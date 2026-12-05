use fcmp_abi::{fnv1a64, CompileError, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_module_sections::parse_module;
use std::io::Write;
use std::process::{Command, Output, Stdio};
fn run(exe: &str, args: &[&str], input: &[u8]) -> Output {
    let mut p = Command::new(exe)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("test oracle installed");
    p.stdin.take().unwrap().write_all(input).unwrap();
    p.wait_with_output().unwrap()
}
fn wat(text: &str) -> Vec<u8> {
    let x = run("wat2wasm", &["-", "--output=-"], text.as_bytes());
    assert!(x.status.success(), "{}", String::from_utf8_lossy(&x.stderr));
    x.stdout
}
fn section(buf: &mut Vec<u8>, id: u8, payload: &[u8]) {
    assert!(payload.len() < 128);
    buf.extend_from_slice(&[id, payload.len() as u8]);
    buf.extend_from_slice(payload);
}
fn check_external(bytes: &[u8]) -> bool {
    run(
        "wasm-validate",
        &["--ignore-custom-section-errors", "-"],
        bytes,
    )
    .status
    .success()
}
#[test]
fn exact_consumption_and_independent_section_order() {
    let mut legal = b"\0asm\x01\0\0\0".to_vec();
    section(&mut legal, 0, &[1, b'x', 17, 18]);
    for id in [1, 2, 3, 4, 5, 6, 7, 9, 12, 10, 11] {
        section(&mut legal, id, &[0]);
        section(&mut legal, 0, &[0]);
    }
    assert!(check_external(&legal));
    let m = parse_module(&legal).unwrap();
    assert_eq!(m.encode(), legal);
    let head = &legal[..8];
    // Compare every pair of section ranks with an independent V8 decoder in
    // one process. An intervening custom section must leave the rank unchanged.
    let ids = [1, 2, 3, 4, 5, 6, 7, 9, 12, 10, 11];
    let mut corpus = String::new();
    let mut expected = Vec::new();
    for (i, &a) in ids.iter().enumerate() {
        for (j, &b) in ids.iter().enumerate() {
            let mut buf = head.to_vec();
            section(&mut buf, a, &[0]);
            section(&mut buf, 0, &[0]);
            section(&mut buf, b, &[0]);
            assert_eq!(parse_module(&buf).is_ok(), i < j);
            for byte in buf {
                use std::fmt::Write;
                write!(corpus, "{byte:02x}").unwrap();
            }
            corpus.push(char::from(10));
            expected.push(if i < j { "1" } else { "0" });
        }
    }
    let script = r#"for(const hex of require('node:fs').readFileSync(0,'utf8').trim().split(/\s+/)) {
        console.log(WebAssembly.validate(Buffer.from(hex,'hex'))?'1':'0');
    }"#;
    let oracle = run("node", &["-e", script], corpus.as_bytes());
    assert!(oracle.status.success());
    assert_eq!(
        String::from_utf8(oracle.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        expected
    );
    for suffix in [&[1, 2, 0, 0][..], &[1, 2, 0][..], &[1, 1, 1][..]] {
        let buf = [head, suffix].concat();
        assert!(!check_external(&buf));
        assert!(matches!(
            parse_module(&buf),
            Err(CompileError::SectionBoundsMismatch { section_id: 1, .. })
        ));
    }
    // Wasm permits redundant value-preserving LEB padding. Re-encoding a
    // section length canonicalizes it while preserving the custom payload.
    let padded = [head, &[0, 0x81, 0, 0]].concat();
    let canonical = parse_module(&padded).unwrap().encode();
    assert_eq!(canonical, [head, &[0, 1, 0]].concat());
    assert!(check_external(&canonical));
}
#[test]
fn declarations_control_and_reference_checks_match_independent_validator() {
    let samples=[
  "(module (import \"m\" \"v\" (global i32)) (global i32 (global.get 0)) (memory 1) (data (global.get 0) \"A\"))",
  "(module (type $f (func (param i32) (result i32))) (table 1 funcref) (func $f (type $f) local.get 0) (elem (i32.const 0) func $f) (func (param i32) (result i32) local.get 0 i32.const 0 call_indirect (type $f)))",
  "(module (table 2 externref) (elem externref (ref.null extern)) (func ref.null extern i32.const 1 table.grow 0 drop) (func (result v128) v128.const i32x4 1 2 3 4 v128.not))",
  "(module (func (param i32 i64) (result i64) local.get 0 local.get 1 block (param i32 i64) (result i64) local.set 1 drop local.get 1 end))",
  "(module (func $f) (elem declare func $f) (func (result funcref) ref.func $f))",
  "(module (func (result i32) unreachable select))",
 ];
    for source in samples {
        let b = wat(source);
        assert!(check_external(&b));
        assert!(
            parse_module(&b).is_ok(),
            "{source}: {:?}",
            parse_module(&b).err()
        );
    }
    let good = wat("(module (func (export \"f\") (result i32) i32.const 7))");
    let original = parse_module(&good).unwrap();
    for (id, changed) in [
        (3, vec![1, 1]),
        (7, vec![1, 1, b'f', 0, 1]),
        (10, vec![1, 4, 0, 0x42, 7, 0x0b]),
        (10, vec![1, 4, 0, 0x20, 0, 0x0b]),
        (10, vec![0]),
    ] {
        let mut b = good[..8].to_vec();
        for sec in original.sections() {
            section(
                &mut b,
                sec.id,
                if sec.id == id { &changed } else { sec.payload },
            );
        }
        assert!(!check_external(&b));
        assert!(
            parse_module(&b).is_err(),
            "section {id} must reject wrong type or index"
        );
    }
    // Start references by themselves do not declare a ref.func target.
    let mut start = good[..8].to_vec();
    for (id, v) in [
        (1, &[1, 0x60, 0, 0][..]),
        (3, &[1, 0][..]),
        (8, &[0][..]),
        (10, &[1, 5, 0, 0xd2, 0, 0x1a, 0x0b][..]),
    ] {
        section(&mut start, id, v);
    }
    assert!(parse_module(&start).is_err());
    assert!(!check_external(&start));
}
const PROGRAM: &str = r#"(module
 (memory (export "memory") 1)
 (global $fuel (export "fuel") (mut i32) (i32.const 17))
 (data (i32.const 4) "AB") (data $passive "xy")
 (func (export "go") (param $x i32) (result i32)
  global.get $fuel i32.const 1 i32.sub global.set $fuel
  local.get $x i32.eqz if unreachable end
  i32.const 12 i32.const 0 i32.const 2 memory.init $passive
  i32.const 20 local.get $x i32.const 3 i32.mul i32.store
  i32.const 20 i32.load))"#;
fn execute(bytes: &[u8], inputs: &[u32]) -> Vec<(ExecutionOutcome, u64)> {
    let js = r#"const fs=require('node:fs');let m=new WebAssembly.Module(fs.readFileSync(0));
 for(const str of process.argv.slice(1)){
   const i=new WebAssembly.Instance(m); let value;
   try{value=String(i.exports.go(Number(str))>>>0);}catch(e){if(!(e instanceof WebAssembly.RuntimeError)||!e.message.includes('unreachable'))throw e;value='trap';}
   let hi=0xcbf29ce4, lo=0x84222325;
   for(const b of new Uint8Array(i.exports.memory.buffer)){
      lo=(lo^b)>>>0;
      const product=lo*435;
      hi=(Math.imul(hi,435)+Math.imul(lo,256)+Math.floor(product/4294967296))>>>0;
      lo=product>>>0;
   }
   console.log(value,i.exports.fuel.value,hi.toString(16)+lo.toString(16).padStart(8,'0'));
 }"#;
    let values = inputs.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    let mut args = vec!["-e", js];
    args.extend(values.iter().map(String::as_str));
    let r = run("node", &args, bytes);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    String::from_utf8(r.stdout)
        .unwrap()
        .lines()
        .map(|line| {
            let fields = line.split_whitespace().collect::<Vec<_>>();
            let fuel = fields[1].parse().unwrap();
            let outcome = if fields[0] == "trap" {
                ExecutionOutcome::Trapped {
                    reason: TrapReason::UnreachableExecuted,
                    remaining_fuel: fuel,
                }
            } else {
                ExecutionOutcome::Values {
                    results: vec![WasmVal::I32(fields[0].parse().unwrap())],
                    remaining_fuel: fuel,
                }
            };
            (outcome, u64::from_str_radix(fields[2], 16).unwrap())
        })
        .collect()
}
#[test]
fn loaded_serialized_module_preserves_v8_outcomes_and_all_memory_bytes() {
    let original = wat(PROGRAM);
    let module = parse_module(&original).unwrap();
    let mut bytes = original[..8].to_vec();
    section(&mut bytes, 0, &[2, b'p', b'1', 42]);
    for sec in module.sections() {
        section(&mut bytes, sec.id, sec.payload);
    }
    let loaded = parse_module(&bytes).unwrap();
    assert_eq!(loaded.function_types().len(), 1);
    assert_eq!(
        loaded.exports().iter().map(|e| e.name).collect::<Vec<_>>(),
        ["memory", "fuel", "go"]
    );
    let rebuilt = loaded.encode();
    assert!(check_external(&rebuilt));
    let mut inputs = vec![0];
    for seed in [0, 2117, 53281, u64::MAX] {
        let mut rng = SplitMix64::new(seed);
        inputs.extend((0..20).map(|_| rng.next_u64() as u32));
    }
    let expected = inputs
        .iter()
        .map(|&x| {
            let mut mem = vec![0; 65536];
            mem[4..6].copy_from_slice(b"AB");
            let result = if x == 0 {
                ExecutionOutcome::Trapped {
                    reason: TrapReason::UnreachableExecuted,
                    remaining_fuel: 16,
                }
            } else {
                let y = x.wrapping_mul(3);
                mem[12..14].copy_from_slice(b"xy");
                mem[20..24].copy_from_slice(&y.to_le_bytes());
                ExecutionOutcome::Values {
                    results: vec![WasmVal::I32(y)],
                    remaining_fuel: 16,
                }
            };
            (result, fnv1a64(&mem))
        })
        .collect::<Vec<_>>();
    assert_eq!(execute(&original, &inputs), expected);
    assert_eq!(execute(&rebuilt, &inputs), expected);
}
