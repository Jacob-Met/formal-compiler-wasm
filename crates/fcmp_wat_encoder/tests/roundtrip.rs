use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_wat_encoder::{
    assemble, CompileError, Export, FuncSig, Numeric, Op, ValType, WasmModuleBuilder,
};
mod common;
use common::run;

fn checked(program: &str, args: &[&str], input: &[u8]) -> Vec<u8> {
    let r = run(program, args, input);
    assert!(
        r.status.success(),
        "{program}: {}",
        String::from_utf8_lossy(&r.stderr)
    );
    r.stdout
}
fn independent(wat: &str) -> Vec<u8> {
    checked("wat2wasm", &["--output=-", "-"], wat.as_bytes())
}
fn disassemble(binary: &[u8]) -> String {
    String::from_utf8(checked("wasm2wat", &["-"], binary)).unwrap()
}

const SAMPLE: &str = r#"(module
  (; outer (; nested ;) comment ;)
  (memory (export "mem") 1 1)
  (data (i32.const 8) "\00\ff\22archive")
  (func $fold (export "潮\u{1f30a}") (param $count i32) (param $fuel i32) (result i32 i32)
      (local $sum i32)
      (block $done
        (loop $again
          (br_if $done (i32.eqz (local.get $count)))
          (local.set $sum (i32.add (local.get $count) (local.get $sum)))
          (local.set $count (i32.sub (local.get $count) (i32.const 1)))
          (local.set $fuel (i32.sub (local.get $fuel) (i32.const 1)))
          (br $again)))
      (i32.store offset=4 align=4 (i32.const 0) (local.get $sum))
      (if (result i32) (local.get $sum)
        (then (call $identity (local.get $sum))) (else (i32.const 0)))
      (local.get $fuel))
  (func $identity (param i32) (result i32) local.get 0)
  (func (export "trap") (param $fuel i32)
      (i32.store (i32.const 0) (i32.sub (local.get $fuel) (i32.const 1)))
      unreachable)
  (func (export "lane") (result i32)
      (i32x4.extract_lane 2 (i32x4.add
        (v128.const i32x4 1 2 3 4)
        (v128.const i32x4 -8 7 10 1)))))"#;

const EXEC: &str = r#"const b=require('fs').readFileSync(0);
const e=new WebAssembly.Instance(new WebAssembly.Module(b)).exports;
const n=Number(process.argv[1]), f=Number(process.argv[2]);
const r=e['潮🌊'](n,f);
function hash() {let h=0xcbf29ce484222325n;for(const v of new Uint8Array(e.mem.buffer))h=BigInt.asUintN(64,(h^BigInt(v))*0x100000001b3n); return h;}
console.log(r[0],r[1],hash().toString(),e.lane());
try {e.trap(f);throw Error('missing trap');}catch(t){if(!(t instanceof WebAssembly.RuntimeError)||!t.message.includes('unreachable'))throw t;}
console.log(new DataView(e.mem.buffer).getUint32(0,true),hash().toString());"#;

fn outcomes(wasm: &[u8], n: u32, fuel: u32) -> (ExecutionOutcome, u64, i32, ExecutionOutcome, u64) {
    let output = checked(
        "node",
        &["-e", EXEC, &n.to_string(), &fuel.to_string()],
        wasm,
    );
    let v: Vec<u64> = std::str::from_utf8(&output)
        .unwrap()
        .split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect();
    (
        ExecutionOutcome::Values {
            results: vec![WasmVal::I32(v[0] as u32)],
            remaining_fuel: v[1],
        },
        v[2],
        v[3] as i32,
        ExecutionOutcome::Trapped {
            reason: TrapReason::UnreachableExecuted,
            remaining_fuel: v[4],
        },
        v[5],
    )
}

#[test]
fn structured_simd_unicode_memory_and_metered_outcomes_survive_two_decoders() {
    let ours = assemble(SAMPLE).unwrap();
    assert_eq!(ours, assemble(SAMPLE).unwrap());
    let reference = independent(SAMPLE);
    checked("wasm-validate", &["-"], &ours);
    let decoded = WasmModuleBuilder::decode(&ours).unwrap().encode().unwrap();
    assert_eq!(ours, decoded);
    let translated = assemble(&disassemble(&reference)).unwrap();
    let mut rng = SplitMix64::new(0x357e);
    for n in [0, 1, (rng.next_u64() % 31 + 2) as u32] {
        let fuel = 73;
        let sum = n * (n + 1) / 2;
        let mut memory = vec![0; 65536];
        memory[8..18].copy_from_slice(b"\0\xff\"archive");
        memory[4..8].copy_from_slice(&sum.to_le_bytes());
        let hash = fnv1a64(&memory);
        memory[..4].copy_from_slice(&(fuel - 1u32).to_le_bytes());
        let expected = (
            ExecutionOutcome::Values {
                results: vec![WasmVal::I32(sum)],
                remaining_fuel: (fuel - n) as u64,
            },
            hash,
            13,
            ExecutionOutcome::Trapped {
                reason: TrapReason::UnreachableExecuted,
                remaining_fuel: (fuel - 1) as u64,
            },
            fnv1a64(&memory),
        );
        for bytes in [&ours, &reference, &translated] {
            assert_eq!(outcomes(bytes, n, fuel), expected);
        }
    }
}

#[test]
fn programmatic_single_opcode_mutation_changes_independent_execution() {
    fn module(op: Numeric) -> Vec<u8> {
        let mut b = WasmModuleBuilder::new();
        let f = b
            .function(
                FuncSig::new(vec![ValType::I32, ValType::I32], vec![ValType::I32]),
                &[],
                vec![Op::LocalGet(0), Op::LocalGet(1), Op::Numeric(op)],
            )
            .unwrap();
        b.export("apply", Export::Function(f));
        b.encode().unwrap()
    }
    let a = module(Numeric::I32Add);
    let b = module(Numeric::I32Sub);
    assert_eq!(a.len(), b.len());
    assert_eq!(a.iter().zip(&b).filter(|(x, y)| x != y).count(), 1);
    let script="const e=new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync(0))).exports;console.log(e.apply(123,57));";
    assert_eq!(checked("node", &["-e", script], &a), b"180\n");
    assert_eq!(checked("node", &["-e", script], &b), b"66\n");
}

#[test]
fn leb_boundaries_utf8_byte_lengths_and_float_bits_match_the_reference() {
    let mut corpus = String::from("(module ");
    for byte_len in [3, 4, 126, 127, 128, 129, 16383, 16384] {
        let name = "z".repeat(byte_len - "潮".len()) + "潮";
        let field = format!(r#"(func (export "{name}") (result i32) i32.const -2147483648)"#);
        let single = assemble(&format!("(module {field})")).unwrap();
        assert_eq!(
            WasmModuleBuilder::decode(&single)
                .unwrap()
                .encode()
                .unwrap(),
            single
        );
        corpus.push_str(&field);
    }
    for (t, values) in [
        (
            "i32",
            vec![
                "0",
                "63",
                "64",
                "-64",
                "-65",
                "127",
                "128",
                "0xffffffff",
                "-0x80000000",
            ],
        ),
        (
            "i64",
            vec![
                "-9223372036854775808",
                "0xffffffffffffffff",
                "9223372036854775807",
                "8192",
                "-8193",
            ],
        ),
        (
            "f32",
            vec![
                "-0.0",
                "0x1.000001p0",
                "0x1.000003p0",
                "0x1p-149",
                "0x1p-150",
                "nan:0x400001",
            ],
        ),
        (
            "f64",
            vec![
                "-inf",
                "0x1.0000000000001p0",
                "0x1p-1074",
                "-0x1p-1075",
                "nan:0x8000000000001",
            ],
        ),
    ] {
        for v in values {
            corpus.push_str(&format!("(func (result {t}) {t}.const {v})"));
        }
    }
    corpus.push(')');
    let actual = assemble(&corpus).unwrap();
    let reference = independent(&corpus);
    assert!(
        actual == reference,
        "encoded boundary corpus differs from WABT"
    );
}

#[test]
fn malformed_sections_indices_types_controls_and_lanes_return_errors() {
    for txt in [
        "(module (func (result i64) i32.const 0))",
        "(module (func br 1))",
        "(module (func local.get 0 drop))",
        "(module (func (if (result i32) (i32.const 1) (then (i32.const 1))) drop))",
        "(module (func i32.const 1))",
        "(module (func i32.const 0 i32.load drop))",
        "(module (memory 1) (func i32.const 0 i32.load align=8 drop))",
        "(module (func v128.const i32x4 1 2 3 4 i32x4.extract_lane 4 drop))",
        "(module (func (export \"x\")) (func (export \"x\")))",
        "(module (func (local $x i32) (local $x i64)))",
        "(module (func (block $x br $missing)))",
        "(module (func else))",
        "(module (export \"\\ff\" (func 0)))",
        "(module (func)) (module)",
    ] {
        assert!(assemble(txt).is_err(), "{txt}");
        assert!(
            !run("wat2wasm", &["--output=-", "-"], txt.as_bytes())
                .status
                .success(),
            "{txt}"
        );
    }
    let wasm = assemble(SAMPLE).unwrap();
    for n in 0..wasm.len() {
        let _ = WasmModuleBuilder::decode(&wasm[..n]);
    }
    for extra in [
        &[1u8, 0x80, 0x80, 0x80, 0x80, 0x10][..],
        &[1, 2, 1],
        &[1, 0],
        &[1, 1, 0, 1, 1, 0],
        &[0, 2, 1, 0xff],
        &[3, 2, 1, 0],
    ] {
        let broken = [&b"\0asm\x01\0\0\0"[..], extra].concat();
        assert!(WasmModuleBuilder::decode(&broken).is_err());
    }
    let padded = [&b"\0asm\x01\0\0\0"[..], &[1, 0x81, 0, 0]].concat();
    checked("wasm-validate", &["-"], &padded);
    assert!(WasmModuleBuilder::decode(&padded).is_ok());
    let m = assemble("(module (func (result i32) i32.const 0))").unwrap();
    let i = m.iter().rposition(|x| *x == 65).unwrap();
    let mut changed = m.clone();
    changed[i] = 66;
    assert!(matches!(
        WasmModuleBuilder::decode(&changed),
        Err(CompileError::OperandStackTypeMismatch { .. })
    ));
    assert!(!run("wasm-validate", &["-"], &changed).status.success());
}
