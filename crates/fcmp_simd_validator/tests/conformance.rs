use fcmp_abi::{fnv1a64, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, WasmVal};
use fcmp_instr_simd128::{decode, interpret, CompiledBlock};
use fcmp_simd_validator::{validate_one, CompileError, Frame, ValType};
use std::io::Write;
use std::process::{Command, Stdio};
fn leb(mut x: u32) -> Vec<u8> {
    let mut bytes = Vec::new();
    loop {
        let b = (x & 127) as u8;
        x >>= 7;
        bytes.push(if x == 0 { b } else { b | 128 });
        if x == 0 {
            return bytes;
        }
    }
}
fn pref(code: u32) -> Vec<u8> {
    let mut v = vec![0xfd];
    v.extend(leb(code));
    v
}
fn memory_width(code: u32) -> Option<u32> {
    match code {
        0 | 11 => Some(16),
        1..=6 | 10 | 87 | 91 | 93 => Some(8),
        7 | 84 | 88 => Some(1),
        8 | 85 | 89 => Some(2),
        9 | 86 | 90 | 92 => Some(4),
        _ => None,
    }
}
fn lanes(code: u32) -> Option<u8> {
    match code {
        21..=23 | 84 | 88 => Some(16),
        24..=26 | 85 | 89 => Some(8),
        27 | 28 | 31 | 32 | 86 | 90 => Some(4),
        29 | 30 | 33 | 34 | 87 | 91 => Some(2),
        _ => None,
    }
}
fn instruction(code: u32, r: &mut SplitMix64) -> Vec<u8> {
    let mut b = pref(code);
    if let Some(w) = memory_width(code) {
        b.extend(leb(w.ilog2()));
        b.extend(leb(129));
    }
    if let Some(n) = lanes(code) {
        b.push(n - 1);
    }
    if code == 12 || code == 13 {
        for _ in 0..16 {
            let x = r.next_u64() as u8;
            b.push(if code == 13 { x % 32 } else { x });
        }
    }
    b
}
fn section(w: &mut Vec<u8>, id: u8, p: &[u8]) {
    w.push(id);
    w.extend(leb(p.len() as u32));
    w.extend(p);
}
fn module(body: &[u8], result: Option<ValType>, memory: bool, export: bool) -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    let mut sig = vec![1, 0x60, 0];
    sig.push(result.is_some() as u8);
    if let Some(t) = result {
        sig.push(byte(t));
    }
    section(&mut w, 1, &sig);
    section(&mut w, 3, &[1, 0]);
    if memory {
        section(&mut w, 5, &[1, 0, 1]);
    }
    if export {
        section(
            &mut w,
            7,
            &[2, 3, b'r', b'u', b'n', 0, 0, 3, b'm', b'e', b'm', 2, 0],
        );
    }
    let mut f = vec![0];
    f.extend(body);
    f.push(11);
    let mut code = vec![1];
    code.extend(leb(f.len() as u32));
    code.extend(f);
    section(&mut w, 10, &code);
    w
}
fn byte(t: ValType) -> u8 {
    match t {
        ValType::I32 => 127,
        ValType::I64 => 126,
        ValType::F32 => 125,
        ValType::F64 => 124,
        ValType::V128 => 123,
        ValType::FuncRef => 112,
        ValType::ExternRef => 111,
    }
}
fn push(t: ValType, b: &mut Vec<u8>) {
    match t {
        ValType::I32 => b.extend([0x41, 0]),
        ValType::I64 => b.extend([0x42, 0]),
        ValType::F32 => b.extend([0x43, 0, 0, 0, 0]),
        ValType::F64 => b.extend([0x44, 0, 0, 0, 0, 0, 0, 0, 0]),
        ValType::V128 => {
            b.extend([0xfd, 12]);
            b.extend([0; 16]);
        }
        _ => {
            b.extend([0xd0, byte(t)]);
        }
    }
}
fn hex(bytes: &[u8]) -> String {
    const D: &[u8] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &x in bytes {
        out.push(D[(x >> 4) as usize] as char);
        out.push(D[(x & 15) as usize] as char);
    }
    out
}
fn engine(script: &str, input: String) -> Vec<String> {
    let mut child = Command::new("node")
        .args(["-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(str::to_string)
        .collect()
}
#[derive(Default)]
struct Oracle {
    lines: String,
    labels: Vec<(u32, &'static str, bool)>,
}
impl Oracle {
    fn add(
        &mut self,
        code: u32,
        case: &'static str,
        ok: bool,
        body: &[u8],
        result: Option<ValType>,
        mem: bool,
    ) {
        self.lines.push_str(&hex(&module(body, result, mem, false)));
        self.lines.push('\n');
        self.labels.push((code, case, ok));
    }
    fn check(self) {
        let values=engine("const fs=require('node:fs');for(const s of fs.readFileSync(0,'utf8').trim().split('\\n')) console.log(+WebAssembly.validate(Buffer.from(s,'hex')));",self.lines);
        assert_eq!(values.len(), self.labels.len());
        println!("V8 compared {} full modules", values.len());
        for ((c, name, want), got) in self.labels.into_iter().zip(values) {
            assert_eq!(got, if want { "1" } else { "0" }, "{c:#x} {name}");
        }
    }
}
fn dead(b: &[u8]) -> Vec<u8> {
    let mut v = vec![0];
    v.extend(b);
    v.push(0);
    v
}
fn body(types: &[ValType], inst: &[u8]) -> Vec<u8> {
    let mut b = Vec::new();
    for &ty in types {
        push(ty, &mut b);
    }
    b.extend(inst);
    b
}
fn message(err: CompileError, expected: &str) {
    assert!(
        matches!(err,CompileError::TranslationValidationFailure(ref m)if m.contains(expected)),
        "{err:?}, expected {expected}"
    );
}
#[test]
fn all_opcodes_and_single_field_mutations_match_v8() {
    let mut oracle = Oracle::default();
    let mut rng = SplitMix64::new(0x302cf);
    let mut count = 0;
    let mut reserved = 0;
    for code in 0..=255 {
        let b = instruction(code, &mut rng);
        let raw = decode(&b);
        let mut stack = Vec::new();
        let dead_frame = Frame {
            height: 0,
            unreachable: true,
        };
        let in_dead = validate_one(&b, true, dead_frame, &mut stack);
        oracle.add(
            code,
            "polymorphic floor",
            in_dead.is_ok(),
            &dead(&b),
            None,
            true,
        );
        if raw.is_err() {
            message(in_dead.unwrap_err(), "reserved");
            reserved += 1;
            continue;
        }
        let (d, used) = raw.unwrap();
        assert_eq!(used, b.len());
        assert_eq!(in_dead.unwrap().1, used);
        count += 1;
        let (args, result) = d.signature();
        let frame = Frame {
            height: 1,
            unreachable: false,
        };
        let mut initial = vec![Some(ValType::ExternRef)];
        initial.extend(args.iter().copied().map(Some));
        let mut valid = initial.clone();
        let (_, used) = validate_one(&b, true, frame, &mut valid).unwrap();
        assert_eq!(used, b.len());
        assert_eq!(&valid[1..], result.map(Some).as_slice());
        oracle.add(code, "reachable", true, &body(&args, &b), result, true);
        for (which, &expected) in args.iter().enumerate() {
            let wrong = if expected == ValType::I64 {
                ValType::F64
            } else {
                ValType::I64
            };
            let mut types = args.clone();
            types[which] = wrong;
            let mut snapshot = initial.clone();
            snapshot[which + 1] = Some(wrong);
            let mut stack = snapshot.clone();
            assert_eq!(
                validate_one(&b, true, frame, &mut stack).unwrap_err(),
                CompileError::OperandStackTypeMismatch {
                    expected,
                    actual: Some(wrong)
                }
            );
            assert_eq!(stack, snapshot);
            oracle.add(
                code,
                "wrong operand",
                false,
                &body(&types, &b),
                result,
                true,
            );
        }
        if let Some(&last) = args.last() {
            let wrong = if last == ValType::I32 {
                ValType::F64
            } else {
                ValType::I32
            };
            let mut st = vec![Some(wrong)];
            assert_eq!(
                validate_one(&b, true, dead_frame, &mut st).unwrap_err(),
                CompileError::OperandStackTypeMismatch {
                    expected: last,
                    actual: Some(wrong)
                }
            );
            let mut body = vec![0];
            push(wrong, &mut body);
            body.extend(&b);
            body.push(0);
            oracle.add(
                code,
                "known operand in unreachable code",
                false,
                &body,
                None,
                true,
            );
            let mut not_enough: Vec<_> = args[1..].iter().copied().map(Some).collect();
            assert_eq!(
                validate_one(&b, true, Frame::default(), &mut not_enough).unwrap_err(),
                CompileError::OperandStackTypeMismatch {
                    expected: args[0],
                    actual: None
                }
            );
        }
        if let Some(n) = lanes(code) {
            let mut bad = b.clone();
            *bad.last_mut().unwrap() = n;
            message(
                validate_one(&bad, true, dead_frame, &mut vec![]).unwrap_err(),
                "lane index",
            );
            oracle.add(code, "lane at upper bound", false, &dead(&bad), None, true);
        }
        if let Some(w) = memory_width(code) {
            let mut bad = b.clone();
            bad[pref(code).len()] = (w.ilog2() + 1) as u8;
            message(
                validate_one(&bad, true, dead_frame, &mut vec![]).unwrap_err(),
                "alignment",
            );
            oracle.add(code, "oversized alignment", false, &dead(&bad), None, true);
            let mut no_mem = initial.clone();
            assert_eq!(
                validate_one(&b, false, frame, &mut no_mem).unwrap_err(),
                CompileError::UnknownIndex {
                    kind: "memory",
                    index: 0
                }
            );
            assert_eq!(no_mem, initial);
            oracle.add(code, "memory missing", false, &dead(&b), None, false);
        }
        if code == 13 {
            for lane in 0..16 {
                let mut bad = b.clone();
                bad[2 + lane] = 32;
                message(
                    validate_one(&bad, true, dead_frame, &mut vec![]).unwrap_err(),
                    "shuffle",
                );
                oracle.add(code, "shuffle selector 32", false, &dead(&bad), None, true);
            }
        }
    }
    assert_eq!((count, reserved), (236, 20));
    oracle.check();
}
#[test]
fn binary_boundaries_and_atomic_frame_floor() {
    let mut r = SplitMix64::new(556);
    let frame = Frame {
        height: 1,
        unreachable: true,
    };
    for op in [0, 11, 12, 13, 21, 34, 84, 91, 92, 93, 0xff] {
        let b = instruction(op, &mut r);
        for len in 0..b.len() {
            let mut s = vec![Some(ValType::I64)];
            assert!(
                validate_one(&b[..len], true, frame, &mut s).is_err(),
                "op {op} prefix {len}"
            );
            assert_eq!(s, [Some(ValType::I64)]);
        }
    }
    for b in [
        [0xfd, 0x80, 0x80, 0x80, 0x80, 0x10],
        [0xfd, 0x80, 0x80, 0x80, 0x80, 0x80],
    ] {
        assert_eq!(
            validate_one(&b, true, frame, &mut vec![None]).unwrap_err(),
            CompileError::InvalidLeb128Encoding
        );
    }
    let b = [0xfd, 0xcd, 0x80, 0x80, 0x80, 0, 0x0b];
    let mut s = vec![Some(ValType::I64)];
    let (i, n) = validate_one(&b, true, frame, &mut s).unwrap();
    assert_eq!((i.opcode(), n), (0x4d, 6));
    assert_eq!(s, [Some(ValType::I64), Some(ValType::V128)]);
    message(
        validate_one(&pref(256), true, frame, &mut vec![None]).unwrap_err(),
        "reserved",
    );
    let mut s = vec![Some(ValType::V128)];
    let before = s.clone();
    assert_eq!(
        validate_one(
            &[0xfd, 0x4d],
            true,
            Frame {
                height: 1,
                unreachable: false
            },
            &mut s
        )
        .unwrap_err(),
        CompileError::OperandStackTypeMismatch {
            expected: ValType::V128,
            actual: None
        }
    );
    assert_eq!(s, before);
    assert!(validate_one(
        &[0xfd, 0x4d],
        true,
        Frame {
            height: 2,
            unreachable: true
        },
        &mut s
    )
    .is_err());
    assert_eq!(s, before);
}
fn i32_const(v: u32, b: &mut Vec<u8>) {
    b.push(0x41);
    let mut n = v as i32;
    loop {
        let byte = (n as u8) & 127;
        n >>= 7;
        let done = (n == 0 && byte & 64 == 0) || (n == -1 && byte & 64 != 0);
        b.push(if done { byte } else { byte | 128 });
        if done {
            break;
        }
    }
}
#[test]
fn validated_lane_programs_preserve_results_traps_fuel_and_memory_hash() {
    let mut rng = SplitMix64::new(0x155676);
    let mut cases = String::new();
    let mut expected = Vec::new();
    let (mut successes, mut traps) = (0, 0);
    for seed in 0..32 {
        let lane_code = 84 + (seed % 4);
        let width = memory_width(lane_code).unwrap();
        let inside = 65536 - width - 1;
        let source = if seed % 8 >= 4 { inside + 1 } else { inside };
        let dest = if seed % 7 == 0 { 65521 } else { 32 };
        let vector = std::array::from_fn(|_| rng.next_u64() as u8);
        let result_bits: [u8; 16] = std::array::from_fn(|_| rng.next_u64() as u8);
        let args = [
            WasmVal::I32(dest),
            WasmVal::I32(source),
            WasmVal::V128(vector),
        ];
        let sig = FuncSig::new(
            vec![ValType::I32, ValType::I32, ValType::V128],
            vec![ValType::I32],
        );
        let mut ops = pref(lane_code);
        ops.extend([width.ilog2() as u8, 1, (16 / width - 1) as u8]);
        ops.extend([0xfd, 11, 4, 0, 0xfd, 12]);
        ops.extend(result_bits);
        ops.extend([0xfd, 27, (seed % 4) as u8]);
        let mut stack: Vec<_> = sig.params.iter().copied().map(Some).collect();
        let mut rest = ops.as_slice();
        while !rest.is_empty() {
            let (_, used) = validate_one(rest, true, Frame::default(), &mut stack).unwrap();
            rest = &rest[used..];
        }
        assert_eq!(stack, [Some(ValType::I32)]);
        let mut mem: Vec<_> = (0..65536).map(|i| (i * 37 + 11) as u8).collect();
        let mut other = mem.clone();
        let mut limited = mem.clone();
        let compiled = CompiledBlock::compile(&ops, sig.clone(), true).unwrap();
        let result = compiled.execute(&args, &mut mem, 7).unwrap();
        assert_eq!(
            result,
            interpret(&ops, &sig, &args, true, &mut other, 7).unwrap()
        );
        assert_eq!(mem, other);
        let expected_prefix = match result {
            ExecutionOutcome::Values {
                results,
                remaining_fuel: 3,
            } => {
                successes += 1;
                let [WasmVal::I32(value)] = results[..] else {
                    panic!("expected single i32")
                };
                value.to_string()
            }
            ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel,
            } => {
                traps += 1;
                assert_eq!(remaining_fuel, if source > inside { 6 } else { 5 });
                "trap".into()
            }
            other => panic!("unexpected result {other:?}"),
        };
        let before = fnv1a64(&limited);
        assert_eq!(
            compiled.execute(&args, &mut limited, 0).unwrap(),
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: 0
            }
        );
        assert_eq!(fnv1a64(&limited), before);
        let mut b = Vec::new();
        i32_const(dest, &mut b);
        i32_const(source, &mut b);
        b.extend([0xfd, 12]);
        b.extend(vector);
        b.extend(ops);
        cases.push_str(&hex(&module(&b, Some(ValType::I32), true, true)));
        cases.push('\n');
        expected.push(format!("{expected_prefix}|{:016x}", fnv1a64(&mem)));
    }
    let script = r#"const fs=require('node:fs');for(const line of fs.readFileSync(0,'utf8').trim().split('\n')){
  const m=new WebAssembly.Module(Buffer.from(line,'hex'));const e=new WebAssembly.Instance(m).exports;
  const mem=new Uint8Array(e.mem.buffer);for(let i=0;i<mem.length;i++)mem[i]=(i*37+11)&255;
  let value;try{value=String(e.run()>>>0);}catch(err){if(!(err instanceof WebAssembly.RuntimeError)||!String(err).includes('out of bounds'))throw err;value='trap';}
  let hash=0xcbf29ce484222325n;for(const byte of mem)hash=BigInt.asUintN(64,(hash^BigInt(byte))*0x100000001b3n);
  console.log(value+'|'+hash.toString(16).padStart(16,'0'));
 }"#;
    assert_eq!(engine(script, cases), expected);
    assert!(successes > 0 && traps > 0);
    println!(
        "V8 execution: {successes} returned, {traps} trapped; all 32 full-memory hashes agree"
    );
}
