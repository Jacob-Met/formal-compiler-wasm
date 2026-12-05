use fcmp_abi::{ExecutionOutcome as Outcome, FuncSig, SplitMix64, TrapReason, ValType, WasmVal};
use fcmp_instr_simd128::{decode, fnv1a64, interpret};
use fcmp_isel_arm64_neon::{compile_module, Compiled};
use std::{fmt::Write, fs, process::Command};

fn leb(mut v: u32) -> Vec<u8> {
    let mut out = vec![];
    loop {
        let low = (v & 127) as u8;
        v >>= 7;
        out.push(low | if v > 0 { 128 } else { 0 });
        if v == 0 {
            return out;
        }
    }
}
fn section(w: &mut Vec<u8>, id: u8, data: &[u8]) {
    w.push(id);
    w.extend(leb(data.len() as u32));
    w.extend(data);
}
fn module(params: &[u8], expr: &[u8]) -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    let mut sig = vec![1, 0x60, params.len() as u8];
    sig.extend(params);
    sig.extend([1, 0x7b]);
    section(&mut w, 1, &sig);
    section(&mut w, 3, &[1, 0]);
    section(&mut w, 5, &[1, 0, 1]);
    let mut body = vec![0];
    body.extend(expr);
    let mut code = vec![1];
    code.extend(leb(body.len() as u32));
    code.extend(body);
    section(&mut w, 10, &code);
    w
}
fn instruction(op: u32) -> Vec<u8> {
    let mut bytes = vec![0xfd];
    bytes.extend(leb(op));
    if op == 13 {
        bytes.extend([31, 1, 16, 2, 17, 15, 3, 18, 19, 4, 20, 21, 5, 22, 6, 7]);
    }
    bytes
}
fn pipeline(op: u32, offset: u32) -> (Vec<u8>, usize) {
    let encoded = instruction(op);
    let n = decode(&encoded)
        .unwrap()
        .0
        .stack_effect()
        .0
        .as_slice()
        .len();
    let mut params = vec![0x7f];
    params.extend(vec![0x7b; n]);
    let mut expr = vec![0x20, 0];
    for i in 1..=n {
        expr.extend([0x20, i as u8]);
    }
    expr.extend(encoded);
    expr.extend([0xfd, 11, 0]);
    expr.extend(leb(offset));
    expr.extend([0x20, 0, 0xfd, 0, 0]);
    expr.extend(leb(offset));
    expr.push(11);
    (module(&params, &expr), n)
}
struct Case {
    args: Vec<WasmVal>,
    memory: Vec<u8>,
    fuel: u64,
}
fn hex(input: &[u8]) -> String {
    input.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}
fn bytes(input: &str) -> Vec<u8> {
    (0..input.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&input[i..i + 2], 16).unwrap())
        .collect()
}

fn run(c: &Compiled, cases: &[Case], tag: &str) -> Vec<(Outcome, Vec<u8>)> {
    let tmp = std::env::temp_dir().join(format!("fcmp-neon-{}-{}", std::process::id(), tag));
    fs::create_dir_all(&tmp).unwrap();
    let src = tmp.join("target.s");
    fs::write(&src, &c.assembly).unwrap();
    let mut input = String::new();
    for e in cases {
        let frame = c
            .frame(&e.args)
            .unwrap()
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        writeln!(
            input,
            "{} {} {} {}",
            hex(&frame),
            hex(&e.memory),
            e.fuel,
            c.result_count()
        )
        .unwrap();
    }
    let stdin = tmp.join("cases");
    fs::write(&stdin, input).unwrap();
    let out = Command::new("python3")
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/target.py"))
        .arg(src)
        .stdin(fs::File::open(stdin).unwrap())
        .output()
        .unwrap();
    fs::remove_dir_all(tmp).unwrap();
    assert!(
        out.status.success(),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let result: Vec<_> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|line| {
            let columns: Vec<_> = line.split_whitespace().collect();
            let cells = bytes(columns[2])
                .chunks_exact(16)
                .map(|x| x.try_into().unwrap())
                .collect::<Vec<_>>();
            (
                c.outcome(
                    columns[0].parse().unwrap(),
                    columns[1].parse().unwrap(),
                    &cells,
                )
                .unwrap(),
                bytes(columns[3]),
            )
        })
        .collect();
    assert_eq!(result.len(), cases.len());
    result
}
fn oracle(op: u32, offset: u32, c: &Case) -> (Outcome, Vec<u8>) {
    let mut mem = c.memory.clone();
    let mut fuel = c.fuel;
    macro_rules! charge {
        () => {{
            if fuel == 0 {
                return (
                    Outcome::Trapped {
                        reason: TrapReason::FuelExhausted,
                        remaining_fuel: 0,
                    },
                    mem,
                );
            }
            fuel -= 1;
        }};
    }
    // First local.get obtains the store address. The remaining gets load the operands.
    for _ in &c.args {
        charge!();
    }
    charge!();
    let sig = FuncSig::new(vec![ValType::V128; c.args.len() - 1], vec![ValType::V128]);
    let Outcome::Values { results, .. } =
        interpret(&instruction(op), &sig, &c.args[1..], true, &mut mem, 1).unwrap()
    else {
        panic!()
    };
    let WasmVal::V128(value) = results[0] else {
        panic!()
    };
    charge!();
    let WasmVal::I32(addr) = c.args[0] else {
        panic!()
    };
    let addr = addr as u64 + offset as u64;
    if addr + 16 > mem.len() as u64 {
        return (
            Outcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel: fuel,
            },
            mem,
        );
    }
    mem[addr as usize..addr as usize + 16].copy_from_slice(&value);
    charge!();
    charge!();
    charge!(); // local.get, v128.load, end
    (
        Outcome::Values {
            results: vec![WasmVal::V128(value)],
            remaining_fuel: fuel,
        },
        mem,
    )
}
fn cases(op: u32, n: usize) -> Vec<Case> {
    let mut rng = SplitMix64::new(0xc0111de ^ op as u64);
    (0..24)
        .map(|i| {
            let addr = match i {
                20 => 48,
                21 => 49,
                22 => u32::MAX,
                _ => 3,
            };
            let mut args = vec![WasmVal::I32(addr)];
            for j in 0..n {
                let mut v = [0u8; 16];
                for b in v.chunks_exact_mut(8) {
                    b.copy_from_slice(&rng.next_u64().to_le_bytes())
                }
                match i {
                    0 => {
                        for b in v.chunks_exact_mut(2) {
                            b.copy_from_slice(&i16::MIN.to_le_bytes())
                        }
                    }
                    1 => {
                        for (k, b) in v.iter_mut().enumerate() {
                            *b = if j == 1 {
                                [0, 15, 16, 17, 127, 128, 255, 4][k % 8]
                            } else {
                                (k * 5 + 3 * j) as u8
                            }
                        }
                    }
                    2 => {
                        for (k, b) in v.chunks_exact_mut(4).enumerate() {
                            b.copy_from_slice(
                                &[
                                    0x7f800001u32 + j as u32,
                                    0x80000000 * (j as u32 & 1),
                                    1,
                                    0xffc81111,
                                ][k]
                                    .to_le_bytes(),
                            )
                        }
                    }
                    3 => {
                        v[..8].copy_from_slice(&(0x7ff0000000000123u64 + j as u64).to_le_bytes());
                        v[8..].copy_from_slice(&((j as u64 & 1) << 63).to_le_bytes())
                    }
                    _ => {}
                }
                args.push(WasmVal::V128(v));
            }
            Case {
                args,
                memory: (0..64).map(|_| rng.next_u64() as u8).collect(),
                fuel: if (10..20).contains(&i) {
                    (i - 10) as u64
                } else {
                    40
                },
            }
        })
        .collect()
}
#[test]
fn emitted_objects_match_wasm_outcomes_and_memory() {
    let ops: Vec<_> = [
        13, 14, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x82, 0xe8, 0xe9, 0xf4, 0xf5,
    ]
    .into_iter()
    .chain(0x7c..=0x7f)
    .chain(0x9c..=0x9f)
    .chain(0xbc..=0xbf)
    .chain(0xdc..=0xdf)
    .chain(0x6e..=0x73)
    .chain(0x8e..=0x93)
    .collect();
    for op in ops {
        let (w, n) = pipeline(op, 0);
        let c = compile_module(&w).unwrap().pop().unwrap();
        let cases = cases(op, n);
        for (i, (actual, mem)) in run(&c, &cases, &format!("op{op}")).into_iter().enumerate() {
            let (expected, reference) = oracle(op, 0, &cases[i]);
            assert_eq!(actual, expected, "op {op:x}, case {i}");
            assert_eq!(fnv1a64(&mem), fnv1a64(&reference), "op {op:x}, case {i}");
            assert_eq!(mem, reference);
        }
    }
}
#[test]
fn changed_machine_opcode_and_wasm_inputs_change_the_result() {
    let op = 0x9d;
    let (w, n) = pipeline(op, 0);
    let mut c = compile_module(&w).unwrap().pop().unwrap();
    let cases = cases(op, n);
    assert!(c.assembly.contains("smull2 v0.8h, v1.16b, v2.16b"));
    c.assembly = c
        .assembly
        .replace("smull2 v0.8h, v1.16b, v2.16b", "smull v0.8h, v1.8b, v2.8b");
    let results = run(&c, &cases, "mutant");
    assert!(results
        .iter()
        .zip(&cases)
        .any(|(a, c)| *a != oracle(op, 0, c)));
}
#[test]
fn address_plus_offset_does_not_wrap() {
    let op = 14;
    let (w, n) = pipeline(op, 1);
    let c = compile_module(&w).unwrap().pop().unwrap();
    let cases = cases(op, n);
    for (result, case) in run(&c, &cases, "offset").into_iter().zip(cases) {
        assert_eq!(result, oracle(op, 1, &case));
    }
}
#[test]
fn malformed_and_unsupported_inputs_return_errors() {
    let (w, _) = pipeline(14, 0);
    for end in 0..w.len() {
        if let Ok(v) = compile_module(&w[..end]) {
            assert!(v.is_empty());
        }
    }
    assert!(compile_module(&module(&[0x7f], &[0x20, 0, 0x20, 0, 0xfd, 14, 11])).is_err());
    assert!(compile_module(&module(
        &[0x7b],
        &[0x20, 0, 0xfd, 0xff, 0xff, 0xff, 0xff, 0xff, 0, 11]
    ))
    .is_err());
    let (w, _) = pipeline(0x53, 0);
    assert!(compile_module(&w).is_err());
}

#[test]
fn conditional_edge_selects_a_real_vector_constant() {
    let mut expr = vec![0x20, 0, 0x04, 0x7b, 0xfd, 12];
    let odd = [0xf7, 1, 3, 2, 6, 8, 1, 0x95, 0xf9, 12, 3, 4, 1, 6, 12, 0xd8];
    expr.extend(odd);
    expr.extend([0x05, 0x20, 1, 0x0b, 0x0b]);
    let w = module(&[0x7f, 0x7b], &expr);
    let c = compile_module(&w).unwrap().pop().unwrap();
    let input = [7; 16];
    let cases: Vec<_> = [0, 1, 0x80000000]
        .into_iter()
        .map(|v| Case {
            args: vec![WasmVal::I32(v), WasmVal::V128(input)],
            memory: vec![9; 16],
            fuel: 20,
        })
        .collect();
    for ((out, mem), case) in run(&c, &cases, "branches").into_iter().zip(cases) {
        assert_eq!(mem, case.memory);
        let expected = if case.args[0] == WasmVal::I32(0) {
            input
        } else {
            odd
        };
        let Outcome::Values { results, .. } = out else {
            panic!()
        };
        assert_eq!(results, [WasmVal::V128(expected)]);
    }
}
