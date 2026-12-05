use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_instr_simd128::{decode, Immediate};
use fcmp_interp_simd::{ExecutionOutcome, FuncSig, SimdFunction, TrapReason, ValType, WasmVal};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};
fn uleb(mut x: u32) -> Vec<u8> {
    let mut v = Vec::new();
    loop {
        let b = (x & 127) as u8;
        x >>= 7;
        v.push(if x == 0 { b } else { b | 128 });
        if x == 0 {
            return v;
        }
    }
}
fn sleb(mut x: i64) -> Vec<u8> {
    let mut v = Vec::new();
    loop {
        let b = x as u8 & 127;
        x >>= 7;
        let done = (x == 0 && b & 64 == 0) || (x == -1 && b & 64 != 0);
        v.push(if done { b } else { b | 128 });
        if done {
            return v;
        }
    }
}
fn op(code: u32) -> Vec<u8> {
    let mut b = vec![0xfd];
    b.extend(uleb(code));
    b
}
fn constant(v: WasmVal) -> Vec<u8> {
    let (tag, x) = match v {
        WasmVal::I32(v) => (0x41, sleb(i64::from(v as i32))),
        WasmVal::I64(v) => (0x42, sleb(v as i64)),
        WasmVal::F32Bits(x) => (0x43, x.to_le_bytes().to_vec()),
        WasmVal::F64Bits(x) => (0x44, x.to_le_bytes().to_vec()),
        WasmVal::V128(x) => {
            let mut b = op(12);
            b.extend(x);
            return b;
        }
    };
    let mut b = vec![tag];
    b.extend(x);
    b
}
fn hex(v: &[u8]) -> String {
    let mut s = String::new();
    for x in v {
        write!(s, "{x:02x}").unwrap();
    }
    s
}
struct Case {
    name: String,
    steps: Vec<Vec<u8>>,
    fuel: u64,
}
fn native(cases: &[Case]) {
    let mut input = String::new();
    let mut observed = Vec::new();
    for c in cases {
        writeln!(
            input,
            "{};{}",
            c.fuel,
            c.steps.iter().map(|s| hex(s)).collect::<Vec<_>>().join("/")
        )
        .unwrap();
        let f = SimdFunction::compile(&c.steps.concat(), FuncSig::new(vec![], vec![]), &[], true)
            .unwrap();
        let mut memory: Vec<u8> = (0..65536).map(|i| ((i * 73 + 19) & 255) as u8).collect();
        let (kind, fuel) = match f.execute(&[], &mut memory, c.fuel).unwrap() {
            ExecutionOutcome::Values {
                results,
                remaining_fuel,
            } => {
                assert!(results.is_empty());
                ("ok", remaining_fuel)
            }
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel,
            } => ("fuel", remaining_fuel),
            ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel,
            } => ("oob", remaining_fuel),
            _ => panic!("unexpected trap"),
        };
        observed.push(format!(
            "{kind} {fuel} {} {}",
            fnv1a64(&memory),
            hex(&memory[128..144])
        ));
    }
    let mut child = Command::new("node")
        .arg("-e")
        .arg(include_str!("engine.js"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut pipe = child.stdin.take().unwrap();
    let output = std::thread::scope(|s| {
        s.spawn(move || pipe.write_all(input.as_bytes()).unwrap());
        child.wait_with_output().unwrap()
    });
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let answer = String::from_utf8(output.stdout).unwrap();
    assert_eq!(answer.lines().count(), cases.len());
    for ((c, ours), v8) in cases.iter().zip(observed).zip(answer.lines()) {
        assert_eq!(ours, v8, "{}", c.name);
    }
}
fn width(name: &str) -> usize {
    if name.starts_with("i8x16") || name.contains("8_lane") {
        1
    } else if name.starts_with("i16x8") || name.contains("16_lane") {
        2
    } else if name.starts_with("i32x4") || name.starts_with("f32x4") || name.contains("32_lane") {
        4
    } else {
        8
    }
}
fn vector(name: &str, j: usize, seed: usize, rng: &mut SplitMix64) -> [u8; 16] {
    let mut a = std::array::from_fn(|i| {
        if seed == 0 {
            [0, 0x80, 0xff, 0x7f, 0x81, 1, 0xfe, 0x40][(i + 3 * j) % 8]
        } else {
            rng.next_u64() as u8
        }
    });
    if name.contains("swizzle") && j == 1 {
        return [0, 15, 16, 31, 127, 128, 255, 4, 3, 2, 1, 0, 8, 7, 6, 5];
    }
    if name.contains("q15mulr") && seed == 0 {
        a[..2].copy_from_slice(&i16::MIN.to_le_bytes());
    }
    if name.starts_with('f') {
        let w = if (name.starts_with("f64") && !name.contains("promote")) || name.contains("demote")
        {
            8
        } else {
            4
        };
        for (i, chunk) in a.chunks_exact_mut(w).enumerate() {
            let x = if seed == 0 {
                (3 * i + j + 1) as f64 / 4.
            } else {
                ((rng.next_u64() % 1300) as f64 - 650.) / 17.
            };
            let x = if name.contains("sqrt") || name.contains("div") {
                x.abs() + 0.25
            } else {
                x
            };
            if seed == 2 && (name.ends_with("pmin") || name.ends_with("pmax")) {
                if w == 4 {
                    let bits = if i % 2 == 0 {
                        if j == 0 {
                            0x7fc04567u32
                        } else {
                            0xffc06789
                        }
                    } else if j == 0 {
                        0x80000000
                    } else {
                        0
                    };
                    chunk.copy_from_slice(&bits.to_le_bytes());
                } else {
                    let bits = if i == 0 {
                        if j == 0 {
                            0x7ff8000000004567u64
                        } else {
                            0xfff8000000006789
                        }
                    } else if j == 0 {
                        1u64 << 63
                    } else {
                        0
                    };
                    chunk.copy_from_slice(&bits.to_le_bytes());
                }
            } else if w == 8 {
                chunk.copy_from_slice(&x.to_le_bytes());
            } else {
                chunk.copy_from_slice(&(x as f32).to_le_bytes());
            }
        }
    }
    a
}
fn fixture(code: u32, seed: usize, rng: &mut SplitMix64) -> Option<Case> {
    let mut bytes = op(code);
    let mut probe = bytes.clone();
    probe.extend([0; 18]);
    let (d, _) = decode(&probe).ok()?;
    let name = d.mnemonic();
    let (args, result) = d.signature();
    let last = (16 / width(name) - 1) as u8;
    match d.immediate() {
        Immediate::Constant(_) => bytes.extend((0..16).map(|_| rng.next_u64() as u8)),
        Immediate::Shuffle(_) => bytes.extend((0..16).map(|i| ((i * 13 + seed * 7) % 32) as u8)),
        Immediate::Lane(_) => bytes.push(if seed == 0 { 0 } else { last }),
        Immediate::Memory { lane, .. } => {
            bytes.extend([0, 3]);
            if lane.is_some() {
                bytes.push(if seed == 0 { 0 } else { last });
            }
        }
        Immediate::None => {}
    }
    let mut steps = Vec::new();
    if result.is_some() {
        steps.push(constant(WasmVal::I32(128)));
    }
    for (j, t) in args.into_iter().enumerate() {
        let v = match t {
            ValType::I32 => WasmVal::I32(if matches!(d.immediate(), Immediate::Memory { .. }) {
                if seed == 2 {
                    65532
                } else {
                    21
                }
            } else {
                [
                    (width(name) * 8 - 1) as u32,
                    (width(name) * 8 + 1) as u32,
                    u32::MAX,
                ][seed]
            }),
            ValType::I64 => WasmVal::I64(rng.next_u64()),
            ValType::F32 => WasmVal::F32Bits((3.125_f32 + seed as f32).to_bits()),
            ValType::F64 => WasmVal::F64Bits((8.75_f64 - seed as f64).to_bits()),
            ValType::V128 => WasmVal::V128(vector(name, j, seed, rng)),
            _ => unreachable!(),
        };
        steps.push(constant(v));
    }
    steps.push(bytes);
    if let Some(t) = result {
        match t {
            ValType::I32 => steps.push(op(0x11)),
            ValType::I64 => steps.push(op(0x12)),
            ValType::F32 => steps.push(op(0x13)),
            ValType::F64 => steps.push(op(0x14)),
            ValType::V128 => {}
            _ => unreachable!(),
        }
        steps.push(vec![0xfd, 0x0b, 0, 0]);
    }
    steps.push(vec![0x0b]);
    Some(Case {
        name: format!("{name}/{seed}"),
        steps,
        fuel: 30,
    })
}
#[test]
fn standard_simd_matches_native_wasm_for_every_decoded_opcode() {
    let mut cases = Vec::new();
    let mut rng = SplitMix64::new(0x71ffeedd);
    for code in 0..=255 {
        for seed in 0..3 {
            if let Some(c) = fixture(code, seed, &mut rng) {
                cases.push(c);
            }
        }
    }
    assert_eq!(cases.len(), 236 * 3, "complete standard SIMD opcode set");
    let steps = vec![
        constant(WasmVal::I32(11)),
        constant(WasmVal::V128([0xe3; 16])),
        vec![0xfd, 0x0b, 0, 0],
        vec![0x0b],
    ];
    for fuel in 0..=5 {
        cases.push(Case {
            name: format!("store fuel {fuel}"),
            steps: steps.clone(),
            fuel,
        });
    }
    native(&cases);
}
