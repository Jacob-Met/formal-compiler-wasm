use fcmp_abi::{fnv1a64, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, ValType, WasmVal};
use fcmp_instr_scalar::decode_one;
use fcmp_interp_alu::{evaluate, AluError, ScalarFunction};
use std::{
    fmt::Write,
    io::Write as IoWrite,
    process::{Command, Stdio},
};

fn opcode(n: u16) -> Vec<u8> {
    if n >= 256 {
        vec![0xfc, (n - 256) as u8]
    } else {
        vec![n as u8]
    }
}
fn shape(n: u16) -> (char, usize, char) {
    match n {
        0x45 => ('i', 1, 'i'),
        0x46..=0x4f => ('i', 2, 'i'),
        0x50 => ('l', 1, 'i'),
        0x51..=0x5a => ('l', 2, 'i'),
        0x5b..=0x60 => ('f', 2, 'i'),
        0x61..=0x66 => ('d', 2, 'i'),
        0x67..=0x69 => ('i', 1, 'i'),
        0x6a..=0x78 => ('i', 2, 'i'),
        0x79..=0x7b => ('l', 1, 'l'),
        0x7c..=0x8a => ('l', 2, 'l'),
        0x8b..=0x91 => ('f', 1, 'f'),
        0x92..=0x98 => ('f', 2, 'f'),
        0x99..=0x9f => ('d', 1, 'd'),
        0xa0..=0xa6 => ('d', 2, 'd'),
        0xa7 => ('l', 1, 'i'),
        0xa8 | 0xa9 | 256 | 257 => ('f', 1, 'i'),
        0xaa | 0xab | 258 | 259 => ('d', 1, 'i'),
        0xac | 0xad => ('i', 1, 'l'),
        0xae | 0xaf | 260 | 261 => ('f', 1, 'l'),
        0xb0 | 0xb1 | 262 | 263 => ('d', 1, 'l'),
        0xb2 | 0xb3 => ('i', 1, 'f'),
        0xb4 | 0xb5 => ('l', 1, 'f'),
        0xb6 => ('d', 1, 'f'),
        0xb7 | 0xb8 => ('i', 1, 'd'),
        0xb9 | 0xba => ('l', 1, 'd'),
        0xbb => ('f', 1, 'd'),
        0xbc => ('f', 1, 'i'),
        0xbd => ('d', 1, 'l'),
        0xbe => ('i', 1, 'f'),
        0xbf => ('l', 1, 'd'),
        0xc0 | 0xc1 => ('i', 1, 'i'),
        0xc2..=0xc4 => ('l', 1, 'l'),
        _ => panic!("opcode"),
    }
}
fn val(kind: char, bits: u64) -> WasmVal {
    match kind {
        'i' => WasmVal::I32(bits as u32),
        'l' => WasmVal::I64(bits),
        'f' => WasmVal::F32Bits(bits as u32),
        'd' => WasmVal::F64Bits(bits),
        _ => panic!("kind"),
    }
}
fn bits(v: WasmVal) -> u64 {
    match v {
        WasmVal::I32(v) | WasmVal::F32Bits(v) => v.into(),
        WasmVal::I64(v) | WasmVal::F64Bits(v) => v,
        _ => panic!("vector"),
    }
}
fn function(n: u16) -> ScalarFunction {
    let (i, c, o) = shape(n);
    let mut body = Vec::new();
    for k in 0..c {
        body.extend([0x20, k as u8]);
    }
    body.extend(opcode(n));
    body.push(0x0b);
    ScalarFunction::compile(
        &body,
        FuncSig::new(vec![val(i, 0).val_type(); c], vec![val(o, 0).val_type()]),
    )
    .unwrap()
}
fn outcome(n: u16, args: &[u64]) -> ExecutionOutcome {
    let (k, _, _) = shape(n);
    function(n)
        .execute(&args.iter().map(|&v| val(k, v)).collect::<Vec<_>>(), 10)
        .unwrap()
}
#[test]
fn edge_cases_and_atomic_errors() {
    use TrapReason::*;
    for (div, rem, min, minus, kind) in [
        (0x6d, 0x6f, 1u64 << 31, u32::MAX as u64, 'i'),
        (0x7f, 0x81, 1u64 << 63, u64::MAX, 'l'),
    ] {
        assert_eq!(
            outcome(div, &[min, minus]),
            ExecutionOutcome::Trapped {
                reason: IntegerConversionOverflow,
                remaining_fuel: 7
            }
        );
        assert_eq!(
            outcome(rem, &[min, minus]),
            ExecutionOutcome::Values {
                results: vec![val(kind, 0)],
                remaining_fuel: 6
            }
        );
        for op in [div, rem] {
            let (instr, _) = decode_one(&opcode(op)).unwrap();
            let original = vec![val(kind, min), val(kind, 0)];
            let mut stack = original.clone();
            assert_eq!(
                evaluate(&instr, &mut stack),
                Err(AluError::Trap(IntegerDivideByZero))
            );
            assert_eq!(stack, original);
        }
    }
    for (n, args, expected) in [
        (0x9e, vec![(-0.5f64).to_bits()], (-0.0f64).to_bits()),
        (0x9e, vec![2.5f64.to_bits()], 2.0f64.to_bits()),
        (0x9e, vec![3.5f64.to_bits()], 4.0f64.to_bits()),
        (0xa4, vec![0, 1 << 63], 1 << 63),
        (0xa5, vec![1 << 63, 0], 0),
        (0xab, vec![(-0.999f64).to_bits()], 0),
        (0xaa, vec![(-2147483648.75f64).to_bits()], 0x80000000),
        (261, vec![f32::INFINITY.to_bits().into()], u64::MAX),
        (262, vec![f64::NAN.to_bits()], 0),
    ] {
        let (_, c, o) = shape(n);
        assert_eq!(
            outcome(n, &args),
            ExecutionOutcome::Values {
                results: vec![val(o, expected)],
                remaining_fuel: 8 - c as u64
            }
        );
    }
    for (op, v) in [
        (0xaa, f64::NAN),
        (0xaa, 2147483648.0),
        (0xab, -1.0),
        (0xb0, 9223372036854775808.0),
        (0xb1, 18446744073709551616.0),
    ] {
        assert_eq!(
            outcome(op, &[v.to_bits()]),
            ExecutionOutcome::Trapped {
                reason: IntegerConversionOverflow,
                remaining_fuel: 8
            }
        );
    }
    let sig = FuncSig::new(vec![], vec![ValType::I32]);
    for body in [
        &[0x41, 0x80][..],
        &[0x42, 0, 0x41, 1, 0x6a, 0xb],
        &[0x41, 1, 0xb, 0],
        &[0xfc, 0x80],
    ] {
        assert!(ScalarFunction::compile(body, sig.clone()).is_err());
    }
    let f = function(0x6a);
    assert!(f.execute(&[WasmVal::I64(0), WasmVal::I32(0)], 3).is_err());
    assert_eq!(
        f.execute(&[WasmVal::I32(1), WasmVal::I32(2)], 2).unwrap(),
        ExecutionOutcome::Trapped {
            reason: FuelExhausted,
            remaining_fuel: 0
        }
    );
    let (instr, _) = decode_one(&[0x6a]).unwrap();
    for original in [
        vec![],
        vec![WasmVal::I32(4)],
        vec![WasmVal::I64(1), WasmVal::I32(3)],
    ] {
        let mut stack = original.clone();
        assert!(matches!(
            evaluate(&instr, &mut stack),
            Err(AluError::Compile(_))
        ));
        assert_eq!(original, stack);
    }
}

fn corpus(k: char, r: &mut SplitMix64) -> Vec<u64> {
    let mut v = vec![0, 1, u64::MAX, 1 << 63, 1 << 31, u32::MAX.into()];
    if k == 'd' || k == 'f' {
        for f in [
            -0.0,
            0.0,
            -0.5,
            0.5,
            1.5,
            -2.5,
            3.5,
            -1.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ] {
            v.push(if k == 'f' {
                (f as f32).to_bits().into()
            } else {
                f.to_bits()
            });
        }
        for n in [31, 32, 63, 64] {
            for s in [-1.0, 1.0] {
                let f = s * 2.0f64.powi(n);
                let b = if k == 'f' {
                    u64::from((f as f32).to_bits())
                } else {
                    f.to_bits()
                };
                v.extend([b - 1, b, b + 1]);
            }
        }
    }
    for _ in 0..80 {
        v.push(r.next_u64());
    }
    v
}

#[test]
fn seeded_all_scalar_opcodes() {
    let mut rows = String::new();
    let mut rng = SplitMix64::new(0x52fc_309a);
    let mut count = 0;
    let mut memory = vec![0; 65536];
    for n in (0x45..=0xc4).chain(256..=263) {
        let (i, c, o) = shape(n);
        let f = function(n);
        let cases = corpus(i, &mut rng);
        for (j, &a) in cases.iter().enumerate() {
            let mut partners = vec![cases[(j * 31 + 5) % cases.len()]];
            if c == 2 && j < 8 {
                partners.extend_from_slice(&cases[..8]);
            }
            for b in partners {
                let args: Vec<_> = [val(i, a), val(i, b)][..c].to_vec();
                let result = f.execute(&args, 10).unwrap();
                let expected = match result {
                    ExecutionOutcome::Values {
                        results,
                        remaining_fuel,
                    } => {
                        assert_eq!(remaining_fuel, 8 - c as u64);
                        assert_eq!(results.len(), 1);
                        let v = results[0];
                        assert_eq!(v.val_type(), val(o, 0).val_type());
                        let raw = bits(v);
                        let width = v.val_type().byte_width();
                        let start = (count % 8192) * 8;
                        memory[start..start + width].copy_from_slice(&raw.to_le_bytes()[..width]);
                        let nan = match v {
                            WasmVal::F32Bits(x) => f32::from_bits(x).is_nan(),
                            WasmVal::F64Bits(x) => f64::from_bits(x).is_nan(),
                            _ => false,
                        };
                        if nan
                            && !matches!(n, 0x8b | 0x8c | 0x98 | 0x99 | 0x9a | 0xa6 | 0xbe | 0xbf)
                        {
                            "nan".to_string()
                        } else {
                            raw.to_string()
                        }
                    }
                    ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel,
                    } => {
                        assert_eq!(remaining_fuel, 9 - c as u64);
                        match reason {
                            TrapReason::IntegerConversionOverflow => "overflow".into(),
                            TrapReason::IntegerDivideByZero => "zero".into(),
                            _ => panic!("unexpected trap"),
                        }
                    }
                };
                writeln!(
                    rows,
                    "{n} {i} {c} {o} {} {} {expected}",
                    bits(val(i, a)),
                    bits(val(i, b))
                )
                .unwrap();
                count += 1;
            }
        }
    }
    let node = std::env::var_os("FCMP_WASM_NODE").unwrap_or_else(|| "node".into());
    let mut child = Command::new(node)
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/engine.js"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(rows.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let receipt = String::from_utf8(output.stdout).unwrap();
    assert_eq!(receipt.trim(), format!("{count} {:x}", fnv1a64(&memory)));
    println!("V8 cases and memory hash: {}", receipt.trim());
}
