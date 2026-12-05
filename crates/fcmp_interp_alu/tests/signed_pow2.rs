use fcmp_abi::{ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_interp_alu::ScalarFunction;

fn sleb(mut n: i64) -> Vec<u8> {
    let mut bytes = Vec::new();
    loop {
        let digit = (n & 127) as u8;
        n >>= 7;
        if (n == 0 && digit & 64 == 0) || (n == -1 && digit & 64 != 0) {
            bytes.push(digit);
            return bytes;
        }
        bytes.push(digit | 128);
    }
}

fn operand(w: u32, x: i128) -> WasmVal {
    if w == 32 {
        WasmVal::I32(x as u32)
    } else {
        WasmVal::I64(x as u64)
    }
}

fn reference(w: u32, x: i128, d: i128, fuel: u64) -> ExecutionOutcome {
    let trapped = |reason, fuel| ExecutionOutcome::Trapped {
        reason,
        remaining_fuel: fuel,
    };
    if fuel < 3 {
        return trapped(TrapReason::FuelExhausted, 0);
    }
    if d == 0 {
        return trapped(TrapReason::IntegerDivideByZero, fuel - 3);
    }
    if x == -(1i128 << (w - 1)) && d == -1 {
        return trapped(TrapReason::IntegerConversionOverflow, fuel - 3);
    }
    if fuel == 3 {
        return trapped(TrapReason::FuelExhausted, 0);
    }
    let magnitude = x.abs() / d.abs();
    let q = if (x < 0) != (d < 0) {
        -magnitude
    } else {
        magnitude
    };
    ExecutionOutcome::Values {
        results: vec![operand(w, q)],
        remaining_fuel: fuel - 4,
    }
}

#[test]
fn lowered_and_dynamic_division_match_wide_integer_arithmetic_and_fuel() {
    let mut cases = 0u64;
    let mut random = 0xe7037ed1a0b428dbu64;
    for w in [32, 64] {
        let (ty, constant, div) = if w == 32 {
            (ValType::I32, 0x41, 0x6d)
        } else {
            (ValType::I64, 0x42, 0x7f)
        };
        let min = -(1i128 << (w - 1));
        let max = -min - 1;
        let dynamic = ScalarFunction::compile(
            &[0x20, 0, 0x20, 1, div, 0x0b],
            FuncSig::new(vec![ty, ty], vec![ty]),
        )
        .unwrap();
        let mut divisors = vec![min, min + 1, max, -7, 0, 3, 7];
        for k in 0..w - 1 {
            divisors.extend([1i128 << k, -(1i128 << k)]);
        }
        divisors.sort();
        divisors.dedup();
        for d in divisors {
            let mut bytes = vec![0x20, 0, constant];
            bytes.extend(sleb(d as i64));
            bytes.extend([div, 0x0b]);
            let lowered =
                ScalarFunction::compile(&bytes, FuncSig::new(vec![ty], vec![ty])).unwrap();
            let mut xs = vec![
                min,
                min + 1,
                -d - 1,
                -d,
                -d + 1,
                -3,
                -1,
                0,
                1,
                3,
                d - 1,
                d,
                d + 1,
                max - 1,
                max,
            ];
            for _ in 0..48 {
                random ^= random << 13;
                random ^= random >> 7;
                random ^= random << 17;
                xs.push(if w == 32 {
                    i128::from(random as i32)
                } else {
                    i128::from(random as i64)
                });
            }
            xs.sort();
            xs.dedup();
            for x in xs.into_iter().filter(|x| (min..=max).contains(x)) {
                let input = operand(w, x);
                for fuel in [0, 1, 2, 3, 4, 9] {
                    let expected = reference(w, x, d, fuel);
                    assert_eq!(
                        lowered.execute(&[input], fuel).unwrap(),
                        expected,
                        "constant i{w} {x}/{d}, fuel {fuel}"
                    );
                    assert_eq!(
                        dynamic.execute(&[input, operand(w, d)], fuel).unwrap(),
                        expected,
                        "dynamic i{w} {x}/{d}, fuel {fuel}"
                    );
                    cases += 1;
                }
            }
        }
    }
    eprintln!("{cases} constant/dynamic/reference triples");
}

#[test]
fn two_lowerings_preserve_stack_order_and_validation() {
    let sig = FuncSig::new(vec![ValType::I32], vec![ValType::I32, ValType::I32]);
    let f = ScalarFunction::compile(
        &[0x20, 0, 0x41, 8, 0x6d, 0x20, 0, 0x41, 0x7e, 0x6d, 0x0b],
        sig,
    )
    .unwrap();
    assert_eq!(
        f.execute(&[WasmVal::I32((-11i32) as u32)], 7).unwrap(),
        ExecutionOutcome::Values {
            results: vec![WasmVal::I32(u32::MAX), WasmVal::I32(5)],
            remaining_fuel: 0
        }
    );
    assert!(ScalarFunction::compile(
        &[0x20, 0, 0x42, 8, 0x6d, 0x0b],
        FuncSig::new(vec![ValType::I32], vec![ValType::I32])
    )
    .is_err());
}
