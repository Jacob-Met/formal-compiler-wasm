use fcmp_abi::SplitMix64;
use fcmp_interp_simd::{
    CompileError, ExecutionOutcome, FuncSig, SimdFunction, SimdInstruction, TrapReason, ValType,
    WasmVal,
};
#[test]
fn validated_locals_preserve_values_and_final_end_consumes_fuel() {
    let sig = FuncSig::new(
        vec![ValType::V128, ValType::I32],
        vec![ValType::V128, ValType::V128],
    );
    let bytes = [0x20, 0, 0x20, 1, 0xfd, 0x6c, 0x22, 2, 0x20, 2, 0x0b];
    let f = SimdFunction::compile(&bytes, sig, &[ValType::V128], false).unwrap();
    let a = WasmVal::V128(std::array::from_fn(|i| 0x80 + i as u8));
    let args = [a, WasmVal::I32(u32::MAX)];
    let expected = WasmVal::V128([0xff; 16]);
    let mut m = [];
    assert_eq!(
        f.execute(&args, &mut m, 6).unwrap(),
        ExecutionOutcome::Values {
            results: vec![expected, expected],
            remaining_fuel: 0
        }
    );
    assert_eq!(
        f.execute(&args, &mut m, 5).unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::FuelExhausted,
            remaining_fuel: 0
        }
    );
    assert!(f.execute(&[a, WasmVal::I64(9)], &mut m, 99).is_err());
    let get = SimdFunction::compile(
        &[0x20, 0, 0x0b],
        FuncSig::new(vec![], vec![ValType::V128]),
        &[ValType::V128],
        false,
    )
    .unwrap();
    assert_eq!(
        get.execute(&[], &mut m, 3).unwrap(),
        ExecutionOutcome::Values {
            results: vec![WasmVal::V128([0; 16])],
            remaining_fuel: 1
        }
    );
}
#[test]
fn single_opcode_mutation_reverses_high_bit_ordering() {
    let original = [0xfd, 0x25];
    let changed = [0xfd, 0x26];
    let inputs = [WasmVal::V128([0x80; 16]), WasmVal::V128([0x7f; 16])];
    for (bytes, expected) in [(original, 0xff), (changed, 0)] {
        let (op, n) = SimdInstruction::decode(&bytes, false).unwrap();
        assert_eq!(n, 2);
        assert_eq!(
            op.evaluate(&inputs, &mut [], 9).unwrap(),
            ExecutionOutcome::Values {
                results: vec![WasmVal::V128([expected; 16])],
                remaining_fuel: 8
            }
        );
        assert!(matches!(
            op.evaluate(&[inputs[0], WasmVal::I32(2)], &mut [], 0),
            Err(CompileError::OperandStackTypeMismatch { .. })
        ));
    }
}
#[test]
fn truncated_reserved_and_ill_typed_programs_fail_at_translation() {
    let sig = FuncSig::new(vec![], vec![]);
    for body in [
        &[0xfd, 0x9a, 1, 0x0b][..],
        &[0xfd, 0x80, 2, 0x0b],
        &[0xfd, 0xff, 0xff, 0xff, 0xff, 0x10],
        &[0xfd, 0x0c, 1, 2, 0x0b],
        &[0xfd, 0x15, 16, 0x0b],
        &[0xfd, 0, 5, 0, 0x0b],
        &[0x20, 0, 0x0b],
        &[0x41, 0x80, 0x80, 0x80, 0x80, 8, 0x1a, 0x0b],
        &[0x41, 0, 0xfd, 0x6c, 0x0b],
        &[0x41, 0, 0x21, 0, 0x0b],
        &[0x41, 0, 0x0b],
        &[0x1a, 0x0b],
        &[0x0b, 0],
        &[0x02, 0x40, 0x0b, 0x0b],
        &[],
    ] {
        assert!(
            SimdFunction::compile(body, sig.clone(), &[], true).is_err(),
            "{body:?}"
        );
    }
    let mut bad_shuffle = vec![0xfd, 0x0d];
    bad_shuffle.extend([0u8; 15]);
    bad_shuffle.push(32);
    assert!(SimdInstruction::decode(&bad_shuffle, false).is_err());
    assert!(matches!(
        SimdInstruction::decode(&[0xfd, 0, 0, 0], false),
        Err(CompileError::UnknownIndex {
            kind: "memory",
            index: 0
        })
    ));
    let mut rng = SplitMix64::new(897);
    for n in 0..2048 {
        let mut s: Vec<_> = (0..(n % 45)).map(|_| rng.next_u64() as u8).collect();
        if n % 2 == 0 {
            s.insert(0, 0xfd);
        }
        let _ = SimdInstruction::decode(&s, true);
        let _ = SimdFunction::compile(&s, sig.clone(), &[], true);
    }
}
