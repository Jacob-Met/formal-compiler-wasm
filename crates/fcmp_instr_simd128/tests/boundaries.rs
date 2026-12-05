use fcmp_abi::SplitMix64;
use fcmp_instr_simd128::*;
fn op(c: u8) -> Vec<u8> {
    if c < 128 {
        vec![0xfd, c]
    } else {
        vec![0xfd, c | 128, 1]
    }
}
fn block(
    code: &[u8],
    args: &[WasmVal],
    results: &[ValType],
    mem: &mut [u8],
    fuel: u64,
) -> ExecutionOutcome {
    let sig = FuncSig::new(args.iter().map(WasmVal::val_type).collect(), results.into());
    let mut second = mem.to_vec();
    let out = CompiledBlock::compile(code, sig.clone(), true)
        .unwrap()
        .execute(args, mem, fuel)
        .unwrap();
    let via = interpret(code, &sig, args, true, &mut second, fuel).unwrap();
    assert_eq!(via, out);
    assert_eq!(mem, second);
    out
}
fn constant(v: [u8; 16]) -> Vec<u8> {
    let mut b = op(12);
    b.extend(v);
    b
}
fn first(r: ExecutionOutcome) -> WasmVal {
    match r {
        ExecutionOutcome::Values { results, .. } => results[0],
        _ => panic!("unexpected trap"),
    }
}
fn empty() -> FuncSig {
    FuncSig::new(vec![], vec![])
}
#[test]
fn leb_immediate_and_stack_validation() {
    let mut padded = vec![0xfd, 0x80, 0x81, 0x80, 0x80, 0];
    padded.extend([0xfd, 0]);
    let (d, n) = decode(&padded).unwrap();
    assert_eq!(d.mnemonic(), "i16x8.abs");
    assert_eq!(n, 6);
    for bytes in [
        &[0xfd, 0xff, 0xff, 0xff, 0xff, 0x10][..],
        &[0xfd, 0x80, 0x80, 0x80, 0x80, 0x80, 0],
        &[0xfd, 0x80],
    ] {
        assert_eq!(
            decode(bytes).unwrap_err(),
            CompileError::InvalidLeb128Encoding
        );
    }
    for reserved in [
        0x9a, 0xa2, 0xa5, 0xa6, 0xaf, 0xb0, 0xb2, 0xb3, 0xb4, 0xbb, 0xc2, 0xc5, 0xc6, 0xcf, 0xd0,
        0xd2, 0xd3, 0xd4, 0xe2, 0xee,
    ] {
        assert!(decode(&op(reserved)).is_err());
    }
    assert!(decode(&[0xfd, 0x80, 2]).is_err());
    for bytes in [
        vec![0xfd, 0, 5, 0],
        vec![0xfd, 84, 0, 0, 16],
        vec![0xfd, 34, 2],
        vec![0x7b, 0],
        vec![0xfd, 0, 0, 0x80],
    ] {
        assert!(decode(&bytes).is_err());
    }
    let mut shuffle = op(13);
    shuffle.extend([32; 16]);
    assert!(decode(&shuffle).is_err());
    shuffle[2..].fill(31);
    assert_eq!(
        decode(&shuffle).unwrap().0.immediate(),
        Immediate::Shuffle([31; 16])
    );
    for full in [
        shuffle,
        constant([3; 16]),
        vec![0xfd, 86, 2, 0x81, 1, 3],
        op(255),
    ] {
        for end in 0..full.len() {
            assert!(decode(&full[..end]).is_err());
        }
    }
    let mem = [0xfd, 86, 2, 0x81, 1, 3];
    assert_eq!(
        decode(&mem).unwrap().0.immediate(),
        Immediate::Memory {
            align_log2: 2,
            offset: 129,
            lane: Some(3)
        }
    );
    assert!(matches!(
        CompiledBlock::compile(&mem, empty(), false),
        Err(CompileError::UnknownIndex { kind: "memory", .. })
    ));
    assert!(matches!(
        CompiledBlock::compile(&op(110), empty(), true),
        Err(CompileError::OperandStackTypeMismatch { .. })
    ));
    assert!(CompiledBlock::compile(
        &op(14),
        FuncSig::new(vec![ValType::I64, ValType::V128], vec![ValType::V128]),
        false
    )
    .is_err());
    assert!(CompiledBlock::compile(&constant([0; 16]), empty(), true).is_err());
    let mut rng = SplitMix64::new(0xacbb2255);
    for i in 0..4096 {
        let len = i % 35;
        let mut b: Vec<_> = (0..len).map(|_| rng.next_u64() as u8).collect();
        if let Some(prefix) = b.first_mut() {
            *prefix = 0xfd;
        }
        let _ = CompiledBlock::compile(&b, empty(), true);
    }
}
#[test]
fn multi_instruction_lowering_and_single_byte_mutation_affect_real_memory() {
    let mut code = constant([0x77; 16]);
    let second = code.len();
    code.extend(constant([0x17; 16]));
    code.extend(op(111));
    code.extend([0xfd, 11, 0, 129, 1]);
    let args = [WasmVal::I32(2)];
    let mut mem = vec![0x31; 180];
    let old = mem.clone();
    assert_eq!(
        block(&code, &args, &[], &mut mem, 6),
        ExecutionOutcome::Values {
            results: vec![],
            remaining_fuel: 2
        }
    );
    assert_eq!(&mem[131..147], &[0x7f; 16]);
    let hash = fnv1a64(&mem);
    let mut changed = code.clone();
    changed[second + 2] = 1;
    let mut other = old.clone();
    block(&changed, &args, &[], &mut other, 4);
    assert_eq!(other[131], 0x78);
    assert_ne!(hash, fnv1a64(&other));
    for (address, fuel, trap, remaining) in [
        (2, 3, TrapReason::FuelExhausted, 0),
        (u32::MAX, 9, TrapReason::OutOfBoundsMemoryAccess, 5),
    ] {
        let mut m = old.clone();
        assert_eq!(
            block(&code, &[WasmVal::I32(address)], &[], &mut m, fuel),
            ExecutionOutcome::Trapped {
                reason: trap,
                remaining_fuel: remaining
            }
        );
        assert_eq!(m, old);
    }
}
#[test]
fn signed_shifts_modulo_lane_width_and_unsigned_narrowing() {
    for (w, c) in [(8u32, 0x6b), (16, 0x8b), (32, 0xab), (64, 0xcb)] {
        let mut raw = [0u8; 16];
        for l in raw.chunks_exact_mut((w / 8) as usize) {
            *l.last_mut().unwrap() = 0x80;
            l[0] |= 1;
        }
        for shift in [0, w - 1, w, w + 1, u32::MAX] {
            for mode in 0..3 {
                let args = [WasmVal::V128(raw), WasmVal::I32(shift)];
                let v = first(block(&op(c + mode), &args, &[ValType::V128], &mut [], 1));
                let source = (1u128 << (w - 1)) | 1;
                let k = shift % w;
                let mask = (1u128 << w) - 1;
                let bits = match mode {
                    0 => (source << k) & mask,
                    1 => (((-((1i128) << (w - 1)) + 1) >> k) as u128) & mask,
                    _ => source >> k,
                };
                let expected: Vec<u8> = bits.to_le_bytes()[..(w / 8) as usize]
                    .iter()
                    .copied()
                    .cycle()
                    .take(16)
                    .collect();
                assert_eq!(
                    v,
                    WasmVal::V128(expected.try_into().unwrap()),
                    "{w}/{shift}/{mode}"
                );
            }
        }
    }
    let mut src = [0; 16];
    for (x, c) in [-1i16, -32768, 0, 254, 255, 256, 32767, 2]
        .iter()
        .zip(src.chunks_exact_mut(2))
    {
        c.copy_from_slice(&x.to_le_bytes());
    }
    let v = first(block(
        &op(0x66),
        &[WasmVal::V128(src); 2],
        &[ValType::V128],
        &mut [],
        1,
    ));
    assert_eq!(
        v,
        WasmVal::V128([0, 0, 0, 254, 255, 255, 255, 2, 0, 0, 0, 254, 255, 255, 255, 2])
    );
}
#[test]
fn ieee_signed_zero_and_pseudo_min_operand_identity() {
    let vecbits = |x: u32| WasmVal::V128(std::array::from_fn(|i| x.to_le_bytes()[i % 4]));
    for (opcode, a, b, expected) in [
        (0xe8, 0, 0x80000000, 0x80000000),
        (0xe9, 0x80000000, 0, 0),
        (0xea, 0x7fc01234, 0x40000000, 0x7fc01234),
        (0xeb, 0x80000000, 0, 0x80000000),
        (0xe8, 0x7fc01234, 0x40000000, 0x7fc00000),
    ] {
        assert_eq!(
            first(block(
                &op(opcode),
                &[vecbits(a), vecbits(b)],
                &[ValType::V128],
                &mut [],
                1
            )),
            vecbits(expected)
        );
    }
}
