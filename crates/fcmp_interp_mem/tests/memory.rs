use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_interp_mem::*;
use ValType::{F32, F64, I32, I64};
use WasmVal::I32 as Int;

fn op(args: &[ValType], results: &[ValType], code: &[u8]) -> MemoryFunction {
    let mut body = Vec::new();
    for k in 0..args.len() {
        body.extend([0x20, k as u8]);
    }
    body.extend(code);
    body.push(0x0b);
    MemoryFunction::compile(&body, FuncSig::new(args.to_vec(), results.to_vec())).unwrap()
}
fn values(results: Vec<WasmVal>, fuel: u64) -> ExecutionOutcome {
    ExecutionOutcome::Values {
        results,
        remaining_fuel: fuel,
    }
}
fn trap(reason: TrapReason, fuel: u64) -> ExecutionOutcome {
    ExecutionOutcome::Trapped {
        reason,
        remaining_fuel: fuel,
    }
}
#[test]
fn effective_address_and_growth_cover_last_wasm32_byte() {
    let mut m = LinearMemory::new(0, Some(MAX_PAGES)).unwrap();
    assert_eq!(m.grow(1), 0);
    let byte = op(&[I32], &[I32], &[0x2d, 0, 0]);
    let offset_byte = op(&[I32], &[I32], &[0x2d, 0, 0x20]);
    m.write(16, 0, &[0x7e]).unwrap();
    assert_eq!(
        offset_byte.execute(&mut m, &[Int(0xfffffff0)], 8).unwrap(),
        trap(TrapReason::OutOfBoundsMemoryAccess, 6)
    );
    assert_eq!(
        byte.execute(&mut m, &[Int(16)], 8).unwrap(),
        values(vec![Int(126)], 5)
    );
    let partial = op(&[I32, I32], &[], &[0x36, 0, 0]);
    let before = m.fnv1a64();
    assert_eq!(
        partial
            .execute(&mut m, &[Int(65535), Int(u32::MAX)], 4)
            .unwrap(),
        trap(TrapReason::OutOfBoundsMemoryAccess, 1)
    );
    assert_eq!(m.fnv1a64(), before);
    assert_eq!(m.copy(65536, 65536, 0), Ok(()));
    assert!(m.copy(65537, 0, 0).is_err());
    assert_eq!(m.grow(65535), 1);
    assert_eq!(m.grow(0), 65536);
    assert_eq!(m.byte_len(), 1u64 << 32);
    let hi = op(&[I32, I32], &[], &[0x3a, 0, 0]);
    assert_eq!(
        hi.execute(&mut m, &[Int(u32::MAX), Int(0x18d)], 5).unwrap(),
        values(vec![], 1)
    );
    assert_eq!(
        byte.execute(&mut m, &[Int(u32::MAX)], 5).unwrap(),
        values(vec![Int(0x8d)], 2)
    );
    assert_eq!(
        offset_byte
            .execute(&mut m, &[Int(u32::MAX - 32)], 4)
            .unwrap(),
        values(vec![Int(0x8d)], 1)
    );
    assert!(m.read(u32::MAX, 1, &mut [0]).is_err());
    assert_eq!(m.grow(1), u32::MAX);
    assert_eq!(m.grow(u32::MAX), u32::MAX);
    let mut other = LinearMemory::new(1, None).unwrap();
    assert_eq!(
        byte.execute(&mut other, &[Int(16)], 5).unwrap(),
        values(vec![Int(0)], 2)
    );
    assert!(LinearMemory::new(2, Some(1)).is_err());
    assert!(LinearMemory::new(0, Some(65537)).is_err());
}
#[test]
fn signed_unaligned_and_floating_bits_round_trip() {
    let mut m = LinearMemory::new(2, None).unwrap();
    let bytes = [0x81, 0xff, 0xfd, 0xfe, 0x09, 0x08, 0xf0, 0xff];
    m.write(65533, 0, &bytes).unwrap();
    let word = u64::from_le_bytes(bytes);
    for (opcode, ty, v) in [
        (0x28, I32, Int(word as u32)),
        (0x29, I64, WasmVal::I64(word)),
        (0x2a, F32, WasmVal::F32Bits(word as u32)),
        (0x2b, F64, WasmVal::F64Bits(word)),
        (0x2c, I32, Int((-127i32) as u32)),
        (0x2d, I32, Int(129)),
        (0x2e, I32, Int((-127i32) as u32)),
        (0x2f, I32, Int(65409)),
        (0x30, I64, WasmVal::I64((-127i64) as u64)),
        (0x31, I64, WasmVal::I64(129)),
        (0x32, I64, WasmVal::I64((-127i64) as u64)),
        (0x33, I64, WasmVal::I64(65409)),
        (0x34, I64, WasmVal::I64((word as i32 as i64) as u64)),
        (0x35, I64, WasmVal::I64(word as u32 as u64)),
    ] {
        assert_eq!(
            op(&[I32], &[ty], &[opcode, 0, 1])
                .execute(&mut m, &[Int(65532)], 3)
                .unwrap(),
            values(vec![v], 0)
        );
    }
    for (opcode, ty, val, n) in [
        (0x36, I32, Int(word as u32), 4),
        (0x37, I64, WasmVal::I64(word), 8),
        (0x38, F32, WasmVal::F32Bits(word as u32), 4),
        (0x39, F64, WasmVal::F64Bits(word), 8),
        (0x3a, I32, Int(word as u32), 1),
        (0x3b, I32, Int(word as u32), 2),
        (0x3c, I64, WasmVal::I64(word), 1),
        (0x3d, I64, WasmVal::I64(word), 2),
        (0x3e, I64, WasmVal::I64(word), 4),
    ] {
        m.fill(65531, 0x55, 12).unwrap();
        assert_eq!(
            op(&[I32, ty], &[], &[opcode, 0, 2])
                .execute(&mut m, &[Int(65531), val], 5)
                .unwrap(),
            values(vec![], 1)
        );
        let mut actual = [0; 12];
        m.read(65531, 0, &mut actual).unwrap();
        let mut expected = [0x55; 12];
        expected[2..2 + n].copy_from_slice(&bytes[..n]);
        assert_eq!(actual, expected);
    }
}
#[test]
fn bulk_copy_snapshot_oracle_and_trap_lifetime() {
    let copy = op(&[I32; 3], &[], &[0xfc, 10, 0, 0]);
    let fill = op(&[I32; 3], &[], &[0xfc, 11, 0]);
    let grow = op(&[I32], &[I32], &[0x40, 0]);
    let size = op(&[], &[I32], &[0x3f, 0]);
    for seed in [0, 1, 53, u64::MAX] {
        let mut rng = SplitMix64::new(seed);
        let mut m = LinearMemory::new(1, Some(3)).unwrap();
        let mut model = vec![0u8; PAGE_SIZE];
        for b in &mut model {
            *b = rng.next_u64() as u8;
        }
        m.write(0, 0, &model).unwrap();
        for step in 0..160 {
            let limit = model.len();
            let x = rng.next_u64() as usize;
            let (actual, expected) = if step % 19 == 0 {
                let delta = if step % 38 == 0 { 1 } else { u32::MAX };
                let old = (limit / PAGE_SIZE) as u32;
                let result = if u64::from(old) + u64::from(delta) <= 3 {
                    model.resize(limit + delta as usize * PAGE_SIZE, 0);
                    old
                } else {
                    u32::MAX
                };
                (
                    grow.execute(&mut m, &[Int(delta)], 7).unwrap(),
                    values(vec![Int(result)], 4),
                )
            } else if step % 17 == 0 {
                (
                    size.execute(&mut m, &[], 7).unwrap(),
                    values(vec![Int((limit / PAGE_SIZE) as u32)], 5),
                )
            } else {
                let src = match step % 6 {
                    0 => limit - 1,
                    1 => PAGE_SIZE - 4095,
                    _ => x % limit,
                };
                let dest = match step % 6 {
                    2 => src.saturating_sub(17),
                    3 => src + 13,
                    4 => limit + 1,
                    _ => src + 1,
                };
                let len = if step % 13 == 0 {
                    0
                } else {
                    1 + rng.next_u64() as usize % 9500
                };
                let is_fill = step % 7 == 0;
                let operand = if is_fill {
                    rng.next_u64() as u32
                } else {
                    src as u32
                };
                let f = if is_fill { &fill } else { &copy };
                let expect = if dest + len <= limit && (is_fill || src + len <= limit) {
                    if is_fill {
                        model[dest..dest + len].fill(operand as u8);
                    } else {
                        let snapshot = model[src..src + len].to_vec();
                        model[dest..dest + len].copy_from_slice(&snapshot);
                    }
                    values(vec![], 2)
                } else {
                    trap(TrapReason::OutOfBoundsMemoryAccess, 3)
                };
                (
                    f.execute(
                        &mut m,
                        &[Int(dest as u32), Int(operand), Int(len as u32)],
                        7,
                    )
                    .unwrap(),
                    expect,
                )
            };
            assert_eq!(actual, expected, "seed={seed}, step={step}");
            assert_eq!(m.fnv1a64(), fnv1a64(&model), "seed={seed}, step={step}");
        }
    }
    let mut m = LinearMemory::new(1, None).unwrap();
    let sig = FuncSig::new(vec![], vec![]);
    let body = [
        0x41, 9, 0x41, 31, 0x3a, 0, 0, 0x41, 0x7f, 0x41, 1, 0x3a, 0, 0, 0x0b,
    ];
    let f = MemoryFunction::compile(&body, sig).unwrap();
    assert_eq!(
        f.execute(&mut m, &[], 12).unwrap(),
        trap(TrapReason::OutOfBoundsMemoryAccess, 6)
    );
    let mut a = [0];
    m.read(9, 0, &mut a).unwrap();
    assert_eq!(a, [31]);
    m.write(9, 0, &[0]).unwrap();
    assert_eq!(
        f.execute(&mut m, &[], 2).unwrap(),
        trap(TrapReason::FuelExhausted, 0)
    );
    m.read(9, 0, &mut a).unwrap();
    assert_eq!(a, [0]);
}
#[test]
fn binary_and_type_mutations_fail_before_execution() {
    let valid = [0x20, 0, 0x28, 2, 0, 0x0b];
    let sig = FuncSig::new(vec![I32], vec![I32]);
    let compile = |b: &[u8]| MemoryFunction::compile(b, sig.clone());
    for n in 0..valid.len() {
        assert!(compile(&valid[..n]).is_err());
    }
    let mut mutated = valid;
    mutated[3] = 3;
    assert!(compile(&mutated).is_err());
    let mut wrong_type = valid;
    wrong_type[2] = 0x29;
    assert!(compile(&wrong_type).is_err());
    assert!(compile(&[0x20, 0, 0x28, 0, 0xff, 0xff, 0xff, 0xff, 0x10, 0x0b]).is_err());
    assert!(compile(&[0x20, 0, 0x40, 1, 0x0b]).is_err());
    let f = compile(&valid).unwrap();
    let mut m = LinearMemory::new(1, None).unwrap();
    assert!(f.execute(&mut m, &[WasmVal::F32Bits(0)], 8).is_err());
    assert!(f.execute(&mut m, &[], 8).is_err());
    let get_size = op(&[], &[I32], &[0x3f, 0]);
    assert_eq!(
        get_size.execute(&mut m, &[], 0).unwrap(),
        trap(TrapReason::FuelExhausted, 0)
    );
}
