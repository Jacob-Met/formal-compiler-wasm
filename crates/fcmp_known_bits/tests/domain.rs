use fcmp_abi::SplitMix64;
use fcmp_known_bits::{Binary, Facts, KnownBits};
fn cubes(w: u8) -> Vec<Facts> {
    let m = 1u64 << w;
    let mut out = Vec::new();
    for z in 0..m {
        for o in 0..m {
            if let Some(f) = Facts::cube(
                w,
                KnownBits {
                    zero_mask: z,
                    one_mask: o,
                },
            ) {
                out.push(f)
            }
        }
    }
    out
}
fn oracle(op: Binary, x: u64, y: u64, w: u8) -> u64 {
    let m = (1u64 << w) - 1;
    let s = (y % u64::from(w)) as u32;
    match op {
        Binary::And => x & y,
        Binary::Or => x | y,
        Binary::Xor => x ^ y,
        Binary::Add => (x + y) & m,
        Binary::Shl => (x << s) & m,
        Binary::ShrU => x >> s,
        Binary::ShrS => {
            let signed = if x > m / 2 {
                x as i64 - ((m + 1) as i64)
            } else {
                x as i64
            };
            ((signed >> s) as u64) & m
        }
        Binary::Ult => u64::from(x < y),
    }
}
#[test]
fn exhaustive_four_bit_cubes_have_exact_projected_bits() {
    let cubes = cubes(4);
    for &a in &cubes {
        for &b in &cubes {
            for op in [
                Binary::And,
                Binary::Or,
                Binary::Xor,
                Binary::Add,
                Binary::Shl,
                Binary::ShrU,
                Binary::ShrS,
                Binary::Ult,
            ] {
                let out = a.apply(op, b).unwrap();
                let (mut ones, mut zeros) = if op == Binary::Ult {
                    (u32::MAX as u64, u32::MAX as u64)
                } else {
                    (15, 15)
                };
                for x in (0..16).filter(|&v| a.contains(v)) {
                    for y in (0..16).filter(|&v| b.contains(v)) {
                        let value = oracle(op, x, y, 4);
                        ones &= value;
                        zeros &= !value;
                        assert!(
                            out.contains(value),
                            "{a:?} {op:?} {b:?}: {value} not in {out:?}"
                        );
                    }
                }
                assert_eq!(
                    out.known(),
                    KnownBits {
                        zero_mask: zeros,
                        one_mask: ones
                    },
                    "{a:?} {op:?} {b:?}"
                );
                assert_eq!(out.known().zero_mask & out.known().one_mask, 0);
            }
        }
    }
}
#[test]
fn interval_wrap_and_native_masked_shift_bounds() {
    let a = Facts::unsigned_interval(32, u32::MAX as u64 - 2, u32::MAX as u64).unwrap();
    let r = a
        .apply(Binary::Add, Facts::constant(32, 2).unwrap())
        .unwrap();
    assert!(r.contains(u32::MAX as u64) && r.contains(0));
    let shifted = a
        .apply(Binary::Add, Facts::constant(32, 8).unwrap())
        .unwrap();
    assert_eq!(shifted.interval(), (5, 7));
    let mut rng = SplitMix64::new(0x639a);
    for _ in 0..2000 {
        let x = rng.next_u64() as u32;
        let y = rng.next_u64() as u32;
        let v = Facts::constant(32, x as u64).unwrap();
        let s = Facts::constant(32, y as u64).unwrap();
        for (op, val) in [
            (Binary::Shl, x.wrapping_shl(y)),
            (Binary::ShrU, x.wrapping_shr(y)),
            (Binary::ShrS, (x as i32).wrapping_shr(y) as u32),
            (Binary::Add, x.wrapping_add(y)),
            (Binary::Ult, u32::from(x < y)),
        ] {
            assert_eq!(v.apply(op, s).unwrap().singleton(), Some(val as u64));
        }
    }
    let x = Facts::unsigned_interval(8, 120, 139)
        .unwrap()
        .resize(64, true)
        .unwrap();
    assert!(x.contains(120) && x.contains((-117i64) as u64));
    assert!(!x.contains(119));
    assert!(Facts::cube(
        32,
        KnownBits {
            one_mask: 1,
            zero_mask: 1
        }
    )
    .is_none());
}
