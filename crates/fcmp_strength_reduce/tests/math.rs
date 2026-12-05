use fcmp_abi::SplitMix64;
use fcmp_strength_reduce::{Kind, Plan, Sequence, TrapReason, Width};
fn reference(width: Width, kind: Kind, n: u64, d: u64) -> Result<u64, TrapReason> {
    let mask = width.mask();
    let n = n & mask;
    match kind {
        Kind::UnsignedDiv => Ok(n / d),
        Kind::UnsignedRem => Ok(n % d),
        _ => {
            let (a, b) = match width {
                Width::I32 => ((n as u32 as i32) as i128, (d as u32 as i32) as i128),
                Width::I64 => ((n as i64) as i128, (d as i64) as i128),
            };
            if kind == Kind::SignedDiv && a == -(1i128 << (width.bits() - 1)) && b == -1 {
                return Err(TrapReason::IntegerConversionOverflow);
            }
            Ok((if kind == Kind::SignedDiv {
                a / b
            } else {
                a % b
            }) as u64
                & mask)
        }
    }
}
fn check(width: Width, kind: Kind, n: u64, d: u64) {
    let p = Plan::new(width, kind, d).unwrap();
    assert_eq!(
        p.evaluate(n),
        reference(width, kind, n, d),
        "{width:?} {kind:?} n={n:x} d={d:x} plan={:?}",
        p.sequence()
    );
}
#[test]
fn all_small_quotient_boundaries_and_full_width_binades() {
    let mut count = 0;
    for width in [Width::I32, Width::I64] {
        let mask = width.mask();
        let sign = 1u64 << (width.bits() - 1);
        for d in 1..=255u64 {
            for n in 0..=4096u64 {
                for kind in [Kind::UnsignedDiv, Kind::UnsignedRem] {
                    check(width, kind, n, d);
                    count += 1;
                }
                for (a, b) in [
                    (n, d),
                    (0u64.wrapping_sub(n) & mask, d),
                    (n, 0u64.wrapping_sub(d) & mask),
                    (0u64.wrapping_sub(n) & mask, 0u64.wrapping_sub(d) & mask),
                ] {
                    for kind in [Kind::SignedDiv, Kind::SignedRem] {
                        check(width, kind, a, b);
                        count += 1;
                    }
                }
            }
        }
        let mut ds = vec![1, 2, 3, 5, 7, 10, sign - 1, sign, sign + 1, mask - 1, mask];
        for k in 1..width.bits() {
            let v = 1u64 << k;
            ds.extend([v - 1, v, v + 1]);
        }
        for d in ds {
            let mut ns = vec![0, 1, 2, sign - 2, sign - 1, sign, sign + 1, mask - 1, mask];
            for q in [1, 2, 3, 7, 31, 127, 1023, 65535] {
                let n = d.wrapping_mul(q) & mask;
                ns.extend([n.wrapping_sub(1) & mask, n, n.wrapping_add(1) & mask]);
            }
            for n in ns {
                for kind in [
                    Kind::UnsignedDiv,
                    Kind::UnsignedRem,
                    Kind::SignedDiv,
                    Kind::SignedRem,
                ] {
                    check(width, kind, n, d);
                    count += 1;
                }
            }
        }
    }
    println!("exact integer boundary comparisons: {count}");
}

#[test]
fn splitmix64_covers_full_width_operands_and_reciprocal_branches() {
    let mut random = SplitMix64::new(0x57a7_e5d0_93be_214f);
    let mut families = [false; 6];
    for width in [Width::I32, Width::I64] {
        for _ in 0..30000 {
            let n = random.next_u64() & width.mask();
            let d = (random.next_u64() & width.mask()).max(1);
            for kind in [
                Kind::UnsignedDiv,
                Kind::UnsignedRem,
                Kind::SignedDiv,
                Kind::SignedRem,
            ] {
                let p = Plan::new(width, kind, d).unwrap();
                match p.sequence() {
                    Sequence::UnsignedMagic { add: false, .. } => families[0] = true,
                    Sequence::UnsignedMagic { add: true, .. } => families[1] = true,
                    Sequence::SignedMagic { adjust: 0, .. } => families[2] = true,
                    Sequence::SignedMagic { adjust: 1, .. } => families[3] = true,
                    Sequence::SignedMagic { adjust: -1, .. } => families[4] = true,
                    _ => {}
                }
                assert_eq!(p.evaluate(n), reference(width, kind, n, d), "{p:?} n={n:x}");
            }
        }
    }
    families[5] = Plan::new(Width::I64, Kind::SignedDiv, 8)
        .unwrap()
        .evaluate((-7i64) as u64)
        == Ok(0);
    assert!(
        families.into_iter().all(|x| x),
        "a reciprocal correction family was untested"
    );
}
#[test]
fn exceptional_divisors_and_signed_power_of_two_bias() {
    for width in [Width::I32, Width::I64] {
        for kind in [
            Kind::UnsignedDiv,
            Kind::UnsignedRem,
            Kind::SignedDiv,
            Kind::SignedRem,
        ] {
            assert!(Plan::new(width, kind, 0).is_err());
        }
        let min = 1u64 << (width.bits() - 1);
        let minus_one = width.mask();
        assert_eq!(
            Plan::new(width, Kind::SignedDiv, minus_one)
                .unwrap()
                .evaluate(min),
            Err(TrapReason::IntegerConversionOverflow)
        );
        assert_eq!(
            Plan::new(width, Kind::SignedRem, minus_one)
                .unwrap()
                .evaluate(min),
            Ok(0)
        );
        for k in 1..width.bits() {
            let d = 1u64 << k;
            for n in [
                min,
                min + 1,
                0u64.wrapping_sub(d).wrapping_sub(1) & width.mask(),
                0u64.wrapping_sub(d).wrapping_add(1) & width.mask(),
                width.mask(),
            ] {
                check(width, Kind::SignedDiv, n, d);
                check(width, Kind::SignedRem, n, d);
            }
        }
    }
    assert!(Plan::new(Width::I32, Kind::UnsignedDiv, 1u64 << 32).is_err());
}
