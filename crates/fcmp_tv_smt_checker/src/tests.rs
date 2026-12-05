use crate::bdd::Bdd;
use crate::word::{self as w};
use crate::*;
#[test]
fn bit_blasting_matches_exhaustive_independent_four_bit_arithmetic() {
    use Binary::*;
    let operations = [
        Add, Sub, Mul, And, Or, Xor, Shl, ShrU, ShrS, Rotl, Rotr, DivU, DivS, RemU, RemS, Eq, Ne,
        LtU, LtS, GtU, GtS, LeU, LeS, GeU, GeS,
    ];
    let signed = |x: u64| if x & 8 != 0 { x as i64 - 16 } else { x as i64 };
    let mut count = 0;
    for op in operations {
        let mut m = Bdd::new(Limits::default());
        let a = (0..4).map(|i| m.variable(i * 2).unwrap()).collect();
        let b = (0..4).map(|i| m.variable(i * 2 + 1).unwrap()).collect();
        let result = w::binary(&mut m, op, &a, &b).unwrap();
        for x in 0u64..16 {
            for y in 0u64..16 {
                let mut model = vec![false; 8];
                for i in 0..4 {
                    model[i * 2] = x & (1 << i) != 0;
                    model[i * 2 + 1] = y & (1 << i) != 0;
                }
                let sx = signed(x);
                let sy = signed(y);
                let s = y as u32 & 3;
                let expected = match op {
                    Add => x.wrapping_add(y) & 15,
                    Sub => x.wrapping_sub(y) & 15,
                    Mul => x * y & 15,
                    And => x & y,
                    Or => x | y,
                    Xor => x ^ y,
                    Shl => (x << s) & 15,
                    ShrU => x >> s,
                    ShrS => (sx >> s) as u64 & 15,
                    Rotl => ((x << s) | (x >> ((4 - s) & 3))) & 15,
                    Rotr => ((x >> s) | (x << ((4 - s) & 3))) & 15,
                    DivU => {
                        if y == 0 {
                            15
                        } else {
                            x / y
                        }
                    }
                    RemU => {
                        if y == 0 {
                            x
                        } else {
                            x % y
                        }
                    }
                    DivS => {
                        if y == 0 {
                            if sx < 0 {
                                1
                            } else {
                                15
                            }
                        } else {
                            (sx / sy) as u64 & 15
                        }
                    }
                    RemS => {
                        if y == 0 {
                            x
                        } else {
                            (sx % sy) as u64 & 15
                        }
                    }
                    Eq => (x == y) as u64,
                    Ne => (x != y) as u64,
                    LtU => (x < y) as u64,
                    LtS => (sx < sy) as u64,
                    GtU => (x > y) as u64,
                    GtS => (sx > sy) as u64,
                    LeU => (x <= y) as u64,
                    LeS => (sx <= sy) as u64,
                    GeU => (x >= y) as u64,
                    GeS => (sx >= sy) as u64,
                };
                assert_eq!(w::value(&m, &result, &model), expected, "{op:?} {x} {y}");
                count += 1;
            }
        }
    }
    assert_eq!(count, 6400);
}
#[test]
fn sixty_five_bit_remainders_do_not_lose_the_high_carry() {
    for d in [3u64, 7, u64::MAX - 10, 1u64 << 63] {
        let mut m = Bdd::new(Limits::default());
        let mut a = w::constant(64, u64::MAX - 63);
        for i in 0..6 {
            a[i] = m.variable(i as u32).unwrap();
        }
        let divisor = w::constant(64, d);
        let q = w::binary(&mut m, Binary::DivU, &a, &divisor).unwrap();
        let r = w::binary(&mut m, Binary::RemU, &a, &divisor).unwrap();
        for low in 0u64..64 {
            let model = (0..6).map(|i| low & (1 << i) != 0).collect::<Vec<_>>();
            let x = u64::MAX - 63 + low;
            assert_eq!(w::value(&m, &q, &model), x / d);
            assert_eq!(w::value(&m, &r, &model), x % d);
        }
    }
}
#[test]
fn reduced_diagrams_and_models_match_boolean_truth_tables() {
    let mut m = Bdd::new(Limits::default());
    let a = m.variable(0).unwrap();
    let b = m.variable(1).unwrap();
    let c = m.variable(2).unwrap();
    let ab = m.and(a, b).unwrap();
    let ac = m.and(a, c).unwrap();
    let lhs = m.or(ab, ac).unwrap();
    let bc = m.or(b, c).unwrap();
    let rhs = m.and(a, bc).unwrap();
    assert_eq!(lhs, rhs);
    assert!(m.model(0).is_none());
    let model = m.model(lhs).unwrap();
    assert!(m.evaluate(lhs, &model));
    for assignment in 0..8 {
        let bits = (0..3)
            .map(|i| assignment & (1 << i) != 0)
            .collect::<Vec<_>>();
        assert_eq!(m.evaluate(lhs, &bits), bits[0] && (bits[1] || bits[2]));
    }
}
