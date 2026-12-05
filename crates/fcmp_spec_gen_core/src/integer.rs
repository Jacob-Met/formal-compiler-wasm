use crate::*;
use fcmp_wat_encoder::{Numeric, Op::*};
use ValType::{I32, I64};
const EDGE32: [u32; 7] = [0, 1, u32::MAX, 0x80000000, 0x7fffffff, 2, 0xfffffffe];
const EDGE64: [u64; 7] = [
    0,
    1,
    u64::MAX,
    0x8000000000000000,
    0x7fffffffffffffff,
    2,
    0xfffffffffffffffe,
];
fn operator(id: u16) -> Numeric {
    use fcmp_wat_encoder::Numeric::*;
    match id {
        1 => I32Add,
        2 => I32Sub,
        3 => I32Mul,
        4 => I32DivS,
        5 => I32And,
        6 => I32Or,
        7 => I32Xor,
        8 => I32Eq,
        9 => I32Ne,
        10 => I32LtS,
        11 => I32GtS,
        12 => I32LeS,
        13 => I32GeS,
        14 => I32Eqz,
        15 => I64Eqz,
        16 => I64Add,
        17 => I64Sub,
        18 => I64Mul,
        19 => I32Add,
        20 => I32Mul,
        21 => I32Xor,
        22 => I32Sub,
        23 => I64Add,
        _ => I64Mul,
    }
}
fn reference32(id: u16, a: u32, b: u32, salt: u32) -> std::result::Result<u32, TrapReason> {
    let (x, y) = (a as i32, b as i32);
    Ok(match id {
        1 => a.wrapping_add(b),
        2 => a.wrapping_sub(b),
        3 => a.wrapping_mul(b),
        4 => {
            if y == 0 {
                return Err(TrapReason::IntegerDivideByZero);
            }
            x.checked_div(y)
                .ok_or(TrapReason::IntegerConversionOverflow)? as u32
        }
        5 => a & b,
        6 => a | b,
        7 => a ^ b,
        8 => u32::from(a == b),
        9 => u32::from(a != b),
        10 => u32::from(x < y),
        11 => u32::from(x > y),
        12 => u32::from(x <= y),
        13 => u32::from(x >= y),
        14 => u32::from(a == 0),
        19 => a.wrapping_add(b) ^ salt,
        20 => a.wrapping_mul(b) ^ salt,
        21 => (a ^ b).wrapping_add(salt),
        22 => a.wrapping_sub(b).wrapping_add(salt),
        _ => unreachable!("typed i32 catalog"),
    })
}
pub(super) fn suite(id: u16, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let wide = matches!(id, 15..=18 | 23 | 24);
    let unary = matches!(id, 14 | 15);
    let composite = id >= 19;
    let ty = if wide { I64 } else { I32 };
    let result_ty = if id == 15 { I32 } else { ty };
    let salt = rng.next_u64();
    let mut ops = vec![LocalGet(0)];
    if !unary {
        ops.push(LocalGet(1));
    }
    ops.push(Numeric(operator(id)));
    if composite {
        if wide {
            ops.extend([
                I64Const(salt as i64),
                Numeric(fcmp_wat_encoder::Numeric::I64Sub),
            ]);
        } else {
            ops.extend([
                I32Const(salt as i32),
                Numeric(if id < 21 {
                    fcmp_wat_encoder::Numeric::I32Xor
                } else {
                    fcmp_wat_encoder::Numeric::I32Add
                }),
            ]);
        }
    }
    let cost = ops.len() as u64 + 1;
    let bytes = module(
        FuncSig::new(vec![ty; if unary { 1 } else { 2 }], vec![result_ty]),
        ops,
    )?;
    let mut values = if wide {
        EDGE64.to_vec()
    } else {
        EDGE32.iter().map(|&v| u64::from(v)).collect()
    };
    values.push(rng.next_u64());
    let mut cases = vec![];
    for &a in &values {
        for &b in if unary { &values[..1] } else { &values[..] } {
            let arg = |n| {
                if wide {
                    WasmVal::I64(n)
                } else {
                    WasmVal::I32(n as u32)
                }
            };
            let args = if unary {
                vec![arg(a)]
            } else {
                vec![arg(a), arg(b)]
            };
            let v = if wide {
                Ok(vec![match id {
                    15 => WasmVal::I32(u32::from(a == 0)),
                    16 => arg(a.wrapping_add(b)),
                    17 => arg(a.wrapping_sub(b)),
                    18 => arg(a.wrapping_mul(b)),
                    23 => arg(a.wrapping_add(b).wrapping_sub(salt)),
                    _ => arg(a.wrapping_mul(b).wrapping_sub(salt)),
                }])
            } else {
                reference32(id, a as u32, b as u32, salt as u32).map(|v| vec![WasmVal::I32(v)])
            };
            let executed = if v.is_err() { cost - 1 } else { cost };
            probes(args, executed, v, &mut cases);
        }
    }
    Ok((bytes, cases))
}
