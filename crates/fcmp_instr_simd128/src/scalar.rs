use super::{Instruction, Op, TrapReason, WasmVal};
use Op::*;
fn mask(w: u32) -> u128 {
    u128::MAX >> (128 - w)
}
fn lane(v: u128, w: u32, i: u32) -> u128 {
    (v >> (w * i)) & mask(w)
}
fn signed(v: u128, w: u32) -> i128 {
    ((v << (128 - w)) as i128) >> (128 - w)
}
fn vector(w: u32, mut f: impl FnMut(u32) -> u128) -> u128 {
    let mut v = 0;
    for i in 0..128 / w {
        v |= (f(i) & mask(w)) << (w * i);
    }
    v
}
fn raw(v: WasmVal) -> u128 {
    match v {
        WasmVal::I32(x) | WasmVal::F32Bits(x) => u128::from(x),
        WasmVal::I64(x) | WasmVal::F64Bits(x) => u128::from(x),
        WasmVal::V128(x) => u128::from_le_bytes(x),
    }
}
fn sat(v: i128, w: u32, unsigned: bool) -> u128 {
    let hi = if unsigned {
        mask(w) as i128
    } else {
        (1i128 << (w - 1)) - 1
    };
    let lo = if unsigned { 0 } else { -hi - 1 };
    v.clamp(lo, hi) as u128
}
fn truth(yes: bool) -> u128 {
    if yes {
        u128::MAX
    } else {
        0
    }
}
fn memory(
    d: &Instruction,
    addr: u128,
    v: u128,
    mem: &mut [u8],
    n: usize,
) -> Result<Option<WasmVal>, TrapReason> {
    let trap = TrapReason::OutOfBoundsMemoryAccess;
    let start = usize::try_from((addr as u32) as u64 + u64::from(d.offset)).map_err(|_| trap)?;
    let end = start.checked_add(n).ok_or(trap)?;
    let range = mem.get_mut(start..end).ok_or(trap)?;
    let w = d.spec.width;
    let index = u32::from(d.lane);
    if matches!(d.spec.op, Store | StoreLane) {
        let data = if d.spec.op == Store {
            v
        } else {
            lane(v, w, index)
        };
        range.copy_from_slice(&data.to_le_bytes()[..n]);
        return Ok(None);
    }
    let mut buf = [0u8; 16];
    buf[..n].copy_from_slice(range);
    let data = u128::from_le_bytes(buf);
    let result = match d.spec.op {
        LoadWideS | LoadWideU => vector(2 * w, |i| {
            let x = lane(data, w, i);
            if d.spec.op == LoadWideS {
                signed(x, w) as u128
            } else {
                x
            }
        }),
        LoadSplat => vector(w, |_| data),
        LoadLane => (v & !(mask(w) << (index * w))) | (data << (index * w)),
        _ => data,
    };
    Ok(Some(WasmVal::V128(result.to_le_bytes())))
}

pub(super) fn eval(
    d: &Instruction,
    inputs: &[WasmVal],
    mem: &mut [u8],
) -> Result<Option<WasmVal>, TrapReason> {
    let arg = |i| inputs.get(i).copied().map(raw).unwrap_or(0);
    let (a, b, c) = (arg(0), arg(1), arg(2));
    if let Some(n) = d.access_size() {
        return memory(d, a, b, mem, n);
    }
    let op = d.spec.op;
    let w = d.spec.width;
    let index = u32::from(d.lane);
    let out = match op {
        Const => u128::from_le_bytes(d.raw),
        Shuffle => vector(8, |i| {
            let j = u32::from(d.raw[i as usize]);
            if j < 16 {
                lane(a, 8, j)
            } else {
                lane(b, 8, j - 16)
            }
        }),
        Swizzle => vector(8, |i| {
            let j = lane(b, 8, i) as u32;
            if j < 16 {
                lane(a, 8, j)
            } else {
                0
            }
        }),
        Splat => vector(w, |_| a),
        ExtractLane | ExtractLaneS | ExtractLaneU => {
            let x = lane(a, w, index);
            let r = match (d.spec.float, w) {
                (true, 32) => WasmVal::F32Bits(x as u32),
                (true, 64) => WasmVal::F64Bits(x as u64),
                (_, 64) => WasmVal::I64(x as u64),
                _ => WasmVal::I32(if op == ExtractLaneS {
                    signed(x, w) as u32
                } else {
                    x as u32
                }),
            };
            return Ok(Some(r));
        }
        ReplaceLane => (a & !(mask(w) << (index * w))) | ((b & mask(w)) << (index * w)),
        Bitselect => (a & c) | (b & !c),
        And => a & b,
        Andnot => a & !b,
        Not => !a,
        Or => a | b,
        Xor => a ^ b,
        AnyTrue => return Ok(Some(WasmVal::I32(u32::from(a != 0)))),
        AllTrue => {
            return Ok(Some(WasmVal::I32(u32::from(
                (0..128 / w).all(|i| lane(a, w, i) != 0),
            ))))
        }
        Bitmask => {
            let bits = (0..128 / w).fold(0, |s, i| s | (((lane(a, w, i) >> (w - 1)) as u32) << i));
            return Ok(Some(WasmVal::I32(bits)));
        }
        NarrowS | NarrowU => vector(w, |i| {
            let n = 64 / w;
            let x = if i < n {
                lane(a, 2 * w, i)
            } else {
                lane(b, 2 * w, i - n)
            };
            sat(signed(x, 2 * w), w, op == NarrowU)
        }),
        PairwiseS | PairwiseU | Dot | ExtendLowS | ExtendLowU | ExtendHighS | ExtendHighU
        | ExtmulLowS | ExtmulLowU | ExtmulHighS | ExtmulHighU => vector(w, |i| {
            let half = w / 2;
            let sign = matches!(
                op,
                PairwiseS | Dot | ExtendLowS | ExtendHighS | ExtmulLowS | ExtmulHighS
            );
            let read = |v, j| {
                let x = lane(v, half, j);
                if sign {
                    signed(x, half)
                } else {
                    x as i128
                }
            };
            match op {
                PairwiseS | PairwiseU => (read(a, 2 * i) + read(a, 2 * i + 1)) as u128,
                Dot => {
                    (read(a, 2 * i) * read(b, 2 * i) + read(a, 2 * i + 1) * read(b, 2 * i + 1))
                        as u128
                }
                _ => {
                    let j = if matches!(op, ExtendHighS | ExtendHighU | ExtmulHighS | ExtmulHighU) {
                        i + 128 / w
                    } else {
                        i
                    };
                    let x = read(a, j);
                    if matches!(op, ExtmulLowS | ExtmulLowU | ExtmulHighS | ExtmulHighU) {
                        (x * read(b, j)) as u128
                    } else {
                        x as u128
                    }
                }
            }
        }),
        Demote => vector(32, |i| {
            if i < 2 {
                f32bits(f64::from_bits(lane(a, 64, i) as u64) as f32)
            } else {
                0
            }
        }),
        Promote => vector(
            64,
            |i| f64bits(f32::from_bits(lane(a, 32, i) as u32) as f64),
        ),
        ConvertS | ConvertU => vector(w, |i| {
            let x = lane(a, 32, i) as u32;
            if w == 32 {
                f32bits(if op == ConvertS {
                    (x as i32) as f32
                } else {
                    x as f32
                })
            } else {
                f64bits(if op == ConvertS {
                    f64::from(x as i32)
                } else {
                    f64::from(x)
                })
            }
        }),
        TruncF32S | TruncF32U | TruncF64S | TruncF64U => vector(32, |i| {
            let is64 = matches!(op, TruncF64S | TruncF64U);
            if is64 && i >= 2 {
                return 0;
            }
            let x = if is64 {
                f64::from_bits(lane(a, 64, i) as u64)
            } else {
                f64::from(f32::from_bits(lane(a, 32, i) as u32))
            };
            if matches!(op, TruncF32U | TruncF64U) {
                (x as u32) as u128
            } else {
                (x as i32) as u32 as u128
            }
        }),
        _ if d.spec.float => vector(w, |i| {
            let (x, y) = (lane(a, w, i), lane(b, w, i));
            if w == 32 {
                float32(op, x, y)
            } else {
                float64(op, x, y)
            }
        }),
        _ => vector(w, |i| {
            let (x, y) = (lane(a, w, i), lane(b, w, i));
            let (s, t) = (signed(x, w), signed(y, w));
            let shift = (b as u32) & (w - 1);
            match op {
                Eq => truth(x == y),
                Ne => truth(x != y),
                LtS => truth(s < t),
                LtU => truth(x < y),
                GtS => truth(s > t),
                GtU => truth(x > y),
                LeS => truth(s <= t),
                LeU => truth(x <= y),
                GeS => truth(s >= t),
                GeU => truth(x >= y),
                Abs => s.unsigned_abs(),
                Neg => (-s) as u128,
                Popcnt => x.count_ones() as u128,
                Shl => x << shift,
                ShrS => (s >> shift) as u128,
                ShrU => x >> shift,
                Add => x + y,
                Sub => x.wrapping_sub(y),
                Mul => x * y,
                AddSatS => sat(s + t, w, false),
                SubSatS => sat(s - t, w, false),
                AddSatU => (x + y).min(mask(w)),
                SubSatU => x.saturating_sub(y),
                MinS => s.min(t) as u128,
                MinU => x.min(y),
                MaxS => s.max(t) as u128,
                MaxU => x.max(y),
                AvgrU => (x + y + 1) >> 1,
                Q15mulrSatS => sat((s * t + 0x4000) >> 15, 16, false),
                _ => unreachable!("validated integer operation"),
            }
        }),
    };
    Ok(Some(WasmVal::V128(out.to_le_bytes())))
}
fn f32bits(x: f32) -> u128 {
    if x.is_nan() {
        0x7fc00000
    } else {
        u128::from(x.to_bits())
    }
}
fn f64bits(x: f64) -> u128 {
    if x.is_nan() {
        0x7ff8000000000000
    } else {
        u128::from(x.to_bits())
    }
}
// Keep f32 arithmetic at its specified width. Pseudo-min/max select an
// operand byte-for-byte, including a signed zero or a NaN payload.
macro_rules! floating {
    ($fun:ident,$float:ty,$bits:ty,$to:ident,$sign:expr) => {
        fn $fun(op: Op, a: u128, b: u128) -> u128 {
            let x = <$float>::from_bits(a as $bits);
            let y = <$float>::from_bits(b as $bits);
            match op {
                Abs => a & !$sign,
                Neg => a ^ $sign,
                Eq => truth(x == y),
                Ne => truth(x != y),
                Lt => truth(x < y),
                Le => truth(x <= y),
                Gt => truth(x > y),
                Ge => truth(x >= y),
                Pmin => {
                    if y < x {
                        b
                    } else {
                        a
                    }
                }
                Pmax => {
                    if x < y {
                        b
                    } else {
                        a
                    }
                }
                Min | Max if x.is_nan() || y.is_nan() => $to(<$float>::NAN),
                Min if x == y => a | b,
                Max if x == y => a & b,
                _ => $to(match op {
                    Min => x.min(y),
                    Max => x.max(y),
                    Add => x + y,
                    Sub => x - y,
                    Mul => x * y,
                    Div => x / y,
                    Ceil => x.ceil(),
                    Floor => x.floor(),
                    Trunc => x.trunc(),
                    Nearest => x.round_ties_even(),
                    Sqrt => x.sqrt(),
                    _ => unreachable!("validated floating-point operation"),
                }),
            }
        }
    };
}
floating!(float32, f32, u32, f32bits, 1u128 << 31);
floating!(float64, f64, u64, f64bits, 1u128 << 63);
