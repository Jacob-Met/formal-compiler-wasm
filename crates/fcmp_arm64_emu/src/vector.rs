use super::*;
fn lane(v: u128, j: u32, w: u32) -> u64 {
    (v >> (j * w)) as u64 & mask(w)
}
fn pack(w: u32, lanes: u32, mut f: impl FnMut(u32) -> u64) -> u128 {
    let mut v = 0;
    for j in 0..lanes {
        v |= u128::from(f(j) & mask(w)) << (j * w);
    }
    v
}
fn fp_minmax(a: u64, b: u64, w: u32, min: bool) -> (u64, bool) {
    let (frac, exp) = if w == 32 { (23, 0xff) } else { (52, 0x7ff) };
    let q = 1u64 << (frac - 1);
    let nan = |x: u64| x >> frac & exp == exp && x & ((1 << frac) - 1) != 0;
    for x in [a, b] {
        if nan(x) && x & q == 0 {
            return (x | q, true);
        }
    }
    for x in [a, b] {
        if nan(x) {
            return (x, false);
        }
    }
    let val = |x| {
        if w == 32 {
            f32::from_bits(x as u32) as f64
        } else {
            f64::from_bits(x)
        }
    };
    let (x, y) = (val(a), val(b));
    (
        if x == y {
            if min {
                a | b
            } else {
                a & b
            }
        } else if (x < y) == min {
            a
        } else {
            b
        },
        false,
    )
}
impl Machine<'_> {
    pub(super) fn vector(&mut self, i: u32) -> Result<bool> {
        let d = (i & 31) as usize;
        let n = ((i >> 5) & 31) as usize;
        let m = ((i >> 16) & 31) as usize;
        let (a, b) = (self.v[n], self.v[m]);
        let q = i & (1 << 30) != 0;
        let total = if q { 128 } else { 64 };
        let w = 8 << ((i >> 22) & 3);
        let regs = i & 0xffe0fc00;
        let unary = i & 0xfffffc00;
        let x = match unary {
            0x1e204000 => Some(a as u32 as u128),
            0x1e604000 => Some(a as u64 as u128),
            0x9e670000 => Some(self.reg(n, false) as u128),
            0x1e270000 => Some(self.reg(n, false) as u32 as u128),
            0x9e660000 | 0x1e260000 => {
                self.put(d, a as u64, if i >> 31 == 0 { 32 } else { 64 }, false);
                return Ok(true);
            }
            0x0e205800 | 0x4e205800 => Some(pack(8, total / 8, |j| {
                u64::from(lane(a, j, 8).count_ones())
            })),
            0x0e31b800 | 0x4e31b800 => {
                Some((0..total / 8).map(|j| lane(a, j, 8)).sum::<u64>() as u8 as u128)
            }
            0x6e205800 => Some(!a),
            _ => None,
        };
        if let Some(v) = x {
            self.v[d] = v;
            return Ok(true);
        }
        if matches!(
            regs,
            0x4e201c00 | 0x4e601c00 | 0x4ea01c00 | 0x6e201c00 | 0x6e601c00
        ) {
            self.v[d] = match regs {
                0x4e201c00 => a & b,
                0x4e601c00 => a & !b,
                0x4ea01c00 => a | b,
                0x6e201c00 => a ^ b,
                _ => self.v[d] & a | !self.v[d] & b,
            };
            return Ok(true);
        }
        if i & 0xbfe08c00 == 0x0e000000 {
            let count = ((i >> 13) & 3) + 1;
            self.v[d] = pack(8, total / 8, |j| {
                let k = lane(b, j, 8) as usize;
                if k >= 16 * count as usize {
                    0
                } else {
                    lane(self.v[(n + k / 16) % 32], (k % 16) as u32, 8)
                }
            });
            return Ok(true);
        }
        let copy = i & 0xffe0fc00;
        if matches!(copy, 0x4e000c00 | 0x4e001c00 | 0x0e003c00 | 0x4e003c00) {
            let imm = (i >> 16) & 31;
            if imm == 0 {
                return Ok(false);
            }
            let log = imm.trailing_zeros();
            if log > 3 {
                return Ok(false);
            }
            let bits = 8 << log;
            let j = imm >> (log + 1);
            match copy {
                0x4e000c00 => {
                    if j != 0 {
                        return Ok(false);
                    }
                    self.v[d] = pack(bits, 128 / bits, |_| self.reg(n, false));
                }
                0x4e001c00 => {
                    let m = u128::from(mask(bits)) << (j * bits);
                    self.v[d] =
                        (self.v[d] & !m) | (u128::from(self.reg(n, false)) << (j * bits) & m);
                }
                _ => {
                    if q != (bits == 64) {
                        return Ok(false);
                    }
                    self.put(d, lane(a, j, bits), if q { 64 } else { 32 }, false);
                }
            }
            return Ok(true);
        }
        let fixed = i & 0xbf3ffc00;
        if matches!(fixed, 0x0e202800 | 0x2e202800) && w < 64 {
            let unsigned = i & (1 << 29) != 0;
            self.v[d] = pack(w * 2, total / (w * 2), |j| {
                let mut a0 = lane(a, j * 2, w);
                let mut a1 = lane(a, j * 2 + 1, w);
                if !unsigned {
                    a0 = sx(a0, w) as u64;
                    a1 = sx(a1, w) as u64;
                }
                a0.wrapping_add(a1)
            });
            return Ok(true);
        }
        let shape = i & 0xbf20fc00;
        if matches!(shape, 0x0e20c000 | 0x2e20c000) && w < 64 {
            let unsigned = i & (1 << 29) != 0;
            let start = if q { 64 / w } else { 0 };
            self.v[d] = pack(w * 2, 64 / w, |j| {
                let (x, y) = (lane(a, j + start, w), lane(b, j + start, w));
                if unsigned {
                    x * y
                } else {
                    (sx(x, w) * sx(y, w)) as u64
                }
            });
            return Ok(true);
        }
        if matches!(
            shape,
            0x0e208400
                | 0x2e208400
                | 0x0e200c00
                | 0x2e200c00
                | 0x0e202c00
                | 0x2e202c00
                | 0x2e20b400
        ) {
            if !q && w == 64 {
                return Ok(false);
            }
            let sat = shape & 0xfc00 != 0x8400;
            let round = shape == 0x2e20b400;
            if round && !matches!(w, 16 | 32) {
                return Ok(false);
            }
            let unsigned = shape & (1 << 29) != 0 && !round;
            let mut clipped = false;
            self.v[d] = pack(w, total / w, |j| {
                let (x, y) = (lane(a, j, w), lane(b, j, w));
                if !sat {
                    return if unsigned {
                        x.wrapping_sub(y)
                    } else {
                        x.wrapping_add(y)
                    };
                }
                let cv = |v| {
                    if unsigned {
                        i128::from(v)
                    } else {
                        i128::from(sx(v, w))
                    }
                };
                let (x, y) = (cv(x), cv(y));
                let raw = if round {
                    (2 * x * y + (1i128 << (w - 1))) >> w
                } else if shape & 0x2000 != 0 {
                    x - y
                } else {
                    x + y
                };
                let (lo, hi) = if unsigned {
                    (0, (1i128 << w) - 1)
                } else {
                    (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1)
                };
                let val = raw.clamp(lo, hi);
                clipped |= val != raw;
                val as u64
            });
            if clipped {
                self.fpsr |= 1 << 27;
            }
            return Ok(true);
        }
        if matches!(i & 0xff20fc00, 0x4e20f400 | 0x4e20e400) {
            if self.fpcr != 0 {
                return Err(bad(
                    "nondefault floating-point control for vector arithmetic",
                ));
            }
            let bits = if i & (1 << 22) != 0 { 64 } else { 32 };
            let eq = i & 0xfc00 == 0xe400;
            if eq && i & (1 << 23) != 0 {
                return Ok(false);
            }
            let mut invalid = false;
            self.v[d] = pack(bits, 128 / bits, |j| {
                let (x, y) = (lane(a, j, bits), lane(b, j, bits));
                if eq {
                    let (_, signal) = fp_minmax(x, y, bits, true);
                    invalid |= signal;
                    let same = if bits == 32 {
                        f32::from_bits(x as u32) == f32::from_bits(y as u32)
                    } else {
                        f64::from_bits(x) == f64::from_bits(y)
                    };
                    if same {
                        mask(bits)
                    } else {
                        0
                    }
                } else {
                    let (r, signal) = fp_minmax(x, y, bits, i & (1 << 23) != 0);
                    invalid |= signal;
                    r
                }
            });
            if invalid {
                self.fpsr |= 1;
            }
            return Ok(true);
        }
        Ok(false)
    }
}
