use super::*;
fn shift(x: u64, w: u32, ty: u32, k: u32) -> u64 {
    let v = x & mask(w);
    match ty {
        0 => v.wrapping_shl(k) & mask(w),
        1 => v >> k,
        2 => (sx(v, w) >> k) as u64 & mask(w),
        _ => {
            if k == 0 {
                v
            } else {
                (v >> k | v << (w - k)) & mask(w)
            }
        }
    }
}
impl Machine<'_> {
    pub(super) fn scalar(&mut self, i: u32) -> Result<bool> {
        let w = if i >> 31 != 0 { 64 } else { 32 };
        let msk = mask(w);
        let d = (i & 31) as usize;
        let n = ((i >> 5) & 31) as usize;
        let m = ((i >> 16) & 31) as usize;
        let a = self.reg(n, false) & msk;
        let b = self.reg(m, false) & msk;
        let tag = i & 0x7fe0fc00;
        let result = if i & 0x1f800000 == 0x12800000 {
            let hw = (i >> 21) & 3;
            if w == 32 && hw > 1 {
                return Ok(false);
            }
            let sh = 16 * hw;
            let v = u64::from((i >> 5) & 0xffff) << sh;
            match (i >> 29) & 3 {
                0 => !v,
                2 => v,
                3 => self.reg(d, false) & !(65535u64 << sh) | v,
                _ => return Ok(false),
            }
        } else if i & 0x1f000000 == 0x10000000 {
            let imm = sx(u64::from(((i >> 5) & 0x7ffff) << 2 | ((i >> 29) & 3)), 21);
            let val = if i >> 31 == 0 {
                self.pc.wrapping_add_signed(imm)
            } else {
                (self.pc & !4095).wrapping_add_signed(imm << 12)
            };
            self.put(d, val, 64, false);
            return Ok(true);
        } else if i & 0x1f800000 == 0x11000000 || i & 0x1f000000 == 0x0b000000 {
            let imm = i & (1 << 28) != 0;
            let extended = !imm && i & (1 << 21) != 0;
            let left = self.reg(n, imm || extended) & msk;
            let right = if imm {
                u64::from((i >> 10) & 4095) << if i & (1 << 22) != 0 { 12 } else { 0 }
            } else if extended {
                if (i >> 22) & 3 != 0 || (i >> 10) & 7 > 4 {
                    return Ok(false);
                }
                let ext = (i >> 13) & 7;
                let bits = 8 << (ext & 3);
                let value = self.reg(m, false);
                let val = if ext & 4 != 0 {
                    sx(value, bits) as u64
                } else {
                    value & mask(bits)
                };
                (val << ((i >> 10) & 7)) & msk
            } else {
                let k = (i >> 10) & 63;
                let ty = (i >> 22) & 3;
                if k >= w || ty == 3 {
                    return Ok(false);
                }
                shift(b, w, ty, k)
            };
            let sub = i & (1 << 30) != 0;
            let flags = i & (1 << 29) != 0;
            let r = if sub {
                left.wrapping_sub(right)
            } else {
                left.wrapping_add(right)
            } & msk;
            if flags {
                self.flags(left, right, r, w, sub);
            }
            self.put(d, r, w, !flags && (imm || extended));
            return Ok(true);
        } else if i & 0x1f000000 == 0x0a000000 || i & 0x1f800000 == 0x12000000 {
            let imm = i & (1 << 28) != 0;
            let right = if imm {
                let s = (i >> 10) & 63;
                let big = (i >> 22) & 1;
                if w == 32 && big != 0 {
                    return Ok(false);
                }
                let tmp = big << 6 | (!s & 63);
                if tmp < 2 {
                    return Ok(false);
                }
                let width = 1 << (31 - tmp.leading_zeros());
                let last = s & (width - 1);
                if last == width - 1 {
                    return Ok(false);
                }
                let ones = u64::MAX >> (63 - last);
                let pattern = shift(ones, width, 3, ((i >> 16) & 63) & (width - 1));
                let mut v = 0;
                for k in (0..w).step_by(width as usize) {
                    v |= pattern << k;
                }
                v
            } else {
                let k = (i >> 10) & 63;
                if k >= w {
                    return Ok(false);
                }
                let v = shift(b, w, (i >> 22) & 3, k);
                if i & (1 << 21) != 0 {
                    !v
                } else {
                    v
                }
            };
            let op = (i >> 29) & 3;
            let r = match op {
                0 | 3 => a & right,
                1 => a | right,
                _ => a ^ right,
            } & msk;
            if op == 3 {
                self.nzcv = (((r >> (w - 1)) as u8) << 3) | (((r == 0) as u8) << 2);
            }
            self.put(d, r, w, imm && op != 3);
            return Ok(true);
        } else if tag == 0x1ac00800 || tag == 0x1ac00c00 {
            if b == 0 {
                0
            } else if tag == 0x1ac00800 {
                a / b
            } else {
                sx(a, w).wrapping_div(sx(b, w)) as u64
            }
        } else if matches!(tag, 0x1ac02000 | 0x1ac02400 | 0x1ac02800 | 0x1ac02c00) {
            shift(a, w, (i >> 10) & 3, (b as u32) & (w - 1))
        } else if i & 0x7ffffc00 == 0x5ac00000 {
            a.reverse_bits() >> (64 - w)
        } else if i & 0x7ffffc00 == 0x5ac01000 {
            u64::from(a.leading_zeros() - (64 - w))
        } else if i & 0x7fe00000 == 0x1b000000 {
            let c = self.reg(((i >> 10) & 31) as usize, false);
            let p = a.wrapping_mul(b);
            if i & (1 << 15) != 0 {
                c.wrapping_sub(p)
            } else {
                c.wrapping_add(p)
            }
        } else {
            return self.load_store(i);
        };
        self.put(d, result, w, false);
        Ok(true)
    }
}
