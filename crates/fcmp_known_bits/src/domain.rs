//! Reduced product of a bit cube and one non-wrapping unsigned interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KnownBits {
    pub zero_mask: u64,
    pub one_mask: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    width: u8,
    bits: KnownBits,
    lo: u64,
    hi: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    And,
    Or,
    Xor,
    Add,
    Shl,
    ShrU,
    ShrS,
    Ult,
}
fn mask(w: u8) -> u64 {
    u64::MAX >> (64 - w)
}
fn valid(w: u8) -> bool {
    w.is_power_of_two() && w <= 64
}
fn reduced(w: u8, z: u64, o: u64, lo: u64, hi: u64) -> Facts {
    let m = mask(w);
    let lo = lo.max(o & m);
    let hi = hi.min(!z & m);
    let diff = lo ^ hi;
    let shared = if diff == 0 {
        m
    } else {
        m & (!0_u64).checked_shl(64 - diff.leading_zeros()).unwrap_or(0)
    };
    Facts {
        width: w,
        bits: KnownBits {
            zero_mask: (z | (!lo & shared)) & m,
            one_mask: (o | (lo & shared)) & m,
        },
        lo,
        hi,
    }
}
fn extend_sign(x: u64, from: u8, to: u8) -> u64 {
    if x & (1u64 << (from - 1)) != 0 {
        x | (mask(to) ^ mask(from))
    } else {
        x
    }
}
impl Facts {
    pub fn unknown(w: u8) -> Option<Self> {
        valid(w).then(|| reduced(w, 0, 0, 0, mask(w)))
    }
    pub fn constant(w: u8, value: u64) -> Option<Self> {
        valid(w).then(|| {
            let v = value & mask(w);
            reduced(w, !v, v, v, v)
        })
    }
    pub fn cube(w: u8, bits: KnownBits) -> Option<Self> {
        if !valid(w)
            || (bits.zero_mask & bits.one_mask) != 0
            || (bits.zero_mask | bits.one_mask) & !mask(w) != 0
        {
            return None;
        }
        Some(reduced(w, bits.zero_mask, bits.one_mask, 0, mask(w)))
    }
    pub fn unsigned_interval(w: u8, lo: u64, hi: u64) -> Option<Self> {
        if !valid(w) || hi < lo || hi > mask(w) {
            return None;
        }
        Some(reduced(w, 0, 0, lo, hi))
    }
    pub fn known(self) -> KnownBits {
        self.bits
    }
    pub fn interval(self) -> (u64, u64) {
        (self.lo, self.hi)
    }
    pub fn singleton(self) -> Option<u64> {
        (self.lo == self.hi).then_some(self.lo)
    }
    pub fn contains(self, x: u64) -> bool {
        self.lo <= x
            && x <= self.hi
            && x & self.bits.zero_mask == 0
            && x & self.bits.one_mask == self.bits.one_mask
    }
    pub fn join(self, b: Self) -> Option<Self> {
        (self.width == b.width).then(|| self.union(b, false))
    }
    pub(super) fn union(self, b: Self, widen: bool) -> Self {
        let z = self.bits.zero_mask & b.bits.zero_mask;
        let o = self.bits.one_mask & b.bits.one_mask;
        let lo = if widen && b.lo < self.lo {
            0
        } else {
            self.lo.min(b.lo)
        };
        let hi = if widen && b.hi > self.hi {
            mask(self.width)
        } else {
            self.hi.max(b.hi)
        };
        reduced(self.width, z, o, lo, hi)
    }
    pub fn resize(self, to: u8, signed: bool) -> Option<Self> {
        if !valid(to) {
            return None;
        }
        let w = self.width;
        let (z, o) = (self.bits.zero_mask, self.bits.one_mask);
        let m = mask(to);
        if to <= w {
            let (lo, hi) = if self.lo & !m == self.hi & !m {
                (self.lo & m, self.hi & m)
            } else {
                (0, m)
            };
            return Some(reduced(to, z & m, o & m, lo, hi));
        }
        let ext = m ^ mask(w);
        let sign = 1 << (w - 1);
        if signed {
            Some(reduced(
                to,
                z | if z & sign != 0 { ext } else { 0 },
                o | if o & sign != 0 { ext } else { 0 },
                extend_sign(self.lo, w, to),
                extend_sign(self.hi, w, to),
            ))
        } else {
            Some(reduced(to, z | ext, o, self.lo, self.hi))
        }
    }
    fn add(self, b: Self) -> Self {
        let w = self.width;
        let (mut low_carry, mut high_carry) = (0u8, 0u8);
        let (mut z, mut o) = (0, 0);
        for i in 0..w {
            let bit = 1u64 << i;
            let low = low_carry
                + u8::from(self.bits.one_mask & bit != 0)
                + u8::from(b.bits.one_mask & bit != 0);
            let high = high_carry
                + u8::from(self.bits.zero_mask & bit == 0)
                + u8::from(b.bits.zero_mask & bit == 0);
            if low == high {
                if low & 1 == 0 {
                    z |= bit
                } else {
                    o |= bit
                }
            }
            low_carry = low >> 1;
            high_carry = high >> 1;
        }
        let lo = u128::from(self.lo) + u128::from(b.lo);
        let hi = u128::from(self.hi) + u128::from(b.hi);
        let m = mask(w);
        let interval = if lo >> w == hi >> w {
            (lo as u64 & m, hi as u64 & m)
        } else {
            (0, m)
        };
        reduced(w, z, o, interval.0, interval.1)
    }
    fn fixed_shift(self, op: Binary, s: u32) -> Self {
        let w = self.width;
        let m = mask(w);
        let (z, o) = (self.bits.zero_mask, self.bits.one_mask);
        if s == 0 {
            return self;
        }
        let high = m ^ (m >> s);
        match op {
            Binary::Shl => {
                let lo = (self.lo as u128) << s;
                let hi = (self.hi as u128) << s;
                let (a, b) = if lo >> w == hi >> w {
                    (lo as u64 & m, hi as u64 & m)
                } else {
                    (0, m)
                };
                reduced(w, (z << s) | ((1u64 << s) - 1), o << s, a, b)
            }
            Binary::ShrS => {
                let sign = 1u64 << (w - 1);
                let sar = |x: u64| (x >> s) | if x & sign != 0 { high } else { 0 };
                reduced(
                    w,
                    (z >> s) | if z & sign != 0 { high } else { 0 },
                    (o >> s) | if o & sign != 0 { high } else { 0 },
                    sar(self.lo),
                    sar(self.hi),
                )
            }
            _ => reduced(w, (z >> s) | high, o >> s, self.lo >> s, self.hi >> s),
        }
    }
    /// Test whether this interval/cube contains any integer with these low bits.
    fn residue(self, r: u64) -> bool {
        let low = u64::from(self.width - 1);
        if r & self.bits.zero_mask != 0 || (self.bits.one_mask & low) & !r != 0 {
            return false;
        }
        let z = self.bits.zero_mask | (!r & low);
        let o = self.bits.one_mask | r;
        let fits = |x: u64| x & z == 0 && x & o == o;
        if fits(self.lo) {
            return true;
        }
        for i in 0..self.width {
            let b = 1u64 << i;
            if self.lo & b != 0 || z & b != 0 {
                continue;
            }
            let above = !(b | (b - 1));
            let prefix = self.lo & above;
            if prefix & z != 0 || ((o & above) & !prefix) != 0 {
                continue;
            }
            let candidate = prefix | b | (o & (b - 1));
            if candidate <= self.hi {
                return true;
            }
        }
        false
    }
    pub fn apply(self, op: Binary, b: Self) -> Option<Self> {
        if self.width != b.width {
            return None;
        }
        let w = self.width;
        let m = mask(w);
        let (az, ao, bz, bo) = (
            self.bits.zero_mask,
            self.bits.one_mask,
            b.bits.zero_mask,
            b.bits.one_mask,
        );
        Some(match op {
            Binary::And => reduced(w, az | bz, ao & bo, 0, self.hi.min(b.hi)),
            Binary::Or => reduced(w, az & bz, ao | bo, self.lo.max(b.lo), m),
            Binary::Xor => reduced(w, (az & bz) | (ao & bo), (ao & bz) | (az & bo), 0, m),
            Binary::Add => self.add(b),
            Binary::Ult => {
                if self.hi < b.lo {
                    Self::constant(32, 1)?
                } else if self.lo >= b.hi {
                    Self::constant(32, 0)?
                } else {
                    reduced(32, !1, 0, 0, 1)
                }
            }
            Binary::Shl | Binary::ShrU | Binary::ShrS => {
                let mut merged = None::<Self>;
                for s in 0..w {
                    if b.residue(u64::from(s)) {
                        let row = self.fixed_shift(op, u32::from(s));
                        merged = Some(merged.map_or(row, |a| a.union(row, false)))
                    }
                }
                merged?
            }
        })
    }
}
