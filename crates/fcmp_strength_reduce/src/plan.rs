//! Compile-time reciprocal generation. Execution uses high products and shifts.
//! Granlund/Montgomery, PLDI 1994: https://gmplib.org/~tege/divcnst-pldi94.pdf
use crate::{bad, CompileError, TrapReason};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    I32,
    I64,
}
impl Width {
    pub fn bits(self) -> u32 {
        match self {
            Self::I32 => 32,
            Self::I64 => 64,
        }
    }
    pub fn mask(self) -> u64 {
        match self {
            Self::I32 => u32::MAX as u64,
            Self::I64 => u64::MAX,
        }
    }
    pub(crate) fn signed(self, x: u64) -> i128 {
        match self {
            Self::I32 => (x as u32 as i32) as i128,
            Self::I64 => (x as i64) as i128,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    UnsignedDiv,
    UnsignedRem,
    SignedDiv,
    SignedRem,
}
impl Kind {
    pub(crate) fn signed(self) -> bool {
        matches!(self, Self::SignedDiv | Self::SignedRem)
    }
    pub(crate) fn rem(self) -> bool {
        matches!(self, Self::SignedRem | Self::UnsignedRem)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sequence {
    UnsignedShift {
        shift: u32,
    },
    UnsignedMagic {
        multiplier: u64,
        shift: u32,
        add: bool,
    },
    SignedShift {
        shift: u32,
        negative: bool,
    },
    SignedMagic {
        multiplier: u64,
        shift: u32,
        adjust: i8,
    },
    CheckedNegation,
    Zero,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    width: Width,
    kind: Kind,
    divisor: u64,
    sequence: Sequence,
}
impl Plan {
    pub fn new(width: Width, kind: Kind, divisor: u64) -> Result<Self, CompileError> {
        if divisor == 0 || divisor & !width.mask() != 0 {
            return Err(bad("constant divisor is zero or exceeds its type"));
        }
        let w = width.bits();
        let mask = width.mask();
        let sequence = if kind.signed() {
            let d = width.signed(divisor);
            let magnitude = d.unsigned_abs();
            let negative = d < 0;
            if magnitude == 1 && kind.rem() {
                Sequence::Zero
            } else if d == -1 {
                Sequence::CheckedNegation
            } else if magnitude.is_power_of_two() {
                Sequence::SignedShift {
                    shift: magnitude.trailing_zeros(),
                    negative,
                }
            } else {
                let top = 1u128 << (w - 1);
                let t = top + u128::from(negative);
                let nc = t - 1 - t % magnitude;
                let mut chosen = None;
                // Find the first reciprocal precision whose worst rounding excess cannot
                // cross an integer quotient boundary. All compile-time values fit u128.
                for p in w..=2 * w - 1 {
                    let numerator = 1u128 << p;
                    let delta = magnitude - numerator % magnitude;
                    let bound = numerator / nc;
                    let residue = numerator % nc;
                    if bound > delta || (bound == delta && residue != 0) {
                        let raw = numerator / magnitude + 1;
                        let m = if negative {
                            0u64.wrapping_sub(raw as u64)
                        } else {
                            raw as u64
                        } & mask;
                        let adjust = if !negative && width.signed(m) < 0 {
                            1
                        } else if negative && width.signed(m) > 0 {
                            -1
                        } else {
                            0
                        };
                        chosen = Some(Sequence::SignedMagic {
                            multiplier: m,
                            shift: p - w,
                            adjust,
                        });
                        break;
                    }
                }
                chosen
                    .ok_or_else(|| bad("signed reciprocal precision exceeded its proven width"))?
            }
        } else if divisor.is_power_of_two() {
            Sequence::UnsignedShift {
                shift: divisor.trailing_zeros(),
            }
        } else {
            let k = 63 - divisor.leading_zeros();
            let numerator = 1u128 << (w + k);
            let d = u128::from(divisor);
            let mut m = numerator / d;
            let remainder = numerator % d;
            let add = d - remainder >= 1u128 << k;
            if add {
                m = 2 * m + u128::from(2 * remainder >= d);
            }
            Sequence::UnsignedMagic {
                multiplier: (m as u64).wrapping_add(1) & mask,
                shift: k,
                add,
            }
        };
        Ok(Self {
            width,
            kind,
            divisor,
            sequence,
        })
    }
    pub fn width(&self) -> Width {
        self.width
    }
    pub fn kind(&self) -> Kind {
        self.kind
    }
    pub fn divisor(&self) -> u64 {
        self.divisor
    }
    pub fn sequence(&self) -> Sequence {
        self.sequence
    }
    /// Evaluate the emitted arithmetic plan. For I32, only the low 32 input bits
    /// are significant. Signed MIN/-1 division traps; the remainder is zero.
    pub fn evaluate(&self, input: u64) -> Result<u64, TrapReason> {
        let w = self.width.bits();
        let mask = self.width.mask();
        let n = input & mask;
        let quotient = match self.sequence {
            Sequence::Zero => return Ok(0),
            Sequence::CheckedNegation => {
                if n == 1u64 << (w - 1) {
                    return Err(TrapReason::IntegerConversionOverflow);
                }
                0u64.wrapping_sub(n) & mask
            }
            Sequence::UnsignedShift { shift } => n >> shift,
            Sequence::UnsignedMagic {
                multiplier,
                shift,
                add,
            } => {
                let high = ((u128::from(n) * u128::from(multiplier)) >> w) as u64;
                let corrected = if add { ((n - high) >> 1) + high } else { high };
                corrected >> shift
            }
            Sequence::SignedShift { shift, negative } => {
                let x = self.width.signed(n);
                let bias = (x >> (w - 1)) & ((1i128 << shift) - 1);
                let q = (x + bias) >> shift;
                (if negative { -q } else { q }) as u64 & mask
            }
            Sequence::SignedMagic {
                multiplier,
                shift,
                adjust,
            } => {
                let x = self.width.signed(n);
                let m = self.width.signed(multiplier);
                let high = (x * m) >> w;
                let sum = self
                    .width
                    .signed((high + i128::from(adjust) * x) as u64 & mask);
                let shifted = sum >> shift;
                (shifted + i128::from(shifted < 0)) as u64 & mask
            }
        };
        Ok(if self.kind.rem() {
            n.wrapping_sub(quotient.wrapping_mul(self.divisor)) & mask
        } else {
            quotient
        })
    }
}
