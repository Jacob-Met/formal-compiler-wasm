//! Selection maps validated opcodes to fixed, ahead-of-time VEX instruction
//! sequences. All inputs are copied before writing a result (including aliases).
use fcmp_abi::WasmVal;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kernel {
    Swizzle,
    Bitselect,
    DotI16,
    MinF32,
    MaxF32,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    Auto,
    Portable,
}
impl Backend {
    pub fn uses_avx2(self) -> bool {
        #[cfg(target_arch = "x86_64")]
        {
            self == Self::Auto && std::is_x86_feature_detected!("avx2")
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            false
        }
    }
}
impl Kernel {
    pub(crate) fn select(op: u32) -> Option<Self> {
        Some(match op {
            0x0e => Self::Swizzle,
            0x52 => Self::Bitselect,
            0xba => Self::DotI16,
            0xe8 => Self::MinF32,
            0xe9 => Self::MaxF32,
            _ => return None,
        })
    }
    pub(crate) fn eval(self, x: &[WasmVal], native: bool) -> super::Result<WasmVal> {
        let v = |i: usize| match x.get(i) {
            Some(WasmVal::V128(v)) => Ok(*v),
            other => Err(fcmp_abi::CompileError::OperandStackTypeMismatch {
                expected: fcmp_abi::ValType::V128,
                actual: other.map(|x| x.val_type()),
            }),
        };
        let mask = if self == Self::Bitselect {
            v(2)?
        } else {
            [0; 16]
        };
        Ok(WasmVal::V128(self.apply(v(0)?, v(1)?, mask, native)))
    }
    pub fn evaluate(self, a: [u8; 16], b: [u8; 16], c: [u8; 16], backend: Backend) -> [u8; 16] {
        self.apply(a, b, c, backend.uses_avx2())
    }
    fn apply(self, a: [u8; 16], b: [u8; 16], c: [u8; 16], native: bool) -> [u8; 16] {
        #[cfg(target_arch = "x86_64")]
        if native {
            // Bitwise-only execution also handles ambient denormal/exception modes.
            if !matches!(self, Self::MinF32 | Self::MaxF32) || super::native::standard_fp() {
                return unsafe { super::native::execute(self, a, b, c) };
            }
        }
        let _ = native;
        match self {
            Self::Swizzle => b.map(|i| a.get(i as usize).copied().unwrap_or(0)),
            Self::Bitselect => std::array::from_fn(|i| (a[i] & c[i]) | (b[i] & !c[i])),
            Self::DotI16 => {
                let mut out = [0u8; 16];
                for ((o, a), b) in out
                    .chunks_exact_mut(4)
                    .zip(a.chunks_exact(4))
                    .zip(b.chunks_exact(4))
                {
                    let word = |x: &[u8], i: usize| i32::from(i16::from_le_bytes([x[i], x[i + 1]]));
                    o.copy_from_slice(
                        &((word(a, 0) * word(b, 0)).wrapping_add(word(a, 2) * word(b, 2)))
                            .to_le_bytes(),
                    );
                }
                out
            }
            Self::MinF32 | Self::MaxF32 => {
                let mut out = [0u8; 16];
                for ((o, a), b) in out
                    .chunks_exact_mut(4)
                    .zip(a.chunks_exact(4))
                    .zip(b.chunks_exact(4))
                {
                    let x = u32::from_le_bytes(a.try_into().unwrap());
                    let y = u32::from_le_bytes(b.try_into().unwrap());
                    let key = |u: u32| if u >> 31 != 0 { !u } else { u ^ (1 << 31) };
                    let bits = if x & 0x7fff_ffff > 0x7f80_0000 || y & 0x7fff_ffff > 0x7f80_0000 {
                        0x7fc0_0000
                    } else if (key(x) < key(y)) == matches!(self, Self::MinF32) {
                        x
                    } else {
                        y
                    };
                    o.copy_from_slice(&bits.to_le_bytes());
                }
                out
            }
        }
    }
}
