//! Foundational WebAssembly 2.0 + SIMD128 value types, function signatures, trap semantics,
//! target ISA descriptors, and canonical bit-level equivalence contracts for `formal-compiler-wasm`.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ValType {
    I32,
    I64,
    F32,
    F64,
    V128,
    FuncRef,
    ExternRef,
}

impl ValType {
    pub const fn byte_width(self) -> usize {
        match self {
            Self::I32 | Self::F32 => 4,
            Self::I64 | Self::F64 | Self::FuncRef | Self::ExternRef => 8,
            Self::V128 => 16,
        }
    }

    pub const fn from_wasm_byte(b: u8) -> Option<Self> {
        match b {
            0x7F => Some(Self::I32),
            0x7E => Some(Self::I64),
            0x7D => Some(Self::F32),
            0x7C => Some(Self::F64),
            0x7B => Some(Self::V128),
            0x70 => Some(Self::FuncRef),
            0x6F => Some(Self::ExternRef),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FuncSig {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

impl FuncSig {
    pub fn new(params: Vec<ValType>, results: Vec<ValType>) -> Self {
        Self { params, results }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TrapReason {
    UnreachableExecuted,
    IntegerDivideByZero,
    IntegerConversionOverflow,
    OutOfBoundsMemoryAccess,
    IndirectCallSignatureMismatch,
    UndefinedTableElement,
    CallStackExhausted,
    FuelExhausted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileError {
    MalformedModuleHeader,
    InvalidLeb128Encoding,
    SectionBoundsMismatch { section_id: u8, remaining: usize },
    InvalidValTypeByte(u8),
    OperandStackTypeMismatch { expected: ValType, actual: Option<ValType> },
    ControlFrameUnbalanced { depth: usize },
    UnknownIndex { kind: &'static str, index: u32 },
    TranslationValidationFailure(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TargetIsa {
    X86_64Avx2,
    AArch64Neon,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmVal {
    I32(u32),
    I64(u64),
    F32Bits(u32),
    F64Bits(u64),
    V128([u8; 16]),
}

impl WasmVal {
    pub fn val_type(&self) -> ValType {
        match self {
            Self::I32(_) => ValType::I32,
            Self::I64(_) => ValType::I64,
            Self::F32Bits(_) => ValType::F32,
            Self::F64Bits(_) => ValType::F64,
            Self::V128(_) => ValType::V128,
        }
    }

    /// Canonicalizes IEEE-754 NaN bit patterns for deterministic differential parity checks.
    pub fn canonicalize_nan(self) -> Self {
        match self {
            Self::F32Bits(bits) => {
                let exp = (bits >> 23) & 0xFF;
                let frac = bits & 0x007F_FFFF;
                if exp == 0xFF && frac != 0 {
                    Self::F32Bits(0x7FC0_0000)
                } else {
                    Self::F32Bits(bits)
                }
            }
            Self::F64Bits(bits) => {
                let exp = (bits >> 52) & 0x7FF;
                let frac = bits & 0x000F_FFFF_FFFF_FFFF;
                if exp == 0x7FF && frac != 0 {
                    Self::F64Bits(0x7FF8_0000_0000_0000)
                } else {
                    Self::F64Bits(bits)
                }
            }
            other => other,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecutionOutcome {
    Values { results: Vec<WasmVal>, remaining_fuel: u64 },
    Trapped { reason: TrapReason, remaining_fuel: u64 },
}

#[derive(Clone, Copy, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valtype_decoding_and_nan_canonicalization() {
        assert_eq!(ValType::from_wasm_byte(0x7F), Some(ValType::I32));
        assert_eq!(ValType::from_wasm_byte(0x7B), Some(ValType::V128));
        assert_eq!(ValType::from_wasm_byte(0x00), None);
        let neg_nan = WasmVal::F32Bits(0xFFC0_0001).canonicalize_nan();
        let pos_nan = WasmVal::F32Bits(0x7FC0_0123).canonicalize_nan();
        assert_eq!(neg_nan, pos_nan);
        let sig = FuncSig::new(vec![ValType::I32, ValType::I64], vec![ValType::I64]);
        assert_eq!(sig.params.len(), 2);
        assert_eq!(sig.results[0].byte_width(), 8);
    }
}
