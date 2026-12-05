//! Bounded WebAssembly integer immediates. A failed read preserves the input position.
#![forbid(unsafe_code)]

use fcmp_abi::CompileError;

#[derive(Clone, Debug)]
pub struct Cursor<'a> {
    input: &'a [u8],
    position: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(input: &'a [u8]) -> Self {
        Self { input, position: 0 }
    }

    pub fn position(&self) -> usize {
        self.position
    }

    pub fn remaining(&self) -> &'a [u8] {
        &self.input[self.position..]
    }

    pub fn read_u32(&mut self) -> Result<u32, CompileError> {
        self.read(32, false).map(|v| v as u32)
    }

    pub fn read_i32(&mut self) -> Result<i32, CompileError> {
        self.read(32, true).map(|v| v as i32)
    }

    /// Signed block type immediate, including the complete unsigned type-index range.
    pub fn read_s33(&mut self) -> Result<i64, CompileError> {
        self.read(33, true).map(|v| v as i64)
    }

    pub fn read_u64(&mut self) -> Result<u64, CompileError> {
        self.read(64, false)
    }

    pub fn read_i64(&mut self) -> Result<i64, CompileError> {
        self.read(64, true).map(|v| v as i64)
    }

    fn read(&mut self, width: usize, signed: bool) -> Result<u64, CompileError> {
        let mut bits = 0u64;
        for (index, &byte) in self.remaining().iter().take(width.div_ceil(7)).enumerate() {
            let shift = index * 7;
            let available = (width - shift).min(7);
            let mask = (1u8 << available) - 1;
            let digit = byte & 0x7f;
            bits |= u64::from(digit & mask) << shift;
            if byte & 0x80 == 0 {
                let negative = signed && digit & (1 << (available - 1)) != 0;
                let spare = 0x7f ^ mask;
                if digit & spare != if negative { spare } else { 0 } {
                    return Err(CompileError::InvalidLeb128Encoding);
                }
                let used = shift + available;
                if negative && used < 64 {
                    bits |= u64::MAX << used;
                }
                self.position += index + 1;
                return Ok(bits);
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
}

/// Canonical integer encoding in inline storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Encoded {
    bytes: [u8; 10],
    length: usize,
}

impl Encoded {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.length]
    }
}

fn encode(mut value: i128, signed: bool) -> Encoded {
    let mut result = Encoded {
        bytes: [0; 10],
        length: 0,
    };
    for byte in &mut result.bytes {
        let digit = (value & 0x7f) as u8;
        value >>= 7;
        let negative = signed && digit & 0x40 != 0;
        let last = value == if negative { -1 } else { 0 };
        *byte = if last { digit } else { digit | 0x80 };
        result.length += 1;
        if last {
            break;
        }
    }
    result
}

pub fn encode_u32(value: u32) -> Encoded {
    encode(value.into(), false)
}
pub fn encode_u64(value: u64) -> Encoded {
    encode(value.into(), false)
}
pub fn encode_i32(value: i32) -> Encoded {
    encode(value.into(), true)
}
pub fn encode_i64(value: i64) -> Encoded {
    encode(value.into(), true)
}

pub fn encode_s33(value: i64) -> Result<Encoded, CompileError> {
    if (-(1i64 << 32)..(1i64 << 32)).contains(&value) {
        Ok(encode_i64(value))
    } else {
        Err(CompileError::InvalidLeb128Encoding)
    }
}
