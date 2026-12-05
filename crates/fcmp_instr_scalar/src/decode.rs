use crate::{invalid, CompileError, Result, ValType};
use ValType::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockType {
    Empty,
    Value(ValType),
    TypeIndex(u32),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemArg {
    pub align_log2: u32,
    pub offset: u32,
    pub mem_idx: u32,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Immediate {
    None,
    Index(u32),
    Pair(u32, u32),
    Block(BlockType),
    BrTable { targets: Vec<u32>, default: u32 },
    Type(ValType),
    Mem(MemArg),
    Bits32(u32),
    Bits64(u64),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Instruction {
    pub opcode: u8,
    pub subopcode: Option<u32>,
    pub immediate: Immediate,
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}
impl Reader<'_> {
    fn byte(&mut self) -> Result<u8> {
        let b = *self
            .bytes
            .get(self.at)
            .ok_or_else(|| invalid("truncated instruction"))?;
        self.at += 1;
        Ok(b)
    }
    fn word<const N: usize>(&mut self) -> Result<[u8; N]> {
        let mut v = [0; N];
        for b in &mut v {
            *b = self.byte()?
        }
        Ok(v)
    }
    // Width and signed range constrain both the byte count and unused high bits.
    // Non-minimal sign/zero extension within that limit is valid Wasm 2.0.
    fn leb(&mut self, bits: u32, signed: bool) -> Result<i128> {
        let mut value = 0i128;
        for i in 0..bits.div_ceil(7) {
            let b = self
                .byte()
                .map_err(|_| CompileError::InvalidLeb128Encoding)?;
            let shift = i * 7;
            value |= i128::from(b & 127) << shift;
            if b & 128 == 0 {
                if signed && b & 64 != 0 {
                    value -= 1i128 << (shift + 7)
                }
                let (min, max) = if signed {
                    (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
                } else {
                    (0, (1i128 << bits) - 1)
                };
                return if value >= min && value <= max {
                    Ok(value)
                } else {
                    Err(CompileError::InvalidLeb128Encoding)
                };
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    fn index(&mut self) -> Result<u32> {
        Ok(self.leb(32, false)? as u32)
    }
    fn memory_zero(&mut self) -> Result<u32> {
        if self.byte()? != 0 {
            return Err(invalid("memory index must be the literal byte zero"));
        }
        Ok(0)
    }
    fn block(&mut self) -> Result<BlockType> {
        let b = *self
            .bytes
            .get(self.at)
            .ok_or_else(|| invalid("missing block type"))?;
        if b == 0x40 {
            self.at += 1;
            return Ok(BlockType::Empty);
        }
        if let Ok(t) = val_type(b) {
            self.at += 1;
            return Ok(BlockType::Value(t));
        }
        let i = self.leb(33, true)?;
        u32::try_from(i)
            .map(BlockType::TypeIndex)
            .map_err(|_| invalid("invalid negative block type"))
    }
}
fn val_type(b: u8) -> Result<ValType> {
    match b {
        0x7f => Ok(I32),
        0x7e => Ok(I64),
        0x7d => Ok(F32),
        0x7c => Ok(F64),
        0x7b => Ok(V128),
        0x70 => Ok(FuncRef),
        0x6f => Ok(ExternRef),
        _ => Err(CompileError::InvalidValTypeByte(b)),
    }
}

/// Decode one instruction, returning the number of consumed bytes. No module
/// context is required; use validate_body for index and stack validation.
pub fn decode_one(bytes: &[u8]) -> Result<(Instruction, usize)> {
    use Immediate::*;
    let mut r = Reader { bytes, at: 0 };
    let opcode = r.byte()?;
    let mut subopcode = Option::None;
    let immediate = match opcode {
        0x00 | 0x01 | 0x05 | 0x0b | 0x0f | 0x1a | 0x1b | 0x45..=0xc4 | 0xd1 => None,
        0x02..=0x04 => Block(r.block()?),
        0x0c | 0x0d | 0x10 | 0x20..=0x26 | 0xd2 => Index(r.index()?),
        0x0e => {
            let count = r.index()? as usize;
            if count >= bytes.len() - r.at {
                return Err(invalid("truncated branch table"));
            }
            let mut targets = Vec::with_capacity(count);
            for _ in 0..count {
                targets.push(r.index()?)
            }
            BrTable {
                targets,
                default: r.index()?,
            }
        }
        0x11 => Pair(r.index()?, r.index()?),
        0x1c => {
            if r.index()? != 1 {
                return Err(invalid("typed select requires exactly one result type"));
            }
            Type(val_type(r.byte()?)?)
        }
        0x28..=0x3e => Mem(MemArg {
            align_log2: r.index()?,
            offset: r.index()?,
            mem_idx: 0,
        }),
        0x3f | 0x40 => Index(r.memory_zero()?),
        0x41 => Bits32(r.leb(32, true)? as u32),
        0x42 => Bits64(r.leb(64, true)? as u64),
        0x43 => Bits32(u32::from_le_bytes(r.word()?)),
        0x44 => Bits64(u64::from_le_bytes(r.word()?)),
        0xd0 => {
            let t = val_type(r.byte()?)?;
            if !matches!(t, FuncRef | ExternRef) {
                return Err(invalid("reference type required"));
            }
            Type(t)
        }
        0xfc => {
            let op = r.index()?;
            subopcode = Some(op);
            match op {
                0..=7 => None,
                8 => Pair(r.index()?, r.memory_zero()?),
                9 | 13 | 15..=17 => Index(r.index()?),
                10 => Pair(r.memory_zero()?, r.memory_zero()?),
                11 => Index(r.memory_zero()?),
                12 | 14 => Pair(r.index()?, r.index()?),
                _ => return Err(invalid("unknown miscellaneous opcode")),
            }
        }
        _ => return Err(invalid("unassigned or unsupported scalar opcode")),
    };
    Ok((
        Instruction {
            opcode,
            subopcode,
            immediate,
        },
        r.at,
    ))
}
