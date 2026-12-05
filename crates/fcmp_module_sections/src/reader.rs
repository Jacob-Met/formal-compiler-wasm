use super::{bad, CompileError, ValType};
#[derive(Clone, Copy)]
pub(crate) struct Reader<'a> {
    pub rest: &'a [u8],
    pub id: u8,
}
impl<'a> Reader<'a> {
    pub fn finish(self) -> Result<(), CompileError> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(self.bounds())
        }
    }
    pub fn bounds(&self) -> CompileError {
        CompileError::SectionBoundsMismatch {
            section_id: self.id,
            remaining: self.rest.len(),
        }
    }
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], CompileError> {
        if n > self.rest.len() {
            return Err(self.bounds());
        }
        let (a, b) = self.rest.split_at(n);
        self.rest = b;
        Ok(a)
    }
    pub fn byte(&mut self) -> Result<u8, CompileError> {
        Ok(self.take(1)?[0])
    }
    pub fn unsigned(&mut self) -> Result<u32, CompileError> {
        let mut value = 0;
        for i in 0..5 {
            let b = self.byte()?;
            if i == 4 && b > 15 {
                return Err(CompileError::InvalidLeb128Encoding);
            }
            value |= u32::from(b & 127) << (7 * i);
            if b & 128 == 0 {
                return Ok(value);
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    pub fn signed(&mut self, bits: u32) -> Result<i64, CompileError> {
        let mut value = 0u64;
        for shift in (0..bits).step_by(7) {
            let b = self.byte()?;
            let part = b & 127;
            let left = bits - shift;
            if left <= 7 {
                let mask = (0x7fu8 << (left - 1)) & 0x7f;
                let high = part & mask;
                if b & 128 != 0 || (high != 0 && high != mask) {
                    return Err(CompileError::InvalidLeb128Encoding);
                }
            }
            value |= u64::from(part) << shift;
            if b & 128 == 0 {
                if b & 64 != 0 && shift + 7 < 64 {
                    value |= u64::MAX << (shift + 7);
                }
                return Ok(value as i64);
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    pub fn bytes(&mut self) -> Result<&'a [u8], CompileError> {
        let n = self.unsigned()?;
        self.take(n as usize)
    }
    pub fn name(&mut self) -> Result<&'a str, CompileError> {
        std::str::from_utf8(self.bytes()?).map_err(|_| bad("invalid UTF-8 name"))
    }
    pub fn val(&mut self) -> Result<ValType, CompileError> {
        let b = self.byte()?;
        ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))
    }
    pub fn reference(&mut self) -> Result<ValType, CompileError> {
        let t = self.val()?;
        if matches!(t, ValType::FuncRef | ValType::ExternRef) {
            Ok(t)
        } else {
            Err(bad("expected reference type"))
        }
    }
    pub fn count(&mut self) -> Result<u32, CompileError> {
        let n = self.unsigned()?;
        if n as usize > self.rest.len() {
            return Err(self.bounds());
        }
        Ok(n)
    }
    pub fn types(&mut self) -> Result<Vec<ValType>, CompileError> {
        (0..self.count()?).map(|_| self.val()).collect()
    }
}
