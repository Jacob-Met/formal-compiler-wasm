use fcmp_abi::{CompileError, ValType};

pub(crate) type Checked<T> = Result<T, CompileError>;
pub(crate) fn invalid(s: &'static str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
pub(crate) struct Reader<'a> {
    pub bytes: &'a [u8],
    pub section: u8,
}
impl<'a> Reader<'a> {
    pub fn take(&mut self, n: usize) -> Checked<&'a [u8]> {
        let (a, b) = self
            .bytes
            .split_at_checked(n)
            .ok_or(CompileError::SectionBoundsMismatch {
                section_id: self.section,
                remaining: self.bytes.len(),
            })?;
        self.bytes = b;
        Ok(a)
    }
    pub fn byte(&mut self) -> Checked<u8> {
        Ok(self.take(1)?[0])
    }
    pub fn u32(&mut self) -> Checked<u32> {
        let mut out = 0;
        for bit in [0, 7, 14, 21, 28] {
            let v = self
                .byte()
                .map_err(|_| CompileError::InvalidLeb128Encoding)?;
            if bit == 28 && v > 15 {
                return Err(CompileError::InvalidLeb128Encoding);
            }
            out |= u32::from(v & 127) << bit;
            if v < 128 {
                return Ok(out);
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    fn signed(&mut self, width: u32) -> Checked<()> {
        for bit in (0..width).step_by(7) {
            let v = self
                .byte()
                .map_err(|_| CompileError::InvalidLeb128Encoding)?;
            let left = width - bit;
            if left < 7 {
                let high = (0x7fu8 << (left - 1)) & 0x7f;
                if v >= 128 || (v & high != 0 && v & high != high) {
                    return Err(CompileError::InvalidLeb128Encoding);
                }
            }
            if v < 128 {
                return Ok(());
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    pub fn name(&mut self, max: usize) -> Checked<&'a str> {
        let n = self.u32()? as usize;
        if n > max {
            return Err(invalid("name byte limit exceeded"));
        }
        std::str::from_utf8(self.take(n)?).map_err(|_| invalid("invalid UTF-8 name"))
    }
    pub fn valtype(&mut self) -> Checked<ValType> {
        let v = self.byte()?;
        ValType::from_wasm_byte(v).ok_or(CompileError::InvalidValTypeByte(v))
    }
    pub fn reftype(&mut self) -> Checked<()> {
        match self.byte()? {
            0x70 | 0x6f => Ok(()),
            v => Err(CompileError::InvalidValTypeByte(v)),
        }
    }
    pub fn limits(&mut self) -> Checked<()> {
        let flag = self.byte()?;
        if flag > 1 {
            return Err(invalid("invalid Wasm 2.0 limits tag"));
        }
        let min = self.u32()?;
        if flag == 1 && self.u32()? < min {
            return Err(invalid("maximum below minimum"));
        }
        Ok(())
    }
    pub fn globaltype(&mut self) -> Checked<()> {
        self.valtype()?;
        if self.byte()? > 1 {
            return Err(invalid("invalid mutability"));
        }
        Ok(())
    }
    pub fn expression(&mut self) -> Checked<()> {
        match self.byte()? {
            0x41 => self.signed(32)?,
            0x42 => self.signed(64)?,
            0x43 => {
                self.take(4)?;
            }
            0x44 => {
                self.take(8)?;
            }
            0x23 | 0xd2 => {
                self.u32()?;
            }
            0xd0 => self.reftype()?,
            0xfd if self.u32()? == 12 => {
                self.take(16)?;
            }
            _ => return Err(invalid("invalid Wasm 2.0 constant expression")),
        }
        if self.byte()? != 0x0b {
            return Err(invalid("missing constant expression end"));
        }
        Ok(())
    }
    pub fn end(&self) -> Checked<()> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(CompileError::SectionBoundsMismatch {
                section_id: self.section,
                remaining: self.bytes.len(),
            })
        }
    }
}
