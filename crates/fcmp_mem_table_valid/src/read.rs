use super::{invalid, Limits, Resources, Result, Table, ValType};

// Read only resource-bearing fields from framed, validated sections. The module
// loader retains original section bytes and owns general structure/stack checking.
pub(super) struct Cursor<'a>(pub(super) &'a [u8]);
impl<'a> Cursor<'a> {
    pub(super) fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (p, rest) = self
            .0
            .split_at_checked(n)
            .ok_or_else(|| invalid("truncated resource field"))?;
        self.0 = rest;
        Ok(p)
    }
    pub(super) fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    pub(super) fn index(&mut self) -> Result<u32> {
        let mut v = 0;
        for shift in (0..=28).step_by(7) {
            let b = self.byte()?;
            if shift == 28 && b > 15 {
                return Err(super::CompileError::InvalidLeb128Encoding);
            }
            v |= u32::from(b & 127) << shift;
            if b < 128 {
                return Ok(v);
            }
        }
        Err(super::CompileError::InvalidLeb128Encoding)
    }
    fn name(&mut self) -> Result<()> {
        let n = self.index()?;
        self.take(n as usize)?;
        Ok(())
    }
    fn limits(&mut self, cap: u32) -> Result<Limits> {
        let flag = self.byte()?;
        let min = self.index()?;
        let max = match flag {
            0 => None,
            1 => Some(self.index()?),
            _ => return Err(invalid("unknown limits flags")),
        };
        let limits = Limits { min, max };
        limits.check(cap)?;
        Ok(limits)
    }
    fn reference(&mut self) -> Result<ValType> {
        match self.byte()? {
            0x70 => Ok(ValType::FuncRef),
            0x6f => Ok(ValType::ExternRef),
            _ => Err(invalid("unknown reference type")),
        }
    }
}
impl Resources {
    fn declaration(&mut self, r: &mut Cursor) -> Result<()> {
        if r.0.first() == Some(&0xfd) {
            r.byte()?;
            if r.index()? != 12 {
                return Err(invalid("unknown vector constant"));
            }
            r.take(16)?;
        } else {
            let (i, n) = fcmp_instr_scalar::decode_one(r.0)?;
            r.take(n)?;
            if let (0xd2, fcmp_instr_scalar::Immediate::Index(f)) = (i.opcode, i.immediate) {
                self.declarations.insert(f);
            }
        }
        if r.byte()? != 0x0b {
            return Err(invalid("unterminated constant expression"));
        }
        Ok(())
    }
    fn add_table(&mut self, r: &mut Cursor) -> Result<()> {
        self.tables.push(Table {
            element: r.reference()?,
            limits: r.limits(u32::MAX)?,
        });
        Ok(())
    }
    fn read_element(&mut self, r: &mut Cursor) -> Result<()> {
        let mode = r.index()?;
        if mode & 1 == 0 {
            if mode & 2 != 0 {
                r.index()?;
            }
            self.declaration(r)?;
        }
        let element = match mode {
            0 | 4 => ValType::FuncRef,
            1..=3 => {
                r.byte()?;
                ValType::FuncRef
            }
            5..=7 => r.reference()?,
            _ => return Err(invalid("unknown element mode")),
        };
        self.elements.push(element);
        for _ in 0..r.index()? {
            if mode & 4 == 0 {
                self.declarations.insert(r.index()?);
            } else {
                self.declaration(r)?;
            }
        }
        Ok(())
    }
    pub(super) fn read_section(&mut self, id: u8, data: &[u8]) -> Result<()> {
        let mut r = Cursor(data);
        match id {
            2 => {
                for _ in 0..r.index()? {
                    r.name()?;
                    r.name()?;
                    match r.byte()? {
                        0 => {
                            r.index()?;
                        }
                        1 => self.add_table(&mut r)?,
                        2 => self.memories.push(r.limits(65536)?),
                        3 => {
                            r.take(2)?;
                        }
                        _ => return Err(invalid("unknown import descriptor")),
                    }
                }
            }
            4 => {
                for _ in 0..r.index()? {
                    self.add_table(&mut r)?;
                }
            }
            5 => {
                for _ in 0..r.index()? {
                    self.memories.push(r.limits(65536)?);
                }
            }
            6 => {
                for _ in 0..r.index()? {
                    r.take(2)?;
                    self.declaration(&mut r)?;
                }
            }
            7 => {
                for _ in 0..r.index()? {
                    r.name()?;
                    let kind = r.byte()?;
                    let ix = r.index()?;
                    if kind == 0 {
                        self.declarations.insert(ix);
                    }
                }
            }
            9 => {
                for _ in 0..r.index()? {
                    self.read_element(&mut r)?;
                }
            }
            12 => self.data_count = Some(r.index()?),
            _ => return Ok(()),
        }
        if !r.0.is_empty() {
            return Err(invalid("unconsumed resource section bytes"));
        }
        Ok(())
    }
}
