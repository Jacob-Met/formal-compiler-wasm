use crate::*;
use fcmp_instr_scalar::{decode_one, Immediate};
use fcmp_module_sections::{parse_module, Module};

#[derive(Debug)]
pub struct InitPlan<'a> {
    pub(crate) module: Module<'a>,
    pub(crate) imports: Vec<Import<'a>>,
    pub(crate) globals: Vec<(GlobalType, Expr)>,
    pub(crate) tables: Vec<(ValType, Limits)>,
    pub(crate) memories: Vec<Limits>,
    pub(crate) elements: Vec<Element>,
    pub(crate) data: Vec<Data<'a>>,
}
impl<'a> InitPlan<'a> {
    pub fn imports(&self) -> &[Import<'a>] {
        &self.imports
    }
    pub fn module(&self) -> &Module<'a> {
        &self.module
    }
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (head, rest) = self
            .0
            .split_at_checked(n)
            .ok_or_else(|| invalid("truncated initializer payload"))?;
        self.0 = rest;
        Ok(head)
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn index(&mut self) -> Result<u32> {
        let mut n = 0;
        for i in 0..5 {
            let b = self.byte()?;
            if i == 4 && b > 15 {
                return Err(CompileError::InvalidLeb128Encoding);
            }
            n |= u32::from(b & 127) << (7 * i);
            if b & 128 == 0 {
                return Ok(n);
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    fn vector(&mut self) -> Result<&'a [u8]> {
        let n = self.index()?;
        self.take(n as usize)
    }
    fn name(&mut self) -> Result<&'a str> {
        std::str::from_utf8(self.vector()?).map_err(|_| invalid("invalid UTF-8 name"))
    }
    fn ty(&mut self) -> Result<ValType> {
        let b = self.byte()?;
        ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))
    }
    fn global(&mut self) -> Result<GlobalType> {
        let value = self.ty()?;
        let mutable = match self.byte()? {
            0 => false,
            1 => true,
            _ => return Err(invalid("invalid mutability")),
        };
        Ok(GlobalType { value, mutable })
    }
    fn limits(&mut self) -> Result<Limits> {
        let flag = self.byte()?;
        let min = self.index()?;
        let max = match flag {
            0 => None,
            1 => Some(self.index()?),
            _ => return Err(invalid("invalid limits flag")),
        };
        Ok(Limits { min, max })
    }
    // parse_module has validated the expression's single result type and
    // imported-global restriction. Decode the immediate without canonicalizing NaNs.
    fn expr(&mut self) -> Result<Expr> {
        let expr = if self.0.first() == Some(&0xfd) {
            self.byte()?;
            if self.index()? != 12 {
                return Err(invalid("expected v128.const"));
            }
            Expr::Value(Value::Bits(WasmVal::V128(
                self.take(16)?
                    .try_into()
                    .map_err(|_| invalid("v128 width"))?,
            )))
        } else {
            let (op, n) = decode_one(self.0)?;
            self.take(n)?;
            match (op.opcode, op.immediate) {
                (0x41, Immediate::Bits32(n)) => Expr::Value(Value::Bits(WasmVal::I32(n))),
                (0x42, Immediate::Bits64(n)) => Expr::Value(Value::Bits(WasmVal::I64(n))),
                (0x43, Immediate::Bits32(n)) => Expr::Value(Value::Bits(WasmVal::F32Bits(n))),
                (0x44, Immediate::Bits64(n)) => Expr::Value(Value::Bits(WasmVal::F64Bits(n))),
                (0xd0, Immediate::Type(ValType::FuncRef)) => Expr::Value(Value::Func(None)),
                (0xd0, Immediate::Type(ValType::ExternRef)) => Expr::Value(Value::Extern(None)),
                (0xd2, Immediate::Index(n)) => Expr::Function(n),
                (0x23, Immediate::Index(n)) => Expr::ImportedGlobal(n),
                _ => return Err(invalid("instruction is not constant")),
            }
        };
        if self.byte()? != 0x0b {
            return Err(invalid("expected expression end"));
        }
        Ok(expr)
    }
    fn element(&mut self) -> Result<Element> {
        let flags = self.index()?;
        let place = if flags & 1 == 0 {
            let table = if flags & 2 == 0 { 0 } else { self.index()? };
            Some((table, self.expr()?))
        } else {
            None
        };
        if flags != 0 && flags != 4 {
            self.byte()?;
        }
        let mut values = Vec::new();
        for _ in 0..self.index()? {
            values.push(if flags & 4 != 0 {
                self.expr()?
            } else {
                Expr::Function(self.index()?)
            });
        }
        Ok(Element {
            place,
            values,
            passive: flags & 3 == 1,
        })
    }
}
/// Validate the entire module, including function bodies, and retain the
/// initialization instructions that the section validator normally discards.
pub fn validate_module(bytes: &[u8]) -> Result<InitPlan<'_>> {
    let module = parse_module(bytes)?;
    let (mut imports, mut globals, mut tables, mut memories, mut elements, mut data) = (
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    for section in module.sections() {
        let mut r = Reader(section.payload);
        match section.id {
            2 => {
                for _ in 0..r.index()? {
                    let name_space = r.name()?;
                    let name = r.name()?;
                    let ty = match r.byte()? {
                        0 => {
                            ExternalType::Func(lookup(module.types(), r.index()?, "type")?.clone())
                        }
                        1 => ExternalType::Table(r.ty()?, r.limits()?),
                        2 => ExternalType::Memory(r.limits()?),
                        3 => ExternalType::Global(r.global()?),
                        _ => return Err(invalid("import kind")),
                    };
                    imports.push(Import {
                        module: name_space,
                        name,
                        ty,
                    });
                }
            }
            4 => {
                for _ in 0..r.index()? {
                    tables.push((r.ty()?, r.limits()?))
                }
            }
            5 => {
                for _ in 0..r.index()? {
                    memories.push(r.limits()?)
                }
            }
            6 => {
                for _ in 0..r.index()? {
                    globals.push((r.global()?, r.expr()?))
                }
            }
            9 => {
                for _ in 0..r.index()? {
                    elements.push(r.element()?)
                }
            }
            11 => {
                for _ in 0..r.index()? {
                    let flag = r.index()?;
                    let offset = match flag {
                        0 => Some(r.expr()?),
                        1 => None,
                        2 => {
                            r.index()?;
                            Some(r.expr()?)
                        }
                        _ => return Err(invalid("data mode")),
                    };
                    data.push(Data {
                        offset,
                        bytes: r.vector()?,
                    });
                }
            }
            _ => continue,
        }
        if !r.0.is_empty() {
            return Err(invalid("trailing section payload"));
        }
    }
    Ok(InitPlan {
        module,
        imports,
        globals,
        tables,
        memories,
        elements,
        data,
    })
}
