//! Resource validation for a parsed Core 2.0 module and for resource immediates
//! produced by lowering. Memory lengths count 64-KiB pages; table lengths count
//! references. Neither the static offset nor the declared alignment is a dynamic
//! address check.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ValType};
pub use fcmp_instr_scalar::MemArg;
use fcmp_module_sections::{parse_module, Module};
use std::collections::BTreeSet;
mod read;
use read::Cursor;
type Result<T> = std::result::Result<T, CompileError>;
fn invalid(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.into())
}
fn unknown(kind: &'static str, index: u32) -> CompileError {
    CompileError::UnknownIndex { kind, index }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    pub min: u32,
    pub max: Option<u32>,
}
impl Limits {
    pub fn check(self, bound: u32) -> Result<()> {
        let max = self.max.unwrap_or(bound);
        if self.min <= max && max <= bound {
            Ok(())
        } else {
            Err(invalid("invalid resource limits"))
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Table {
    pub element: ValType,
    pub limits: Limits,
}
#[derive(Debug, Default)]
pub struct Resources {
    memories: Vec<Limits>,
    tables: Vec<Table>,
    elements: Vec<ValType>,
    data_count: Option<u32>,
    declarations: BTreeSet<u32>,
    functions: usize,
}
impl Resources {
    pub fn memories(&self) -> &[Limits] {
        &self.memories
    }
    pub fn tables(&self) -> &[Table] {
        &self.tables
    }
    pub fn element_types(&self) -> &[ValType] {
        &self.elements
    }
    pub fn data_count(&self) -> Option<u32> {
        self.data_count
    }
    pub fn declared_functions(&self) -> &BTreeSet<u32> {
        &self.declarations
    }

    /// The width is bytes actually accessed, including narrowed stores, widening
    /// vector loads and lane operations. Comparing exponents avoids integer shifts
    /// by an untrusted alignment. All u32 static offsets are legal.
    pub fn check_memarg(&self, arg: MemArg, width: u8) -> Result<()> {
        self.memories
            .get(arg.mem_idx as usize)
            .ok_or_else(|| unknown("memory", arg.mem_idx))?;
        if !matches!(width, 1 | 2 | 4 | 8 | 16) || arg.align_log2 > width.trailing_zeros() {
            return Err(invalid("memory access alignment exceeds its byte width"));
        }
        Ok(())
    }
    pub fn check_data_index(&self, index: u32) -> Result<()> {
        let count = self
            .data_count
            .ok_or_else(|| invalid("data index requires DataCount"))?;
        if index >= count {
            Err(unknown("data", index))
        } else {
            Ok(())
        }
    }
    pub fn check_ref_func(&self, index: u32) -> Result<()> {
        if index as usize >= self.functions {
            return Err(unknown("function", index));
        }
        if !self.declarations.contains(&index) {
            return Err(invalid("function is not declared for ref.func"));
        }
        Ok(())
    }
    fn table(&self, index: u32) -> Result<ValType> {
        self.tables
            .get(index as usize)
            .map(|t| t.element)
            .ok_or_else(|| unknown("table", index))
    }
    fn equal_refs(a: ValType, b: ValType) -> Result<()> {
        if a == b {
            Ok(())
        } else {
            Err(CompileError::OperandStackTypeMismatch {
                expected: a,
                actual: Some(b),
            })
        }
    }
    pub fn check_table_init(&self, element: u32, table: u32) -> Result<()> {
        let t = *self
            .elements
            .get(element as usize)
            .ok_or_else(|| unknown("element", element))?;
        Self::equal_refs(self.table(table)?, t)
    }
    pub fn check_table_copy(&self, dst: u32, src: u32) -> Result<()> {
        Self::equal_refs(self.table(dst)?, self.table(src)?)
    }
}
/// A checked scalar or SIMD memory instruction, indexed relative to its original
/// function body (including the local declaration prefix).
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct MemoryAccess {
    pub function_index: usize,
    pub instruction_offset: usize,
    pub arg: MemArg,
    pub width: u8,
}

/// Retains the context so a later pass can validate new immediates against the
/// same declarations as the input module. The module owns no runtime instances.
#[derive(Debug)]
pub struct ValidatedModule<'a> {
    pub module: Module<'a>,
    pub resources: Resources,
    pub memory_accesses: Vec<MemoryAccess>,
}
pub fn validate(bytes: &[u8]) -> Result<ValidatedModule<'_>> {
    let module = parse_module(bytes)?;
    let mut resources = Resources {
        functions: module.function_types().len(),
        ..Resources::default()
    };
    for section in module.sections() {
        resources.read_section(section.id, section.payload)?
    }
    let mut memory_accesses = Vec::new();
    let imported = module.function_types().len() - module.bodies().len();
    for (ordinal, body) in module.bodies().iter().enumerate() {
        resources.check_body(body, imported + ordinal, &mut memory_accesses)?;
    }
    Ok(ValidatedModule { module, resources, memory_accesses })
}

impl Resources {
    fn check_body(&self, body: &[u8], function_index: usize, sites: &mut Vec<MemoryAccess>) -> Result<()> {
        use fcmp_instr_scalar::{decode_one, Immediate::*};
        let mut r = Cursor(body);
        for _ in 0..r.index()? {
            r.index()?;
            r.byte()?;
        }
        while !r.0.is_empty() {
            let instruction_offset = body.len() - r.0.len();
            let mut record = |arg, width| -> Result<()> {
                self.check_memarg(arg, width)?;
                sites.push(MemoryAccess {function_index, instruction_offset, arg, width});
                Ok(())
            };
            if r.0[0] == 0xfd {
                r.byte()?;
                let sub = r.index()?;
                let width = match sub {
                    0 | 11 => 16,
                    1..=6 | 10 | 87 | 91 | 93 => 8,
                    7 | 84 | 88 => 1,
                    8 | 85 | 89 => 2,
                    9 | 86 | 90 | 92 => 4,
                    _ => 0,
                };
                if width != 0 {
                    record(
                        MemArg {
                            align_log2: r.index()?,
                            offset: r.index()?,
                            mem_idx: 0,
                        },
                        width,
                    )?;
                }
                match sub {
                    12 | 13 => {
                        r.take(16)?;
                    }
                    21..=34 | 84..=91 => {
                        r.byte()?;
                    }
                    _ => {}
                }
                continue;
            }
            let (i, n) = decode_one(r.0)?;
            r.take(n)?;
            match (i.opcode, i.subopcode, i.immediate) {
                (op, _, Mem(arg)) => {
                    let width = match op {
                        0x28 | 0x2a | 0x34..=0x36 | 0x38 | 0x3e => 4,
                        0x29 | 0x2b | 0x37 | 0x39 => 8,
                        0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
                        _ => 1,
                    };
                    record(arg, width)?;
                }
                (0xd2, _, Index(f)) => self.check_ref_func(f)?,
                (0xfc, Some(8), Pair(d, _)) | (0xfc, Some(9), Index(d)) => {
                    self.check_data_index(d)?
                }
                (0xfc, Some(12), Pair(e, t)) => self.check_table_init(e, t)?,
                (0xfc, Some(14), Pair(d, s)) => self.check_table_copy(d, s)?,
                _ => {}
            }
        }
        Ok(())
    }
}
