//! Wasm 2.0 module decoding and validation. Payloads borrow their original bytes.
//! Section order follows the December 2024 Core 2.0 specification, §5.5.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, FuncSig, ValType};
use std::collections::HashSet;
mod fixed;
mod instructions;
mod reader;
use reader::Reader;
const HEADER: &[u8; 8] = b"\0asm\x01\0\0\0";
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn index<'a, T>(v: &'a [T], i: u32, k: &'static str) -> Result<&'a T, CompileError> {
    v.get(i as usize)
        .ok_or(CompileError::UnknownIndex { kind: k, index: i })
}
#[derive(Debug, Clone, Copy)]
pub struct Section<'a> {
    pub id: u8,
    pub payload: &'a [u8],
}
#[derive(Debug, Clone, Copy)]
pub struct Export<'a> {
    pub name: &'a str,
    pub kind: u8,
    pub index: u32,
}
#[derive(Debug, Default)]
pub struct Module<'a> {
    sections: Vec<Section<'a>>,
    types: Vec<FuncSig>,
    function_types: Vec<u32>,
    exports: Vec<Export<'a>>,
    start: Option<u32>,
    bodies: Vec<&'a [u8]>,
    tables: Vec<ValType>,
    memories: u32,
    globals: Vec<(ValType, bool)>,
    imported_globals: usize,
    imported_functions: usize,
    elements: Vec<ValType>,
    data_count: Option<u32>,
    data_length: u32,
    refs: HashSet<u32>,
}
impl<'a> Module<'a> {
    pub fn sections(&self) -> &[Section<'a>] {
        &self.sections
    }
    pub fn types(&self) -> &[FuncSig] {
        &self.types
    }
    pub fn function_types(&self) -> &[u32] {
        &self.function_types
    }
    pub fn exports(&self) -> &[Export<'a>] {
        &self.exports
    }
    pub fn start(&self) -> Option<u32> {
        self.start
    }
    pub fn bodies(&self) -> &[&'a [u8]] {
        &self.bodies
    }
    /// Reframe the validated, immutable section payloads. Section lengths use
    /// minimal unsigned LEB; custom payloads and instruction bytes are preserved.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = HEADER.to_vec();
        for s in &self.sections {
            out.push(s.id);
            let mut n = s.payload.len();
            while n >= 128 {
                out.push((n as u8 & 127) | 128);
                n >>= 7;
            }
            out.push(n as u8);
            out.extend_from_slice(s.payload);
        }
        out
    }
    fn signature(&self, i: u32) -> Result<&FuncSig, CompileError> {
        index(
            &self.types,
            *index(&self.function_types, i, "function")?,
            "type",
        )
    }
    fn memory(&self, i: u32) -> Result<(), CompileError> {
        if i < self.memories {
            Ok(())
        } else {
            Err(CompileError::UnknownIndex {
                kind: "memory",
                index: i,
            })
        }
    }
}
fn limits(r: &mut Reader<'_>, max: u32) -> Result<(), CompileError> {
    let flags = r.byte()?;
    let lo = r.unsigned()?;
    let hi = match flags {
        0 => max,
        1 => r.unsigned()?,
        _ => return Err(bad("unknown limits flags")),
    };
    if lo > hi || hi > max {
        return Err(bad("invalid limits"));
    }
    Ok(())
}
fn global_type(r: &mut Reader<'_>) -> Result<(ValType, bool), CompileError> {
    let t = r.val()?;
    match r.byte()? {
        0 => Ok((t, false)),
        1 => Ok((t, true)),
        _ => Err(bad("global mutability")),
    }
}
fn constant(r: &mut Reader<'_>, m: &mut Module<'_>, expected: ValType) -> Result<(), CompileError> {
    let t = match r.byte()? {
        0x41 => {
            r.signed(32)?;
            ValType::I32
        }
        0x42 => {
            r.signed(64)?;
            ValType::I64
        }
        0x43 => {
            r.take(4)?;
            ValType::F32
        }
        0x44 => {
            r.take(8)?;
            ValType::F64
        }
        0x23 => {
            let i = r.unsigned()?;
            let &(ty, mutable) = index(&m.globals, i, "global")?;
            if mutable || i as usize >= m.imported_globals {
                return Err(bad("constant global.get requires immutable import"));
            }
            ty
        }
        0xd0 => r.reference()?,
        0xd2 => {
            let i = r.unsigned()?;
            m.signature(i)?;
            m.refs.insert(i);
            ValType::FuncRef
        }
        0xfd if r.unsigned()? == 12 => {
            r.take(16)?;
            ValType::V128
        }
        _ => return Err(bad("invalid constant expression")),
    };
    if t != expected {
        return Err(CompileError::OperandStackTypeMismatch {
            expected,
            actual: Some(t),
        });
    }
    if r.byte()? != 0x0b {
        return Err(bad("constant expression must end"));
    }
    Ok(())
}
fn declare(m: &mut Module<'_>, r: &mut Reader<'_>, kind: u8) -> Result<(), CompileError> {
    match kind {
        0 => {
            let i = r.unsigned()?;
            index(&m.types, i, "type")?;
            m.function_types.push(i);
        }
        1 => {
            let t = r.reference()?;
            limits(r, u32::MAX)?;
            m.tables.push(t);
        }
        2 => {
            limits(r, 65536)?;
            if m.memories != 0 {
                return Err(bad("multiple memories require a post-2.0 feature"));
            }
            m.memories = 1;
        }
        3 => m.globals.push(global_type(r)?),
        _ => return Err(bad("unknown import descriptor")),
    }
    Ok(())
}
fn element(r: &mut Reader<'_>, m: &mut Module<'_>) -> Result<(), CompileError> {
    let flags = r.unsigned()?;
    if flags > 7 {
        return Err(bad("invalid element mode"));
    }
    let table = if flags % 2 == 0 {
        let n = if flags & 2 == 0 { 0 } else { r.unsigned()? };
        let t = *index(&m.tables, n, "table")?;
        constant(r, m, ValType::I32)?;
        Some(t)
    } else {
        None
    };
    let ty = if flags == 0 || flags == 4 {
        ValType::FuncRef
    } else if flags & 4 != 0 {
        r.reference()?
    } else {
        if r.byte()? != 0 {
            return Err(bad("invalid elemkind"));
        }
        ValType::FuncRef
    };
    if table.is_some_and(|t| t != ty) {
        return Err(bad("element/table reference mismatch"));
    }
    for _ in 0..r.count()? {
        if flags & 4 != 0 {
            constant(r, m, ty)?;
        } else {
            let f = r.unsigned()?;
            m.signature(f)?;
            m.refs.insert(f);
        }
    }
    m.elements.push(ty);
    Ok(())
}
fn payload<'a>(m: &mut Module<'a>, id: u8, bytes: &'a [u8]) -> Result<(), CompileError> {
    let mut r = Reader { rest: bytes, id };
    match id {
        0 => {
            r.name()?;
            r.take(r.rest.len())?;
        }
        1 => {
            for _ in 0..r.count()? {
                if r.byte()? != 0x60 {
                    return Err(bad("expected function type"));
                }
                m.types.push(FuncSig::new(r.types()?, r.types()?));
            }
        }
        2 => {
            for _ in 0..r.count()? {
                r.name()?;
                r.name()?;
                let k = r.byte()?;
                declare(m, &mut r, k)?;
            }
            m.imported_functions = m.function_types.len();
            m.imported_globals = m.globals.len();
        }
        3..=5 => {
            for _ in 0..r.count()? {
                declare(m, &mut r, id - 3)?;
            }
        }
        6 => {
            for _ in 0..r.count()? {
                let t = global_type(&mut r)?;
                constant(&mut r, m, t.0)?;
                m.globals.push(t);
            }
        }
        7 => {
            let mut names = HashSet::new();
            for _ in 0..r.count()? {
                let name = r.name()?;
                if !names.insert(name) {
                    return Err(bad("duplicate export name"));
                }
                let kind = r.byte()?;
                let i = r.unsigned()?;
                match kind {
                    0 => {
                        m.signature(i)?;
                        m.refs.insert(i);
                    }
                    1 => {
                        index(&m.tables, i, "table")?;
                    }
                    2 => m.memory(i)?,
                    3 => {
                        index(&m.globals, i, "global")?;
                    }
                    _ => return Err(bad("export descriptor")),
                }
                m.exports.push(Export {
                    name,
                    kind,
                    index: i,
                });
            }
        }
        8 => {
            let i = r.unsigned()?;
            let sig = m.signature(i)?;
            if !sig.params.is_empty() || !sig.results.is_empty() {
                return Err(bad("start must have signature [] -> []"));
            }
            m.start = Some(i);
        }
        9 => {
            for _ in 0..r.count()? {
                element(&mut r, m)?;
            }
        }
        12 => m.data_count = Some(r.unsigned()?),
        10 => {
            for _ in 0..r.count()? {
                m.bodies.push(r.bytes()?);
            }
        }
        11 => {
            m.data_length = r.count()?;
            for _ in 0..m.data_length {
                match r.unsigned()? {
                    0 => {
                        m.memory(0)?;
                        constant(&mut r, m, ValType::I32)?;
                    }
                    1 => {}
                    2 => {
                        m.memory(r.unsigned()?)?;
                        constant(&mut r, m, ValType::I32)?;
                    }
                    _ => return Err(bad("invalid data mode")),
                }
                r.bytes()?;
            }
        }
        _ => return Err(bad("unknown section")),
    }
    r.finish()
}
pub fn parse_module(bytes: &[u8]) -> Result<Module<'_>, CompileError> {
    let mut r = Reader {
        rest: bytes
            .strip_prefix(HEADER)
            .ok_or(CompileError::MalformedModuleHeader)?,
        id: 0,
    };
    let mut m = Module::default();
    let mut last = 0;
    while !r.rest.is_empty() {
        let id = r.byte()?;
        r.id = id;
        if id != 0 {
            let rank = match id {
                1..=9 => id,
                12 => 10,
                10 => 11,
                11 => 12,
                _ => return Err(bad("unknown standard section")),
            };
            if rank <= last {
                return Err(bad("duplicate or unordered standard section"));
            }
            last = rank;
        }
        let data = r.bytes()?;
        payload(&mut m, id, data)?;
        m.sections.push(Section { id, payload: data });
    }
    if m.bodies.len() != m.function_types.len() - m.imported_functions {
        return Err(bad("function and code counts differ"));
    }
    if m.data_count.is_some_and(|n| n != m.data_length) {
        return Err(bad("declared data count differs from data section"));
    }
    for (i, body) in m.bodies.iter().enumerate() {
        let function = u32::try_from(i + m.imported_functions)
            .map_err(|_| bad("function index space overflow"))?;
        instructions::validate(&m, m.signature(function)?, body)?;
    }
    Ok(m)
}
