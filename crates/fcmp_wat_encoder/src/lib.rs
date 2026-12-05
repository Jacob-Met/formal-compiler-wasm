//! In-memory module construction and compact WAT for compiler fixtures.
//! The native format covers functions, memory32, active data, exports,
//! structured control, scalar arithmetic, and SIMD128 constants/lane operations.
//! Unknown instructions and sections are explicit errors in the fixture decoder.
pub use fcmp_abi::{CompileError, FuncSig, ValType};
use std::collections::HashSet;
pub type Result<T> = std::result::Result<T, CompileError>;
fn err(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn index_error(kind: &'static str, index: u32) -> CompileError {
    CompileError::UnknownIndex { kind, index }
}
fn count(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| err("vector exceeds u32"))
}

mod binary;
mod check;
mod syntax;
mod text;
pub use text::assemble;
use ValType::*;

// name, mnemonic, opcode, operand types, result types. All scalar immediateless
// instructions use this one table for validation, reading, writing and text.
macro_rules! numeric {
    ($(($name:ident,$wat:literal,$op:literal,[$($a:ident),*],[$($b:ident),*])),* $(,)?)=>{
        #[derive(Clone,Copy,Debug,PartialEq,Eq)]
        pub enum Numeric { $($name),* }
        impl Numeric {
            fn code(self)->u8 {match self {$(Self::$name=>$op),*}}
            fn parse_code(x:u8)->Option<Self>{match x {$($op=>Some(Self::$name),)* _=>None}}
            fn parse_text(s:&str)->Option<Self>{match s {$($wat=>Some(Self::$name),)* _=>None}}
            fn effect(self)->(&'static [ValType],&'static [ValType]){
                match self {$(Self::$name=>(&[$($a),*],&[$($b),*])),*}
            }
        }
    }
}
numeric! {
 (I32Eqz,"i32.eqz",0x45,[I32],[I32]),(I32Eq,"i32.eq",0x46,[I32,I32],[I32]),
 (I32Ne,"i32.ne",0x47,[I32,I32],[I32]),(I32LtS,"i32.lt_s",0x48,[I32,I32],[I32]),
 (I32GtS,"i32.gt_s",0x4a,[I32,I32],[I32]),(I32LeS,"i32.le_s",0x4c,[I32,I32],[I32]),
 (I32GeS,"i32.ge_s",0x4e,[I32,I32],[I32]),(I64Eqz,"i64.eqz",0x50,[I64],[I32]),
 (I32Add,"i32.add",0x6a,[I32,I32],[I32]),(I32Sub,"i32.sub",0x6b,[I32,I32],[I32]),
 (I32Mul,"i32.mul",0x6c,[I32,I32],[I32]),(I32DivS,"i32.div_s",0x6d,[I32,I32],[I32]),
 (I32And,"i32.and",0x71,[I32,I32],[I32]),(I32Or,"i32.or",0x72,[I32,I32],[I32]),
 (I32Xor,"i32.xor",0x73,[I32,I32],[I32]),(I64Add,"i64.add",0x7c,[I64,I64],[I64]),
 (I64Sub,"i64.sub",0x7d,[I64,I64],[I64]),(I64Mul,"i64.mul",0x7e,[I64,I64],[I64]),
 (F32Add,"f32.add",0x92,[F32,F32],[F32]),(F32Sub,"f32.sub",0x93,[F32,F32],[F32]),
 (F32Mul,"f32.mul",0x94,[F32,F32],[F32]),(F32Div,"f32.div",0x95,[F32,F32],[F32]),
 (F64Add,"f64.add",0xa0,[F64,F64],[F64]),(F64Sub,"f64.sub",0xa1,[F64,F64],[F64]),
 (F64Mul,"f64.mul",0xa2,[F64,F64],[F64]),(F64Div,"f64.div",0xa3,[F64,F64],[F64]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockType {
    Empty,
    Value(ValType),
    Type(u32),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Unreachable,
    Nop,
    Block(BlockType),
    Loop(BlockType),
    If(BlockType),
    Else,
    End,
    Br(u32),
    BrIf(u32),
    Return,
    Call(u32),
    Drop,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    I32Const(i32),
    I64Const(i64),
    F32Const(u32),
    F64Const(u64),
    Numeric(Numeric),
    I32Load { align: u32, offset: u32 },
    I32Store { align: u32, offset: u32 },
    V128Const([u8; 16]),
    I32x4Add,
    I32x4Extract(u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub type_index: u32,
    /// Run lengths permit validation of large binary local declarations without expanding them.
    pub locals: Vec<(u32, ValType)>,
    /// Nested control ends are explicit. The final function end is supplied by the encoder.
    pub body: Vec<Op>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Export {
    Function(u32),
    Memory(u32),
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WasmModuleBuilder {
    types: Vec<FuncSig>,
    funcs: Vec<Function>,
    memory: Option<(u32, Option<u32>)>,
    exports: Vec<(String, Export)>,
    data: Vec<(i32, Vec<u8>)>,
}
impl WasmModuleBuilder {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn intern_type(&mut self, sig: FuncSig) -> Result<u32> {
        if let Some(i) = self.types.iter().position(|s| s == &sig) {
            return count(i);
        }
        let i = count(self.types.len())?;
        self.types.push(sig);
        Ok(i)
    }
    pub fn function(
        &mut self,
        signature: FuncSig,
        locals: &[ValType],
        body: Vec<Op>,
    ) -> Result<u32> {
        let type_index = self.intern_type(signature)?;
        let mut groups: Vec<(u32, ValType)> = Vec::new();
        for &ty in locals {
            if let Some((n, t)) = groups.last_mut() {
                if *t == ty {
                    *n = n
                        .checked_add(1)
                        .ok_or_else(|| err("local count overflow"))?;
                    continue;
                }
            }
            groups.push((1, ty));
        }
        let id = count(self.funcs.len())?;
        self.funcs.push(Function {
            type_index,
            locals: groups,
            body,
        });
        Ok(id)
    }
    pub fn export(&mut self, name: impl Into<String>, item: Export) {
        self.exports.push((name.into(), item))
    }
    pub fn memory(&mut self, min: u32, max: Option<u32>) -> Result<()> {
        if self.memory.is_some() || min > 65536 || max.is_some_and(|v| v < min || v > 65536) {
            return Err(err("invalid memory32 limits"));
        }
        self.memory = Some((min, max));
        Ok(())
    }
    pub fn data(&mut self, offset: i32, bytes: Vec<u8>) {
        self.data.push((offset, bytes));
    }
    pub fn functions(&self) -> &[Function] {
        &self.funcs
    }
    pub fn validate(&self) -> Result<()> {
        let mut names = HashSet::new();
        for (name, item) in &self.exports {
            if !names.insert(name) {
                return Err(err("duplicate export name"));
            }
            match item {
                Export::Function(n) if (*n as usize) >= self.funcs.len() => {
                    return Err(index_error("function", *n))
                }
                Export::Memory(n) if *n != 0 || self.memory.is_none() => {
                    return Err(index_error("memory", *n))
                }
                _ => {}
            }
        }
        if self.memory.is_none() && !self.data.is_empty() {
            return Err(index_error("memory", 0));
        }
        for f in &self.funcs {
            check::function(self, f)?;
        }
        Ok(())
    }
    pub fn encode(&self) -> Result<Vec<u8>> {
        self.validate()?;
        binary::encode(self)
    }
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        let m = binary::decode(bytes)?;
        m.validate()?;
        Ok(m)
    }
}
