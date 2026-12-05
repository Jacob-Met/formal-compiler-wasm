//! WebAssembly 2.0 initialization. Validation precedes linking, imported
//! addresses retain identity, and an instance is published only after its start returns.
#![forbid(unsafe_code)]
mod decode;
mod runtime;
pub use decode::{validate_module, InitPlan};
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
pub use runtime::{Instance, Instantiation, StartCall, Store};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, CompileError>;
fn invalid(text: &str) -> CompileError {
    CompileError::TranslationValidationFailure(text.to_owned())
}
fn lookup<'a, T>(slice: &'a [T], n: u32, kind: &'static str) -> Result<&'a T> {
    slice
        .get(n as usize)
        .ok_or(CompileError::UnknownIndex { kind, index: n })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Bits(WasmVal),
    Func(Option<usize>),
    Extern(Option<u64>),
}
impl Value {
    pub fn ty(self) -> ValType {
        match self {
            Self::Bits(v) => v.val_type(),
            Self::Func(_) => ValType::FuncRef,
            Self::Extern(_) => ValType::ExternRef,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GlobalType {
    pub value: ValType,
    pub mutable: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub min: u32,
    pub max: Option<u32>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternalType {
    Func(FuncSig),
    Global(GlobalType),
    Memory(Limits),
    Table(ValType, Limits),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    Func(usize),
    Global(usize),
    Memory(usize),
    Table(usize),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import<'a> {
    pub module: &'a str,
    pub name: &'a str,
    pub ty: ExternalType,
}
#[derive(Clone, Copy, Debug)]
enum Expr {
    Value(Value),
    ImportedGlobal(u32),
    Function(u32),
}
#[derive(Clone, Debug)]
struct Element {
    place: Option<(u32, Expr)>,
    values: Vec<Expr>,
    passive: bool,
}
#[derive(Clone, Copy, Debug)]
struct Data<'a> {
    offset: Option<Expr>,
    bytes: &'a [u8],
}
