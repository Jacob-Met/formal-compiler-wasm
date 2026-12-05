//! Typed block-argument SSA. Each branch *occurrence* carries the successor's
//! phi operands in parameter order, including repeated br_table targets.
//! Traps terminate execution. A synthetic edge block consumes zero guest fuel.
#![forbid(unsafe_code)]
mod execute;
mod lower;
mod transform;
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
pub use fcmp_instr_scalar::Context;
pub use lower::{compile_body, lower_body};

type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.to_owned())
}
pub type Value = usize;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Def {
    pub id: Value,
    pub ty: ValType,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opcode {
    Const(WasmVal),
    Eqz,
    Add,
    Sub,
    Mul,
    DivS,
    Eq,
    LtS,
    Load32(u32),
    Store32(u32),
}
impl Opcode {
    fn input_count(self) -> usize {
        match self {
            Self::Const(_) => 0,
            Self::Eqz | Self::Load32(_) => 1,
            _ => 2,
        }
    }
    fn result(self) -> Option<ValType> {
        match self {
            Self::Const(x) => Some(x.val_type()),
            Self::Store32(_) => None,
            _ => Some(ValType::I32),
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Op {
    pub opcode: Opcode,
    pub inputs: Vec<Value>,
    pub result: Option<Def>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
    pub target: usize,
    pub args: Vec<Value>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Goto(Edge),
    If {
        condition: Value,
        yes: Edge,
        no: Edge,
    },
    Table {
        index: Value,
        arms: Vec<Edge>,
        default: Edge,
    },
    Return(Vec<Value>),
    Trap(TrapReason),
}
impl Term {
    fn edges(&self) -> Vec<&Edge> {
        match self {
            Self::Goto(e) => vec![e],
            Self::If { yes, no, .. } => vec![yes, no],
            Self::Table { arms, default, .. } => {
                arms.iter().chain(std::iter::once(default)).collect()
            }
            _ => vec![],
        }
    }
    fn edges_mut(&mut self) -> Vec<&mut Edge> {
        match self {
            Self::Goto(e) => vec![e],
            Self::If { yes, no, .. } => vec![yes, no],
            Self::Table { arms, default, .. } => {
                arms.iter_mut().chain(std::iter::once(default)).collect()
            }
            _ => vec![],
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub params: Vec<Def>,
    pub operations: Vec<Op>,
    pub term: Term,
    pub fuel: u64,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub signature: FuncSig,
    pub entry: usize,
    pub blocks: Vec<Block>,
}
