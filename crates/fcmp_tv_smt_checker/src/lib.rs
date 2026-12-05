//! Sound, budgeted bit-vector translation validation with explicit countermodels.
//! A resource limit or unsupported operation is never reported as equivalence.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, TrapReason};
mod adapter;
mod bdd;
mod engine;
mod word;
pub use adapter::{
    apply_checked, validate_function, validate_wasm, FuelMode, FunctionReport, GuardResult,
};
pub type Reg = usize;
type Result<T> = std::result::Result<T, CompileError>;
type SResult<T> = std::result::Result<T, SolveError>;
#[derive(Debug)]
enum SolveError {
    Budget(&'static str),
    Unsupported(String),
}
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    I32,
    I64,
}
impl Width {
    pub fn bits(self) -> usize {
        match self {
            Self::I32 => 32,
            Self::I64 => 64,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Global {
    pub width: Width,
    pub mutable: bool,
}
#[derive(Clone, Debug)]
pub enum Assumption {
    InputRange { index: usize, low: u64, high: u64 },
    FuelAtLeast(u64),
}
#[derive(Clone, Debug, Default)]
pub struct Contract {
    pub inputs: Vec<Width>,
    pub globals: Vec<Global>,
    pub memory_bytes: u64,
    pub assumptions: Vec<Assumption>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    Rotl,
    Rotr,
    DivU,
    DivS,
    RemU,
    RemS,
    Eq,
    Ne,
    LtU,
    LtS,
    GtU,
    GtS,
    LeU,
    LeS,
    GeU,
    GeS,
}
impl Binary {
    fn comparison(self) -> bool {
        matches!(
            self,
            Self::Eq
                | Self::Ne
                | Self::LtU
                | Self::LtS
                | Self::GtU
                | Self::GtS
                | Self::LeU
                | Self::LeS
                | Self::GeU
                | Self::GeS
        )
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unary {
    Not,
    Eqz,
    Clz,
    Ctz,
    Popcnt,
    Wrap32,
    ExtendU64,
    ExtendS64,
    Sign8,
    Sign16,
    Sign32,
}
#[derive(Clone, Debug)]
pub enum Inst {
    Const {
        dst: Reg,
        width: Width,
        bits: u64,
    },
    Binary {
        dst: Reg,
        op: Binary,
        a: Reg,
        b: Reg,
    },
    Unary {
        dst: Reg,
        op: Unary,
        a: Reg,
    },
    Select {
        dst: Reg,
        condition: Reg,
        yes: Reg,
        no: Reg,
    },
    Load {
        dst: Reg,
        width: Width,
        bytes: u8,
        signed: bool,
        address: Reg,
        offset: u32,
        checked: bool,
    },
    Store {
        value: Reg,
        bytes: u8,
        address: Reg,
        offset: u32,
        checked: bool,
    },
    GetGlobal {
        dst: Reg,
        index: usize,
    },
    SetGlobal {
        index: usize,
        value: Reg,
    },
    Charge {
        cost: Reg,
    },
    Trap(TrapReason),
}
#[derive(Clone, Debug, Default)]
pub struct Block {
    pub instructions: Vec<Inst>,
    pub outputs: Vec<Reg>,
}
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub nodes: usize,
    pub steps: usize,
    pub variables: u32,
    pub memory_reads: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            nodes: 150_000,
            steps: 1_500_000,
            variables: 2048,
            memory_reads: 48,
        }
    }
}
#[derive(Clone, Debug, Default)]
pub struct Statistics {
    pub nodes: usize,
    pub steps: usize,
    pub variables: u32,
    pub memory_reads: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub trap: Option<TrapReason>,
    pub outputs: Vec<u64>,
    pub globals: Vec<u64>,
    pub remaining_fuel: u64,
    pub witness_byte: Option<u8>,
}
#[derive(Clone, Debug)]
pub struct Counterexample {
    pub inputs: Vec<u64>,
    pub globals: Vec<u64>,
    pub fuel: u64,
    pub initial_memory: Vec<(u64, u8)>,
    pub memory_witness: Option<u64>,
    pub before: Observation,
    pub after: Observation,
}
#[derive(Clone, Debug)]
pub enum Verdict {
    Equivalent(Statistics),
    Different {
        counterexample: Counterexample,
        statistics: Statistics,
    },
    Unproved {
        reason: String,
        statistics: Statistics,
    },
}
impl Verdict {
    pub fn is_proved(&self) -> bool {
        matches!(self, Self::Equivalent(_))
    }
}
/// Proves the declared block contract over all input bits and all initial memory
/// contents satisfying its explicit assumptions. Memory/fuel differences on traps
/// are observable too. The array model uses a fresh extensional witness address.
pub fn check(
    contract: &Contract,
    before: &Block,
    after: &Block,
    limits: Limits,
) -> Result<Verdict> {
    engine::check(contract, before, after, limits)
}

#[cfg(test)]
mod tests;
