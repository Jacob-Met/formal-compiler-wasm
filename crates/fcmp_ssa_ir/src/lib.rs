//! Typed SSA for validated Wasm modules. Each edge supplies every formal of its
//! destination, in order and simultaneously. Reverify after editing and before
//! lowering to the workspace CFG. A source step survives even if its Wasm
//! operation became an SSA alias, preserving existing instruction-fuel accounting.
#![forbid(unsafe_code)]
mod dominance;
mod lower;
mod verify;
pub use fcmp_abi::{CompileError, FuncSig, ValType};
pub use fcmp_cfg_lifter::Opcode;
pub use lower::from_wasm;
pub use verify::{verify, Verified};

type Result<T> = std::result::Result<T, CompileError>;
fn bad(message: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ValueId(pub usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct BlockId(pub usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct InstId(pub usize);
pub type Formal = (ValueId, ValType);
#[derive(Clone, Debug)]
pub struct JumpTarget {
    pub block: BlockId,
    pub args: Vec<ValueId>,
}
#[derive(Clone, Debug)]
pub enum Terminator {
    Trap,
    Jump(JumpTarget),
    If {
        condition: ValueId,
        taken: JumpTarget,
        otherwise: JumpTarget,
    },
    Table {
        selector: ValueId,
        arms: Vec<JumpTarget>,
        default: JumpTarget,
    },
    Return(Vec<ValueId>),
}
impl Terminator {
    fn edges(&self) -> Vec<&JumpTarget> {
        match self {
            Self::Jump(e) => vec![e],
            Self::If {
                taken, otherwise, ..
            } => vec![taken, otherwise],
            Self::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
            _ => vec![],
        }
    }
}
#[derive(Clone, Debug)]
pub struct Instruction {
    pub id: InstId,
    pub offset: usize,
    /// Index into the immutable, module-resolved operation signatures. None
    /// retains the source fuel charge for a control or local instruction.
    pub operation: Option<usize>,
    pub args: Vec<ValueId>,
    pub results: Vec<Formal>,
}
#[derive(Clone, Debug)]
pub struct Block {
    pub params: Vec<Formal>,
    pub instructions: Vec<Instruction>,
    pub terminator: Terminator,
}
#[derive(Clone, Debug)]
pub struct Function {
    pub function_index: u32,
    pub signature: FuncSig,
    pub arguments: Vec<Formal>,
    pub zeros: Vec<Formal>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
    operations: Vec<Operation>,
}
#[derive(Clone, Debug)]
pub struct Operation {
    opcode: Opcode,
    signature: FuncSig,
}
impl Function {
    pub fn operation(&self, index: usize) -> Option<&Operation> {
        self.operations.get(index)
    }
}
impl Operation {
    pub fn opcode(&self) -> &Opcode {
        &self.opcode
    }
    pub fn signature(&self) -> &FuncSig {
        &self.signature
    }
    pub fn effects(&self) -> Effects {
        match &self.opcode {
            Opcode::Scalar(i) => scalar_effects(i),
            Opcode::Simd(i) => {
                if matches!(i.immediate(), fcmp_instr_simd128::Immediate::Memory { .. }) {
                    if i.mnemonic().contains("store") {
                        Effects(TRAP | WRITE)
                    } else {
                        Effects(TRAP | READ)
                    }
                } else {
                    Effects(PURE)
                }
            }
        }
    }
}
/// Reads/writes cover observable Wasm store state, including globals, tables,
/// segments and memory. Calls conservatively include all three non-pure effects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Effect {
    Pure,
    Trapping,
    ReadsMem,
    WritesMem,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Effects(u8);
const PURE: u8 = 0;
const READ: u8 = 1;
const TRAP: u8 = 2;
const WRITE: u8 = 4;
impl Effects {
    pub fn contains(self, e: Effect) -> bool {
        match e {
            Effect::Pure => self.0 == PURE,
            Effect::ReadsMem => self.0 & READ != 0,
            Effect::Trapping => self.0 & TRAP != 0,
            Effect::WritesMem => self.0 & WRITE != 0,
        }
    }
}
fn scalar_effects(i: &fcmp_instr_scalar::Instruction) -> Effects {
    Effects(match i.opcode {
        0x10 | 0x11 => READ | WRITE | TRAP, // calls, including an indirect-call trap
        0x23 | 0x3f => READ,
        0x24 => WRITE,
        0x25 | 0x28..=0x35 => READ | TRAP,
        0x26 | 0x36..=0x3e => WRITE | TRAP,
        0x40 => READ | WRITE,
        0x6d..=0x70 | 0x7f..=0x82 | 0xa8..=0xab | 0xae..=0xb1 => TRAP,
        0xfc => match i.subopcode {
            Some(0..=7) => PURE,
            Some(8 | 10 | 12 | 14) => READ | WRITE | TRAP,
            Some(9 | 13) => WRITE,
            Some(11 | 17) => WRITE | TRAP,
            Some(15) => READ | WRITE,
            Some(16) => READ,
            _ => READ | WRITE | TRAP,
        },
        _ => PURE,
    })
}
