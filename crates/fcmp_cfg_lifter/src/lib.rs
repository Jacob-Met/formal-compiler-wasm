//! Lift validated Wasm functions to a graph with typed SSA block arguments.
//! Byte offsets name original instructions relative to the local-declarations end.
//! Every executed source instruction retains a step, including branches and local copies.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, FuncSig, ValType};
pub use fcmp_instr_scalar::Instruction as Scalar;
pub use fcmp_instr_simd128::Instruction as Simd;
use fcmp_module_sections::parse_module;
mod build;
mod locals;
mod ssa;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
pub type Value = usize;
pub type BlockId = usize;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Opcode {
    Scalar(Scalar),
    Simd(Simd),
}
#[derive(Clone, Debug)]
pub struct Operation {
    pub opcode: Opcode,
    pub inputs: Vec<Value>,
    pub outputs: Vec<Value>,
}
#[derive(Clone, Debug)]
pub struct Step {
    pub offset: usize,
    pub op: Option<Operation>,
}
#[derive(Clone, Debug)]
pub struct Edge {
    pub target: BlockId,
    pub arguments: Vec<Value>,
}
#[derive(Clone, Debug)]
pub enum Terminator {
    Trap,
    Jump(Edge),
    If {
        condition: Value,
        taken: Edge,
        otherwise: Edge,
    },
    Table {
        selector: Value,
        arms: Vec<Edge>,
        default: Edge,
    },
    Return(Vec<Value>),
}
impl Terminator {
    pub fn edges(&self) -> Vec<&Edge> {
        match self {
            Self::Jump(e) => vec![e],
            Self::If {
                taken, otherwise, ..
            } => vec![taken, otherwise],
            Self::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
            _ => vec![],
        }
    }
    fn edges_mut(&mut self) -> Vec<&mut Edge> {
        match self {
            Self::Jump(e) => vec![e],
            Self::If {
                taken, otherwise, ..
            } => vec![taken, otherwise],
            Self::Table { arms, default, .. } => arms.iter_mut().chain([default]).collect(),
            _ => vec![],
        }
    }
}
#[derive(Debug)]
pub struct Block {
    pub parameters: Vec<Value>,
    pub steps: Vec<Step>,
    pub terminator: Terminator,
}
#[derive(Debug)]
pub struct FuncIr {
    pub function_index: u32,
    pub signature: FuncSig,
    pub value_types: Vec<ValType>,
    /// Values defined on invocation, followed by shared typed local initializers.
    pub arguments: Vec<Value>,
    pub zeros: Vec<Value>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
}
/// Validate the whole module before lowering any body. Functions retain imported-index offsets.
pub fn lift_module(bytes: &[u8]) -> Result<Vec<FuncIr>> {
    let module = parse_module(bytes)?;
    let plans = fcmp_ctrl_validator::validate_module(bytes)?;
    let traces = fcmp_type_stack::validate_module(bytes)?;
    if plans.len() != traces.len() || plans.len() != module.bodies().len() {
        return Err(bad("inconsistent module body counts"));
    }
    let mut functions = Vec::with_capacity(plans.len());
    for ((plan, trace), &body) in plans.into_iter().zip(traces).zip(module.bodies()) {
        let index = plan.function_index;
        if trace.function_index != index {
            return Err(bad("inconsistent function indices"));
        }
        let t = *module
            .function_types()
            .get(index as usize)
            .ok_or_else(|| bad("missing function type"))?;
        let signature = module
            .types()
            .get(t as usize)
            .ok_or_else(|| bad("missing signature"))?;
        let (locals, expr) = locals::Layout::parse(signature, body)?;
        functions.push(build::lift(
            index,
            signature,
            &locals,
            expr,
            &module,
            &plan.control,
            &trace.points,
        )?);
    }
    Ok(functions)
}
