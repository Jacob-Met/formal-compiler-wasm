//! Source-exact fuel barriers for the existing typed SSA lifter.
//!
//! Charges belong to original Wasm execution points, not optimized SSA op
//! counts. Removing or folding an operation leaves its charge barrier intact.
//! Each effect/trap boundary and loop reentry follows fcmp_fuel_model. Runtime
//! backends implement operations; this driver owns debits and CFG transfers.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_cfg_lifter::{Edge, FuncIr};
pub use fcmp_cfg_lifter::{Opcode, Operation, Terminator, Value};
use fcmp_fuel_model::FuelPlan;
pub use fcmp_fuel_model::{Charge, Context};
use fcmp_instr_scalar::Immediate;
use std::collections::{BTreeMap, BTreeSet};
mod lowered;
mod module_image;
pub use lowered::{CompilerModule, Executable};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}

#[derive(Debug)]
pub struct MeteredStep {
    pub source_offset: usize,
    charge: Option<Charge>,
    bulk_length: Option<Value>,
    op: Option<Operation>,
}
impl MeteredStep {
    pub fn charge(&self) -> Option<Charge> {
        self.charge
    }
    pub fn operation(&self) -> Option<&Operation> {
        self.op.as_ref()
    }
}
#[derive(Debug)]
pub struct MeteredBlock {
    pub parameters: Vec<Value>,
    steps: Vec<MeteredStep>,
    pub terminator: Terminator,
}
impl MeteredBlock {
    pub fn steps(&self) -> &[MeteredStep] {
        &self.steps
    }
}
#[derive(Debug)]
pub struct MeteredFunction {
    pub function_index: u32,
    pub signature: FuncSig,
    value_types: Vec<ValType>,
    arguments: Vec<Value>,
    zeros: Vec<Value>,
    entry: usize,
    blocks: Vec<MeteredBlock>,
}
impl MeteredFunction {
    pub fn blocks(&self) -> &[MeteredBlock] {
        &self.blocks
    }
    pub fn value_types(&self) -> &[ValType] {
        &self.value_types
    }
    pub fn operation_count(&self) -> usize {
        self.blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter(|s| s.op.is_some())
            .count()
    }
}
fn leb(bytes: &[u8], at: &mut usize) -> Result<u32> {
    let mut n = 0;
    for shift in [0, 7, 14, 21, 28] {
        let b = *bytes
            .get(*at)
            .ok_or_else(|| bad("truncated local declarations"))?;
        *at += 1;
        if shift == 28 && b & 0xf0 != 0 {
            return Err(CompileError::InvalidLeb128Encoding);
        }
        n |= u32::from(b & 127) << shift;
        if b & 128 == 0 {
            return Ok(n);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}
fn locals(body: &[u8]) -> Result<(Vec<ValType>, &[u8])> {
    let mut at = 0;
    let groups = leb(body, &mut at)?;
    let mut locals = Vec::new();
    for _ in 0..groups {
        let count =
            usize::try_from(leb(body, &mut at)?).map_err(|_| bad("local count overflow"))?;
        let b = *body.get(at).ok_or_else(|| bad("missing local type"))?;
        at += 1;
        let t = ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))?;
        let next = locals
            .len()
            .checked_add(count)
            .ok_or_else(|| bad("local count overflow"))?;
        if next > 1_000_000 {
            return Err(bad("implementation local resource limit"));
        }
        locals
            .try_reserve(count)
            .map_err(|_| bad("local allocation failed"))?;
        locals.resize(next, t);
    }
    Ok((locals, &body[at..]))
}
/// Loader contexts are supplied in defined-function order (as for FuelPlan).
/// The actual entire module is validated independently by the existing lifter;
/// a permissive caller context cannot admit an invalid module.
pub fn instrument_module(wasm: &[u8], contexts: &[Context]) -> Result<Vec<MeteredFunction>> {
    instrument_with(wasm, Some(contexts.len()), |i| &contexts[i])
}

/// Instrument a module whose functions share one declaration environment.
pub fn instrument_shared(wasm: &[u8], context: &Context) -> Result<Vec<MeteredFunction>> {
    instrument_with(wasm, None, |_| context)
}

fn instrument_with<'a>(
    wasm: &[u8],
    count: Option<usize>,
    context: impl Fn(usize) -> &'a Context,
) -> Result<Vec<MeteredFunction>> {
    let module = fcmp_module_sections::parse_module(wasm)?;
    if count.is_some_and(|n| n != module.bodies().len()) {
        return Err(bad("context/body count mismatch"));
    }
    let layouts: Vec<_> = module
        .bodies()
        .iter()
        .map(|b| locals(b))
        .collect::<Result<_>>()?;
    let functions = fcmp_cfg_lifter::lift_module(wasm)?;
    if functions.len() != layouts.len() {
        return Err(bad("lifter/body count mismatch"));
    }
    functions
        .into_iter()
        .zip(layouts)
        .enumerate()
        .map(|(i, (ir, (locals, expr)))| {
            let plan = FuelPlan::compile(expr, context(i), &ir.signature, &locals)?;
            attach(ir, &plan)
        })
        .collect()
}
fn attach(ir: FuncIr, plan: &FuelPlan) -> Result<MeteredFunction> {
    let mut blocks = Vec::with_capacity(ir.blocks.len());
    for block in ir.blocks {
        let mut steps = Vec::with_capacity(block.steps.len());
        for step in block.steps {
            let charge = plan.header(step.offset).map(|b| b.charge);
            let bulk_length = if charge == Some(Charge::BulkBytes) {
                let op = step
                    .op
                    .as_ref()
                    .ok_or_else(|| bad("bulk charge lacks an SSA operation"))?;
                let value = *op
                    .inputs
                    .last()
                    .ok_or_else(|| bad("bulk charge lacks a length"))?;
                if ir.value_types.get(value) != Some(&ValType::I32) {
                    return Err(bad("bulk length is not i32"));
                }
                Some(value)
            } else {
                None
            };
            steps.push(MeteredStep {
                source_offset: step.offset,
                charge,
                bulk_length,
                op: step.op,
            });
        }
        blocks.push(MeteredBlock {
            parameters: block.parameters,
            steps,
            terminator: block.terminator,
        });
    }
    Ok(MeteredFunction {
        function_index: ir.function_index,
        signature: ir.signature,
        value_types: ir.value_types,
        arguments: ir.arguments,
        zeros: ir.zeros,
        entry: ir.entry,
        blocks,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome<V> {
    Values {
        results: Vec<V>,
        remaining_fuel: u64,
    },
    Trapped {
        reason: TrapReason,
        remaining_fuel: u64,
    },
}
impl From<Outcome<WasmVal>> for ExecutionOutcome {
    fn from(o: Outcome<WasmVal>) -> Self {
        match o {
            Outcome::Values {
                results,
                remaining_fuel,
            } => Self::Values {
                results,
                remaining_fuel,
            },
            Outcome::Trapped {
                reason,
                remaining_fuel,
            } => Self::Trapped {
                reason,
                remaining_fuel,
            },
        }
    }
}
#[derive(Debug)]
pub enum OperationError {
    Compile(CompileError),
    Trap(TrapReason),
}
/// A backend value can also represent Wasm references, unlike the numeric-only
/// foundational WasmVal. Arguments and outputs are checked against SSA types.
/// One counter shared by the caller and every nested metered callee.
#[derive(Debug)]
pub struct Fuel {
    remaining: u64,
}
impl Fuel {
    pub fn new(remaining: u64) -> Self {
        Self { remaining }
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
}

pub trait Backend {
    type Value: Clone;
    fn value_type(&self, value: &Self::Value) -> ValType;
    fn zero(&self, ty: ValType) -> Result<Self::Value>;
    fn i32(&self, value: &Self::Value) -> Result<u32>;
    fn operation(
        &mut self,
        opcode: &Opcode,
        inputs: &[Self::Value],
        fuel: &mut Fuel,
    ) -> std::result::Result<Vec<Self::Value>, OperationError>;
}
fn read<V: Clone>(values: &[Option<V>], id: usize) -> Result<V> {
    values
        .get(id)
        .and_then(|v| v.as_ref())
        .cloned()
        .ok_or_else(|| bad("unbound SSA value"))
}
fn jump<V: Clone>(edge: &Edge, blocks: &[MeteredBlock], values: &mut [Option<V>]) -> Result<usize> {
    let target = blocks
        .get(edge.target)
        .ok_or_else(|| bad("invalid block target"))?;
    if target.parameters.len() != edge.arguments.len() {
        return Err(bad("block argument arity mismatch"));
    }
    // Snapshot ALL predecessor values before overwriting ANY target parameter.
    let args: Vec<_> = edge
        .arguments
        .iter()
        .map(|&v| read(values, v))
        .collect::<Result<_>>()?;
    for (&id, value) in target.parameters.iter().zip(args) {
        *values
            .get_mut(id)
            .ok_or_else(|| bad("invalid block parameter"))? = Some(value);
    }
    Ok(edge.target)
}
impl MeteredFunction {
    pub fn execute<B: Backend>(
        &self,
        backend: &mut B,
        args: &[B::Value],
        fuel: u64,
    ) -> Result<Outcome<B::Value>> {
        self.execute_with_fuel(backend, args, &mut Fuel::new(fuel))
    }
    /// Nested calls pass this same counter; no per-function budget reset.
    pub fn execute_with_fuel<B: Backend>(
        &self,
        backend: &mut B,
        args: &[B::Value],
        fuel: &mut Fuel,
    ) -> Result<Outcome<B::Value>> {
        if args.len() != self.signature.params.len() {
            return Err(bad("argument count mismatch"));
        }
        let mut values = vec![None; self.value_types.len()];
        for ((&id, value), &ty) in self.arguments.iter().zip(args).zip(&self.signature.params) {
            if backend.value_type(value) != ty {
                return Err(bad("argument type mismatch"));
            }
            *values
                .get_mut(id)
                .ok_or_else(|| bad("invalid argument value"))? = Some(value.clone());
        }
        for &id in &self.zeros {
            let ty = *self
                .value_types
                .get(id)
                .ok_or_else(|| bad("invalid local initializer"))?;
            values[id] = Some(backend.zero(ty)?);
        }
        let mut block = self.entry;
        macro_rules! trap {
            ($why:expr) => {
                return Ok(Outcome::Trapped {
                    reason: $why,
                    remaining_fuel: fuel.remaining,
                })
            };
        }
        loop {
            let current = self
                .blocks
                .get(block)
                .ok_or_else(|| bad("invalid current block"))?;
            for step in &current.steps {
                if let Some(charge) = step.charge {
                    let count = if let Some(id) = step.bulk_length {
                        backend.i32(&read(&values, id)?)?
                    } else {
                        0
                    };
                    let cost = charge.cost(|| count);
                    if fuel.remaining < cost {
                        fuel.remaining = 0;
                        trap!(TrapReason::FuelExhausted);
                    }
                    fuel.remaining -= cost;
                }
                let Some(op) = &step.op else { continue };
                let input: Vec<_> = op
                    .inputs
                    .iter()
                    .map(|&v| read(&values, v))
                    .collect::<Result<_>>()?;
                let output = match backend.operation(&op.opcode, &input, fuel) {
                    Ok(v) => v,
                    Err(OperationError::Compile(e)) => return Err(e),
                    Err(OperationError::Trap(t)) => trap!(t),
                };
                if output.len() != op.outputs.len() {
                    return Err(bad("backend result count mismatch"));
                }
                for (&id, value) in op.outputs.iter().zip(output) {
                    if self.value_types.get(id) != Some(&backend.value_type(&value)) {
                        return Err(bad("backend result type mismatch"));
                    }
                    *values
                        .get_mut(id)
                        .ok_or_else(|| bad("invalid result value"))? = Some(value);
                }
            }
            block = match &current.terminator {
                Terminator::Trap => trap!(TrapReason::UnreachableExecuted),
                Terminator::Return(ids) => {
                    let results = ids
                        .iter()
                        .map(|&id| read(&values, id))
                        .collect::<Result<_>>()?;
                    return Ok(Outcome::Values {
                        results,
                        remaining_fuel: fuel.remaining,
                    });
                }
                Terminator::Jump(e) => jump(e, &self.blocks, &mut values)?,
                Terminator::If {
                    condition,
                    taken,
                    otherwise,
                } => {
                    let condition = backend.i32(&read(&values, *condition)?)?;
                    jump(
                        if condition != 0 { taken } else { otherwise },
                        &self.blocks,
                        &mut values,
                    )?
                }
                Terminator::Table {
                    selector,
                    arms,
                    default,
                } => {
                    let selector = backend.i32(&read(&values, *selector)?)?;
                    jump(
                        arms.get(selector as usize).unwrap_or(default),
                        &self.blocks,
                        &mut values,
                    )?
                }
            };
        }
    }
    /// A real downstream SSA optimization. Constant folding and dead constant
    /// elimination alter operations only; source fuel events remain immutable.
    pub fn optimize_constants(&mut self) -> usize {
        let mut changed = 0;
        for block in &mut self.blocks {
            let mut constants = BTreeMap::new();
            for step in &mut block.steps {
                let Some(op) = &mut step.op else { continue };
                let Opcode::Scalar(i) = &op.opcode else {
                    continue;
                };
                let value = match (i.opcode, &i.immediate) {
                    (0x41, Immediate::Bits32(v)) => Some(*v),
                    (0x6a..=0x6c | 0x71..=0x73, _) if op.inputs.len() == 2 => {
                        match (constants.get(&op.inputs[0]), constants.get(&op.inputs[1])) {
                            (Some(&a), Some(&b)) => Some(match i.opcode {
                                0x6a => u32::wrapping_add(a, b),
                                0x6b => u32::wrapping_sub(a, b),
                                0x6c => u32::wrapping_mul(a, b),
                                0x71 => a & b,
                                0x72 => a | b,
                                _ => a ^ b,
                            }),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(value) = value {
                    if let Some(&id) = op.outputs.first() {
                        constants.insert(id, value);
                        if i.opcode != 0x41 {
                            op.opcode = Opcode::Scalar(fcmp_cfg_lifter::Scalar {
                                opcode: 0x41,
                                subopcode: None,
                                immediate: Immediate::Bits32(value),
                            });
                            op.inputs.clear();
                            changed += 1;
                        }
                    }
                }
            }
        }
        loop {
            let mut used = BTreeSet::new();
            for block in &self.blocks {
                for step in &block.steps {
                    if let Some(v) = step.bulk_length {
                        used.insert(v);
                    }
                    if let Some(op) = &step.op {
                        used.extend(&op.inputs);
                    }
                }
                for edge in block.terminator.edges() {
                    used.extend(&edge.arguments);
                }
                match &block.terminator {
                    Terminator::If { condition, .. } => {
                        used.insert(*condition);
                    }
                    Terminator::Table { selector, .. } => {
                        used.insert(*selector);
                    }
                    Terminator::Return(v) => used.extend(v),
                    _ => {}
                }
            }
            let mut removed = 0;
            for block in &mut self.blocks {
                for step in &mut block.steps {
                    let dead = step
                        .op
                        .as_ref()
                        .map(|op| {
                            matches!(&op.opcode,Opcode::Scalar(i) if i.opcode==0x41)
                                && op.outputs.iter().all(|v| !used.contains(v))
                        })
                        .unwrap_or(false);
                    if dead {
                        step.op = None;
                        removed += 1;
                    }
                }
            }
            changed += removed;
            if removed == 0 {
                break;
            }
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn parallel_phi_swap_and_failed_jump_are_atomic() {
        let blocks = vec![MeteredBlock {
            parameters: vec![0, 1],
            steps: vec![],
            terminator: Terminator::Return(vec![0, 1]),
        }];
        let mut values = vec![Some(WasmVal::I32(17)), Some(WasmVal::I32(29)), None];
        let edge = Edge {
            target: 0,
            arguments: vec![1, 0],
        };
        assert_eq!(jump(&edge, &blocks, &mut values).unwrap(), 0);
        assert_eq!(values[0], Some(WasmVal::I32(29)));
        assert_eq!(values[1], Some(WasmVal::I32(17)));
        let before = values.clone();
        let missing = Edge {
            target: 0,
            arguments: vec![0, 2],
        };
        assert!(jump(&missing, &blocks, &mut values).is_err());
        assert_eq!(values, before);
        assert!(jump(
            &Edge {
                target: 9,
                arguments: vec![]
            },
            &blocks,
            &mut values
        )
        .is_err());
    }
}
