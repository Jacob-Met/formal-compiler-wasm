//! Wasm SIMD instruction selection on verified SSA. The five selected operations
//! call fixed native VEX sequences on x86-64 AVX2. Other validated SIMD
//! operations use the workspace interpreter, including all memory accesses.
//! This backend accepts numeric SIMD functions and SSA control transfers;
//! scalar computational instructions require the separate scalar backend.
mod kernel;
#[cfg(target_arch = "x86_64")]
mod native;
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_instr_simd128::{CompiledBlock, Immediate, Instruction};
use fcmp_ssa_ir::{Formal, JumpTarget, Opcode, Terminator, ValueId, Verified};
pub use kernel::{Backend, Kernel};
use std::collections::HashMap;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn zero(t: ValType) -> Result<WasmVal> {
    Ok(match t {
        ValType::I32 => WasmVal::I32(0),
        ValType::I64 => WasmVal::I64(0),
        ValType::F32 => WasmVal::F32Bits(0),
        ValType::F64 => WasmVal::F64Bits(0),
        ValType::V128 => WasmVal::V128([0; 16]),
        _ => return Err(bad("SIMD backend expects numeric value types")),
    })
}
fn leb(mut n: u32, b: &mut Vec<u8>) {
    loop {
        let low = (n & 127) as u8;
        n >>= 7;
        b.push(if n == 0 { low } else { low | 128 });
        if n == 0 {
            break;
        }
    }
}
// The validated public instruction preserves every immediate; re-encode only
// on fallback, once during instruction selection.
fn from_instruction(op: &Instruction) -> Result<CompiledBlock> {
    let mut b = vec![0xfd];
    leb(op.opcode(), &mut b);
    match op.immediate() {
        Immediate::None => {}
        Immediate::Constant(v) | Immediate::Shuffle(v) => b.extend(v),
        Immediate::Lane(v) => b.push(v),
        Immediate::Memory {
            align_log2,
            offset,
            lane,
        } => {
            leb(align_log2, &mut b);
            leb(offset, &mut b);
            b.extend(lane)
        }
    }
    let (args, out) = op.signature();
    CompiledBlock::compile(&b, FuncSig::new(args, out.into_iter().collect()), true)
}
#[derive(Debug)]
enum Action {
    Noop,
    Selected(Kernel),
    Fallback(CompiledBlock),
}
#[derive(Debug)]
struct Step {
    action: Action,
    args: [usize; 3],
    arity: usize,
    dest: Option<usize>,
}
#[derive(Debug)]
struct Edge {
    to: usize,
    from: Vec<usize>,
}
#[derive(Debug)]
enum End {
    Trap,
    Jump(Edge),
    If(usize, Edge, Edge),
    Table(usize, Vec<Edge>, Edge),
    Return(Vec<usize>),
}
#[derive(Debug)]
struct Block {
    params: Vec<usize>,
    steps: Vec<Step>,
    end: End,
}
#[derive(Debug)]
pub struct Function {
    signature: FuncSig,
    entry: usize,
    args: Vec<usize>,
    init: Vec<WasmVal>,
    blocks: Vec<Block>,
    selected: [usize; 5],
}
impl Function {
    pub fn compile(module: &[u8], index: u32) -> Result<Self> {
        let fs = fcmp_ssa_ir::from_wasm(module)?;
        let f =
            fs.iter()
                .find(|f| f.function_index == index)
                .ok_or(CompileError::UnknownIndex {
                    kind: "function",
                    index,
                })?;
        Self::lower(&fcmp_ssa_ir::verify(f)?)
    }
    pub fn selected_count(&self, k: Kernel) -> usize {
        self.selected[k as usize]
    }
    pub fn lower(verified: &Verified<'_>) -> Result<Self> {
        let f = verified.function();
        let mut slots = HashMap::<ValueId, usize>::new();
        let mut init = Vec::new();
        // Sparse user-supplied SSA identities never determine an allocation size.
        for &(id, t) in f
            .arguments
            .iter()
            .chain(&f.zeros)
            .chain(f.blocks.iter().flat_map(|b| {
                b.params
                    .iter()
                    .chain(b.instructions.iter().flat_map(|i| &i.results))
            }))
        {
            slots.insert(id, init.len());
            init.push(zero(t)?);
        }
        let slot = |id: &ValueId| {
            slots
                .get(id)
                .copied()
                .ok_or_else(|| bad("undefined SSA value"))
        };
        let ids = |v: &[ValueId]| v.iter().map(&slot).collect::<Result<Vec<_>>>();
        let formals = |v: &[Formal]| v.iter().map(|(x, _)| slot(x)).collect::<Result<Vec<_>>>();
        let edge = |e: &JumpTarget| {
            Ok::<_, CompileError>(Edge {
                to: e.block.0,
                from: ids(&e.args)?,
            })
        };
        let mut selected = [0; 5];
        let mut blocks = Vec::new();
        for b in &f.blocks {
            let mut steps = Vec::new();
            for i in &b.instructions {
                let action = if let Some(idx) = i.operation {
                    let op = f
                        .operation(idx)
                        .ok_or_else(|| bad("missing verified operation"))?;
                    match op.opcode() {
                        Opcode::Simd(v) => match Kernel::select(v.opcode()) {
                            Some(k) => {
                                selected[k as usize] += 1;
                                Action::Selected(k)
                            }
                            None => Action::Fallback(from_instruction(v)?),
                        },
                        Opcode::Scalar(_) => {
                            return Err(bad("scalar computational opcode requires scalar backend"))
                        }
                    }
                } else {
                    Action::Noop
                };
                let mut args = [0; 3];
                if i.args.len() > args.len() || i.results.len() > 1 {
                    return Err(bad("unsupported SIMD signature"));
                }
                for (a, id) in args.iter_mut().zip(&i.args) {
                    *a = slot(id)?
                }
                steps.push(Step {
                    action,
                    args,
                    arity: i.args.len(),
                    dest: i.results.first().map(|(id, _)| slot(id)).transpose()?,
                })
            }
            let end = match &b.terminator {
                Terminator::Trap => End::Trap,
                Terminator::Jump(e) => End::Jump(edge(e)?),
                Terminator::If {
                    condition,
                    taken,
                    otherwise,
                } => End::If(slot(condition)?, edge(taken)?, edge(otherwise)?),
                Terminator::Table {
                    selector,
                    arms,
                    default,
                } => End::Table(
                    slot(selector)?,
                    arms.iter().map(&edge).collect::<Result<_>>()?,
                    edge(default)?,
                ),
                Terminator::Return(v) => End::Return(ids(v)?),
            };
            blocks.push(Block {
                params: formals(&b.params)?,
                steps,
                end,
            })
        }
        Ok(Self {
            signature: f.signature.clone(),
            entry: f.entry.0,
            args: formals(&f.arguments)?,
            init,
            blocks,
            selected,
        })
    }
    pub fn execute(
        &self,
        args: &[WasmVal],
        memory: &mut [u8],
        mut fuel: u64,
        backend: Backend,
    ) -> Result<ExecutionOutcome> {
        if args.len() != self.signature.params.len() {
            return Err(bad("wrong function arity"));
        }
        let mut slots = self.init.clone();
        for ((&v, &t), &s) in args.iter().zip(&self.signature.params).zip(&self.args) {
            if v.val_type() != t {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected: t,
                    actual: Some(v.val_type()),
                });
            }
            slots[s] = v;
        }
        let native = backend.uses_avx2();
        let mut block = self.entry;
        let mut transfer = Vec::new();
        let mut silent = 0usize;
        loop {
            let b = &self.blocks[block];
            if b.steps.is_empty() {
                silent += 1;
                if silent > self.blocks.len() {
                    return Err(bad("cyclic control flow without a source fuel step"));
                }
            } else {
                silent = 0
            }
            for s in &b.steps {
                if fuel == 0 {
                    return Ok(ExecutionOutcome::Trapped {
                        reason: TrapReason::FuelExhausted,
                        remaining_fuel: 0,
                    });
                }
                fuel -= 1;
                if matches!(s.action, Action::Noop) {
                    continue;
                }
                let mut a = [WasmVal::I32(0); 3];
                for (v, &id) in a.iter_mut().zip(&s.args[..s.arity]) {
                    *v = slots[id]
                }
                let value = match &s.action {
                    Action::Selected(k) => Some(k.eval(&a[..s.arity], native)?),
                    Action::Fallback(op) => match op.execute(&a[..s.arity], memory, 1)? {
                        ExecutionOutcome::Values { results, .. } => results.first().copied(),
                        ExecutionOutcome::Trapped { reason, .. } => {
                            return Ok(ExecutionOutcome::Trapped {
                                reason,
                                remaining_fuel: fuel,
                            })
                        }
                    },
                    Action::Noop => unreachable!(),
                };
                if let Some(dest) = s.dest {
                    slots[dest] = value.ok_or_else(|| bad("operation omitted its SSA result"))?
                }
            }
            let index = |v| match slots[v] {
                WasmVal::I32(n) => Ok(n),
                _ => Err(bad("non-i32 control selector")),
            };
            let e = match &b.end {
                End::Trap => {
                    return Ok(ExecutionOutcome::Trapped {
                        reason: TrapReason::UnreachableExecuted,
                        remaining_fuel: fuel,
                    })
                }
                End::Return(v) => {
                    return Ok(ExecutionOutcome::Values {
                        results: v.iter().map(|&id| slots[id]).collect(),
                        remaining_fuel: fuel,
                    })
                }
                End::Jump(e) => e,
                End::If(v, t, f) => {
                    if index(*v)? != 0 {
                        t
                    } else {
                        f
                    }
                }
                End::Table(v, arms, default) => arms.get(index(*v)? as usize).unwrap_or(default),
            };
            transfer.clear();
            transfer.extend(e.from.iter().map(|&id| slots[id]));
            for (&dest, &v) in self.blocks[e.to].params.iter().zip(&transfer) {
                slots[dest] = v
            }
            block = e.to;
        }
    }
}
