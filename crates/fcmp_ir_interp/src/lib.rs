//! Execute the lifter's block-argument SSA directly, including functions rewritten by later passes.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
pub use fcmp_cfg_lifter::{Block, Edge, FuncIr, Opcode, Operation, Step, Terminator};
pub use fcmp_global_init_valid::Address;
pub use fcmp_global_init_valid::Value;
use fcmp_global_init_valid::{InitPlan, Instance, Store};
use std::{collections::BTreeMap, rc::Rc};
mod link;
use fcmp_instr_scalar::Immediate as I;
use fcmp_interp_mem::LinearMemory;
pub use link::{GlobalType, Limits, Linker};
use std::collections::BTreeSet;
mod ops;
mod run;

pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.into())
}
enum Fault {
    Compile(CompileError),
    Trap(TrapReason),
}
impl From<CompileError> for Fault {
    fn from(e: CompileError) -> Self {
        Self::Compile(e)
    }
}
impl From<TrapReason> for Fault {
    fn from(e: TrapReason) -> Self {
        Self::Trap(e)
    }
}
type Eval<T> = std::result::Result<T, Fault>;

pub struct Program<'a> {
    /// The evaluator reads these graphs at invocation, so a pass can replace instructions or edges.
    pub functions: Vec<FuncIr>,
    init: InitPlan<'a>,
    identity: Rc<()>,
    imported_functions: usize,
    limits: Option<fcmp_mem_table_valid::Limits>,
}
/// Per-instance state. Linear memory, mutable globals, tables and segment drops survive calls.
pub struct State<'a> {
    pub memory: Option<LinearMemory>,
    instance: Instance<'a>,
    identity: Rc<()>,
    hosts: BTreeMap<usize, link::Host>,
    by_address: BTreeMap<usize, u32>,
    store: Store,
    dropped_data: BTreeSet<u32>,
    dropped_elements: BTreeSet<u32>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Values(Vec<Value>, u64),
    Trapped(TrapReason, u64),
}
impl Outcome {
    pub fn numeric(self) -> Result<ExecutionOutcome> {
        Ok(match self {
            Self::Values(v, fuel) => ExecutionOutcome::Values {
                results: v.into_iter().map(bits).collect::<Result<_>>()?,
                remaining_fuel: fuel,
            },
            Self::Trapped(reason, fuel) => ExecutionOutcome::Trapped {
                reason,
                remaining_fuel: fuel,
            },
        })
    }
}
fn bits(v: Value) -> Result<WasmVal> {
    if let Value::Bits(b) = v {
        Ok(b)
    } else {
        Err(bad("expected numeric/vector value"))
    }
}
fn i32val(v: Value) -> Result<u32> {
    if let Value::Bits(WasmVal::I32(n)) = v {
        Ok(n)
    } else {
        Err(bad("expected i32"))
    }
}
fn int(n: u32) -> Value {
    Value::Bits(WasmVal::I32(n))
}
fn zero(t: ValType) -> Value {
    use WasmVal as V;
    match t {
        ValType::I32 => int(0),
        ValType::I64 => Value::Bits(V::I64(0)),
        ValType::F32 => Value::Bits(V::F32Bits(0)),
        ValType::F64 => Value::Bits(V::F64Bits(0)),
        ValType::V128 => Value::Bits(V::V128([0; 16])),
        ValType::FuncRef => Value::Func(None),
        ValType::ExternRef => Value::Extern(None),
    }
}
fn types(v: &[Value], ts: &[ValType]) -> Result<()> {
    if v.len() != ts.len() {
        return Err(bad("SSA value count mismatch"));
    }
    for (x, &t) in v.iter().zip(ts) {
        if x.ty() != t {
            return Err(CompileError::OperandStackTypeMismatch {
                expected: t,
                actual: Some(x.ty()),
            });
        }
    }
    Ok(())
}

impl<'a> Program<'a> {
    pub fn compile(bytes: &'a [u8]) -> Result<Self> {
        let init = fcmp_global_init_valid::validate_module(bytes)?;
        let validated = fcmp_mem_table_valid::validate(bytes)?;
        Ok(Self {
            functions: fcmp_cfg_lifter::lift_module(bytes)?,
            identity: Rc::new(()),
            imported_functions: init.module().function_types().len() - init.module().bodies().len(),
            limits: validated.resources.memories().first().copied(),
            init,
        })
    }
    /// Instantiate a closed module. The outcome includes effects and fuel of its SSA start function.
    pub fn instantiate(&self, fuel: u64) -> Result<(Option<State<'a>>, ExecutionOutcome)> {
        self.instantiate_with(Linker::default(), fuel)
    }
    pub fn instantiate_with(
        &self,
        linker: Linker,
        fuel: u64,
    ) -> Result<(Option<State<'a>>, ExecutionOutcome)> {
        let Linker {
            mut store,
            names,
            hosts,
            mut memories,
        } = linker;
        let result = self.init.instantiate(
            &mut store,
            |import| {
                names
                    .get(&(import.module.to_owned(), import.name.to_owned()))
                    .copied()
            },
            fuel,
            |_, _, _, f| ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: f,
            },
        )?;
        let Some(instance) = result.instance else {
            return Ok((None, result.outcome));
        };
        let memory = if let Some(limits) = self.limits {
            let Address::Memory(id) = instance.memory(0)? else {
                return Err(bad("invalid memory address"));
            };
            let mut mem = match memories.remove(&id) {
                Some(mem) => mem,
                None => LinearMemory::new(limits.min, limits.max)?,
            };
            for section in self.init.module().sections().iter().filter(|s| s.id == 11) {
                initialize_data(section.payload, &mut mem, &store, &instance)?;
            }
            Some(mem)
        } else {
            None
        };
        let mut by_address = BTreeMap::new();
        for idx in 0..self.init.module().function_types().len() {
            let n = u32::try_from(idx).map_err(|_| bad("function index overflow"))?;
            if let Address::Func(a) = instance.function(n)? {
                by_address.insert(a, n);
            }
        }
        let mut state = State {
            identity: self.identity.clone(),
            hosts,
            by_address,
            memory,
            instance,
            store,
            dropped_data: BTreeSet::new(),
            dropped_elements: BTreeSet::new(),
        };
        let outcome = if let Some(start) = self.init.module().start() {
            self.invoke(&mut state, start, &[], fuel)?
        } else {
            result.outcome
        };
        if matches!(outcome, ExecutionOutcome::Trapped { .. }) {
            Ok((None, outcome))
        } else {
            Ok((Some(state), outcome))
        }
    }
    pub fn invoke(
        &self,
        state: &mut State<'a>,
        index: u32,
        args: &[WasmVal],
        fuel: u64,
    ) -> Result<ExecutionOutcome> {
        self.invoke_values(
            state,
            index,
            &args.iter().copied().map(Value::Bits).collect::<Vec<_>>(),
            fuel,
        )?
        .numeric()
    }
    pub fn invoke_values(
        &self,
        state: &mut State<'a>,
        index: u32,
        args: &[Value],
        mut fuel: u64,
    ) -> Result<Outcome> {
        if !Rc::ptr_eq(&state.identity, &self.identity) {
            return Err(bad("state belongs to a different program"));
        }
        state.check_refs(args)?;
        match run::execute(self, state, index, args, &mut fuel) {
            Ok(v) => Ok(Outcome::Values(v, fuel)),
            Err(Fault::Trap(t)) => Ok(Outcome::Trapped(t, fuel)),
            Err(Fault::Compile(e)) => Err(e),
        }
    }
    fn function(&self, index: u32) -> Result<&FuncIr> {
        self.functions
            .get(
                (index as usize)
                    .checked_sub(self.imported_functions)
                    .ok_or_else(|| bad("requested host body as SSA"))?,
            )
            .filter(|f| f.function_index == index)
            .ok_or(CompileError::UnknownIndex {
                kind: "function",
                index,
            })
    }
}

fn uleb(bytes: &mut &[u8]) -> Result<u32> {
    let mut cursor = fcmp_leb128::Cursor::new(bytes);
    let n = cursor.read_u32()?;
    *bytes = cursor.remaining();
    Ok(n)
}
// The shared Wasm validator and instantiator have already checked indices, types, and bounds.
// Apply only active payloads to sparse memory, even for a full-sized memory32 address space.
fn initialize_data(
    mut bytes: &[u8],
    mem: &mut LinearMemory,
    store: &Store,
    instance: &Instance<'_>,
) -> Result<()> {
    let count = uleb(&mut bytes)?;
    for _ in 0..count {
        let flags = uleb(&mut bytes)?;
        let address = match flags {
            0 | 2 => {
                if flags == 2 && uleb(&mut bytes)? != 0 {
                    return Err(bad("unknown data memory"));
                }
                let (op, n) = fcmp_instr_scalar::decode_one(bytes)?;
                let base = match (op.opcode, op.immediate) {
                    (0x41, I::Bits32(n)) => n,
                    (0x23, I::Index(n)) => i32val(store.global(instance.global(n)?)?)?,
                    _ => return Err(bad("invalid data offset expression")),
                };
                bytes = bytes
                    .get(n..)
                    .and_then(|r| r.strip_prefix(&[0x0b]))
                    .ok_or_else(|| bad("data offset expression lacks end"))?;
                Some(base)
            }
            1 => None,
            _ => return Err(bad("invalid data flags")),
        };
        let n = uleb(&mut bytes)? as usize;
        let (payload, rest) = bytes
            .split_at_checked(n)
            .ok_or_else(|| bad("truncated data payload"))?;
        bytes = rest;
        if let Some(base) = address {
            mem.write(base, 0, payload)
                .map_err(|_| bad("active data outside initialized memory"))?;
        }
    }
    if !bytes.is_empty() {
        return Err(bad("trailing data bytes"));
    }
    Ok(())
}
