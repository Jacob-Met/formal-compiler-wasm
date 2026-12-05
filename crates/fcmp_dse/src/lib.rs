//! Backward dead-store elimination for validated, private Wasm32 memory.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, ExecutionOutcome, WasmVal};
use fcmp_ir_interp::{FuncIr, Linker, Outcome, Program, State, Value};
use fcmp_ssa_ir::{verify, InstId};
use std::collections::{BTreeMap, BTreeSet};
mod analysis;
mod source;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.to_owned())
}
#[derive(Default)]
pub struct Options {
    /// An embedding may designate (function index, expression byte offset) as
    /// externally observable, e.g. a volatile access. Every such site is a
    /// full barrier. Thread/atomic proposals must pass the Wasm 2.0 validator.
    pub observable: BTreeSet<(u32, usize)>,
}
#[derive(Clone, Debug)]
pub struct Removal {
    pub function: u32,
    pub offset: usize,
    pub id: InstId,
    /// True when a dominating identical write already established the bytes.
    /// Otherwise the optimized graph runs only above a proven fuel budget.
    pub always: bool,
}
struct Alternative {
    slot: usize,
    graph: FuncIr,
    minimum_fuel: u64,
}
pub struct Executable<'a> {
    baseline: Program<'a>,
    alternatives: BTreeMap<u32, Alternative>,
    minimum: u64,
    pub removals: Vec<Removal>,
}
impl<'a> Executable<'a> {
    pub fn instantiate(&self, fuel: u64) -> Result<(Option<State<'a>>, ExecutionOutcome)> {
        self.baseline.instantiate(fuel)
    }
    pub fn instantiate_with(
        &self,
        linker: Linker,
        fuel: u64,
    ) -> Result<(Option<State<'a>>, ExecutionOutcome)> {
        self.baseline.instantiate_with(linker, fuel)
    }
    pub fn fast_fuel_threshold(&self, function: u32) -> Option<u64> {
        self.alternatives.get(&function).map(|a| a.minimum_fuel)
    }
    pub fn invoke(
        &mut self,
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
        &mut self,
        state: &mut State<'a>,
        index: u32,
        args: &[Value],
        fuel: u64,
    ) -> Result<Outcome> {
        let memory_size = state.memory.as_ref().map(|m| m.byte_len()).unwrap_or(0);
        let Some(alt) = self
            .alternatives
            .get_mut(&index)
            .filter(|a| fuel >= a.minimum_fuel && memory_size >= self.minimum)
        else {
            return self.baseline.invoke_values(state, index, args, fuel);
        };
        // The interpreter retains the same linked instance, globals, table and
        // memory. All normal and exceptional returns restore its graph.
        std::mem::swap(&mut self.baseline.functions[alt.slot], &mut alt.graph);
        let result = self.baseline.invoke_values(state, index, args, fuel);
        std::mem::swap(&mut self.baseline.functions[alt.slot], &mut alt.graph);
        result
    }
}
pub fn compile(bytes: &[u8]) -> Result<Executable<'_>> {
    compile_with(bytes, &Options::default())
}
pub fn compile_with<'a>(bytes: &'a [u8], opts: &Options) -> Result<Executable<'a>> {
    let mut baseline = Program::compile(bytes)?;
    let functions = fcmp_ssa_ir::from_wasm(bytes)?;
    let metadata = source::Source::read(bytes)?;
    if baseline.functions.len() != functions.len() || metadata.bodies.len() != functions.len() {
        return Err(bad("mismatched code body count"));
    }
    let mut alternatives = BTreeMap::new();
    let mut removals = vec![];
    if let Some(minimum) = metadata.minimum {
        for (slot, (mut f, body)) in functions.into_iter().zip(metadata.bodies).enumerate() {
            verify(&f)?;
            let p = analysis::plan(&f, body, minimum, opts)?;
            if p.changes.is_empty() {
                continue;
            }
            let mut ordinary = f.clone();
            let changes: BTreeMap<_, _> = p.changes.iter().map(|r| (r.id, r.always)).collect();
            for (b, other) in f.blocks.iter_mut().zip(&mut ordinary.blocks) {
                for (i, j) in b.instructions.iter_mut().zip(&mut other.instructions) {
                    if let Some(&always) = changes.get(&i.id) {
                        // Retain ID and original byte offset; this is still a
                        // fixed-cost source step on both sides of a fuel cut.
                        i.operation = None;
                        i.args.clear();
                        if always {
                            j.operation = None;
                            j.args.clear();
                        }
                    }
                }
            }
            if p.changes.iter().any(|r| !r.always) {
                alternatives.insert(
                    f.function_index,
                    Alternative {
                        slot,
                        graph: verify(&f)?.lower(),
                        minimum_fuel: p
                            .bound
                            .ok_or_else(|| bad("unbounded fuel specialization"))?,
                    },
                );
            }
            baseline.functions[slot] = verify(&ordinary)?.lower();
            removals.extend(p.changes);
        }
    }
    Ok(Executable {
        baseline,
        alternatives,
        minimum: metadata.minimum.unwrap_or(0),
        removals,
    })
}
