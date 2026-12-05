//! Dominance-scoped bounds proofs for validated Wasm32 memory operations.
//! A possible backend can omit its explicit guard at a Proven site. The
//! reference execution remains the original interpreter with checked memory.
#![forbid(unsafe_code)]
mod address;
use address::{memory, Addresses};
use fcmp_abi::{CompileError, ExecutionOutcome, WasmVal};
use fcmp_domtree::DominatorTree;
use fcmp_ir_interp::{FuncIr, Linker, Operation, Program, State};
use fcmp_ssa_ir::{from_wasm, verify, Function};
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
const ADDRESS_SPACE: u64 = 1u64 << 32;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Site {
    pub function: u32,
    pub block: usize,
    pub step: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Base {
    Register(usize),
    Constant(u32),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Proof {
    DeclaredMinimum,
    EarlierAccess(Site),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Guard {
    Check,
    Proven(Proof),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Access {
    pub site: Site,
    pub source_offset: usize,
    pub memory: u32,
    pub base: Base,
    pub maximum_base: u32,
    pub offset: u32,
    pub width: u8,
    pub guard: Guard,
}
impl Access {
    pub fn relative_end(&self) -> u64 {
        u64::from(self.offset) + u64::from(self.width)
    }
    fn can_succeed(&self) -> bool {
        let min = match self.base {
            Base::Constant(v) => u64::from(v),
            _ => 0,
        };
        min + self.relative_end() <= ADDRESS_SPACE
    }
}
struct FunctionPlan {
    tree: DominatorTree,
    sites: BTreeMap<Site, Access>,
}
impl FunctionPlan {
    fn build(f: &FuncIr, minimum: &[u64]) -> Result<Self> {
        let tree = DominatorTree::from_function(f)?;
        let facts = Addresses::from_ir(f, &tree);
        let mut sites = BTreeMap::new();
        for (b, block) in f.blocks.iter().enumerate() {
            for (s, step) in block.steps.iter().enumerate() {
                let Some(op) = step.op.as_ref() else { continue };
                if let Some((mem, offset, width)) = memory(op) {
                    if minimum.get(mem as usize).is_none() {
                        return Err(bad("memory outside declared resources"));
                    }
                    let id = *op
                        .inputs
                        .first()
                        .ok_or_else(|| bad("memory address missing"))?;
                    let root = facts.roots[id];
                    let base = facts.exact[root].map_or(Base::Register(root), Base::Constant);
                    let site = Site {
                        function: f.function_index,
                        block: b,
                        step: s,
                    };
                    sites.insert(
                        site,
                        Access {
                            site,
                            source_offset: step.offset,
                            memory: mem,
                            base,
                            maximum_base: facts.upper[root],
                            offset,
                            width,
                            guard: Guard::Check,
                        },
                    );
                }
            }
        }
        let mut children = vec![Vec::new(); f.blocks.len()];
        for &b in tree.reverse_postorder() {
            if b != f.entry {
                if let Some(parent) = tree.immediate_dominator(b) {
                    children[parent].push(b)
                }
            }
        }
        type Key = (u32, Base);
        type Saved = Vec<(Key, Option<Access>)>;
        enum Visit {
            Enter(usize),
            Leave(Saved),
        }
        let mut active = BTreeMap::<Key, Access>::new();
        let mut stack = vec![Visit::Enter(f.entry)];
        while let Some(visit) = stack.pop() {
            match visit {
                Visit::Leave(saved) => {
                    for (key, previous) in saved.into_iter().rev() {
                        if let Some(old) = previous {
                            active.insert(key, old);
                        } else {
                            active.remove(&key);
                        }
                    }
                }
                Visit::Enter(b) => {
                    let mut saved = vec![];
                    let first = Site {
                        function: f.function_index,
                        block: b,
                        step: 0,
                    };
                    let last = Site {
                        step: usize::MAX,
                        ..first
                    };
                    for a in sites.range_mut(first..=last).map(|(_, a)| a) {
                        let key = (a.memory, a.base);
                        let prior = active.get(&key).copied();
                        if u64::from(a.maximum_base) + a.relative_end()
                            <= minimum[a.memory as usize]
                        {
                            a.guard = Guard::Proven(Proof::DeclaredMinimum)
                        } else if let Some(witness) = prior
                            .filter(|p| p.relative_end() >= a.relative_end() && a.can_succeed())
                        {
                            a.guard = Guard::Proven(Proof::EarlierAccess(witness.site))
                        }
                        // Only normal completion of this actual instruction supplies the bound.
                        // A later store, call or grow cannot decrease Wasm32 memory length.
                        if a.can_succeed()
                            && prior.is_none_or(|p| p.relative_end() < a.relative_end())
                        {
                            saved.push((key, active.insert(key, *a)));
                        }
                    }
                    stack.push(Visit::Leave(saved));
                    for &c in children[b].iter().rev() {
                        stack.push(Visit::Enter(c))
                    }
                }
            }
        }
        Ok(Self { tree, sites })
    }
    fn accepts(&self, site: Site, proof: Proof, minimum: &[u64]) -> bool {
        let Some(a) = self.sites.get(&site) else {
            return false;
        };
        if self.tree.interval(site.block).is_none() {
            return false;
        }
        match proof {
            Proof::DeclaredMinimum => minimum
                .get(a.memory as usize)
                .is_some_and(|&m| u64::from(a.maximum_base) + a.relative_end() <= m),
            Proof::EarlierAccess(prior) => {
                let Some(p) = self.sites.get(&prior) else {
                    return false;
                };
                let ordered = if prior.block == site.block {
                    prior.step < site.step
                } else {
                    self.tree.dominates(prior.block, site.block)
                };
                ordered
                    && a.can_succeed()
                    && p.can_succeed()
                    && p.base == a.base
                    && p.memory == a.memory
                    && p.relative_end() >= a.relative_end()
            }
        }
    }
}
/// Keeps the proofs bound to one immutable set of verified, lowered functions.
pub struct Annotated<'a> {
    program: Program<'a>,
    plans: BTreeMap<u32, FunctionPlan>,
    minimum: Vec<u64>,
}
pub struct Instance<'a>(State<'a>);
impl Instance<'_> {
    pub fn memory_digest(&self) -> Option<u64> {
        self.0.memory.as_ref().map(|m| m.fnv1a64())
    }
    pub fn memory_pages(&self) -> Option<u32> {
        self.0.memory.as_ref().map(|m| m.size())
    }
}
impl<'a> Annotated<'a> {
    pub fn accesses(&self) -> impl Iterator<Item = &Access> {
        self.plans.values().flat_map(|p| p.sites.values())
    }
    pub fn access(&self, site: Site) -> Option<&Access> {
        self.plans.get(&site.function)?.sites.get(&site)
    }
    /// Check a proposed certificate against the current graph and module resources.
    /// A cached site number alone is insufficient after graph or declaration edits.
    pub fn accepts(&self, site: Site, proof: Proof) -> bool {
        self.plans
            .get(&site.function)
            .is_some_and(|p| p.accepts(site, proof, &self.minimum))
    }
    /// Emit each original fixed-width access with its explicit-guard decision.
    /// Dynamic-length memory instructions and their native checks are unaffected.
    pub fn visit_accesses(&self, mut visit: impl FnMut(&Access, &Operation)) {
        for f in &self.program.functions {
            if let Some(p) = self.plans.get(&f.function_index) {
                for a in p.sites.values() {
                    if let Some(op) = &f.blocks[a.site.block].steps[a.site.step].op {
                        visit(a, op)
                    }
                }
            }
        }
    }
    pub fn instantiate(&self, fuel: u64) -> Result<(Option<Instance<'a>>, ExecutionOutcome)> {
        self.instantiate_with(Linker::default(), fuel)
    }
    pub fn instantiate_with(
        &self,
        linker: Linker,
        fuel: u64,
    ) -> Result<(Option<Instance<'a>>, ExecutionOutcome)> {
        let (s, o) = self.program.instantiate_with(linker, fuel)?;
        Ok((s.map(Instance), o))
    }
    pub fn invoke(
        &self,
        state: &mut Instance<'a>,
        index: u32,
        args: &[WasmVal],
        fuel: u64,
    ) -> Result<ExecutionOutcome> {
        self.program.invoke(&mut state.0, index, args, fuel)
    }
    /// Consuming the annotated program drops its proofs before exposing graph mutation.
    pub fn into_checked_program(self) -> Program<'a> {
        self.program
    }
}
pub fn compile(bytes: &[u8]) -> Result<Annotated<'_>> {
    compile_after(bytes, |_| Ok(()))
}
/// A transformation may edit SSA before analysis; reverify and rebuild the
/// plan from the actual opcode, not historical source offsets or prior hints.
pub fn compile_after<'a>(
    bytes: &'a [u8],
    mut edit: impl FnMut(&mut Function) -> Result<()>,
) -> Result<Annotated<'a>> {
    let module = fcmp_mem_table_valid::validate(bytes)?;
    let minimum: Vec<_> = module
        .resources
        .memories()
        .iter()
        .map(|m| u64::from(m.min) * 65536)
        .collect();
    let typed = from_wasm(bytes)?;
    let mut program = Program::compile(bytes)?;
    let mut functions = Vec::with_capacity(typed.len());
    let mut plans = BTreeMap::new();
    for mut f in typed {
        let index = f.function_index;
        let signature = f.signature.clone();
        edit(&mut f)?;
        if index != f.function_index || signature != f.signature {
            return Err(bad("changed module function linkage"));
        }
        let ir = verify(&f)?.lower();
        plans.insert(index, FunctionPlan::build(&ir, &minimum)?);
        functions.push(ir)
    }
    program.functions = functions;
    Ok(Annotated {
        program,
        plans,
        minimum,
    })
}
