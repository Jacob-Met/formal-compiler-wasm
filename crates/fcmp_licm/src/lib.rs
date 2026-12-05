#![forbid(unsafe_code)]
//! Loop-invariant code motion on verified Wasm block-argument SSA.
//! Every source instruction is also a fuel event. Simply moving a step out
//! of a loop changes behavior. Instead we split the guaranteed header prefix
//! into first-entry and backedge paths. Each original source offset is charged
//! exactly once per visit, in order; backedges reuse the preheader's values.
use fcmp_abi::CompileError;
use fcmp_domtree::{DominatorTree, NaturalLoop};
use fcmp_ir_interp::Program;
use fcmp_ssa_ir::{
    verify, Block, BlockId, Effect, Formal, Function, InstId, Instruction, JumpTarget, Terminator,
    ValueId,
};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.to_owned())
}

#[derive(Clone, Debug)]
pub struct Hoist {
    pub original: InstId,
    pub preheader_inst: InstId,
    pub source_offset: usize,
}
#[derive(Clone, Debug)]
pub struct LoopChange {
    pub function_index: u32,
    pub header: BlockId,
    pub preheader: BlockId,
    pub backedge_prefix: BlockId,
    pub hoisted: Vec<Hoist>,
}
pub struct Optimized {
    pub function: Function,
    pub changes: Vec<LoopChange>,
}
fn edges(t: &Terminator) -> Vec<&JumpTarget> {
    match t {
        Terminator::Jump(e) => vec![e],
        Terminator::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        Terminator::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
        _ => vec![],
    }
}
fn redirect(t: &mut Terminator, old: BlockId, new: BlockId) {
    let change = |e: &mut JumpTarget| {
        if e.block == old {
            e.block = new
        }
    };
    match t {
        Terminator::Jump(e) => change(e),
        Terminator::If {
            taken, otherwise, ..
        } => {
            change(taken);
            change(otherwise);
        }
        Terminator::Table { arms, default, .. } => {
            for e in arms {
                change(e);
            }
            change(default);
        }
        _ => {}
    }
}
fn tree(f: &Function) -> Result<DominatorTree> {
    let graph = f
        .blocks
        .iter()
        .map(|b| edges(&b.terminator).iter().map(|e| e.block.0).collect())
        .collect::<Vec<_>>();
    DominatorTree::from_cfg(f.entry.0, &graph)
}
struct Fresh {
    used: BTreeSet<usize>,
    next: usize,
}
impl Fresh {
    fn new(used: BTreeSet<usize>) -> Self {
        Self { used, next: 0 }
    }
    fn next(&mut self) -> Result<usize> {
        while self.used.contains(&self.next) {
            self.next = self
                .next
                .checked_add(1)
                .ok_or_else(|| bad("identifier space exhausted"))?;
        }
        let i = self.next;
        self.used.insert(i);
        Ok(i)
    }
}
fn incoming(f: &Function) -> Vec<Vec<(usize, &JumpTarget)>> {
    let mut result = vec![vec![]; f.blocks.len()];
    for (i, b) in f.blocks.iter().enumerate() {
        for e in edges(&b.terminator) {
            result[e.block.0].push((i, e));
        }
    }
    result
}
/// An unchanged local is often forwarded through branch formals on the way
/// to a latch. Prove copies by unanimous incoming origins, keeping all
/// original header formals distinct even when their types match.
fn stable_formals(
    f: &Function,
    l: &NaturalLoop,
    body: &BTreeSet<usize>,
    pred: &[Vec<(usize, &JumpTarget)>],
) -> BTreeSet<ValueId> {
    let mut origin: BTreeMap<ValueId, ValueId> = f.blocks[l.header]
        .params
        .iter()
        .map(|&(v, _)| (v, v))
        .collect();
    loop {
        let mut changed = false;
        for &b in &l.body {
            if b == l.header {
                continue;
            }
            for (j, &(v, _)) in f.blocks[b].params.iter().enumerate() {
                if origin.contains_key(&v) {
                    continue;
                }
                let mut inputs = pred[b].iter().map(|(_, e)| e.args[j]).filter(|&a| a != v);
                if let Some(first) = inputs.next().and_then(|a| origin.get(&a).copied()) {
                    if inputs.all(|a| origin.get(&a) == Some(&first)) {
                        origin.insert(v, first);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    f.blocks[l.header]
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, &(v, _))| {
            pred[l.header]
                .iter()
                .filter(|(b, _)| body.contains(b))
                .all(|(_, edge)| origin.get(&edge.args[i]) == Some(&v))
                .then_some(v)
        })
        .collect()
}
/// Single-entry, unconditional chains are one execution prefix. Remove their
/// intervening jumps only on the candidate copy, so a no-op pass cannot alter
/// the input graph. Phi substitution uses the original parallel edge operands.
fn join_straight_prefix(f: &mut Function, l: &NaturalLoop) {
    let h = l.header;
    loop {
        let header = &f.blocks[h];
        let Terminator::Jump(edge) = &header.terminator else {
            break;
        };
        let next = edge.block.0;
        if next == h || !l.body.contains(&next) || next == f.entry.0 {
            break;
        }
        if header
            .instructions
            .iter()
            .filter_map(|i| i.operation)
            .any(|op| {
                f.operation(op)
                    .is_none_or(|o| !o.effects().contains(Effect::Pure))
            })
        {
            break;
        }
        if incoming(f)[next].len() != 1 {
            break;
        }
        let renames: BTreeMap<_, _> = f.blocks[next]
            .params
            .iter()
            .zip(&edge.args)
            .map(|(&(v, _), &arg)| (v, arg))
            .collect();
        let empty = Block {
            params: vec![],
            instructions: vec![],
            terminator: Terminator::Trap,
        };
        let moved = std::mem::replace(&mut f.blocks[next], empty);
        f.blocks[h].instructions.extend(moved.instructions);
        f.blocks[h].terminator = moved.terminator;
        let rename = |v: &mut ValueId| {
            if let Some(&new) = renames.get(v) {
                *v = new;
            }
        };
        let operands = |e: &mut JumpTarget| e.args.iter_mut().for_each(rename);
        for b in &mut f.blocks {
            for i in &mut b.instructions {
                i.args.iter_mut().for_each(rename);
            }
            match &mut b.terminator {
                Terminator::Jump(e) => operands(e),
                Terminator::If {
                    condition,
                    taken,
                    otherwise,
                } => {
                    rename(condition);
                    operands(taken);
                    operands(otherwise);
                }
                Terminator::Table {
                    selector,
                    arms,
                    default,
                } => {
                    rename(selector);
                    arms.iter_mut().for_each(operands);
                    operands(default);
                }
                Terminator::Return(v) => v.iter_mut().for_each(rename),
                Terminator::Trap => {}
            }
        }
    }
}

struct Path {
    params: Vec<Formal>,
    instructions: Vec<Instruction>,
    names: BTreeMap<ValueId, ValueId>,
}
impl Path {
    fn new(params: &[Formal], values: &mut Fresh) -> Result<Self> {
        let mut p = Self {
            params: vec![],
            instructions: vec![],
            names: BTreeMap::new(),
        };
        for &(v, t) in params {
            let n = ValueId(values.next()?);
            p.params.push((n, t));
            p.names.insert(v, n);
        }
        Ok(p)
    }
    fn value(&self, v: ValueId) -> ValueId {
        self.names.get(&v).copied().unwrap_or(v)
    }
    fn finish(self, target: BlockId, formals: &[Formal]) -> Block {
        let args = formals.iter().map(|&(v, _)| self.value(v)).collect();
        Block {
            params: self.params,
            instructions: self.instructions,
            terminator: Terminator::Jump(JumpTarget {
                block: target,
                args,
            }),
        }
    }
}
fn transform(
    f: &mut Function,
    l: &NaturalLoop,
    values: &mut Fresh,
    ids: &mut Fresh,
) -> Result<Option<LoopChange>> {
    let body: BTreeSet<_> = l.body.iter().copied().collect();
    let pred = incoming(f);
    // A detached/unreachable predecessor can enter a non-header block in raw IR.
    // Such an edge would bypass the new dominating definition.
    if l.body
        .iter()
        .any(|&b| b != l.header && pred[b].iter().any(|(source, _)| !body.contains(source)))
    {
        return Ok(None);
    }
    let mut invariant = stable_formals(f, l, &body, &pred);
    let defined: BTreeSet<_> = l
        .body
        .iter()
        .flat_map(|&b| {
            f.blocks[b].params.iter().chain(
                f.blocks[b]
                    .instructions
                    .iter()
                    .flat_map(|i| i.results.iter()),
            )
        })
        .map(|&(v, _)| v)
        .collect();
    let header = &f.blocks[l.header];
    let mut hoist = BTreeSet::new();
    let mut end = 0;
    for (i, step) in header.instructions.iter().enumerate() {
        let Some(op) = step.operation else {
            continue;
        };
        let op = f.operation(op).ok_or_else(|| bad("missing operation"))?;
        if !op.effects().contains(Effect::Pure) {
            break;
        }
        if !step.results.is_empty()
            && step
                .args
                .iter()
                .all(|v| !defined.contains(v) || invariant.contains(v))
        {
            invariant.extend(step.results.iter().map(|&(v, _)| v));
            hoist.insert(step.id);
            end = i + 1;
        }
    }
    if end == 0 {
        return Ok(None);
    }
    let h = BlockId(l.header);
    let p = BlockId(f.blocks.len());
    let r = BlockId(p.0 + 1);
    let mut enter = Path::new(&header.params, values)?;
    let mut reenter = Path::new(&header.params, values)?;
    let mut join = header.params.clone();
    let mut report = vec![];
    for src in &header.instructions[..end] {
        let mut first = src.clone();
        first.id = InstId(ids.next()?);
        first.args = src.args.iter().map(|&v| enter.value(v)).collect();
        let mut repeat = src.clone();
        repeat.args = src.args.iter().map(|&v| reenter.value(v)).collect();
        if hoist.contains(&src.id) {
            // Both paths charge this *same offset*. The entry path defines the
            // reusable SSA value. The recurring fuel-only step cannot reexecute it.
            report.push(Hoist {
                original: src.id,
                preheader_inst: first.id,
                source_offset: src.offset,
            });
            repeat.operation = None;
            repeat.args.clear();
            repeat.results.clear();
        } else {
            for (k, &(v, ty)) in src.results.iter().enumerate() {
                let a = ValueId(values.next()?);
                let b = ValueId(values.next()?);
                first.results[k] = (a, ty);
                repeat.results[k] = (b, ty);
                enter.names.insert(v, a);
                reenter.names.insert(v, b);
                join.push((v, ty));
            }
        }
        enter.instructions.push(first);
        reenter.instructions.push(repeat);
    }
    let first = enter.finish(h, &join);
    let repeat = reenter.finish(h, &join);
    let header = &mut f.blocks[l.header];
    header.params = join;
    header.instructions.drain(..end);
    for (b, block) in f.blocks.iter_mut().enumerate() {
        redirect(
            &mut block.terminator,
            h,
            if body.contains(&b) { r } else { p },
        );
    }
    if f.entry == h {
        f.entry = p;
    }
    f.blocks.push(first);
    f.blocks.push(repeat);
    Ok(Some(LoopChange {
        function_index: f.function_index,
        header: h,
        preheader: p,
        backedge_prefix: r,
        hoisted: report,
    }))
}
/// Inner loops are optimized first. Only a guaranteed, pure header prefix
/// is eligible. Conditional bodies, reads, writes, calls and traps survive
/// unchanged; eligible dependent operations move in definition order.
pub fn optimize(input: &Function) -> Result<Optimized> {
    verify(input)?;
    let mut f = input.clone();
    let original = tree(&f)?;
    let mut headers = original
        .natural_loops()
        .iter()
        .map(|l| (l.body.len(), l.header))
        .collect::<Vec<_>>();
    headers.sort();
    let mut v = f
        .arguments
        .iter()
        .chain(&f.zeros)
        .map(|&(v, _)| v.0)
        .collect::<BTreeSet<_>>();
    let mut id = BTreeSet::new();
    for b in &f.blocks {
        v.extend(b.params.iter().map(|&(v, _)| v.0));
        for i in &b.instructions {
            id.insert(i.id.0);
            v.extend(i.results.iter().map(|&(v, _)| v.0));
        }
    }
    let (mut values, mut ids) = (Fresh::new(v), Fresh::new(id));
    let mut changes = vec![];
    for (_, header) in headers {
        let t = tree(&f)?;
        if let Some(l) = t.natural_loops().iter().find(|l| l.header == header) {
            let mut candidate = f.clone();
            join_straight_prefix(&mut candidate, l);
            let t = tree(&candidate)?;
            if let Some(l) = t.natural_loops().iter().find(|l| l.header == header) {
                if let Some(change) = transform(&mut candidate, l, &mut values, &mut ids)? {
                    verify(&candidate)?;
                    f = candidate;
                    changes.push(change);
                }
            }
        }
    }
    Ok(Optimized {
        function: f,
        changes,
    })
}
/// Install only reverified optimized graphs in the live Wasm interpreter.
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Vec<LoopChange>)> {
    let mut program = Program::compile(bytes)?;
    let functions = fcmp_ssa_ir::from_wasm(bytes)?;
    if functions.len() != program.functions.len() {
        return Err(bad("function count mismatch"));
    }
    let mut changes = vec![];
    for (dst, src) in program.functions.iter_mut().zip(functions) {
        let result = optimize(&src)?;
        *dst = verify(&result.function)?.lower();
        changes.extend(result.changes);
    }
    Ok((program, changes))
}
