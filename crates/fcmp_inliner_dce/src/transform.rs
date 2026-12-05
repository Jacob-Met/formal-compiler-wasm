use super::{bad, Result, Site, Stats};
use fcmp_cfg_lifter::{Block, Edge, FuncIr, Step, Terminator as Term};

fn block_copy(b: &Block) -> Block {
    Block {
        parameters: b.parameters.clone(),
        steps: b.steps.clone(),
        terminator: b.terminator.clone(),
    }
}
pub(super) fn copy(f: &FuncIr) -> FuncIr {
    FuncIr {
        function_index: f.function_index,
        signature: f.signature.clone(),
        value_types: f.value_types.clone(),
        arguments: f.arguments.clone(),
        zeros: f.zeros.clone(),
        entry: f.entry,
        blocks: f.blocks.iter().map(block_copy).collect(),
    }
}
fn for_edges(t: &mut Term, mut visit: impl FnMut(&mut Edge)) {
    match t {
        Term::Jump(e) => visit(e),
        Term::If {
            taken, otherwise, ..
        } => {
            visit(taken);
            visit(otherwise);
        }
        Term::Table { arms, default, .. } => {
            for edge in arms {
                visit(edge);
            }
            visit(default);
        }
        Term::Return(_) | Term::Trap => {}
    }
}

pub(super) fn inline(caller: &mut FuncIr, b: usize, pos: usize, callee: &FuncIr) -> Result<()> {
    let block_base = caller.blocks.len();
    let continuation = block_base
        .checked_add(callee.blocks.len())
        .ok_or_else(|| bad("inline block count overflow"))?;
    let value_base = caller.value_types.len();
    value_base
        .checked_add(callee.value_types.len())
        .ok_or_else(|| bad("inline value count overflow"))?;
    let source = &mut caller.blocks[b];
    let tail = source.steps.split_off(pos + 1);
    let site = source
        .steps
        .pop()
        .ok_or_else(|| bad("missing inline site"))?;
    let op = site.op.ok_or_else(|| bad("missing inline call"))?;
    if op.inputs.len() != callee.arguments.len()
        || op.outputs.len() != callee.signature.results.len()
    {
        return Err(bad("inline call signature mismatch"));
    }
    // Only immutable SSA arguments alias caller registers; mutable Wasm locals
    // have already been lifted to definitions and simultaneous edge copies.
    let mut registers = vec![usize::MAX; callee.value_types.len()];
    for (&parameter, &input) in callee.arguments.iter().zip(&op.inputs) {
        registers[parameter] = input;
    }
    for (slot, &ty) in registers.iter_mut().zip(&callee.value_types) {
        if *slot == usize::MAX {
            *slot = caller.value_types.len();
            caller.value_types.push(ty);
        }
    }
    caller
        .zeros
        .extend(callee.zeros.iter().map(|&v| registers[v]));
    // A direct call debits two fuel units before entering the callee. There is
    // no intervening operation. Insufficient fuel in either tick returns zero.
    for _ in 0..2 {
        source.steps.push(Step {
            offset: site.offset,
            op: None,
        });
    }
    let original_term = std::mem::replace(
        &mut source.terminator,
        Term::Jump(Edge {
            target: block_base + callee.entry,
            arguments: vec![],
        }),
    );
    let remap = |ids: &mut [usize]| {
        for id in ids {
            *id = registers[*id];
        }
    };
    for old in &callee.blocks {
        let mut new = block_copy(old);
        remap(&mut new.parameters);
        for step in &mut new.steps {
            if let Some(op) = &mut step.op {
                remap(&mut op.inputs);
                remap(&mut op.outputs);
            }
        }
        for_edges(&mut new.terminator, |e| {
            e.target += block_base;
            remap(&mut e.arguments);
        });
        match &mut new.terminator {
            Term::Return(v) => {
                let mut arguments = std::mem::take(v);
                remap(&mut arguments);
                new.terminator = Term::Jump(Edge {
                    target: continuation,
                    arguments,
                });
            }
            Term::If { condition, .. } => *condition = registers[*condition],
            Term::Table { selector, .. } => *selector = registers[*selector],
            _ => {}
        }
        caller.blocks.push(new);
    }
    caller.blocks.push(Block {
        parameters: op.outputs,
        steps: tail,
        terminator: original_term,
    });
    Ok(())
}

/// A demanded formal demands the corresponding actual on every incoming edge,
/// including self and duplicate table edges. Cycles without an observable use
/// are swept. Source ticks survive the deletion of pure computations.
pub(super) fn sweep(f: &mut FuncIr, sites: &[Site], stats: &mut Stats) {
    let mut deps = vec![Vec::new(); f.value_types.len()];
    let mut pending = Vec::new();
    for b in &f.blocks {
        for step in &b.steps {
            if let Some(op) = &step.op {
                if !sites[step.offset].pure {
                    pending.extend_from_slice(&op.inputs);
                } else {
                    for &out in &op.outputs {
                        deps[out].extend_from_slice(&op.inputs);
                    }
                }
            }
        }
        match &b.terminator {
            Term::Return(v) => pending.extend_from_slice(v),
            Term::If { condition, .. } => pending.push(*condition),
            Term::Table { selector, .. } => pending.push(*selector),
            _ => {}
        }
        for e in b.terminator.edges() {
            for (&formal, &actual) in f.blocks[e.target].parameters.iter().zip(&e.arguments) {
                deps[formal].push(actual);
            }
        }
    }
    let mut live = vec![false; deps.len()];
    while let Some(v) = pending.pop() {
        if !live[v] {
            live[v] = true;
            pending.extend_from_slice(&deps[v]);
        }
    }
    let masks: Vec<Vec<bool>> = f
        .blocks
        .iter()
        .map(|b| b.parameters.iter().map(|&v| live[v]).collect())
        .collect();
    for b in &mut f.blocks {
        for s in &mut b.steps {
            if let Some(op) = &s.op {
                if sites[s.offset].pure && op.outputs.iter().all(|&v| !live[v]) {
                    s.op = None;
                    stats.dead_operations += 1;
                }
            }
        }
        let before = b.parameters.len();
        b.parameters.retain(|&v| live[v]);
        stats.removed_formals += before - b.parameters.len();
        for_edges(&mut b.terminator, |edge| {
            let mut mask = masks[edge.target].iter();
            edge.arguments.retain(|_| mask.next() == Some(&true));
        });
    }
    f.zeros.retain(|&v| live[v]);
}
