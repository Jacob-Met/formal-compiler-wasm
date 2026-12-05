use crate::constant::{self as c, L};
use crate::{bad, Result};
use fcmp_abi::WasmVal;
use fcmp_cfg_lifter::{Block, Edge, FuncIr, Step, Terminator};
use fcmp_domtree::DominatorTree;
use std::collections::{BTreeSet, HashMap, VecDeque};
fn edges_mut(t: &mut Terminator) -> Vec<&mut Edge> {
    match t {
        Terminator::Jump(e) => vec![e],
        Terminator::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        Terminator::Table { arms, default, .. } => arms.iter_mut().chain([default]).collect(),
        _ => vec![],
    }
}
fn branch(t: &Terminator, v: &[L]) -> Option<usize> {
    match t {
        Terminator::If { condition, .. } => match v[*condition] {
            L::Const(WasmVal::I32(x)) => Some(usize::from(x == 0)),
            _ => None,
        },
        Terminator::Table { selector, arms, .. } => match v[*selector] {
            L::Const(WasmVal::I32(x)) => Some((x as usize).min(arms.len())),
            _ => None,
        },
        _ => None,
    }
}
fn enqueue(b: usize, q: &mut VecDeque<usize>, queued: &mut [bool]) {
    if !queued[b] {
        queued[b] = true;
        q.push_back(b);
    }
}
fn update(
    values: &mut [L],
    id: usize,
    new: L,
    users: &[BTreeSet<usize>],
    q: &mut VecDeque<usize>,
    queued: &mut [bool],
) {
    let next = c::meet(values[id], new);
    if next != values[id] {
        values[id] = next;
        for &b in &users[id] {
            enqueue(b, q, queued);
        }
    }
}
pub(crate) fn sccp(f: &mut FuncIr) -> Result<(usize, usize, usize)> {
    let mut values = vec![L::Top; f.value_types.len()];
    for &v in &f.arguments {
        values[v] = L::Overdefined;
    }
    for &v in &f.zeros {
        values[v] = c::zero(f.value_types[v]);
    }
    let mut users = vec![BTreeSet::new(); values.len()];
    for (bi, b) in f.blocks.iter().enumerate() {
        for op in b.steps.iter().filter_map(|s| s.op.as_ref()) {
            for &v in &op.inputs {
                users[v].insert(bi);
            }
        }
        for e in b.terminator.edges() {
            for &v in &e.arguments {
                users[v].insert(bi);
            }
        }
        match b.terminator {
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => {
                users[condition].insert(bi);
            }
            _ => {}
        }
    }
    let mut live = vec![false; f.blocks.len()];
    live[f.entry] = true;
    let mut q = VecDeque::new();
    let mut queued = vec![false; f.blocks.len()];
    let mut executable = BTreeSet::new();
    enqueue(f.entry, &mut q, &mut queued);
    while let Some(bi) = q.pop_front() {
        queued[bi] = false;
        if !live[bi] {
            continue;
        }
        let b = &f.blocks[bi];
        for op in b.steps.iter().filter_map(|s| s.op.as_ref()) {
            let value = if op.outputs.len() == 1 {
                c::evaluate(op, &values)
            } else {
                L::Overdefined
            };
            for &v in &op.outputs {
                update(&mut values, v, value, &users, &mut q, &mut queued);
            }
        }
        let chosen = branch(&b.terminator, &values);
        let unknown = match b.terminator {
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => values[condition] == L::Top,
            _ => false,
        };
        for (ordinal, e) in b.terminator.edges().iter().enumerate() {
            if !unknown && chosen.is_none_or(|i| i == ordinal) {
                executable.insert((bi, ordinal));
            }
            if !executable.contains(&(bi, ordinal)) {
                continue;
            }
            if !live[e.target] {
                live[e.target] = true;
                enqueue(e.target, &mut q, &mut queued);
            }
            for (&src, &dst) in e.arguments.iter().zip(&f.blocks[e.target].parameters) {
                let value = values[src];
                update(&mut values, dst, value, &users, &mut q, &mut queued);
            }
        }
    }
    let mut constants = 0;
    let mut branches = 0;
    for b in &mut f.blocks {
        if let Some(i) = branch(&b.terminator, &values) {
            b.terminator = Terminator::Jump(b.terminator.edges()[i].clone());
            branches += 1;
        }
        for s in &mut b.steps {
            if let Some(op) = &mut s.op {
                if op.outputs.len() == 1 && c::total(&op.opcode) && c::literal(&op.opcode).is_none()
                {
                    if let L::Const(v) = values[op.outputs[0]] {
                        if let Some(code) = c::materialize(v) {
                            op.opcode = code;
                            op.inputs.clear();
                            constants += 1;
                        }
                    }
                }
            }
        }
    }
    let count = f.blocks.len();
    critical_rpo(f, false)?;
    Ok((constants, branches, count - f.blocks.len()))
}
fn root(a: &[usize], mut v: usize) -> usize {
    while a[v] != v {
        v = a[v];
    }
    v
}
fn rewrite_term(t: &mut Terminator, a: &[usize]) {
    for e in edges_mut(t) {
        for v in &mut e.arguments {
            *v = root(a, *v);
        }
    }
    match t {
        Terminator::If { condition, .. }
        | Terminator::Table {
            selector: condition,
            ..
        } => *condition = root(a, *condition),
        Terminator::Return(v) => {
            for v in v {
                *v = root(a, *v);
            }
        }
        _ => {}
    }
}
pub(crate) fn gvn(f: &mut FuncIr) -> Result<usize> {
    let tree = DominatorTree::from_function(f)?;
    let mut children = vec![vec![]; f.blocks.len()];
    for &b in tree.reverse_postorder() {
        if let Some(p) = tree.immediate_dominator(b) {
            if p != b {
                children[p].push(b);
            }
        }
    }
    enum Visit {
        Enter(usize),
        Leave(Vec<String>),
    }
    let mut stack = vec![Visit::Enter(f.entry)];
    let mut active: HashMap<String, usize> = HashMap::new();
    let mut aliases: Vec<usize> = (0..f.value_types.len()).collect();
    let mut count = 0;
    while let Some(event) = stack.pop() {
        match event {
            Visit::Leave(keys) => {
                for k in keys {
                    active.remove(&k);
                }
            }
            Visit::Enter(b) => {
                let mut added = vec![];
                for s in &mut f.blocks[b].steps {
                    let Some(op) = &mut s.op else {
                        continue;
                    };
                    for v in &mut op.inputs {
                        *v = root(&aliases, *v);
                    }
                    if op.outputs.len() != 1 || !c::total(&op.opcode) {
                        continue;
                    }
                    let out = op.outputs[0];
                    let key = format!("{:?}:{:?}:{:?}", op.opcode, op.inputs, f.value_types[out]);
                    if let Some(&prior) = active.get(&key) {
                        aliases[out] = root(&aliases, prior);
                        s.op = None;
                        count += 1;
                    } else {
                        active.insert(key.clone(), out);
                        added.push(key);
                    }
                }
                stack.push(Visit::Leave(added));
                for &child in children[b].iter().rev() {
                    stack.push(Visit::Enter(child));
                }
            }
        }
    }
    for b in &mut f.blocks {
        for op in b.steps.iter_mut().filter_map(|s| s.op.as_mut()) {
            for v in &mut op.inputs {
                *v = root(&aliases, *v);
            }
        }
        rewrite_term(&mut b.terminator, &aliases);
    }
    Ok(count)
}
pub(crate) fn licm(f: &mut FuncIr) -> Result<usize> {
    let mut examined = BTreeSet::new();
    let mut moved = 0;
    loop {
        let tree = DominatorTree::from_function(f)?;
        let next = tree
            .natural_loops()
            .iter()
            .filter(|l| !examined.contains(&l.header))
            .min_by_key(|l| (l.body.len(), l.header))
            .cloned();
        let Some(lp) = next else {
            break;
        };
        examined.insert(lp.header);
        let body: BTreeSet<usize> = lp.body.iter().copied().collect();
        if !f.blocks.iter().enumerate().any(|(i, b)| {
            !body.contains(&i) && b.terminator.edges().iter().any(|e| e.target == lp.header)
        }) {
            continue;
        }
        let mut owners = vec![None; f.value_types.len()];
        for &v in f.arguments.iter().chain(&f.zeros) {
            owners[v] = Some(usize::MAX);
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            for &v in &b.parameters {
                owners[v] = Some(bi);
            }
            for op in b.steps.iter().filter_map(|s| s.op.as_ref()) {
                for &v in &op.outputs {
                    owners[v] = Some(bi);
                }
            }
        }
        let mut invariant: Vec<bool> = owners
            .iter()
            .map(|o| match o {
                Some(p) if *p == usize::MAX => true,
                Some(p) => !body.contains(p) && tree.dominates(*p, lp.header),
                _ => false,
            })
            .collect();
        let mut selected = BTreeSet::new();
        let mut order = vec![];
        loop {
            let mut changed = false;
            for &bi in tree.reverse_postorder() {
                if !body.contains(&bi) {
                    continue;
                }
                for (si, s) in f.blocks[bi].steps.iter().enumerate() {
                    let Some(op) = &s.op else {
                        continue;
                    };
                    if selected.contains(&(bi, si))
                        || op.outputs.is_empty()
                        || !c::total(&op.opcode)
                        || !op.inputs.iter().all(|&v| invariant[v])
                    {
                        continue;
                    }
                    selected.insert((bi, si));
                    order.push((bi, si));
                    for &v in &op.outputs {
                        invariant[v] = true;
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if order.is_empty() {
            continue;
        }
        let mut params = vec![];
        for &v in &f.blocks[lp.header].parameters {
            params.push(f.value_types.len());
            f.value_types.push(f.value_types[v]);
        }
        let mut steps = vec![];
        for (bi, si) in order {
            let s = &mut f.blocks[bi].steps[si];
            steps.push(Step {
                offset: s.offset,
                op: s.op.take(),
            });
            moved += 1;
        }
        let pre = f.blocks.len();
        for (bi, b) in f.blocks.iter_mut().enumerate() {
            if !body.contains(&bi) {
                for e in edges_mut(&mut b.terminator) {
                    if e.target == lp.header {
                        e.target = pre;
                    }
                }
            }
        }
        f.blocks.push(Block {
            parameters: params.clone(),
            steps,
            terminator: Terminator::Jump(Edge {
                target: lp.header,
                arguments: params,
            }),
        });
    }
    Ok(moved)
}
/// Split edges with independent forwarding parameters, then retain reachable
/// blocks in deterministic reverse postorder. Parallel edge arguments stay simultaneous.
pub(crate) fn critical_rpo(f: &mut FuncIr, split: bool) -> Result<usize> {
    let mut count = 0;
    if split {
        let n = f.blocks.len();
        let mut pred = vec![0usize; n];
        pred[f.entry] = 1;
        for b in &f.blocks {
            for e in b.terminator.edges() {
                pred[e.target] += 1;
            }
        }
        for bi in 0..n {
            let targets = f.blocks[bi]
                .terminator
                .edges()
                .iter()
                .map(|e| e.target)
                .collect::<Vec<_>>();
            if targets.len() < 2 {
                continue;
            }
            for (ordinal, target) in targets.into_iter().enumerate() {
                if pred[target] < 2 {
                    continue;
                }
                let mut params = vec![];
                for &v in &f.blocks[target].parameters {
                    params.push(f.value_types.len());
                    f.value_types.push(f.value_types[v]);
                }
                let bridge = f.blocks.len();
                f.blocks.push(Block {
                    parameters: params.clone(),
                    steps: vec![],
                    terminator: Terminator::Jump(Edge {
                        target,
                        arguments: params,
                    }),
                });
                edges_mut(&mut f.blocks[bi].terminator)[ordinal].target = bridge;
                count += 1;
            }
        }
    }
    let tree = DominatorTree::from_function(f)?;
    let order = tree.reverse_postorder();
    let mut map = vec![usize::MAX; f.blocks.len()];
    for (new, &old) in order.iter().enumerate() {
        map[old] = new;
    }
    let mut old = std::mem::take(&mut f.blocks)
        .into_iter()
        .map(Some)
        .collect::<Vec<_>>();
    let mut blocks = Vec::with_capacity(order.len());
    for &id in order {
        let mut b = old[id].take().ok_or_else(|| bad("duplicate RPO block"))?;
        for e in edges_mut(&mut b.terminator) {
            if map[e.target] == usize::MAX {
                return Err(bad("reachable edge to removed block"));
            }
            e.target = map[e.target];
        }
        blocks.push(b);
    }
    f.entry = map[f.entry];
    f.blocks = blocks;
    Ok(count)
}
