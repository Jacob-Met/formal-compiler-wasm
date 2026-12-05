use super::*;
use fcmp_ssa_ir::{Effect, Function, Instruction, JumpTarget, Opcode, Terminator, ValueId};
use std::collections::{BTreeMap as Map, BTreeSet as Set};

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
struct Graph {
    next: Vec<Vec<usize>>,
    prev: Vec<Vec<usize>>,
    order: Vec<usize>,
    back: Set<(usize, usize)>,
}
impl Graph {
    fn new(f: &Function) -> Self {
        let n = f.blocks.len();
        let next: Vec<Vec<usize>> = f
            .blocks
            .iter()
            .map(|b| {
                edges(&b.terminator)
                    .iter()
                    .map(|e| e.block.0)
                    .collect::<Set<_>>()
                    .into_iter()
                    .collect()
            })
            .collect();
        let mut prev = vec![vec![]; n];
        let mut color = vec![0; n];
        let mut order = vec![];
        let mut back = Set::new();
        let mut stack = vec![(f.entry.0, 0)];
        color[f.entry.0] = 1;
        while let Some((b, k)) = stack.last_mut() {
            if let Some(&to) = next[*b].get(*k) {
                *k += 1;
                prev[to].push(*b);
                match color[to] {
                    0 => {
                        color[to] = 1;
                        stack.push((to, 0));
                    }
                    1 => {
                        back.insert((*b, to));
                    }
                    _ => {}
                }
            } else {
                order.push(*b);
                color[*b] = 2;
                stack.pop();
            }
        }
        order.reverse();
        Self {
            next,
            prev,
            order,
            back,
        }
    }
}
#[derive(Copy, Clone, PartialEq, Eq, Ord, PartialOrd)]
enum Origin {
    Constant(u32),
    Variable(ValueId),
}
fn root(m: &Map<ValueId, Origin>, v: ValueId) -> Origin {
    m.get(&v).copied().unwrap_or(Origin::Variable(v))
}
fn origins(f: &Function, body: &[u8], g: &Graph) -> Result<Map<ValueId, Origin>> {
    let mut m = Map::new();
    let mut inputs: Map<ValueId, Vec<ValueId>> = Map::new();
    for &(z, ty) in &f.zeros {
        if ty == fcmp_abi::ValType::I32 {
            m.insert(z, Origin::Constant(0));
        }
    }
    for &b in &g.order {
        for i in &f.blocks[b].instructions {
            if let Some(Opcode::Scalar(op)) =
                i.operation.and_then(|k| f.operation(k)).map(|o| o.opcode())
            {
                if op.opcode == 0x41 {
                    m.insert(
                        i.results[0].0,
                        Origin::Constant(source::constant(body, i.offset)?),
                    );
                }
            }
        }
        for e in edges(&f.blocks[b].terminator) {
            for (&(v, _), &arg) in f.blocks[e.block.0].params.iter().zip(&e.args) {
                inputs.entry(v).or_default().push(arg);
            }
        }
    }
    // Values forwarded by every predecessor of an acyclic join have a
    // common origin. Backedge destinations retain fresh SSA identities:
    // their incoming addresses may change from one iteration to the next.
    for &b in &g.order {
        if g.prev[b].iter().any(|&p| g.back.contains(&(p, b))) {
            continue;
        }
        for &(v, _) in &f.blocks[b].params {
            let Some(args) = inputs.get(&v) else { continue };
            let mut origins = args.iter().map(|&a| root(&m, a));
            if let Some(first) = origins.next() {
                if origins.all(|a| a == first) {
                    m.insert(v, first);
                }
            }
        }
    }
    Ok(m)
}
#[derive(Copy, Clone, PartialEq, Eq, Ord, PartialOrd)]
enum Base {
    Absolute,
    Variable(ValueId),
}
#[derive(Copy, Clone, PartialEq, Eq, Ord, PartialOrd)]
struct Region {
    base: Base,
    lo: u64,
    hi: u64,
}
impl Region {
    fn covers(self, b: Self) -> bool {
        self.base == b.base && self.lo <= b.lo && self.hi >= b.hi
    }
    fn may_overlap(self, b: Self) -> bool {
        self.base != b.base || (self.lo < b.hi && b.lo < self.hi)
    }
}
#[derive(Copy, Clone)]
enum Kind {
    Pure,
    Opaque,
    Load(Region),
    Store(Region, Origin),
}
fn kind(
    f: &Function,
    i: &Instruction,
    body: &[u8],
    m: &Map<ValueId, Origin>,
    opts: &Options,
) -> Result<Kind> {
    if opts.observable.contains(&(f.function_index, i.offset)) {
        return Ok(Kind::Opaque);
    }
    let Some(op) = i.operation.and_then(|k| f.operation(k)) else {
        return Ok(Kind::Pure);
    };
    if let Opcode::Scalar(s) = op.opcode() {
        let w = match s.opcode {
            0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1,
            0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
            0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
            0x29 | 0x2b | 0x37 | 0x39 => 8,
            _ => 0,
        };
        if w != 0 {
            let offset = u64::from(source::offset(body, i.offset, s.opcode)?);
            let (base, lo) = match root(m, i.args[0]) {
                Origin::Constant(c) => (Base::Absolute, u64::from(c) + offset),
                Origin::Variable(v) => (Base::Variable(v), offset),
            };
            let r = Region {
                base,
                lo,
                hi: lo + w,
            };
            return Ok(if s.opcode >= 0x36 {
                Kind::Store(r, root(m, i.args[1]))
            } else {
                Kind::Load(r)
            });
        }
    }
    Ok(if op.effects().contains(Effect::Pure) {
        Kind::Pure
    } else {
        Kind::Opaque
    })
}
#[derive(Default, Clone)]
struct Facts {
    bounds: Map<Base, u64>,
    values: Map<Region, Origin>,
}
impl Facts {
    fn meet(&mut self, other: &Self) {
        self.bounds.retain(|k, v| {
            if let Some(&n) = other.bounds.get(k) {
                *v = (*v).min(n);
                true
            } else {
                false
            }
        });
        self.values.retain(|k, v| other.values.get(k) == Some(v));
    }
}
#[derive(Copy, Clone)]
struct Step {
    kind: Kind,
    safe: bool,
    idempotent: bool,
}
pub(crate) struct Plan {
    pub changes: Vec<Removal>,
    pub bound: Option<u64>,
}
pub(crate) fn plan(f: &Function, body: &[u8], minimum: u64, opts: &Options) -> Result<Plan> {
    let g = Graph::new(f);
    let m = origins(f, body, &g)?;
    let mut blocks = vec![Vec::new(); f.blocks.len()];
    let mut out = vec![Facts::default(); f.blocks.len()];
    let mut universe = Set::new();
    let mut bound = if g.back.is_empty() { Some(0u64) } else { None };
    for &b in &g.order {
        let mut facts = Facts::default();
        if b != f.entry.0 && g.prev[b].iter().all(|&p| !g.back.contains(&(p, b))) {
            if let Some((&first, rest)) = g.prev[b].split_first() {
                facts = out[first].clone();
                for &p in rest {
                    facts.meet(&out[p]);
                }
            }
        }
        for i in &f.blocks[b].instructions {
            // Calls and dynamically metered bulk operations need the baseline
            // fuel path. For a call-free DAG each fixed-cost step runs at most once.
            if let Some(Opcode::Scalar(op)) =
                i.operation.and_then(|k| f.operation(k)).map(|o| o.opcode())
            {
                if matches!(op.opcode, 0x10 | 0x11 | 0xfc) {
                    bound = None;
                }
            }
            bound = bound.and_then(|v| v.checked_add(1));
            let kind = kind(f, i, body, &m, opts)?;
            let mut safe = false;
            let mut idempotent = false;
            match kind {
                Kind::Opaque => facts = Facts::default(),
                Kind::Store(r, _) | Kind::Load(r) => {
                    let guaranteed = if r.base == Base::Absolute { minimum } else { 0 };
                    safe = r.hi <= guaranteed.max(*facts.bounds.get(&r.base).unwrap_or(&0));
                    let end = facts.bounds.entry(r.base).or_default();
                    *end = (*end).max(r.hi);
                    if let Kind::Store(r, value) = kind {
                        idempotent = facts.values.get(&r) == Some(&value);
                        facts.values.retain(|other, _| !r.may_overlap(*other));
                        facts.values.insert(r, value);
                        universe.insert(r);
                    }
                }
                Kind::Pure => {}
            }
            blocks[b].push(Step {
                kind,
                safe,
                idempotent,
            });
        }
        out[b] = facts;
    }
    let mut before: Vec<Set<Region>> = vec![Set::new(); f.blocks.len()];
    let mut changes = vec![];
    for &b in g.order.iter().rev() {
        let mut killed = Set::new();
        if g.next[b].iter().all(|&d| !g.back.contains(&(b, d))) {
            if let Some((&first, rest)) = g.next[b].split_first() {
                killed = before[first].clone();
                for &d in rest {
                    killed.retain(|r| before[d].contains(r));
                }
            }
        }
        for (i, s) in f.blocks[b].instructions.iter().zip(&blocks[b]).rev() {
            match s.kind {
                Kind::Store(r, _) if s.safe => {
                    if killed.contains(&r) && (s.idempotent || bound.is_some()) {
                        changes.push(Removal {
                            function: f.function_index,
                            offset: i.offset,
                            id: i.id,
                            always: s.idempotent,
                        });
                    }
                    killed.extend(universe.iter().filter(|&&q| r.covers(q)).copied());
                }
                Kind::Load(r) if s.safe => killed.retain(|q| !r.may_overlap(*q)),
                Kind::Pure => {}
                _ => killed.clear(),
            }
        }
        before[b] = killed;
    }
    changes.sort_by_key(|r| r.id);
    Ok(Plan { changes, bound })
}
