//! Backward dataflow and physical-register availability on verified machine IR.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, TargetIsa};
use fcmp_domtree::DominatorTree;
use fcmp_mach_ir::{
    BlockId, Edge, Location, MachFunc, MachInst, MachTerm, OperandPos, PReg, RegClass, Role, VReg,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::Range;

type Result<T> = std::result::Result<T, CompileError>;
pub type Values = BTreeSet<VReg>;
fn invalid(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.into())
}

fn edges(term: &MachTerm) -> Vec<&Edge> {
    match term {
        MachTerm::Jump(e) => vec![e],
        MachTerm::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        MachTerm::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
        _ => vec![],
    }
}
fn terminal_uses(term: &MachTerm) -> Vec<VReg> {
    match term {
        MachTerm::If { condition, .. } => [*condition].into(),
        MachTerm::Table { selector, .. } => [*selector].into(),
        MachTerm::Return(values) => values.iter().copied().collect(),
        _ => Vec::new(),
    }
}
/// IN is immediately before incoming block parameter definitions. OUT is the
/// union at the control transfer, including arguments of parallel copies;
/// conditional selectors and return values are uses of the terminator itself.
#[derive(Debug, Clone, Default)]
pub struct BlockLive {
    pub live_in: Values,
    pub live_out: Values,
    pub entry_point: usize,
    pub terminator_point: usize,
    pub steps: Vec<InstructionPoints>,
    pub edges: Vec<EdgePoints>,
    pub loop_depth: usize,
    pub reachable: bool,
}
#[derive(Debug, Clone, Copy)]
pub struct InstructionPoints {
    pub input: usize,
    pub early: usize,
    pub output: usize,
}
#[derive(Debug, Clone)]
pub struct EdgePoints {
    pub target: BlockId,
    pub copies: Vec<(VReg, VReg)>,
    pub read: usize,
    pub write: usize,
}
#[derive(Debug, Clone)]
pub struct Fixed {
    pub value: VReg,
    pub location: Location,
}
/// Occupancy includes transient writes even when the result is never used.
#[derive(Debug, Clone)]
pub struct Point {
    pub occupied: Values,
    pub fixed: Vec<Fixed>,
    /// A tied output requires a local copy if its input remains live.
    pub ties: Vec<(VReg, VReg)>,
    unavailable: BTreeMap<PReg, Values>,
    region: usize,
}
impl Point {
    pub fn conflicts_with_physical(&self, v: VReg, r: PReg) -> bool {
        self.unavailable.get(&r).is_some_and(|s| s.contains(&v))
    }
    fn new(occupied: Values, region: usize) -> Self {
        Self {
            occupied,
            fixed: vec![],
            ties: vec![],
            unavailable: BTreeMap::new(),
            region,
        }
    }
    fn fixed(&mut self, v: VReg, loc: Location) {
        self.fixed.push(Fixed {
            value: v,
            location: loc,
        });
        if let Location::Reg(r) = loc {
            self.unavailable
                .entry(r)
                .or_default()
                .extend(self.occupied.iter().filter(|&&x| x != v));
        }
    }
    fn clobber(&mut self, regs: &[PReg], values: &Values) {
        for &r in regs {
            self.unavailable.entry(r).or_default().extend(values);
        }
    }
}
#[derive(Debug)]
pub struct Interference {
    ids: BTreeMap<VReg, usize>,
    bits: Vec<u64>,
    stride: usize,
    neighbors: BTreeMap<VReg, Values>,
}
impl Interference {
    pub fn interferes(&self, a: VReg, b: VReg) -> bool {
        let (Some(&i), Some(&j)) = (self.ids.get(&a), self.ids.get(&b)) else {
            return false;
        };
        self.bits[i * self.stride + j / 64] & (1u64 << (j % 64)) != 0
    }
    pub fn neighbors(&self, v: VReg) -> Option<&Values> {
        self.neighbors.get(&v)
    }
    fn build(f: &MachFunc, points: &[Point]) -> Result<Self> {
        let ids: BTreeMap<_, _> = f
            .types
            .keys()
            .copied()
            .enumerate()
            .map(|(i, v)| (v, i))
            .collect();
        let stride = ids.len().div_ceil(64);
        let len = ids
            .len()
            .checked_mul(stride)
            .ok_or_else(|| invalid("interference matrix overflow"))?;
        let mut bits = Vec::new();
        bits.try_reserve_exact(len)
            .map_err(|_| invalid("interference matrix capacity"))?;
        bits.resize(len, 0);
        // OR active words into each member row, sharing work across repeated
        // wide cliques. Keep GPR and SIMD interference independent.
        let names: Vec<_> = ids.keys().copied().collect();
        let mut mask = vec![0u64; stride];
        for point in points {
            for class in [RegClass::Gpr, RegClass::Simd] {
                let members: Vec<_> = point
                    .occupied
                    .iter()
                    .filter(|v| RegClass::of(f.types[v]) == class)
                    .map(|v| ids[v])
                    .collect();
                let mut active_words = Vec::new();
                for &member in &members {
                    let word = member / 64;
                    if mask[word] == 0 {
                        active_words.push(word);
                    }
                    mask[word] |= 1 << (member % 64);
                }
                for &member in &members {
                    let row = member * stride;
                    for &word in &active_words {
                        bits[row + word] |= mask[word];
                    }
                    bits[row + member / 64] &= !(1u64 << (member % 64));
                }
                for word in active_words {
                    mask[word] = 0;
                }
            }
        }
        let mut neighbors = BTreeMap::new();
        for (i, &v) in names.iter().enumerate() {
            let mut set = Values::new();
            for (word, &bits) in bits[i * stride..(i + 1) * stride].iter().enumerate() {
                let mut remaining = bits;
                while remaining != 0 {
                    set.insert(names[word * 64 + remaining.trailing_zeros() as usize]);
                    remaining &= remaining - 1;
                }
            }
            neighbors.insert(v, set);
        }
        Ok(Self {
            ids,
            bits,
            stride,
            neighbors,
        })
    }
}
#[derive(Debug)]
pub struct Analysis {
    pub blocks: Vec<BlockLive>,
    pub points: Vec<Point>,
    pub interference: Interference,
    pub spill_cost: BTreeMap<VReg, u64>,
    target: TargetIsa,
    classes: BTreeMap<VReg, RegClass>,
}
impl Analysis {
    /// Half-open ranges include the last read and stop at its next program point.
    /// Alternative edge copies and distinct basic blocks occupy separate regions.
    pub fn intervals(&self, v: VReg) -> Vec<Range<usize>> {
        self.ranges(v, None)
    }
    /// Logical liveness survives calls. A volatile register has a hole at its
    /// clobber phase, so the allocator must save, move or split the value.
    /// Fixed operand demands are recorded separately; an argument may be copied
    /// to multiple fixed locations at a call.
    pub fn register_ranges(&self, v: VReg, r: PReg) -> Vec<Range<usize>> {
        if !r.allocatable(self.target) || self.classes.get(&v) != Some(&r.class) {
            return vec![];
        }
        self.ranges(v, Some(r))
    }
    fn ranges(&self, v: VReg, r: Option<PReg>) -> Vec<Range<usize>> {
        let mut out: Vec<Range<usize>> = vec![];
        let mut last = None;
        for (i, p) in self.points.iter().enumerate() {
            if !p.occupied.contains(&v) || r.is_some_and(|r| p.conflicts_with_physical(v, r)) {
                continue;
            }
            if last == Some(p.region) && out.last().is_some_and(|range| range.end == i) {
                out.last_mut().unwrap().end = i + 1;
            } else {
                out.push(i..i + 1);
            }
            last = Some(p.region);
        }
        out
    }
}
pub fn analyze_module(bytes: &[u8], target: TargetIsa) -> Result<Vec<(MachFunc, Analysis)>> {
    fcmp_mach_ir::from_wasm(bytes, target)?
        .into_iter()
        .map(|f| {
            let a = analyze(&f)?;
            Ok((f, a))
        })
        .collect()
}
/// The machine verifier checks the current CFG, typed operands and target constraints.
pub fn analyze(f: &MachFunc) -> Result<Analysis> {
    f.verify()?;
    let succ: Vec<Vec<_>> = f
        .blocks
        .iter()
        .map(|b| edges(&b.term).iter().map(|e| e.target.0).collect())
        .collect();
    let dom = DominatorTree::from_cfg(f.entry.0, &succ)?;
    let mut pred = vec![vec![]; f.blocks.len()];
    for (b, targets) in succ.iter().enumerate() {
        for &t in targets {
            pred[t].push(b);
        }
    }
    let mut blocks = vec![BlockLive::default(); f.blocks.len()];
    let mut queue: VecDeque<_> = (0..f.blocks.len()).rev().collect();
    let mut queued = vec![true; f.blocks.len()];
    while let Some(b) = queue.pop_front() {
        queued[b] = false;
        let block = &f.blocks[b];
        let mut out = Values::new();
        for edge in edges(&block.term) {
            out.extend(&blocks[edge.target.0].live_in);
            out.extend(&edge.args);
        }
        let mut input = out.clone();
        input.extend(terminal_uses(&block.term));
        for i in block.insts.iter().rev() {
            input = backwards(i, &input).0;
        }
        for v in &block.params {
            input.remove(v);
        }
        blocks[b].live_out = out;
        if input != blocks[b].live_in {
            blocks[b].live_in = input;
            for &p in &pred[b] {
                if !queued[p] {
                    queue.push_back(p);
                    queued[p] = true;
                }
            }
        }
    }
    let mut points = vec![];
    let mut spill_cost = f.types.keys().map(|&v| (v, 0u64)).collect();
    let mut region = 0;
    for b in 0..f.blocks.len() {
        let block = &f.blocks[b];
        let reachable = dom.interval(b).is_some();
        let depth = dom.loop_depth(b);
        let weight = if reachable {
            10u64.saturating_pow(depth.try_into().unwrap_or(u32::MAX))
        } else {
            0
        };
        let mut state = blocks[b].live_out.clone();
        state.extend(terminal_uses(&block.term));
        let mut states = Vec::with_capacity(block.insts.len());
        for i in block.insts.iter().rev() {
            let (before, through) = backwards(i, &state);
            states.push((through, std::mem::replace(&mut state, before)));
        }
        let entry = points.len();
        points.push(Point::new(state, region));
        let mut steps = vec![];
        for (inst, (through, after)) in block.insts.iter().zip(states.into_iter().rev()) {
            steps.push(emit(inst, through, after, &mut points, region));
            for op in &inst.operands {
                count(&mut spill_cost, op.value, weight);
            }
        }
        let term = points.len();
        let mut ends = blocks[b].live_out.clone();
        ends.extend(terminal_uses(&block.term));
        points.push(Point::new(ends, region));
        region += 1;
        for v in terminal_uses(&block.term) {
            count(&mut spill_cost, v, weight);
        }
        let mut transfers = vec![];
        for e in edges(&block.term) {
            let copies = f.edge_copies(e)?;
            let through = &blocks[e.target.0].live_in;
            let mut source = through.clone();
            let mut dest = through.clone();
            for &(src, dst) in &copies {
                source.insert(src);
                dest.insert(dst);
                count(&mut spill_cost, src, weight);
                count(&mut spill_cost, dst, weight);
            }
            let read = points.len();
            points.push(Point::new(source, region));
            points.push(Point::new(dest, region));
            region += 1;
            transfers.push(EdgePoints {
                target: e.target,
                copies,
                read,
                write: read + 1,
            });
        }
        let result = &mut blocks[b];
        result.reachable = reachable;
        result.loop_depth = depth;
        result.entry_point = entry;
        result.steps = steps;
        result.edges = transfers;
        result.terminator_point = term;
    }
    let interference = Interference::build(f, &points)?;
    Ok(Analysis {
        blocks,
        points,
        interference,
        spill_cost,
        target: f.target,
        classes: f
            .types
            .iter()
            .map(|(&v, &t)| (v, RegClass::of(t)))
            .collect(),
    })
}
fn count(cost: &mut BTreeMap<VReg, u64>, v: VReg, w: u64) {
    let c = cost.entry(v).or_default();
    *c = c.saturating_add(w);
}
fn backwards(i: &MachInst, after: &Values) -> (Values, Values) {
    let mut through = after.clone();
    for operand in &i.operands {
        if operand.role == Role::Def {
            through.remove(&operand.value);
        }
    }
    let mut before = through.clone();
    for operand in &i.operands {
        if operand.role == Role::Use {
            before.insert(operand.value);
        }
    }
    (before, through)
}
fn emit(
    inst: &MachInst,
    through: Values,
    after: Values,
    points: &mut Vec<Point>,
    region: usize,
) -> InstructionPoints {
    let mut input = through.clone();
    let mut mid = through.clone();
    let mut output = after;
    let mut early_hazards = through.clone();
    for op in &inst.operands {
        match op.role {
            Role::Use => {
                input.insert(op.value);
                if op.pos == OperandPos::LateUse {
                    mid.insert(op.value);
                    early_hazards.insert(op.value);
                }
            }
            Role::Def => {
                output.insert(op.value);
                if op.pos == OperandPos::EarlyDef {
                    input.insert(op.value);
                    mid.insert(op.value);
                }
            }
        }
    }
    let mut input = Point::new(input, region);
    let mut mid = Point::new(mid, region);
    let mut output = Point::new(output, region);
    mid.clobber(&inst.clobbers.early, &early_hazards);
    output.clobber(&inst.clobbers.late, &through);
    for op in &inst.operands {
        let p = if op.role == Role::Use {
            &mut input
        } else {
            &mut output
        };
        match op.pos {
            OperandPos::FixedReg(r) => p.fixed(op.value, Location::Reg(r)),
            OperandPos::FixedStack(s) => p.fixed(op.value, Location::Stack(s)),
            OperandPos::TiedDefUse(j) => p.ties.push((inst.operands[j].value, op.value)),
            _ => {}
        }
    }
    let n = points.len();
    points.extend([input, mid, output]);
    InstructionPoints {
        input: n,
        early: n + 1,
        output: n + 2,
    }
}
