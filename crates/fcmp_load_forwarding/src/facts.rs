use fcmp_domtree::DominatorTree;
use fcmp_instr_scalar::Immediate;
use fcmp_ir_interp::{FuncIr, Opcode, Operation};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Base {
    Absolute,
    Register(usize),
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Range {
    pub base: Base,
    pub start: u64,
    pub width: u8,
}
impl Range {
    pub fn contains(self, other: Self) -> bool {
        self.base == other.base
            && self.start <= other.start
            && self.start + u64::from(self.width) >= other.start + u64::from(other.width)
    }
    fn may_alias(self, other: Self) -> bool {
        self.base != other.base
            || (self.start < other.start + u64::from(other.width)
                && other.start < self.start + u64::from(self.width))
    }
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Fact {
    pub range: Range,
    pub code: u8,
    pub value: usize,
    pub block: usize,
    pub step: usize,
}
pub(super) type Set = BTreeSet<Fact>;
pub(super) struct Info {
    pub root: Vec<usize>,
    pub defs: Vec<Option<(usize, Option<usize>)>>,
    constants: Vec<Option<u32>>,
}
impl Info {
    pub fn new(ir: &FuncIr, dom: &DominatorTree) -> Self {
        let n = ir.value_types.len();
        let mut constants = vec![None; n];
        let mut defs = vec![None; n];
        for &v in &ir.zeros {
            if ir.value_types[v] == fcmp_abi::ValType::I32 {
                constants[v] = Some(0)
            }
        }
        for (bi, b) in ir.blocks.iter().enumerate() {
            for &v in &b.parameters {
                defs[v] = Some((bi, None))
            }
            for (si, s) in b.steps.iter().enumerate() {
                if let Some(op) = &s.op {
                    for &v in &op.outputs {
                        defs[v] = Some((bi, Some(si)))
                    }
                    if let (Opcode::Scalar(i), [v]) = (&op.opcode, op.outputs.as_slice()) {
                        if let (0x41, Immediate::Bits32(c)) = (i.opcode, &i.immediate) {
                            constants[*v] = Some(*c)
                        }
                    }
                }
            }
        }
        let mut incoming = vec![Vec::new(); ir.blocks.len()];
        for &b in dom.reverse_postorder() {
            for edge in ir.blocks[b].terminator.edges() {
                incoming[edge.target].push(&edge.arguments)
            }
        }
        let mut root: Vec<_> = (0..n).collect();
        // A phi has an invariant defining value only when every reachable incoming
        // arm agrees. Its own loop-carried identity copy introduces no new value.
        loop {
            let mut changed = false;
            for &b in dom.reverse_postorder() {
                if b == ir.entry {
                    continue;
                }
                for (j, &v) in ir.blocks[b].parameters.iter().enumerate() {
                    if root[v] != v {
                        continue;
                    }
                    let mut values = incoming[b].iter().map(|e| root[e[j]]).filter(|&x| x != v);
                    let Some(a) = values.next() else { continue };
                    if values.all(|x| x == a)
                        && defs[a].is_none_or(|(d, _)| d != b && dom.dominates(d, b))
                    {
                        root[v] = a;
                        changed = true
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for i in 0..n {
            let mut v = root[i];
            while v != root[v] {
                v = root[v]
            }
            root[i] = v
        }
        Self {
            root,
            defs,
            constants,
        }
    }
    pub fn access(&self, op: &Operation, b: usize, s: usize) -> Option<Fact> {
        let Opcode::Scalar(i) = &op.opcode else {
            return None;
        };
        let Immediate::Mem(arg) = &i.immediate else {
            return None;
        };
        if arg.mem_idx != 0 {
            return None;
        }
        let width = match i.opcode {
            0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
            0x29 | 0x2b | 0x37 | 0x39 => 8,
            0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1,
            0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
            _ => return None,
        };
        let addr = self.root[*op.inputs.first()?];
        let (base, start) = match self.constants[addr] {
            Some(c) => (Base::Absolute, u64::from(c) + u64::from(arg.offset)),
            None => (Base::Register(addr), u64::from(arg.offset)),
        };
        let value = if i.opcode >= 0x36 {
            self.root[*op.inputs.get(1)?]
        } else {
            *op.outputs.first()?
        };
        Some(Fact {
            range: Range { base, start, width },
            value,
            code: i.opcode,
            block: b,
            step: s,
        })
    }
}
fn forget(set: &mut Set, ids: &[usize]) {
    set.retain(|f| {
        !ids.contains(&f.value) && !matches!(f.range.base,Base::Register(id) if ids.contains(&id))
    })
}
pub(super) fn transfer(set: &mut Set, info: &Info, op: &Operation, b: usize, s: usize) {
    forget(set, &op.outputs);
    if let Some(f) = info.access(op, b, s) {
        if f.code >= 0x36 {
            set.retain(|v| !v.range.may_alias(f.range))
        }
        set.insert(f);
        return;
    }
    // Non-scalar memory writes, calls and bulk memory effects are fences.
    // Conservatively forget provenance at memory.grow and other prefixed effects.
    if match &op.opcode {
        Opcode::Scalar(i) => matches!(i.opcode, 0x10 | 0x11 | 0x40 | 0xfc),
        Opcode::Simd(i) => i.mnemonic().contains("store"),
    } {
        set.clear()
    }
}
pub(super) fn incoming(ir: &FuncIr, info: &Info) -> Vec<Option<Set>> {
    let mut states = vec![None; ir.blocks.len()];
    states[ir.entry] = Some(Set::new());
    let mut queue = VecDeque::from([ir.entry]);
    let mut queued = vec![false; ir.blocks.len()];
    queued[ir.entry] = true;
    while let Some(b) = queue.pop_front() {
        queued[b] = false;
        let mut out = states[b].clone().unwrap_or_default();
        for (s, step) in ir.blocks[b].steps.iter().enumerate() {
            if let Some(op) = &step.op {
                transfer(&mut out, info, op, b, s)
            }
        }
        for edge in ir.blocks[b].terminator.edges() {
            let d = edge.target;
            let mut sent = out.clone();
            forget(&mut sent, &ir.blocks[d].parameters);
            let changed = if let Some(old) = &mut states[d] {
                let len = old.len();
                old.retain(|v| sent.contains(v));
                len != old.len()
            } else {
                states[d] = Some(sent);
                true
            };
            if changed && !queued[d] {
                queued[d] = true;
                queue.push_back(d)
            }
        }
    }
    states
}
