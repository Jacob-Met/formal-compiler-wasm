use super::*;
use layout::{registers, Frame};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Scan<'a> {
    f: &'a MachFunc,
    // Active intervals have a register. Inactive pieces retain a recoverable
    // stack copy until a later use, including across noncontiguous CFG blocks.
    active: BTreeMap<PReg, VReg>,
    backed: BTreeSet<VReg>,
    uses: BTreeMap<VReg, Vec<usize>>,
    calls: Vec<usize>,
}
impl<'a> Scan<'a> {
    pub fn new(f: &'a MachFunc, b: &MachBlock, outgoing: &BTreeSet<VReg>) -> Self {
        let mut uses: BTreeMap<VReg, Vec<usize>> = BTreeMap::new();
        let mut calls = vec![];
        for (i, mi) in b.insts.iter().enumerate() {
            if mi.clobbers.late.len() > 2 {
                calls.push(i)
            }
            for op in &mi.operands {
                if op.role == Role::Use {
                    uses.entry(op.value).or_default().push(i)
                }
            }
        }
        b.term
            .visit_uses(|v| uses.entry(v).or_default().push(b.insts.len()));
        for &v in outgoing {
            uses.entry(v).or_default().push(b.insts.len());
        }
        Self {
            f,
            active: BTreeMap::new(),
            backed: BTreeSet::new(),
            uses,
            calls,
        }
    }
    fn next(&self, v: VReg, i: usize) -> usize {
        self.uses
            .get(&v)
            .and_then(|xs| xs.get(xs.partition_point(|&p| p <= i)))
            .copied()
            .unwrap_or(usize::MAX)
    }
    fn reg(&self, v: VReg) -> Option<PReg> {
        self.active
            .iter()
            .find_map(|(&r, &w)| (w == v).then_some(r))
    }
    pub fn source(&self, v: VReg, frame: &mut Frame) -> Result<Location> {
        if let Some(r) = self.reg(v) {
            return Ok(Location::Reg(r));
        }
        if self.backed.contains(&v) {
            return frame.home(v);
        }
        Err(bad(format!("interval {v:?} has no source")))
    }
    pub fn bind(&mut self, v: VReg, l: Location) {
        if let Location::Reg(r) = l {
            self.active.insert(r, v);
        } else {
            self.backed.insert(v);
        }
    }
    fn select(&self, op: &Operand, i: usize, blocked: impl Fn(PReg) -> bool) -> Result<PReg> {
        let after_call = self
            .calls
            .get(self.calls.partition_point(|&p| p < i))
            .is_some_and(|&p| {
                self.uses
                    .get(&op.value)
                    .and_then(|xs| xs.last())
                    .is_some_and(|&last| last > p)
            });
        registers(self.f.target, op.class())
            .filter(|&r| !blocked(r))
            .max_by_key(|&r| {
                let owner = self.active.get(&r).copied();
                let next = owner.map_or(usize::MAX, |v| self.next(v, i));
                let saved = match (self.f.target, r.class) {
                    (TargetIsa::X86_64Avx2, RegClass::Gpr) => matches!(r.number, 3 | 12..=15),
                    (TargetIsa::AArch64Neon, RegClass::Gpr) => r.number >= 19,
                    _ => false,
                };
                (
                    owner == Some(op.value),
                    next == usize::MAX,
                    next,
                    saved == after_call,
                    std::cmp::Reverse(r.number),
                )
            })
            .ok_or_else(|| bad("operand constraints exhaust physical register bank"))
    }
    fn operands(&self, mi: &MachInst, i: usize) -> Result<Vec<Location>> {
        let mut locs: Vec<Option<Location>> = mi
            .operands
            .iter()
            .map(|op| match op.pos {
                OperandPos::FixedReg(r) => Some(Location::Reg(r)),
                OperandPos::FixedStack(s) => Some(Location::Stack(s)),
                _ => None,
            })
            .collect();
        // Keep fixed constraints visible to earlier operands. A tie to a live
        // input is handled later as a value-preserving split before destruction.
        for (j, op) in mi.operands.iter().enumerate() {
            if locs[j].is_some() {
                continue;
            }
            if let OperandPos::TiedDefUse(input) = op.pos {
                locs[j] = Some(
                    locs.get(input)
                        .copied()
                        .flatten()
                        .ok_or_else(|| bad("unbound tied input"))?,
                );
                continue;
            }
            let r = self.select(op, i, |r| {
                (op.pos == OperandPos::LateUse && mi.clobbers.early.contains(&r))
                    || mi.operands.iter().zip(&locs).any(|(other, loc)| {
                        *loc == Some(Location::Reg(r))
                            && (other.role == op.role
                                || op.pos == OperandPos::EarlyDef
                                || other.pos == OperandPos::EarlyDef)
                            && (other.value != op.value || other.role != op.role)
                    })
            })?;
            locs[j] = Some(Location::Reg(r));
        }
        locs.into_iter()
            .map(|l| l.ok_or_else(|| bad("unassigned operand")))
            .collect()
    }
    // Fixed stack arguments can be arbitrarily numerous. Check simultaneous
    // uses/defs by physical location in one ordered pass, without rescanning
    // earlier arguments for each fixed ABI operand.
    fn check_phases(&self, mi: &MachInst, locs: &[Location]) -> Result<()> {
        let mut phases: BTreeMap<_, (Option<VReg>, Option<VReg>, bool)> = BTreeMap::new();
        for (op, &loc) in mi.operands.iter().zip(locs) {
            let entry = phases.entry(layout::key(loc)).or_default();
            match op.role {
                Role::Use => {
                    if entry.2 || entry.0.is_some_and(|v| v != op.value) {
                        return Err(bad("overlapping input operands"));
                    }
                    entry.0 = Some(op.value);
                }
                Role::Def => {
                    let early = op.pos == OperandPos::EarlyDef;
                    if entry.1.is_some() || (early && entry.0.is_some()) {
                        return Err(bad("overlapping result operands"));
                    }
                    entry.1 = Some(op.value);
                    entry.2 = early;
                }
            }
        }
        Ok(())
    }
    pub fn step(&mut self, frame: &mut Frame, i: usize, mi: &MachInst) -> Result<Step> {
        let operands = self.operands(mi, i)?;
        self.check_phases(mi, &operands)?;
        let mut writes: BTreeSet<PReg> = mi
            .clobbers
            .early
            .iter()
            .chain(&mi.clobbers.late)
            .copied()
            .collect();
        let mut input_moves = vec![];
        for (op, &to) in mi.operands.iter().zip(&operands) {
            if op.role == Role::Use {
                let from = self.source(op.value, frame)?;
                if from != to {
                    input_moves.push(Copy {
                        from,
                        to,
                        ty: op.ty,
                    });
                    if let Location::Reg(r) = to {
                        writes.insert(r);
                    }
                }
            } else if let Location::Reg(r) = to {
                writes.insert(r);
            }
        }
        let mut before = vec![];
        for &r in &writes {
            if let Some(&v) = self.active.get(&r) {
                if self.next(v, i) != usize::MAX && !self.backed.contains(&v) {
                    let to = frame.home(v)?;
                    frame.emit(
                        &mut before,
                        Copy {
                            from: Location::Reg(r),
                            to,
                            ty: self.f.types[&v],
                        },
                    );
                    self.backed.insert(v);
                }
            }
        }
        frame.parallel(&mut before, input_moves)?;
        for r in writes {
            self.active.remove(&r);
        }
        // Keep a reloaded use resident if its physical bits survived the opcode.
        let defs: BTreeSet<_> = mi
            .operands
            .iter()
            .zip(&operands)
            .filter_map(|(op, l)| match (op.role, l) {
                (Role::Def, Location::Reg(r)) => Some(*r),
                _ => None,
            })
            .collect();
        for (op, &loc) in mi.operands.iter().zip(&operands) {
            if let (Role::Use, Location::Reg(r)) = (op.role, loc) {
                if !defs.contains(&r)
                    && !mi.clobbers.early.contains(&r)
                    && !mi.clobbers.late.contains(&r)
                    && self.reg(op.value).is_none()
                {
                    self.active.insert(r, op.value);
                }
            }
        }
        let mut after = vec![];
        for (op, &loc) in mi.operands.iter().zip(&operands) {
            if op.role == Role::Def {
                self.backed.remove(&op.value);
                if let Location::Reg(r) = loc {
                    self.active.insert(r, op.value);
                } else if self.next(op.value, i) != usize::MAX {
                    let to = frame.home(op.value)?;
                    frame.emit(
                        &mut after,
                        Copy {
                            from: loc,
                            to,
                            ty: op.ty,
                        },
                    );
                    self.backed.insert(op.value);
                }
            }
        }
        Ok(Step {
            before,
            operands,
            after,
        })
    }
}
