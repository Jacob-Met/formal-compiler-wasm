use super::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Slot {
    pub offset: u32,
    pub size: u32,
}
#[derive(Clone, Copy, Debug)]
pub struct Copy {
    pub from: Location,
    pub to: Location,
    pub ty: ValType,
}
#[derive(Default, Clone, Debug)]
pub struct Step {
    pub before: Vec<Copy>,
    pub operands: Vec<Location>,
    pub after: Vec<Copy>,
}
#[derive(Default, Clone, Debug)]
pub struct Block {
    pub parameters: Vec<Location>,
    pub steps: Vec<Step>,
    pub exit_moves: Vec<Copy>,
    pub selector: Option<Location>,
    pub edges: Vec<Vec<Copy>>,
}
#[derive(Default, Clone, Debug)]
pub struct Plan {
    pub slots: Vec<Slot>,
    pub zero_locals: Vec<Location>,
    pub prologue: Vec<Copy>,
    pub blocks: Vec<Block>,
}

pub(super) fn storage(target: TargetIsa, types: &[ValType], returns: bool) -> Vec<Location> {
    let gprs: &[u8] = match (target, returns) {
        (TargetIsa::X86_64Avx2, false) => &[7, 6, 2, 1, 8, 9],
        (TargetIsa::AArch64Neon, false) => &[0, 1, 2, 3, 4, 5, 6, 7],
        (TargetIsa::X86_64Avx2, true) => &[0, 2],
        (TargetIsa::AArch64Neon, true) => &[0, 1],
    };
    let (mut g, mut s, mut overflow) = (0, 0, 0);
    types
        .iter()
        .map(|&ty| {
            let class = RegClass::of(ty);
            let number = match class {
                RegClass::Gpr => {
                    g += 1;
                    gprs.get(g - 1).copied()
                }
                RegClass::Simd => {
                    s += 1;
                    (s <= if returns { 2 } else { 8 }).then_some((s - 1) as u8)
                }
            };
            match number {
                Some(number) => Location::Reg(PReg { class, number }),
                None => {
                    overflow += 1;
                    Location::Stack(StackSlotId(overflow - 1))
                }
            }
        })
        .collect()
}
pub(super) fn scratch(target: TargetIsa, class: RegClass) -> PReg {
    let number = match (target, class) {
        (TargetIsa::X86_64Avx2, RegClass::Gpr) => 11,
        (TargetIsa::X86_64Avx2, RegClass::Simd) => 15,
        (TargetIsa::AArch64Neon, RegClass::Gpr) => 17,
        (TargetIsa::AArch64Neon, RegClass::Simd) => 31,
    };
    PReg { class, number }
}
pub(super) fn registers(target: TargetIsa, class: RegClass) -> impl Iterator<Item = PReg> {
    (0..32)
        .map(move |number| PReg { class, number })
        .filter(move |&r| r.allocatable(target) && r != scratch(target, class))
}
type Key = (u8, usize);
pub(super) fn key(l: Location) -> Key {
    match l {
        Location::Reg(r) => (
            if r.class == RegClass::Gpr { 0 } else { 1 },
            r.number as usize,
        ),
        Location::Stack(s) => (2, s.0),
    }
}
pub(super) struct Frame {
    pub target: TargetIsa,
    pub slots: Vec<Slot>,
    homes: BTreeMap<VReg, Location>,
    cycle: Option<Location>,
}
impl Frame {
    pub fn new(target: TargetIsa) -> Self {
        Self {
            target,
            slots: vec![],
            homes: BTreeMap::new(),
            cycle: None,
        }
    }
    pub fn push(&mut self) -> Result<Location> {
        let i = self.slots.len();
        let offset = u32::try_from(i)
            .ok()
            .and_then(|n| n.checked_mul(16))
            .and_then(|o| o.checked_add(16).map(|_| o))
            .ok_or_else(|| bad("spill frame too large"))?;
        self.slots.push(Slot { offset, size: 16 });
        Ok(Location::Stack(StackSlotId(i)))
    }
    pub fn home(&mut self, v: VReg) -> Result<Location> {
        if let Some(&loc) = self.homes.get(&v) {
            return Ok(loc);
        }
        let loc = self.push()?;
        self.homes.insert(v, loc);
        Ok(loc)
    }
    pub fn emit(&self, out: &mut Vec<Copy>, m: Copy) {
        if m.from == m.to {
            return;
        }
        if matches!((m.from, m.to), (Location::Stack(_), Location::Stack(_))) {
            let tmp = Location::Reg(scratch(self.target, RegClass::of(m.ty)));
            out.push(Copy { to: tmp, ..m });
            out.push(Copy { from: tmp, ..m });
        } else {
            out.push(m)
        }
    }
    // Schedule simultaneous copies by consuming destinations with no unread
    // value. One private slot breaks a cycle; the scratch register stays free
    // for stack-to-stack transfers, even inside memory-only cycles.
    pub fn parallel(&mut self, out: &mut Vec<Copy>, copies: Vec<Copy>) -> Result<()> {
        let mut pending = BTreeMap::new();
        let mut readers: BTreeMap<Key, BTreeSet<Key>> = BTreeMap::new();
        for m in copies.into_iter().filter(|m| m.from != m.to) {
            let dst = key(m.to);
            if let Some(old) = pending.insert(dst, m) {
                if old.from != m.from || old.ty != m.ty {
                    return Err(bad("conflicting parallel destinations"));
                }
            }
            readers.entry(key(m.from)).or_default().insert(dst);
        }
        let mut ready: Vec<_> = pending
            .keys()
            .filter(|d| !readers.contains_key(*d))
            .copied()
            .collect();
        while !pending.is_empty() {
            if let Some(dst) = ready.pop() {
                let m = pending
                    .remove(&dst)
                    .ok_or_else(|| bad("stale copy destination"))?;
                self.emit(out, m);
                let src = key(m.from);
                if let Some(r) = readers.get_mut(&src) {
                    r.remove(&dst);
                    if r.is_empty() {
                        readers.remove(&src);
                        if pending.contains_key(&src) {
                            ready.push(src)
                        }
                    }
                }
            } else {
                let (&dst, m) = pending
                    .first_key_value()
                    .ok_or_else(|| bad("empty cycle"))?;
                let old = m.to;
                let users = readers
                    .remove(&dst)
                    .ok_or_else(|| bad("missing cycle readers"))?;
                let ty = pending[users.first().ok_or_else(|| bad("empty cycle"))?].ty;
                let tmp = match self.cycle {
                    Some(l) => l,
                    None => {
                        let l = self.push()?;
                        self.cycle = Some(l);
                        l
                    }
                };
                self.emit(
                    out,
                    Copy {
                        from: old,
                        to: tmp,
                        ty,
                    },
                );
                for &k in &users {
                    pending
                        .get_mut(&k)
                        .ok_or_else(|| bad("invalid cycle"))?
                        .from = tmp;
                }
                readers.insert(key(tmp), users);
                ready.push(dst);
            }
        }
        Ok(())
    }
}
