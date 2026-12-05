use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Move {
    pub from: Location,
    pub to: Location,
    pub ty: ValType,
}
#[derive(Clone, Copy, Debug)]
pub struct Scratch {
    pub gpr: PReg,
    pub simd: PReg,
}
impl Scratch {
    pub fn for_target(t: TargetIsa) -> Self {
        let (g, v) = match t {
            TargetIsa::X86_64Avx2 => (11, 15),
            TargetIsa::AArch64Neon => (17, 31),
        };
        Self {
            gpr: PReg {
                class: RegClass::Gpr,
                number: g,
            },
            simd: PReg {
                class: RegClass::Simd,
                number: v,
            },
        }
    }
    fn get(self, ty: ValType) -> PReg {
        if RegClass::of(ty) == RegClass::Gpr {
            self.gpr
        } else {
            self.simd
        }
    }
}
#[derive(Clone, Debug)]
pub struct Schedule {
    pub copies: Vec<Move>,
    /// Original slots followed by any emergency slots required to park scratch.
    pub slots: Vec<Slot>,
    pub frame_bytes: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Reg(PReg),
    StackWord(u32),
}
fn atoms(target: TargetIsa, slots: &[Slot], loc: Location, ty: ValType) -> Result<Vec<Atom>> {
    match loc {
        Location::Reg(r) if r.allocatable(target) && r.class == RegClass::of(ty) => {
            Ok(vec![Atom::Reg(r)])
        }
        Location::Reg(_) => Err(bad("invalid physical operand register")),
        Location::Stack(s) => {
            let slot = slots.get(s.0).ok_or_else(|| bad("unknown stack slot"))?;
            let bytes = ty.byte_width() as u32;
            if slot.size < bytes || slot.offset % bytes != 0 {
                return Err(bad("misaligned or short move operand"));
            }
            Ok((0..bytes / 4)
                .map(|i| Atom::StackWord(slot.offset / 4 + i))
                .collect())
        }
    }
}
struct Work {
    pending: Vec<Move>,
    // Retiring a read releases every writer blocked on its old bits.
    waiting: Vec<Vec<usize>>,
    blockers: Vec<usize>,
    ready: VecDeque<usize>,
    owner: [Option<usize>; 2],
    parked: Vec<Option<StackSlotId>>,
    free: [Vec<StackSlotId>; 2],
    scratch: Scratch,
    out: Schedule,
}
fn bank(t: ValType) -> usize {
    usize::from(RegClass::of(t) == RegClass::Simd)
}
impl Work {
    fn retire(&mut self, i: usize) {
        for w in self.waiting[i].drain(..) {
            self.blockers[w] -= 1;
            if self.blockers[w] == 0 {
                self.ready.push_back(w);
            }
        }
    }
    fn park(&mut self, b: usize) -> Result<()> {
        let Some(i) = self.owner[b].take() else {
            return Ok(());
        };
        let m = self.pending[i];
        let size = if m.ty == ValType::V128 { 16 } else { 8 };
        let class = usize::from(size == 16);
        let id = if let Some(id) = self.free[class].pop() {
            id
        } else {
            let offset = align(self.out.frame_bytes, size)?;
            self.out.frame_bytes = offset
                .checked_add(size)
                .ok_or_else(|| bad("emergency spill overflow"))?;
            let id = StackSlotId(self.out.slots.len());
            self.out.slots.push(Slot { offset, size });
            id
        };
        self.out.copies.push(Move {
            from: m.from,
            to: Location::Stack(id),
            ty: m.ty,
        });
        self.pending[i].from = Location::Stack(id);
        self.parked[i] = Some(id);
        Ok(())
    }
    fn emit(&mut self, i: usize) -> Result<()> {
        let m = self.pending[i];
        let b = bank(m.ty);
        if matches!((m.from, m.to), (Location::Stack(_), Location::Stack(_))) {
            self.park(b)?;
            let tmp = Location::Reg(self.scratch.get(m.ty));
            self.out.copies.push(Move { to: tmp, ..m });
            self.out.copies.push(Move { from: tmp, ..m });
        } else {
            self.out.copies.push(m);
        }
        if self.owner[b] == Some(i) {
            self.owner[b] = None;
        }
        if let Some(id) = self.parked[i].take() {
            self.free[usize::from(self.out.slots[id.0].size == 16)].push(id);
        }
        self.retire(i);
        Ok(())
    }
    fn save(&mut self, i: usize) -> Result<()> {
        let m = self.pending[i];
        let b = bank(m.ty);
        self.park(b)?;
        let tmp = Location::Reg(self.scratch.get(m.ty));
        self.out.copies.push(Move { to: tmp, ..m });
        self.pending[i].from = tmp;
        self.owner[b] = Some(i);
        self.retire(i);
        Ok(())
    }
}
/// Resolve one simultaneous assignment. Scratch registers must be reserved for
/// this site. Protected live registers are readable but cannot be overwritten.
/// A lone scratch suffices for register cycles. Memory cycles can require a
/// temporary stack cell when the same scratch must also legalize an x86/Arm
/// memory-to-memory copy. All work uses physical register and byte aliases.
pub fn resolve(
    target: TargetIsa,
    slots: &[Slot],
    moves: &[Move],
    scratch: Scratch,
    protected: &[PReg],
) -> Result<Schedule> {
    let protected: BTreeSet<_> = protected.iter().copied().collect();
    if [scratch.gpr, scratch.simd]
        .iter()
        .any(|r| !r.allocatable(target) || protected.contains(r))
        || scratch.gpr.class != RegClass::Gpr
        || scratch.simd.class != RegClass::Simd
    {
        return Err(bad("scratch unavailable"));
    }
    let mut high = 0;
    for s in slots {
        if s.size == 0 {
            return Err(bad("empty stack slot"));
        }
        high = high.max(
            s.offset
                .checked_add(s.size)
                .ok_or_else(|| bad("frame extent overflow"))?,
        );
    }
    let mut claims = BTreeMap::<Atom, usize>::new();
    let mut unique: Vec<(Move, Vec<Atom>, Vec<Atom>)> = vec![];
    for &m in moves {
        let src = atoms(target, slots, m.from, m.ty)?;
        let dst = atoms(target, slots, m.to, m.ty)?;
        if [m.from, m.to]
            .iter()
            .any(|l| matches!(l,Location::Reg(r) if *r==scratch.gpr||*r==scratch.simd))
        {
            return Err(bad("reserved scratch appears as parallel operand"));
        }
        if let Location::Reg(r) = m.to {
            if protected.contains(&r) && src != dst {
                return Err(bad("overwrites protected live register"));
            }
        }
        if let Some(&prev) = dst.iter().find_map(|k| claims.get(k)) {
            let (old, old_src, old_dst) = &unique[prev];
            if *old_dst == dst && *old_src == src && old.ty == m.ty {
                continue;
            }
            return Err(bad("overlapping parallel destinations"));
        }
        for a in &dst {
            claims.insert(*a, unique.len());
        }
        unique.push((m, src, dst));
    }
    unique.retain(|(_, s, d)| s != d);
    claims.clear();
    for (i, (_, _, dst)) in unique.iter().enumerate() {
        for a in dst {
            claims.insert(*a, i);
        }
    }
    let n = unique.len();
    let mut waiting = vec![vec![]; n];
    let mut blockers = vec![0; n];
    for (reader, (_, src, _)) in unique.iter().enumerate() {
        let mut writers = src
            .iter()
            .filter_map(|a| claims.get(a).copied())
            .collect::<Vec<_>>();
        writers.sort_unstable();
        writers.dedup();
        for w in writers {
            if w != reader {
                waiting[reader].push(w);
                blockers[w] += 1;
            }
        }
    }
    let ready = (0..n).filter(|&i| blockers[i] == 0).collect();
    let mut work = Work {
        pending: unique.into_iter().map(|(m, _, _)| m).collect(),
        waiting,
        blockers,
        ready,
        owner: [None; 2],
        parked: vec![None; n],
        free: Default::default(),
        scratch,
        out: Schedule {
            copies: vec![],
            slots: slots.to_vec(),
            frame_bytes: high,
        },
    };
    let mut done = 0;
    let mut next_cycle = 0;
    while done < n {
        if let Some(i) = work.ready.pop_front() {
            work.emit(i)?;
            done += 1;
        } else {
            while next_cycle < n && work.waiting[next_cycle].is_empty() {
                next_cycle += 1;
            }
            if next_cycle == n {
                return Err(bad("inconsistent parallel-copy dependency graph"));
            }
            work.save(next_cycle)?;
            next_cycle += 1;
        }
    }
    work.out.frame_bytes = align(work.out.frame_bytes, 16)?;
    Ok(work.out)
}

/// Common frame layout for independently executed move groups. Emergency
/// extents from different sites overlay at the same offsets; the frame pays
/// for the maximum demand at any one site, not the sum of all sites.
#[derive(Clone, Debug)]
pub struct SiteSchedules {
    pub slots: Vec<Slot>,
    pub frame_bytes: u32,
    pub copies: Vec<Vec<Move>>,
}
pub fn resolve_sites(
    target: TargetIsa,
    slots: &[Slot],
    groups: &[(&[Move], &[PReg])],
    scratch: Scratch,
) -> Result<SiteSchedules> {
    let empty = resolve(target, slots, &[], scratch, &[])?;
    let mut sites = SiteSchedules {
        slots: empty.slots,
        frame_bytes: empty.frame_bytes,
        copies: vec![],
    };
    let mut physical = BTreeMap::new();
    for &(moves, protected) in groups {
        let schedule = resolve(target, slots, moves, scratch, protected)?;
        sites.frame_bytes = sites.frame_bytes.max(schedule.frame_bytes);
        let remap: Vec<_> = schedule.slots[slots.len()..]
            .iter()
            .map(|s| {
                *physical.entry((s.offset, s.size)).or_insert_with(|| {
                    let id = StackSlotId(sites.slots.len());
                    sites.slots.push(*s);
                    id
                })
            })
            .collect();
        let loc = |l| match l {
            Location::Stack(id) if id.0 >= slots.len() => {
                Location::Stack(remap[id.0 - slots.len()])
            }
            x => x,
        };
        sites.copies.push(
            schedule
                .copies
                .into_iter()
                .map(|m| Move {
                    from: loc(m.from),
                    to: loc(m.to),
                    ty: m.ty,
                })
                .collect(),
        );
    }
    Ok(sites)
}
