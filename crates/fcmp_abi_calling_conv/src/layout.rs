use super::*;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Area {
    Outgoing,
    Local,
    Incoming,
    Temporary,
    Private,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    Reg(PReg),
    Mem(Area, u32),
}
pub use Place::{Mem, Reg};
pub(crate) fn gp(i: u8) -> PReg {
    PReg {
        class: RegClass::Gpr,
        number: i,
    }
}
pub(crate) fn simd(i: u8) -> PReg {
    PReg {
        class: RegClass::Simd,
        number: i,
    }
}
pub fn context(t: TargetIsa) -> PReg {
    gp(if t == TargetIsa::X86_64Avx2 { 7 } else { 0 })
}
// Both canonical allocators exclude RBP/X29. Hold their logical RDI/X0 here
// so translated ordinary instructions can always use the real context register.
pub(crate) fn body_reg(t: TargetIsa, r: PReg) -> PReg {
    if r == context(t) {
        gp(if t == TargetIsa::X86_64Avx2 { 5 } else { 29 })
    } else {
        r
    }
}
pub(crate) fn align(n: u32, a: u32) -> Result<u32> {
    n.checked_add((a - n % a) % a)
        .ok_or_else(|| bad("frame extent overflow"))
}
fn bank(t: TargetIsa, ret: bool) -> &'static [u8] {
    match (t, ret) {
        (TargetIsa::X86_64Avx2, false) => &[7, 6, 2, 1, 8, 9],
        (TargetIsa::X86_64Avx2, true) => &[0, 2],
        (TargetIsa::AArch64Neon, false) => &[0, 1, 2, 3, 4, 5, 6, 7],
        (TargetIsa::AArch64Neon, true) => &[0, 1],
    }
}
pub(crate) fn positions(
    t: TargetIsa,
    types: &[ValType],
    ret: bool,
    area: Area,
    external: bool,
) -> Result<(Vec<Place>, u32)> {
    let mut regs = bank(t, ret);
    if external && !ret {
        regs = &regs[1..];
    }
    let (mut g, mut v, mut bytes) = (0, 0, 0);
    let mut out = Vec::with_capacity(types.len());
    for &ty in types {
        let reg = if RegClass::of(ty) == RegClass::Gpr {
            let r = regs.get(g).copied().map(gp);
            g += 1;
            r
        } else {
            let r = (v < if ret { 2 } else { 8 }).then(|| simd(v as u8));
            v += 1;
            r
        };
        if let Some(r) = reg {
            out.push(Reg(if external { r } else { body_reg(t, r) }));
        } else {
            let width = (ty.byte_width() as u32).max(8);
            let offset = if external {
                align(bytes, width)?
            } else {
                bytes
            };
            out.push(Mem(area, offset));
            bytes = offset
                .checked_add(if external { width } else { 16 })
                .ok_or_else(|| bad("argument area overflow"))?;
        }
    }
    Ok((out, bytes))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Convention {
    pub parameters: Vec<Place>,
    pub results: Vec<Place>,
    pub stack_bytes: u32,
}
impl Convention {
    /// Caller-visible register and SP-relative stack locations. The reservation
    /// is rounded to 16 bytes and is reused after the callee consumes its inputs.
    pub fn outgoing(t: TargetIsa, sig: &fcmp_abi::FuncSig) -> Result<Self> {
        Self::for_site(t, &sig.params, &sig.results, Area::Outgoing)
    }
    pub(crate) fn for_site(t: TargetIsa, p: &[ValType], r: &[ValType], area: Area) -> Result<Self> {
        let (parameters, a) = positions(t, p, false, area, true)?;
        let (results, b) = positions(t, r, true, area, true)?;
        Ok(Self {
            parameters,
            results,
            stack_bytes: align(a.max(b), 16)?,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer {
    pub from: Place,
    pub to: Place,
    pub ty: ValType,
}
pub(crate) fn emit(t: TargetIsa, m: Transfer, out: &mut Vec<Transfer>) {
    if m.from == m.to {
        return;
    }
    if matches!((m.from, m.to), (Mem(..), Mem(..))) {
        let r = Reg(scratch(t, m.ty));
        out.push(Transfer { to: r, ..m });
        out.push(Transfer { from: r, ..m });
    } else {
        out.push(m);
    }
}
fn scratch(t: TargetIsa, ty: ValType) -> PReg {
    let regs = fcmp_spill_coalesce::Scratch::for_target(t);
    if RegClass::of(ty) == RegClass::Gpr {
        regs.gpr
    } else {
        regs.simd
    }
}
/// Resolve simultaneous assignments through the shared physical move legalizer.
/// Synthetic offsets keep the four independent stack areas disjoint while
/// preserving every overlapping byte range within each area.
pub fn parallel(t: TargetIsa, moves: &[Transfer]) -> Result<(Vec<Transfer>, u32)> {
    use fcmp_spill_coalesce as spill;
    use std::collections::{BTreeMap, BTreeSet};
    let scratch = spill::Scratch::for_target(t);
    let mut sizes = BTreeMap::<Area, u32>::new();
    let mut used = BTreeSet::new();
    let shadow = body_reg(t, context(t));
    for m in moves {
        for p in [m.from, m.to] {
            match p {
                Reg(r) if r.class != RegClass::of(m.ty) || (!r.allocatable(t) && r != shadow) => {
                    return Err(bad("invalid boundary register"))
                }
                Reg(r) => {
                    used.insert(r);
                }
                Mem(Area::Temporary, _) => return Err(bad("temporary is private")),
                Mem(a, i) => {
                    let end = plus(i, m.ty.byte_width() as u32)?;
                    let max = sizes.entry(a).or_default();
                    *max = (*max).max(end);
                }
            }
        }
    }
    // The allocator excludes the optional FP, which our boundary uses as the
    // body register corresponding to RDI/X0. Give it a free GPR identity for
    // dependency analysis, then restore its hardware number in emitted moves.
    let surrogate = if used.contains(&shadow) {
        (0..32)
            .map(gp)
            .find(|r| r.allocatable(t) && *r != scratch.gpr && !used.contains(r))
            .ok_or_else(|| bad("no boundary GPR identity"))?
    } else {
        shadow
    };
    let mut base = BTreeMap::new();
    let mut next = 0;
    for (a, size) in sizes {
        next = align(next, 16)?;
        base.insert(a, next);
        next = plus(next, size)?;
    }
    let mut slots = vec![];
    let mut names = vec![];
    let mut operands = vec![];
    for m in moves {
        let mut encode = |p: Place| -> Result<Location> {
            Ok(match p {
                Reg(r) => Location::Reg(if r == shadow { surrogate } else { r }),
                Mem(a, i) => {
                    let id = fcmp_mach_ir::StackSlotId(slots.len());
                    slots.push(spill::Slot {
                        offset: plus(base[&a], i)?,
                        size: m.ty.byte_width() as u32,
                    });
                    names.push(p);
                    Location::Stack(id)
                }
            })
        };
        operands.push(spill::Move {
            from: encode(m.from)?,
            to: encode(m.to)?,
            ty: m.ty,
        });
    }
    let schedule = spill::resolve(t, &slots, &operands, scratch, &[])?;
    let extra = &schedule.slots[slots.len()..];
    let origin = extra.first().map_or(0, |s| s.offset / 16 * 16);
    let mut temporary = 0;
    for s in extra {
        let off = s.offset - origin;
        names.push(Mem(Area::Temporary, off));
        temporary = temporary.max(plus(off, s.size)?);
    }
    let decode = |l| match l {
        Location::Reg(r) => Reg(if r == surrogate { shadow } else { r }),
        Location::Stack(id) => names[id.0],
    };
    Ok((
        schedule
            .copies
            .iter()
            .map(|m| Transfer {
                from: decode(m.from),
                to: decode(m.to),
                ty: m.ty,
            })
            .collect(),
        temporary,
    ))
}
