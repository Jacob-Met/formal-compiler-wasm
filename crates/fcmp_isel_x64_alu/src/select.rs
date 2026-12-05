use super::*;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Copy, Debug)]
pub(crate) struct Address {
    pub base: Option<V>,
    pub index: Option<(V, u32)>,
    pub disp: i32,
}
impl Address {
    pub fn inputs(&self) -> impl Iterator<Item = V> {
        self.base.into_iter().chain(self.index.map(|x| x.0))
    }
}
#[derive(Clone, Debug)]
pub(crate) enum Selected {
    Raw,
    Lea(Address),
    Memory(Address),
    Shift(V),
}
pub(crate) struct Cover {
    pub ins: BTreeMap<usize, Selected>,
    pub live: BTreeSet<V>,
}
type Defs<'a> = BTreeMap<V, (&'a Inst, &'a Scalar)>;
fn constant(defs: &Defs, v: V) -> Option<u64> {
    match &defs.get(&v)?.1.immediate {
        Immediate::Bits32(k) => Some(u64::from(*k)),
        Immediate::Bits64(k) => Some(*k),
        _ => None,
    }
}
fn leaf(v: V) -> Address {
    Address {
        base: Some(v),
        index: None,
        disp: 0,
    }
}
fn terms(defs: &Defs, v: V, width: Width, depth: u8, leaves: &mut Vec<(V, u32)>, disp: &mut u64) {
    if depth != 0 {
        if let Some(&(i, s)) = defs.get(&v) {
            if let Some(c) = constant(defs, v) {
                *disp = disp.wrapping_add(c);
                return;
            }
            if let [a, b] = i.args[..] {
                let is32 = width == Width::I32;
                if s.opcode == if is32 { 0x6a } else { 0x7c } {
                    terms(defs, a, width, depth - 1, leaves, disp);
                    terms(defs, b, width, depth - 1, leaves, disp);
                    return;
                }
                if s.opcode == if is32 { 0x74 } else { 0x86 } {
                    if let Some(k) = constant(defs, b) {
                        let sh = k & (u64::from(width.bits()) - 1);
                        if sh <= 3 {
                            leaves.push((a, 1 << sh));
                            return;
                        }
                    }
                }
                if s.opcode == if is32 { 0x6c } else { 0x7e } {
                    for (v, c) in [(a, b), (b, a)] {
                        if let Some(k @ (1 | 2 | 4 | 8)) = constant(defs, c) {
                            leaves.push((v, k as u32));
                            return;
                        }
                    }
                }
            }
        }
    }
    leaves.push((v, 1));
}
fn address(defs: &Defs, v: V, width: Width) -> Option<Address> {
    let mut leaves = vec![];
    let mut disp = 0;
    terms(defs, v, width, 5, &mut leaves, &mut disp);
    let signed = if width == Width::I32 {
        disp as i32
    } else {
        i32::try_from(disp as i64).ok()?
    };
    leaves.sort_by_key(|x| x.1);
    let (base, index) = match leaves.as_slice() {
        [] => (None, None),
        [(v, 1)] => (Some(*v), None),
        [(v, k)] => (None, Some((*v, *k))),
        [(v, 1), (i, s)] => (Some(*v), Some((*i, *s))),
        _ => return None,
    };
    Some(Address {
        base,
        index,
        disp: signed,
    })
}
pub(crate) fn operands(i: &Inst, s: &Selected) -> Vec<V> {
    match s {
        Selected::Lea(a) => a.inputs().collect(),
        Selected::Memory(a) => a.inputs().chain(i.args.iter().skip(1).copied()).collect(),
        Selected::Shift(n) => vec![i.args[0], *n],
        Selected::Raw => i.args.clone(),
    }
}
pub(crate) fn cover(f: &Function) -> Result<Cover> {
    let mut defs = Defs::new();
    for block in &f.blocks {
        for i in &block.instructions {
            if let Some(s) = scalar(f, i)? {
                if let [(v, _)] = i.results[..] {
                    defs.insert(v, (i, s));
                }
            }
        }
    }
    let mut ins = BTreeMap::new();
    let mut pending = Vec::new();
    for block in &f.blocks {
        match &block.terminator {
            Term::Jump(e) => pending.extend(&e.args),
            Term::If {
                condition,
                taken,
                otherwise,
            } => {
                pending.push(*condition);
                pending.extend(&taken.args);
                pending.extend(&otherwise.args);
            }
            Term::Table {
                selector,
                arms,
                default,
            } => {
                pending.push(*selector);
                for e in arms.iter().chain([default]) {
                    pending.extend(&e.args);
                }
            }
            Term::Return(v) => pending.extend(v),
            Term::Trap => {}
        }
        for i in &block.instructions {
            let Some(s) = scalar(f, i)? else { continue };
            let selected = match s.opcode {
                0x6a | 0x6c | 0x74 | 0x7c | 0x7e | 0x86 if i.results.len() == 1 => {
                    let w = width(i.results[0].1)?;
                    address(&defs, i.results[0].0, w)
                        .filter(|a| !a.inputs().any(|v| v == i.results[0].0))
                        .map(Selected::Lea)
                }
                _ => None,
            }
            .or_else(|| {
                if matches!(s.opcode,0x74..=0x78|0x86..=0x8a) {
                    let &(_, rhs) = defs.get(&i.args[1])?;
                    let (mask, and) = if s.opcode < 0x80 {
                        (31, 0x71)
                    } else {
                        (63, 0x83)
                    };
                    if rhs.opcode == and {
                        let (op, _) = defs.get(&i.args[1])?;
                        let [a, b] = op.args[..] else { return None };
                        for (n, c) in [(a, b), (b, a)] {
                            if constant(&defs, c) == Some(mask) {
                                return Some(Selected::Shift(n));
                            }
                        }
                    }
                }
                None
            })
            .unwrap_or_else(|| {
                if matches!(s.opcode, 0x28..=0x3e) {
                    Selected::Memory(
                        address(&defs, i.args[0], Width::I32).unwrap_or_else(|| leaf(i.args[0])),
                    )
                } else {
                    Selected::Raw
                }
            });
            if matches!(s.opcode,0x28..=0x3e|0x6d..=0x70|0x7f..=0x82) {
                pending.extend(operands(i, &selected));
            }
            ins.insert(i.id.0, selected);
        }
    }
    let mut live = BTreeSet::new();
    while let Some(v) = pending.pop() {
        if live.insert(v) {
            if let Some((i, _)) = defs.get(&v) {
                pending.extend(operands(i, &ins[&i.id.0]));
            }
        }
    }
    Ok(Cover { ins, live })
}
