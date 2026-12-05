use super::*;
use std::collections::VecDeque;

/// Sparse backward propagation stops at the SSA definition. An edge argument
/// is a use in its predecessor, while the receiving parameter is a definition.
/// This leaves genuine holes on branches that never reach a use.
pub(super) struct Ranges {
    pub incoming: Vec<BTreeMap<VReg, Location>>,
    pub live: Vec<BTreeSet<VReg>>,
    pub outgoing: Vec<BTreeSet<VReg>>,
}
pub(super) fn build(f: &MachFunc, frame: &mut Frame) -> Result<Ranges> {
    let n = f.blocks.len();
    let mut pred = vec![Vec::new(); n];
    let mut origin: BTreeMap<_, _> = f
        .arguments()
        .chain(f.zero_locals())
        .map(|v| (v, f.entry.0))
        .collect();
    for (i, b) in f.blocks.iter().enumerate() {
        for e in edges(&b.term) {
            pred[e.target.0].push(i)
        }
        for &v in &b.params {
            origin.insert(v, i);
        }
        for op in b
            .insts
            .iter()
            .flat_map(|mi| &mi.operands)
            .filter(|o| o.role == Role::Def)
        {
            origin.insert(op.value, i);
        }
    }
    let mut live = vec![BTreeSet::new(); n];
    let mut queue = VecDeque::new();
    for (i, b) in f.blocks.iter().enumerate() {
        let mut use_value = |v: VReg| {
            if origin.get(&v) != Some(&i) && live[i].insert(v) {
                queue.push_back((i, v))
            }
        };
        for op in b
            .insts
            .iter()
            .flat_map(|mi| &mi.operands)
            .filter(|o| o.role == Role::Use)
        {
            use_value(op.value)
        }
        b.term.visit_uses(use_value);
    }
    let mut outgoing = vec![BTreeSet::new(); n];
    while let Some((i, v)) = queue.pop_front() {
        for &p in &pred[i] {
            outgoing[p].insert(v);
            if origin.get(&v) != Some(&p) && live[p].insert(v) {
                queue.push_back((p, v))
            }
        }
    }
    let mut incoming = vec![];
    // Preserve register affinity when an interval returns after a hole. An
    // inactive preference is only a hint and never reserves a register.
    let mut affinity = BTreeMap::new();
    for (i, b) in f.blocks.iter().enumerate() {
        let mut active = BTreeSet::new();
        let mut home = BTreeMap::new();
        let values = live[i].iter().chain(&b.params);
        for &v in values.clone() {
            if let Some(&r) = affinity.get(&v) {
                if active.insert(r) {
                    home.insert(v, Location::Reg(r));
                }
            }
        }
        for &v in values {
            if home.contains_key(&v) {
                continue;
            }
            let l = match registers(f.target, RegClass::of(f.types[&v]))
                .find(|r| !active.contains(r))
            {
                Some(r) => {
                    active.insert(r);
                    affinity.insert(v, r);
                    Location::Reg(r)
                }
                None => frame.home(v)?,
            };
            home.insert(v, l);
        }
        incoming.push(home);
    }
    Ok(Ranges {
        incoming,
        outgoing,
        live,
    })
}
