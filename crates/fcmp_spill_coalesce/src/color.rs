use super::*;
use fcmp_mach_ir::{MachTerm, OperandPos, Role};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Debug)]
pub struct Frame {
    /// Fixed ABI slots first, then distinct (offset,size) spill extents.
    pub slots: Vec<Slot>,
    pub homes: BTreeMap<VReg, StackSlotId>,
    pub abi_bytes: u32,
    pub used_bytes: u32,
    pub frame_bytes: u32,
    /// True if the high-water mark is proven minimal for the constructed graph.
    pub optimal: bool,
}
type Set = BTreeSet<usize>;
fn link(g: &mut [Set], a: usize, b: usize) {
    if a != b {
        g[a].insert(b);
        g[b].insert(a);
    }
}
fn successors(t: &MachTerm) -> Vec<usize> {
    match t {
        MachTerm::If {
            taken, otherwise, ..
        } => vec![taken.target.0, otherwise.target.0],
        MachTerm::Table { arms, default, .. } => {
            arms.iter().chain([default]).map(|e| e.target.0).collect()
        }
        MachTerm::Jump(e) => vec![e.target.0],
        _ => vec![],
    }
}
fn interference(f: &MachFunc, ids: &BTreeMap<VReg, usize>) -> Vec<Set> {
    let count = f.blocks.len();
    let mut uses = vec![Set::new(); count];
    let mut defs = uses.clone();
    let mut succ = vec![vec![]; count];
    let mut pred = vec![vec![]; count];
    for (b, block) in f.blocks.iter().enumerate() {
        defs[b].extend(block.params.iter().filter_map(|v| ids.get(v).copied()));
        for ins in &block.insts {
            for op in &ins.operands {
                if let Some(&v) = ids.get(&op.value) {
                    match op.role {
                        Role::Use => {
                            if !defs[b].contains(&v) {
                                uses[b].insert(v);
                            }
                        }
                        Role::Def => {
                            defs[b].insert(v);
                        }
                    }
                }
            }
        }
        block.term.visit_uses(|v| {
            if let Some(&i) = ids.get(&v) {
                if !defs[b].contains(&i) {
                    uses[b].insert(i);
                }
            }
        });
        succ[b] = successors(&block.term);
        succ[b].sort_unstable();
        succ[b].dedup();
        for &k in &succ[b] {
            pred[k].push(b);
        }
    }
    let mut live_in = vec![Set::new(); count];
    let mut live_out = live_in.clone();
    let mut queue: VecDeque<_> = (0..count).rev().collect();
    let mut queued = vec![true; count];
    while let Some(b) = queue.pop_front() {
        queued[b] = false;
        let out: Set = succ[b]
            .iter()
            .flat_map(|&k| live_in[k].iter().copied())
            .collect();
        let mut input = uses[b].clone();
        input.extend(out.difference(&defs[b]).copied());
        live_out[b] = out;
        if input != live_in[b] {
            live_in[b] = input;
            for &k in &pred[b] {
                if !queued[k] {
                    queued[k] = true;
                    queue.push_back(k);
                }
            }
        }
    }
    let mut g = vec![Set::new(); ids.len()];
    // A dying input can share a result's home. Simultaneous definitions
    // and writes of dead results must still preserve live homes.
    let mut bind = |defs: &[usize], live: &mut Set| {
        for &d in defs {
            for &v in live.iter().chain(defs) {
                link(&mut g, d, v);
            }
        }
        for d in defs {
            live.remove(d);
        }
    };
    for (i, block) in f.blocks.iter().enumerate() {
        let mut live = live_out[i].clone();
        block.term.visit_uses(|v| {
            if let Some(&k) = ids.get(&v) {
                live.insert(k);
            }
        });
        for ins in block.insts.iter().rev() {
            let defined: Vec<_> = ins
                .operands
                .iter()
                .filter(|o| o.role == Role::Def)
                .filter_map(|o| ids.get(&o.value).copied())
                .collect();
            bind(&defined, &mut live);
            live.extend(
                ins.operands
                    .iter()
                    .filter(|o| o.role == Role::Use)
                    .filter_map(|o| ids.get(&o.value).copied()),
            );
        }
        let params: Vec<_> = block
            .params
            .iter()
            .filter_map(|v| ids.get(v).copied())
            .collect();
        bind(&params, &mut live);
        if i == f.entry.0 {
            let inputs: Vec<_> = f
                .arguments()
                .chain(f.zero_locals())
                .filter_map(|v| ids.get(&v).copied())
                .collect();
            bind(&inputs, &mut live);
        }
    }
    g
}
fn stack_count(tys: &[ValType], target: TargetIsa, returns: bool) -> usize {
    let g = tys
        .iter()
        .filter(|&&t| RegClass::of(t) == RegClass::Gpr)
        .count();
    let g_limit = if returns {
        2
    } else if target == TargetIsa::X86_64Avx2 {
        6
    } else {
        8
    };
    g.saturating_sub(g_limit) + (tys.len() - g).saturating_sub(if returns { 2 } else { 8 })
}
fn abi_slots(f: &MachFunc) -> Result<usize> {
    let mut count = stack_count(&f.signature().params, f.target, false).max(stack_count(
        &f.signature().results,
        f.target,
        true,
    ));
    for op in f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .flat_map(|i| &i.operands)
    {
        if let OperandPos::FixedStack(s) = op.pos {
            count = count.max(s.0.checked_add(1).ok_or_else(|| bad("ABI slot overflow"))?);
        }
    }
    Ok(count)
}
fn fits(v: usize, at: usize, starts: &[Option<usize>], g: &[Set], width: &[usize]) -> bool {
    g[v].iter()
        .all(|&n| starts[n].is_none_or(|p| at + width[v] <= p || p + width[n] <= at))
}
fn positions(g: &[Set], w: &[usize]) -> (Vec<usize>, usize, bool) {
    let mut order: Vec<_> = (0..g.len()).collect();
    order.sort_by_key(|&i| (std::cmp::Reverse(g[i].len()), std::cmp::Reverse(w[i]), i));
    let mut starts = vec![None; g.len()];
    let mut high = 0;
    for &v in &order {
        let mut occupied = vec![false; high + 2 * w[v]];
        for &j in &g[v] {
            if let Some(at) = starts[j] {
                occupied[at..at + w[j]].fill(true);
            }
        }
        let mut at = 0;
        while occupied[at..at + w[v]].iter().any(|b| *b) {
            at += w[v];
        }
        starts[v] = Some(at);
        high = high.max(at + w[v]);
    }
    let mut best: Vec<_> = starts.iter().map(|a| a.unwrap_or(0)).collect();
    let mut clique = vec![];
    for &v in &order {
        if clique.iter().all(|q| g[v].contains(q)) {
            clique.push(v);
        }
    }
    let lower = clique
        .iter()
        .map(|&v| w[v])
        .sum::<usize>()
        .max(w.iter().copied().max().unwrap_or(0));
    if high == lower {
        return (best, high, true);
    }
    if g.len() > 18 {
        return (best, high, false);
    }
    // Prove small instances against every smaller aligned high-water mark.
    fn search(
        depth: usize,
        cap: usize,
        fuel: &mut usize,
        ord: &[usize],
        g: &[Set],
        w: &[usize],
        x: &mut [Option<usize>],
    ) -> bool {
        if depth == ord.len() {
            return true;
        }
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let v = ord[depth];
        if cap < w[v] {
            return false;
        }
        for at in (0..=cap - w[v]).step_by(w[v]) {
            if fits(v, at, x, g, w) {
                x[v] = Some(at);
                if search(depth + 1, cap, fuel, ord, g, w, x) {
                    return true;
                }
                x[v] = None;
            }
            if *fuel == 0 {
                break;
            }
        }
        false
    }
    let mut fuel = 50000;
    let mut optimal = true;
    for cap in lower..high {
        starts.fill(None);
        if search(0, cap, &mut fuel, &order, g, w, &mut starts) {
            best = starts.iter().map(|a| a.unwrap()).collect();
            high = cap;
            break;
        }
        if fuel == 0 {
            optimal = false;
            break;
        }
    }
    (best, high, optimal)
}
pub fn pack(f: &MachFunc, spills: &[VReg]) -> Result<Frame> {
    f.verify()?;
    let values: BTreeSet<_> = spills.iter().copied().collect();
    if values.len() != spills.len() {
        return Err(bad("duplicate spill value"));
    }
    let ids: BTreeMap<_, _> = values
        .iter()
        .copied()
        .enumerate()
        .map(|(i, v)| (v, i))
        .collect();
    let widths: Vec<_> = values
        .iter()
        .map(|v| {
            f.types
                .get(v)
                .map(|&t| if t == ValType::V128 { 2 } else { 1 })
                .ok_or_else(|| bad("unknown spill value"))
        })
        .collect::<Result<_>>()?;
    let g = interference(f, &ids);
    let (starts, high, optimal) = positions(&g, &widths);
    let abi = abi_slots(f)?;
    let bytes = |n: usize| {
        u32::try_from(n.checked_mul(8).ok_or_else(|| bad("frame too large"))?)
            .map_err(|_| bad("frame too large"))
    };
    let abi_bytes = bytes(
        abi.checked_mul(2)
            .ok_or_else(|| bad("ABI area too large"))?,
    )?;
    let used_bytes = abi_bytes
        .checked_add(bytes(high)?)
        .ok_or_else(|| bad("frame too large"))?;
    let mut slots = (0..abi)
        .map(|i| Slot {
            offset: 16 * i as u32,
            size: 16,
        })
        .collect::<Vec<_>>();
    let mut homes = BTreeMap::new();
    let mut physical = BTreeMap::new();
    for (&v, &i) in &ids {
        let key = (abi_bytes + bytes(starts[i])?, bytes(widths[i])?);
        let id = *physical.entry(key).or_insert_with(|| {
            let id = StackSlotId(slots.len());
            slots.push(Slot {
                offset: key.0,
                size: key.1,
            });
            id
        });
        homes.insert(v, id);
    }
    Ok(Frame {
        slots,
        homes,
        abi_bytes,
        used_bytes,
        frame_bytes: align(used_bytes, 16)?,
        optimal,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use fcmp_abi::SplitMix64;
    // Enumerate starts in natural vertex order, checking all previously placed
    // pairs directly. No ordering, bounds or fit predicate from the colorer.
    fn possible(v: usize, cap: usize, g: &[Set], w: &[usize], at: &mut Vec<usize>) -> bool {
        if v == w.len() {
            return true;
        }
        for start in 0..cap {
            if start % w[v] != 0 || start + w[v] > cap {
                continue;
            }
            if at
                .iter()
                .enumerate()
                .any(|(j, &a)| g[v].contains(&j) && a < start + w[v] && start < a + w[j])
            {
                continue;
            }
            at.push(start);
            if possible(v + 1, cap, g, w, at) {
                return true;
            }
            at.pop();
        }
        false
    }
    #[test]
    fn bounded_exact_search_matches_independent_small_frame_optimum() {
        let mut rng = SplitMix64::new(0x563811);
        for n in 1..=7 {
            for _ in 0..40 {
                let widths = (0..n)
                    .map(|_| 1 + (rng.next_u64() % 3 == 0) as usize)
                    .collect::<Vec<_>>();
                let mut g = vec![Set::new(); n];
                for i in 0..n {
                    for j in 0..i {
                        if rng.next_u64() & 1 != 0 {
                            link(&mut g, i, j);
                        }
                    }
                }
                let (starts, high, proved) = positions(&g, &widths);
                let optimum = (1..=high)
                    .find(|&c| possible(0, c, &g, &widths, &mut vec![]))
                    .unwrap();
                assert!(proved);
                assert_eq!(high, optimum);
                for i in 0..n {
                    assert_eq!(starts[i] % widths[i], 0);
                    for &j in &g[i] {
                        assert!(
                            starts[i] + widths[i] <= starts[j]
                                || starts[j] + widths[j] <= starts[i]
                        );
                    }
                }
            }
        }
    }
}
