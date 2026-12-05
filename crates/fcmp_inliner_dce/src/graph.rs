use super::{Call, FuncIr, FuncSig, HashMap, Site};
const LIMIT: usize = 1024;
const UNBOUNDED: usize = LIMIT + 1;
pub(super) struct Graph {
    component: Vec<usize>,
    cycle: Vec<bool>,
    prefix: Vec<usize>,
    suffix: Vec<usize>,
}
impl Graph {
    pub(super) fn recursive(&self, node: usize) -> bool {
        self.cycle[self.component[node]]
    }
    pub(super) fn depth_safe(&self, caller: usize, callee: usize) -> bool {
        self.prefix[self.component[caller]] + self.suffix[self.component[callee]] <= LIMIT
    }
}
/// An indirect-call signature hub has zero activation frames. Include all compatible
/// definitions and a conservative host target. Cycles give an unbounded stack
/// prefix and suffix even when a particular set of input values avoids the cycle.
pub(super) fn analyze(funcs: &[FuncIr], sites: &[Site], index: &HashMap<u32, usize>) -> Graph {
    let host = funcs.len();
    let mut edges = vec![Vec::new(); host + 1];
    let mut hubs: HashMap<&FuncSig, usize> = HashMap::new();
    let mut compatible: HashMap<&FuncSig, Vec<usize>> = HashMap::new();
    for (i, f) in funcs.iter().enumerate() {
        compatible.entry(&f.signature).or_default().push(i);
    }
    for (i, f) in funcs.iter().enumerate() {
        for step in f.blocks.iter().flat_map(|b| &b.steps) {
            match &sites[step.offset].call {
                Call::Direct(n) => edges[i].push(index.get(n).copied().unwrap_or(host)),
                Call::Indirect(sig) => {
                    let hub = *hubs.entry(sig).or_insert_with(|| {
                        let mut targets = compatible.remove(sig).unwrap_or_default();
                        targets.push(host);
                        let id = edges.len();
                        edges.push(targets);
                        id
                    });
                    edges[i].push(hub);
                }
                Call::None => {}
            }
        }
        edges[i].sort_unstable();
        edges[i].dedup();
    }
    let n = edges.len();
    let mut reverse = vec![vec![]; n];
    for (i, targets) in edges.iter().enumerate() {
        for &j in targets {
            reverse[j].push(i);
        }
    }
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    for root in 0..n {
        if seen[root] {
            continue;
        }
        let mut stack = vec![(root, 0)];
        seen[root] = true;
        while let Some((i, next)) = stack.last_mut() {
            if let Some(&j) = edges[*i].get(*next) {
                *next += 1;
                if !seen[j] {
                    seen[j] = true;
                    stack.push((j, 0));
                }
            } else {
                order.push(*i);
                stack.pop();
            }
        }
    }
    let mut component = vec![usize::MAX; n];
    let mut weight = Vec::new();
    let mut cycle = Vec::new();
    for &root in order.iter().rev() {
        if component[root] != usize::MAX {
            continue;
        }
        let c = weight.len();
        let mut size = 0;
        let mut real = 0;
        let mut self_loop = false;
        component[root] = c;
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            size += 1;
            real += usize::from(i <= host);
            for &j in &reverse[i] {
                self_loop |= i == j;
                if component[j] == usize::MAX {
                    component[j] = c;
                    stack.push(j);
                }
            }
        }
        cycle.push(size > 1 || self_loop);
        weight.push(if size > 1 || self_loop {
            UNBOUNDED
        } else {
            real
        });
    }
    let mut dag = vec![vec![]; weight.len()];
    for (i, targets) in edges.iter().enumerate() {
        for &j in targets {
            if component[i] != component[j] {
                dag[component[i]].push(component[j]);
            }
        }
    }
    let mut prefix = weight.clone();
    let mut suffix = weight.clone();
    for i in 0..dag.len() {
        for &j in &dag[i] {
            prefix[j] = prefix[j].max((prefix[i] + weight[j]).min(UNBOUNDED));
        }
    }
    for i in (0..dag.len()).rev() {
        for &j in &dag[i] {
            suffix[i] = suffix[i].max((suffix[j] + weight[i]).min(UNBOUNDED));
        }
    }
    Graph {
        component,
        cycle,
        prefix,
        suffix,
    }
}
