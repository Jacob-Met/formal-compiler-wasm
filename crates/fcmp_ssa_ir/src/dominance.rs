//! Iterative DFS and the Cooper–Harvey–Kennedy immediate-dominator algorithm.
use super::*;
fn postorder(root: usize, g: &[Vec<usize>], seen: &mut [bool], out: &mut Vec<usize>) {
    if seen[root] {
        return;
    }
    seen[root] = true;
    let mut stack = vec![(root, 0)];
    while let Some((v, i)) = stack.last_mut() {
        if let Some(&w) = g[*v].get(*i) {
            *i += 1;
            if !seen[w] {
                seen[w] = true;
                stack.push((w, 0))
            }
        } else {
            out.push(*v);
            stack.pop();
        }
    }
}
pub(super) struct Dominance {
    enter: Vec<usize>,
    exit: Vec<usize>,
}
impl Dominance {
    pub fn build(f: &Function) -> Result<Self> {
        let n = f.blocks.len();
        let root = n;
        let mut succ = vec![vec![]; n + 1];
        let mut pred = vec![vec![]; n + 1];
        for (i, b) in f.blocks.iter().enumerate() {
            for e in b.terminator.edges() {
                let j = e.block.0;
                if j >= n {
                    return Err(bad(format!("block {i} targets absent block {j}")));
                }
                succ[i].push(j);
                pred[j].push(i);
            }
        }
        let mut live = vec![false; n + 1];
        let mut finish = vec![];
        postorder(f.entry.0, &succ, &mut live, &mut finish);
        let mut seen = live.clone();
        finish.clear();
        for i in 0..n {
            postorder(i, &succ, &mut seen, &mut finish)
        }
        // Unreachable source SCCs have no distinguished entry. Admit entry at
        // each member so a cycle alone cannot establish a definition. Dead
        // edges into live code do not alter dominance of executable paths.
        let mut component = vec![usize::MAX; n + 1];
        let mut count = 0;
        let mut seen = live.clone();
        for &v in finish.iter().rev() {
            if !seen[v] {
                let mut members = vec![];
                postorder(v, &pred, &mut seen, &mut members);
                for w in members {
                    component[w] = count
                }
                count += 1;
            }
        }
        let mut source = vec![true; count];
        for i in 0..n {
            if !live[i] {
                for &j in &succ[i] {
                    if !live[j] && component[i] != component[j] {
                        source[component[j]] = false
                    }
                }
            }
        }
        for i in 0..n {
            if !live[i] {
                succ[i].retain(|&j| !live[j])
            } else {
                pred[i].retain(|&p| live[p])
            }
            if i == f.entry.0 || (!live[i] && source[component[i]]) {
                succ[root].push(i);
                pred[i].push(root)
            }
        }
        let mut order = vec![];
        postorder(root, &succ, &mut vec![false; n + 1], &mut order);
        order.reverse();
        let mut rank = vec![0; n + 1];
        for (r, &b) in order.iter().enumerate() {
            rank[b] = r
        }
        let mut dom = vec![usize::MAX; n + 1];
        dom[root] = root;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in order.iter().skip(1) {
                let mut idom = None;
                for &p in &pred[b] {
                    if dom[p] != usize::MAX {
                        let mut a = p;
                        if let Some(mut c) = idom {
                            while a != c {
                                if rank[a] > rank[c] {
                                    a = dom[a]
                                } else {
                                    c = dom[c]
                                }
                            }
                        }
                        idom = Some(a);
                    }
                }
                if let Some(d) = idom {
                    if d != dom[b] {
                        dom[b] = d;
                        changed = true
                    }
                }
            }
        }
        let mut tree = vec![vec![]; n + 1];
        for (b, &d) in dom[..n].iter().enumerate() {
            if d == usize::MAX {
                return Err(bad("incomplete dominator forest"));
            }
            tree[d].push(b)
        }
        let mut enter = vec![0; n + 1];
        let mut exit = vec![0; n + 1];
        let mut clock = 0;
        let mut stack = vec![(root, false)];
        while let Some((b, done)) = stack.pop() {
            if done {
                exit[b] = clock
            } else {
                enter[b] = clock;
                clock += 1;
                stack.push((b, true));
                stack.extend(tree[b].iter().map(|&c| (c, false)));
            }
        }
        Ok(Self { enter, exit })
    }
    pub fn dominates(&self, a: usize, b: usize) -> bool {
        self.enter[a] <= self.enter[b] && self.enter[b] < self.exit[a]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fcmp_abi::SplitMix64;
    #[test]
    fn dominance_agrees_with_independent_vertex_removal_on_random_cyclic_cfgs() {
        let mut rng = SplitMix64::new(8147);
        for n in 2..28 {
            for _ in 0..5 {
                let mut adjacency = vec![vec![]; n];
                let mut blocks = vec![];
                for (i, edges) in adjacency.iter_mut().enumerate() {
                    // A forward chain keeps all vertices reachable. Secondary
                    // edges jump arbitrarily into loops and irreducible regions.
                    if i + 1 < n {
                        edges.push(i + 1)
                    }
                    edges.push(rng.next_u64() as usize % n);
                    edges.push(rng.next_u64() as usize % n);
                    let links: Vec<_> = edges
                        .iter()
                        .map(|&j| JumpTarget {
                            block: BlockId(j),
                            args: vec![],
                        })
                        .collect();
                    blocks.push(Block {
                        params: vec![],
                        instructions: vec![],
                        terminator: Terminator::Table {
                            selector: ValueId(0),
                            arms: links[1..].to_vec(),
                            default: links[0].clone(),
                        },
                    });
                }
                let f = Function {
                    function_index: 0,
                    signature: FuncSig::new(vec![ValType::I32], vec![]),
                    arguments: vec![(ValueId(0), ValType::I32)],
                    zeros: vec![],
                    entry: BlockId(0),
                    blocks,
                    operations: vec![],
                };
                let dom = Dominance::build(&f).unwrap();
                for removed in 0..n {
                    let mut reachable = vec![false; n];
                    let mut todo = vec![0];
                    while let Some(v) = todo.pop() {
                        if v != removed && !reachable[v] {
                            reachable[v] = true;
                            todo.extend(&adjacency[v])
                        }
                    }
                    for (v, &seen) in reachable.iter().enumerate() {
                        assert_eq!(dom.dominates(removed, v), !seen)
                    }
                }
            }
        }
    }
}
