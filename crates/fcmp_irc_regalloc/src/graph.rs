use super::*;
pub(super) type Id = usize;
#[derive(Clone, Copy)]
pub(super) struct Node {
    pub class: RegClass,
    pub fixed: Option<PReg>,
    pub home: Option<VReg>,
    pub cost: u64,
}
#[derive(Default)]
pub(super) struct Graph {
    pub nodes: Vec<Node>,
    pub adjacent: Vec<BTreeSet<Id>>,
    pub moves: BTreeSet<(Id, Id)>,
}
impl Graph {
    pub fn node(&mut self, n: Node) -> Id {
        let i = self.nodes.len();
        self.nodes.push(n);
        self.adjacent.push(BTreeSet::new());
        i
    }
    pub fn edge(&mut self, a: Id, b: Id) {
        if a != b && self.nodes[a].class == self.nodes[b].class {
            self.adjacent[a].insert(b);
            self.adjacent[b].insert(a);
        }
    }
    pub fn affinity(&mut self, a: Id, b: Id) {
        if a != b && self.nodes[a].class == self.nodes[b].class {
            self.moves.insert((a.min(b), a.max(b)));
        }
    }
}
pub(super) enum Coloring {
    Complete(Vec<PReg>),
    Rewrite(BTreeSet<VReg>),
}
fn root(alias: &[Id], mut n: Id) -> Id {
    while alias[n] != n {
        n = alias[n]
    }
    n
}
struct Round<'a> {
    original: &'a Graph,
    adj: Vec<BTreeSet<Id>>,
    active: BTreeSet<Id>,
    moves: BTreeSet<(Id, Id)>,
    alias: Vec<Id>,
    cost: Vec<u64>,
    homes: Vec<usize>,
    limit: Vec<usize>,
    stack: Vec<Id>,
}
impl<'a> Round<'a> {
    fn new(g: &'a Graph, target: TargetIsa) -> Self {
        let limits = [
            bank(target, RegClass::Gpr).len(),
            bank(target, RegClass::Simd).len(),
        ];
        Self {
            original: g,
            adj: g.adjacent.clone(),
            active: (0..g.nodes.len()).collect(),
            moves: g.moves.clone(),
            alias: (0..g.nodes.len()).collect(),
            cost: g.nodes.iter().map(|n| n.cost).collect(),
            homes: g
                .nodes
                .iter()
                .map(|n| usize::from(n.home.is_some()))
                .collect(),
            limit: g
                .nodes
                .iter()
                .map(|n| limits[usize::from(n.class == RegClass::Simd)])
                .collect(),
            stack: vec![],
        }
    }
    fn fixed(&self, n: Id) -> bool {
        self.original.nodes[n].fixed.is_some()
    }
    fn neighbors(&self, n: Id) -> impl Iterator<Item = Id> + '_ {
        self.adj[n].intersection(&self.active).copied()
    }
    fn degree(&self, n: Id) -> usize {
        self.neighbors(n).count()
    }
    fn high(&self, n: Id) -> bool {
        self.fixed(n) || self.degree(n) >= self.limit[n]
    }
    fn safe(&self, u: Id, v: Id) -> bool {
        if self.fixed(u) {
            // George: every significant nonprecolored neighbor of v must
            // already conflict with the destination physical color.
            self.neighbors(v)
                .all(|t| self.fixed(t) || !self.high(t) || self.adj[u].contains(&t))
        } else {
            // Briggs: the union has fewer than K distinct significant neighbors.
            self.adj[u]
                .union(&self.adj[v])
                .filter(|&&t| self.active.contains(&t) && self.high(t))
                .count()
                < self.limit[u]
        }
    }
    fn merge(&mut self, u: Id, v: Id) {
        self.active.remove(&v);
        self.alias[v] = u;
        self.cost[u] = self.cost[u].saturating_add(self.cost[v]);
        self.homes[u] += self.homes[v];
        for t in std::mem::take(&mut self.adj[v]) {
            self.adj[t].remove(&v);
            if t != u {
                self.adj[t].insert(u);
                self.adj[u].insert(t);
            }
        }
        self.moves = std::mem::take(&mut self.moves)
            .into_iter()
            .filter_map(|(a, b)| {
                let a = if a == v { u } else { a };
                let b = if b == v { u } else { b };
                (a != b).then_some((a.min(b), a.max(b)))
            })
            .collect();
    }
    fn run(&mut self, stats: &mut Statistics) {
        loop {
            let related: BTreeSet<_> = self.moves.iter().flat_map(|&(a, b)| [a, b]).collect();
            let low: Vec<_> = self
                .active
                .iter()
                .copied()
                .filter(|&i| !self.high(i))
                .collect();
            if let Some(&n) = low.iter().find(|n| !related.contains(n)) {
                self.active.remove(&n);
                self.stack.push(n);
                continue;
            }
            let mut changed = false;
            for &(a, b) in &self.moves {
                let (u, v) = if self.fixed(b) { (b, a) } else { (a, b) };
                if self.fixed(v) || self.adj[u].contains(&v) {
                    self.moves.remove(&(a, b));
                    changed = true;
                    break;
                }
                if self.safe(u, v) {
                    if self.fixed(u) {
                        stats.george_merges += 1
                    } else {
                        stats.briggs_merges += 1
                    }
                    self.merge(u, v);
                    changed = true;
                    break;
                }
            }
            if changed {
                continue;
            }
            if let Some(&n) = low.first() {
                self.moves.retain(|&(a, b)| a != n && b != n);
                stats.freezes += 1;
                continue;
            }
            let Some(n) = self
                .active
                .iter()
                .copied()
                .filter(|&n| !self.fixed(n))
                .min_by(|&a, &b| {
                    // Prefer spillable ranges over instruction-local operands.
                    (self.homes[a] == 0)
                        .cmp(&(self.homes[b] == 0))
                        .then_with(|| {
                            (u128::from(self.cost[a]) * self.degree(b).max(1) as u128)
                                .cmp(&(u128::from(self.cost[b]) * self.degree(a).max(1) as u128))
                        })
                        .then(a.cmp(&b))
                })
            else {
                break;
            };
            self.moves.retain(|&(a, b)| a != n && b != n);
            self.active.remove(&n);
            self.stack.push(n);
            stats.optimistic_removals += 1;
        }
    }
}
pub(super) fn color(g: &Graph, target: TargetIsa, stats: &mut Statistics) -> Result<Coloring> {
    let mut r = Round::new(g, target);
    r.run(stats);
    let mut colors: Vec<_> = g.nodes.iter().map(|n| n.fixed).collect();
    let mut failed = BTreeSet::new();
    for &n in r.stack.iter().rev() {
        let used: BTreeSet<_> = r.adj[n]
            .iter()
            .filter_map(|&t| colors[root(&r.alias, t)])
            .collect();
        colors[n] = bank(target, g.nodes[n].class)
            .into_iter()
            .find(|c| !used.contains(c));
        if colors[n].is_none() {
            failed.insert(n);
        }
    }
    if failed.is_empty() {
        return (0..g.nodes.len())
            .map(|n| colors[root(&r.alias, n)].ok_or_else(|| bad("missing color")))
            .collect::<Result<_>>()
            .map(Coloring::Complete);
    }
    let mut rewrite = BTreeSet::new();
    for n in failed {
        let own: Vec<_> = g
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.home.filter(|_| root(&r.alias, i) == n))
            .collect();
        if !own.is_empty() {
            rewrite.extend(own);
            continue;
        }
        // A short instruction range failed: evict its cheapest interfering home
        // and rebuild, breaking any former coalescing with that home.
        let h = g
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, v)| {
                let repr = root(&r.alias, i);
                v.home
                    .filter(|_| r.adj[n].contains(&repr))
                    .map(|h| (v.cost, h))
            })
            .min()
            .ok_or_else(|| bad("operand constraints exceed the register bank"))?;
        rewrite.insert(h.1);
    }
    Ok(Coloring::Rewrite(rewrite))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn virtual_node(g: &mut Graph, v: usize) -> Id {
        g.node(Node {
            class: RegClass::Gpr,
            fixed: None,
            home: Some(VReg(v)),
            cost: 1,
        })
    }
    #[test]
    fn aggressive_briggs_merge_would_destroy_k_colorability() {
        let t = TargetIsa::X86_64Avx2;
        let k = bank(t, RegClass::Gpr).len();
        let mut g = Graph::default();
        let clique: Vec<_> = (0..k).map(|i| virtual_node(&mut g, i)).collect();
        for i in 0..k {
            for j in 0..i {
                g.edge(clique[i], clique[j]);
            }
        }
        let u = virtual_node(&mut g, k);
        let v = virtual_node(&mut g, k + 1);
        for j in 0..k {
            if j != 0 {
                g.edge(u, clique[j])
            }
            if j != 1 {
                g.edge(v, clique[j])
            }
        }
        g.affinity(u, v);
        let mut stats = Statistics::default();
        let Coloring::Complete(colors) = color(&g, t, &mut stats).unwrap() else {
            panic!("unnecessary spill")
        };
        assert_ne!(colors[u], colors[v]);
        assert_eq!(stats.briggs_merges, 0);
        assert!(stats.freezes > 0);
        assert_eq!(colors[u], colors[clique[0]]);
        assert_eq!(colors[v], colors[clique[1]]);
    }
    #[test]
    fn george_blocks_a_high_degree_neighbor_that_needs_the_fixed_color() {
        let t = TargetIsa::AArch64Neon;
        let mut g = Graph::default();
        let physical: Vec<_> = bank(t, RegClass::Gpr)
            .into_iter()
            .map(|r| {
                g.node(Node {
                    class: r.class,
                    fixed: Some(r),
                    home: None,
                    cost: 0,
                })
            })
            .collect();
        let u = virtual_node(&mut g, 0);
        let v = virtual_node(&mut g, 1);
        for (j, &r) in physical.iter().enumerate() {
            if j != 0 {
                g.edge(u, r)
            }
            if j > 1 {
                g.edge(v, r)
            }
        }
        g.edge(u, v);
        g.affinity(v, physical[0]);
        let mut stats = Statistics::default();
        let Coloring::Complete(c) = color(&g, t, &mut stats).unwrap() else {
            panic!("unnecessary spill")
        };
        assert_eq!(c[u], c[physical[0]]);
        assert_eq!(c[v], c[physical[1]]);
        assert_eq!(stats.george_merges, 0);
        assert!(stats.freezes > 0);
    }
}
