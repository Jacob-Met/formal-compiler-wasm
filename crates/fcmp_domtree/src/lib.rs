//! Dominance and natural-loop analysis over reachable blocks of a validated Wasm CFG.
//! Unreachable blocks have no dominator, frontier or loop membership, including
//! reflexive dominance. Numbers supplied to public queries may be out of bounds.
#![forbid(unsafe_code)]
use fcmp_abi::CompileError;
use fcmp_cfg_lifter::{lift_module, BlockId, FuncIr};
type Result<T> = std::result::Result<T, CompileError>;
const NONE: usize = usize::MAX;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NaturalLoop {
    pub header: BlockId,
    /// Distinct sources of edges back to this header, in block-index order.
    pub latches: Vec<BlockId>,
    /// Union of the natural-loop bodies of these backedges, in block-index order.
    pub body: Vec<BlockId>,
}
#[derive(Debug)]
pub struct DominatorTree {
    rpo: Vec<BlockId>,
    idom: Vec<Option<BlockId>>,
    intervals: Vec<Option<(usize, usize)>>,
    frontiers: Vec<Vec<BlockId>>,
    loops: Vec<NaturalLoop>,
    depth: Vec<usize>,
}
/// Analyze typed, lifted function bodies in their original Wasm order. All
/// control targets, operand types and stack shapes go through the workspace lifter.
pub fn analyze_module(bytes: &[u8]) -> Result<Vec<(FuncIr, DominatorTree)>> {
    lift_module(bytes)?
        .into_iter()
        .map(|ir| {
            let tree = DominatorTree::from_function(&ir)?;
            Ok((ir, tree))
        })
        .collect()
}
impl DominatorTree {
    pub fn from_function(ir: &FuncIr) -> Result<Self> {
        let edges: Vec<_> = ir
            .blocks
            .iter()
            .map(|b| b.terminator.edges().iter().map(|e| e.target).collect())
            .collect();
        Self::from_cfg(ir.entry, &edges)
    }
    /// Accept a numbered directed graph. All edges, even unreachable ones, must name valid blocks.
    pub fn from_cfg(entry: BlockId, edges: &[Vec<BlockId>]) -> Result<Self> {
        let n = edges.len();
        if entry >= n || edges.iter().flatten().any(|&v| v >= n) {
            return Err(CompileError::TranslationValidationFailure(
                "invalid CFG entry or edge target".into(),
            ));
        }
        let mut pred = vec![Vec::new(); n];
        for (v, succ) in edges.iter().enumerate() {
            for &w in succ {
                pred[w].push(v);
            }
        }
        let walk = dfs(entry, edges);
        let idom = immediate_dominators(n, &walk, &pred);
        let mut children = vec![Vec::new(); n];
        for (v, p) in idom.iter().enumerate() {
            if let Some(p) = p {
                children[*p].push(v);
            }
        }
        let (intervals, tree_post) = tree_intervals(entry, &children);
        let mut frontiers: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut seen = vec![NONE; n];
        for v in tree_post {
            let mut frontier = Vec::new();
            for &w in edges[v].iter().chain(
                children[v]
                    .iter()
                    .flat_map(|&child| frontiers[child].iter()),
            ) {
                if idom[w] != Some(v) && seen[w] != v {
                    seen[w] = v;
                    frontier.push(w);
                }
            }
            frontier.sort_unstable();
            frontiers[v] = frontier;
        }
        let mut tree = Self {
            rpo: walk.rpo,
            idom,
            intervals,
            frontiers,
            loops: Vec::new(),
            depth: vec![0; n],
        };
        tree.find_loops(edges, &pred);
        Ok(tree)
    }
    pub fn reverse_postorder(&self) -> &[BlockId] {
        &self.rpo
    }
    /// None for the entry and all unreachable/unknown blocks.
    pub fn immediate_dominator(&self, v: BlockId) -> Option<BlockId> {
        self.idom.get(v).copied().flatten()
    }
    /// Half-open DFS interval in the dominator tree, or None for unreachable/unknown blocks.
    pub fn interval(&self, v: BlockId) -> Option<(usize, usize)> {
        self.intervals.get(v).copied().flatten()
    }
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        matches!((self.interval(a),self.interval(b)),(Some((a0,a1)),Some((b0,b1))) if a0<=b0 && b1<=a1)
    }
    pub fn dominance_frontier(&self, v: BlockId) -> &[BlockId] {
        self.frontiers.get(v).map_or(&[], Vec::as_slice)
    }
    pub fn natural_loops(&self) -> &[NaturalLoop] {
        &self.loops
    }
    /// Count distinct natural-loop headers enclosing the block. Multi-entry SCCs
    /// are not natural loops unless an edge returns to a dominating header.
    pub fn loop_depth(&self, v: BlockId) -> usize {
        self.depth.get(v).copied().unwrap_or(0)
    }
    fn find_loops(&mut self, edges: &[Vec<usize>], pred: &[Vec<usize>]) {
        let n = edges.len();
        let mut latches = vec![Vec::new(); n];
        for (tail, succ) in edges.iter().enumerate() {
            for &head in succ {
                if self.dominates(head, tail) && latches[head].last() != Some(&tail) {
                    latches[head].push(tail);
                }
            }
        }
        let mut seen = vec![NONE; n];
        for (header, tails) in latches.into_iter().enumerate() {
            if tails.is_empty() {
                continue;
            }
            let mut body = vec![header];
            let mut stack = Vec::new();
            seen[header] = header;
            for &t in &tails {
                if t != header {
                    seen[t] = header;
                    stack.push(t);
                    body.push(t);
                }
            }
            while let Some(v) = stack.pop() {
                for &p in &pred[v] {
                    if seen[p] != header && self.interval(p).is_some() {
                        seen[p] = header;
                        stack.push(p);
                        body.push(p);
                    }
                }
            }
            body.sort_unstable();
            for &v in &body {
                self.depth[v] += 1;
            }
            self.loops.push(NaturalLoop {
                header,
                latches: tails,
                body,
            });
        }
    }
}
struct Walk {
    order: Vec<usize>,
    rank: Vec<usize>,
    parent: Vec<usize>,
    rpo: Vec<usize>,
}
fn dfs(entry: usize, edges: &[Vec<usize>]) -> Walk {
    let mut rank = vec![NONE; edges.len()];
    rank[entry] = 0;
    let mut order = vec![entry];
    let mut parent = vec![NONE];
    let mut rpo = Vec::new();
    let mut stack = vec![(entry, 0)];
    while let Some((v, i)) = stack.last_mut() {
        if let Some(&w) = edges[*v].get(*i) {
            *i += 1;
            if rank[w] == NONE {
                rank[w] = order.len();
                order.push(w);
                parent.push(rank[*v]);
                stack.push((w, 0));
            }
        } else {
            rpo.push(*v);
            stack.pop();
        }
    }
    rpo.reverse();
    Walk {
        order,
        rank,
        parent,
        rpo,
    }
}
// Lengauer–Tarjan's simple link/eval algorithm. All arrays below use DFS
// preorder numbers, so the minimum semidominator is a numerical minimum.
fn immediate_dominators(n: usize, walk: &Walk, pred: &[Vec<usize>]) -> Vec<Option<usize>> {
    let size = walk.order.len();
    let mut semi: Vec<_> = (0..size).collect();
    let mut labels = semi.clone();
    let mut ancestor = vec![NONE; size];
    let mut bucket = vec![Vec::new(); size];
    let mut dom = vec![NONE; size];
    let mut path = Vec::new();
    for w in (1..size).rev() {
        for &p in &pred[walk.order[w]] {
            let v = walk.rank[p];
            if v != NONE {
                let u = eval(v, &mut ancestor, &mut labels, &semi, &mut path);
                semi[w] = semi[w].min(semi[u]);
            }
        }
        bucket[semi[w]].push(w);
        let p = walk.parent[w];
        ancestor[w] = p;
        for v in std::mem::take(&mut bucket[p]) {
            let u = eval(v, &mut ancestor, &mut labels, &semi, &mut path);
            dom[v] = if semi[u] < semi[v] { u } else { p };
        }
    }
    let mut result = vec![None; n];
    for w in 1..size {
        if dom[w] != semi[w] {
            dom[w] = dom[dom[w]];
        }
        result[walk.order[w]] = Some(walk.order[dom[w]]);
    }
    result
}
fn eval(
    v: usize,
    ancestor: &mut [usize],
    labels: &mut [usize],
    semi: &[usize],
    path: &mut Vec<usize>,
) -> usize {
    path.clear();
    let mut x = v;
    while ancestor[x] != NONE && ancestor[ancestor[x]] != NONE {
        path.push(x);
        x = ancestor[x];
    }
    while let Some(w) = path.pop() {
        let a = ancestor[w];
        if semi[labels[a]] < semi[labels[w]] {
            labels[w] = labels[a];
        }
        ancestor[w] = ancestor[a];
    }
    labels[v]
}
fn tree_intervals(
    entry: usize,
    children: &[Vec<usize>],
) -> (Vec<Option<(usize, usize)>>, Vec<usize>) {
    let mut intervals = vec![None; children.len()];
    let mut post = Vec::new();
    let mut tick = 1;
    let mut stack = vec![(entry, 0, 0)];
    while let Some((v, i, start)) = stack.last_mut() {
        if let Some(&child) = children[*v].get(*i) {
            *i += 1;
            stack.push((child, 0, tick));
            tick += 1;
        } else {
            intervals[*v] = Some((*start, tick));
            post.push(*v);
            stack.pop();
        }
    }
    (intervals, post)
}
