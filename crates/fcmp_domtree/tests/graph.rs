use fcmp_abi::SplitMix64;
use fcmp_domtree::{DominatorTree, NaturalLoop};
fn reachable(g: &[Vec<usize>], start: usize, skip: Option<usize>) -> Vec<bool> {
    let mut seen = vec![false; g.len()];
    if skip == Some(start) {
        return seen;
    }
    let mut todo = vec![start];
    seen[start] = true;
    while let Some(v) = todo.pop() {
        for &w in &g[v] {
            if !seen[w] && skip != Some(w) {
                seen[w] = true;
                todo.push(w);
            }
        }
    }
    seen
}
fn reference_rpo(g: &[Vec<usize>], v: usize, seen: &mut [bool], out: &mut Vec<usize>) {
    if seen[v] {
        return;
    }
    seen[v] = true;
    for &w in &g[v] {
        reference_rpo(g, w, seen, out);
    }
    out.push(v);
}
fn compare(g: &[Vec<usize>], entry: usize) {
    let n = g.len();
    let tree = DominatorTree::from_cfg(entry, g).unwrap();
    let live = reachable(g, entry, None);
    let cut: Vec<_> = (0..n).map(|v| reachable(g, entry, Some(v))).collect();
    let dom = |a: usize, b: usize| live[a] && live[b] && !cut[a][b];
    let mut expected = Vec::new();
    reference_rpo(g, entry, &mut vec![false; n], &mut expected);
    expected.reverse();
    assert_eq!(tree.reverse_postorder(), expected);
    let mut loops = vec![];
    let mut depth = vec![0; n];
    for a in 0..n {
        assert_eq!(tree.interval(a).is_some(), live[a]);
        for b in 0..n {
            assert_eq!(
                tree.dominates(a, b),
                dom(a, b),
                "entry={entry}, {a} dominates {b}, g={g:?}"
            );
        }
        let strict: Vec<_> = (0..n).filter(|&v| v != a && dom(v, a)).collect();
        let idom = strict
            .iter()
            .copied()
            .find(|&v| strict.iter().all(|&d| dom(d, v)));
        assert_eq!(tree.immediate_dominator(a), idom);
        let df: Vec<_> = (0..n)
            .filter(|&w| !(a != w && dom(a, w)) && (0..n).any(|p| dom(a, p) && g[p].contains(&w)))
            .collect();
        assert_eq!(tree.dominance_frontier(a), df);
        let tails: Vec<_> = (0..n).filter(|&t| g[t].contains(&a) && dom(a, t)).collect();
        if !tails.is_empty() {
            let body: Vec<_> = (0..n)
                .filter(|&v| {
                    v == a
                        || (dom(a, v) && {
                            let paths = reachable(g, v, Some(a));
                            tails.iter().any(|&t| paths[t])
                        })
                })
                .collect();
            for &v in &body {
                depth[v] += 1;
            }
            loops.push(NaturalLoop {
                header: a,
                latches: tails,
                body,
            });
        }
    }
    assert_eq!(tree.natural_loops(), loops);
    for (v, k) in depth.into_iter().enumerate() {
        assert_eq!(tree.loop_depth(v), k);
    }
}
#[test]
fn exhaustion_and_seeded_path_deletion_oracle() {
    for bits in 0..512usize {
        let g: Vec<Vec<_>> = (0..3)
            .map(|a| (0..3).filter(|b| bits & (1 << (3 * a + b)) != 0).collect())
            .collect();
        for e in 0..3 {
            compare(&g, e);
        }
    }
    let mut r = SplitMix64::new(0x5bb9_431e);
    for _ in 0..384 {
        let n = 4 + (r.next_u64() % 17) as usize;
        let g: Vec<Vec<_>> = (0..n)
            .map(|_| {
                (0..(r.next_u64() % 6))
                    .map(|_| (r.next_u64() % n as u64) as usize)
                    .collect()
            })
            .collect();
        compare(&g, (r.next_u64() % n as u64) as usize);
    }
}
#[test]
fn nested_multi_latch_unreachable_and_single_edge() {
    // Outer loop with two latches, an inner self-loop and an unreachable incoming edge.
    let g = vec![
        vec![1],
        vec![2, 6],
        vec![3, 4],
        vec![3, 1],
        vec![5],
        vec![1],
        vec![],
        vec![3, 7],
    ];
    compare(&g, 0);
    let before = DominatorTree::from_cfg(0, &g).unwrap();
    assert_eq!(before.loop_depth(3), 2);
    assert_eq!(before.natural_loops()[0].latches, [3, 5]);
    assert!(!before.dominates(7, 7));
    let mut changed = g.clone();
    changed[0].push(3);
    compare(&changed, 0);
    let after = DominatorTree::from_cfg(0, &changed).unwrap();
    assert!(before.dominates(1, 3));
    assert!(!after.dominates(1, 3));
    assert_eq!(after.immediate_dominator(3), Some(0));
    assert_eq!(after.loop_depth(3), 1);
}
#[test]
fn long_graph_is_iterative_and_invalid_ids_are_total() {
    const N: usize = 65_536;
    let mut g = vec![Vec::new(); N];
    for (v, e) in g.iter_mut().take(N - 1).enumerate() {
        e.push(v + 1);
    }
    g[N - 1].push(N / 2);
    let tree = DominatorTree::from_cfg(0, &g).unwrap();
    assert_eq!(tree.reverse_postorder().len(), N);
    assert_eq!(tree.natural_loops()[0].body.len(), N / 2);
    for v in 1..N {
        assert_eq!(tree.immediate_dominator(v), Some(v - 1));
        assert!(tree.dominates(0, v));
        assert!(!tree.dominates(v, v - 1));
    }
    assert!(!tree.dominates(usize::MAX, usize::MAX));
    assert!(tree.dominance_frontier(N).is_empty());
    assert!(DominatorTree::from_cfg(0, &[]).is_err());
    assert!(DominatorTree::from_cfg(0, &[vec![], vec![usize::MAX]]).is_err());
}
