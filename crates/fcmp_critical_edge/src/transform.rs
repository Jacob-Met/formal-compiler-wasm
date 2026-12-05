use super::*;
use std::collections::{HashMap, VecDeque};

// Iterative DFS avoids recursion on deep validated programs. Edges are visited
// in terminator order. Postorder is reversed only after all children finish.
fn rpo(f: &Function) -> Result<Vec<usize>> {
    if f.entry >= f.blocks.len() {
        return Err(bad("missing entry block"));
    }
    for b in &f.blocks {
        if b.term.edges().iter().any(|e| e.target >= f.blocks.len()) {
            return Err(bad("unknown block target"));
        }
    }
    let mut seen = vec![false; f.blocks.len()];
    let mut out = Vec::new();
    let mut stack = vec![(f.entry, false)];
    while let Some((b, exit)) = stack.pop() {
        if exit {
            out.push(b);
            continue;
        }
        if seen[b] {
            continue;
        }
        seen[b] = true;
        stack.push((b, true));
        for e in f.blocks[b].term.edges().into_iter().rev() {
            if !seen[e.target] {
                stack.push((e.target, false));
            }
        }
    }
    out.reverse();
    Ok(out)
}
struct Dominance {
    entry: usize,
    parent: Vec<usize>,
    rank: Vec<usize>,
}
impl Dominance {
    fn new(f: &Function, order: &[usize]) -> Self {
        let n = f.blocks.len();
        let mut preds = vec![Vec::new(); n];
        let mut rank = vec![usize::MAX; n];
        for (i, &b) in order.iter().enumerate() {
            rank[b] = i;
            for e in f.blocks[b].term.edges() {
                preds[e.target].push(b);
            }
        }
        let mut parent = vec![usize::MAX; n];
        parent[f.entry] = f.entry;
        loop {
            let mut changed = false;
            for &b in &order[1..] {
                let mut ready = preds[b]
                    .iter()
                    .copied()
                    .filter(|&p| parent[p] != usize::MAX);
                let Some(mut common) = ready.next() else {
                    continue;
                };
                for mut p in ready {
                    while p != common {
                        if rank[p] > rank[common] {
                            p = parent[p];
                        } else {
                            common = parent[common];
                        }
                    }
                }
                if parent[b] != common {
                    parent[b] = common;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Self {
            entry: f.entry,
            parent,
            rank,
        }
    }
    fn dominates(&self, a: usize, mut b: usize) -> bool {
        while self.rank[b] > self.rank[a] && b != self.entry {
            b = self.parent[b];
        }
        a == b
    }
}
impl Function {
    /// Check reachable phi signatures, definition-before-use and dominance.
    /// Zero-cost cycles would bypass input fuel and therefore fail verification.
    pub fn validate(&self) -> Result<()> {
        let order = rpo(self)?;
        let dom = Dominance::new(self, &order);
        let mut defs = HashMap::new();
        if self.blocks[self.entry].params.iter().map(|d| d.ty).ne(self
            .signature
            .params
            .iter()
            .copied())
        {
            return Err(bad("entry parameter types"));
        }
        for &b in &order {
            let block = &self.blocks[b];
            for (d, when) in block.params.iter().map(|d| (d, 0)).chain(
                block
                    .operations
                    .iter()
                    .enumerate()
                    .filter_map(|(i, op)| op.result.as_ref().map(|d| (d, i + 1))),
            ) {
                if defs.insert(d.id, (d.ty, b, when)).is_some() {
                    return Err(bad("duplicate SSA definition"));
                }
            }
        }
        let mut zero_in = vec![0usize; self.blocks.len()];
        let mut zeros = 0;
        for &b in &order {
            let block = &self.blocks[b];
            let check = |value: Value, expected: ValType, at: usize| -> Result<()> {
                let &(ty, source, defined) =
                    defs.get(&value).ok_or_else(|| bad("undefined SSA value"))?;
                if ty != expected {
                    return Err(CompileError::OperandStackTypeMismatch {
                        expected,
                        actual: Some(ty),
                    });
                }
                if (source == b && defined > at) || !dom.dominates(source, b) {
                    return Err(bad("SSA use outside defining dominance"));
                }
                Ok(())
            };
            for (i, op) in block.operations.iter().enumerate() {
                if op.inputs.len() != op.opcode.input_count()
                    || op.result.map(|d| d.ty) != op.opcode.result()
                {
                    return Err(bad("operation signature"));
                }
                for &v in &op.inputs {
                    check(v, ValType::I32, i)?;
                }
            }
            let at = block.operations.len();
            match &block.term {
                Term::If { condition, .. } => check(*condition, ValType::I32, at)?,
                Term::Table { index, .. } => check(*index, ValType::I32, at)?,
                Term::Return(xs) => {
                    if xs.len() != self.signature.results.len() {
                        return Err(bad("return arity"));
                    }
                    for (&x, &ty) in xs.iter().zip(&self.signature.results) {
                        check(x, ty, at)?;
                    }
                }
                _ => {}
            }
            if block.fuel == 0 {
                zeros += 1;
            }
            for e in block.term.edges() {
                let params = &self.blocks[e.target].params;
                if params.len() != e.args.len() {
                    return Err(bad("edge parameter arity"));
                }
                for (&v, p) in e.args.iter().zip(params) {
                    check(v, p.ty, at)?;
                }
                if block.fuel == 0 && self.blocks[e.target].fuel == 0 {
                    zero_in[e.target] += 1;
                }
            }
        }
        let mut q: VecDeque<_> = order
            .iter()
            .copied()
            .filter(|&b| self.blocks[b].fuel == 0 && zero_in[b] == 0)
            .collect();
        while let Some(b) = q.pop_front() {
            zeros -= 1;
            for e in self.blocks[b].term.edges() {
                if self.blocks[e.target].fuel == 0 {
                    zero_in[e.target] -= 1;
                    if zero_in[e.target] == 0 {
                        q.push_back(e.target);
                    }
                }
            }
        }
        if zeros != 0 {
            return Err(bad("unmetered CFG cycle"));
        }
        Ok(())
    }

    /// Sweep dead islands, split every critical successor slot, and renumber
    /// blocks and SSA definitions in reverse postorder. Every inserted block
    /// contains exactly one edge carrying the original parallel assignment.
    pub fn split_critical_edges(&self) -> Result<Self> {
        self.validate()?;
        let source_order = rpo(self)?;
        let mut pred = vec![0usize; self.blocks.len()];
        pred[self.entry] = 1;
        for &b in &source_order {
            for e in self.blocks[b].term.edges() {
                pred[e.target] += 1;
            }
        }
        let mut f = self.clone();
        for &b in &source_order {
            if f.blocks[b].term.edges().len() < 2 {
                continue;
            }
            let mut extra = Vec::new();
            let base = f.blocks.len();
            for e in f.blocks[b].term.edges_mut() {
                if pred[e.target] > 1 {
                    let original = std::mem::replace(
                        e,
                        Edge {
                            target: base + extra.len(),
                            args: vec![],
                        },
                    );
                    extra.push(Block {
                        params: vec![],
                        operations: vec![],
                        term: Term::Goto(original),
                        fuel: 0,
                    });
                }
            }
            f.blocks.extend(extra);
        }
        let order = rpo(&f)?;
        let mut block_map = vec![usize::MAX; f.blocks.len()];
        let mut values = HashMap::new();
        for (i, &b) in order.iter().enumerate() {
            block_map[b] = i;
            let body = &f.blocks[b];
            for d in body
                .params
                .iter()
                .chain(body.operations.iter().filter_map(|op| op.result.as_ref()))
            {
                let id = values.len();
                values.insert(d.id, id);
            }
        }
        let mut blocks = Vec::with_capacity(order.len());
        for b in order {
            let mut body = f.blocks[b].clone();
            for d in &mut body.params {
                d.id = values[&d.id];
            }
            for op in &mut body.operations {
                if let Some(d) = &mut op.result {
                    d.id = values[&d.id];
                }
                for i in &mut op.inputs {
                    *i = values[i];
                }
            }
            match &mut body.term {
                Term::If { condition, .. } => *condition = values[condition],
                Term::Table { index, .. } => *index = values[index],
                Term::Return(xs) => {
                    for v in xs {
                        *v = values[v];
                    }
                }
                _ => {}
            }
            for e in body.term.edges_mut() {
                e.target = block_map[e.target];
                for v in &mut e.args {
                    *v = values[v];
                }
            }
            blocks.push(body);
        }
        let result = Self {
            signature: f.signature,
            entry: 0,
            blocks,
        };
        result.validate()?;
        Ok(result)
    }
}
