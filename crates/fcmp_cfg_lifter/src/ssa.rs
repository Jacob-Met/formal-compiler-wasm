use super::*;
use std::collections::{BTreeMap, VecDeque};
#[derive(Default)]
struct State {
    incoming: Vec<BlockId>,
    layout: Vec<(u32, Value)>,
    defs: BTreeMap<u32, Value>,
    sealed: bool,
}
pub(super) struct Builder<'a> {
    pub ir: FuncIr,
    pub layout: &'a locals::Layout,
    states: Vec<State>,
    ready: VecDeque<(BlockId, u32)>,
}
impl<'a> Builder<'a> {
    pub fn new(index: u32, sig: &FuncSig, layout: &'a locals::Layout) -> Self {
        let mut b = Self {
            ir: FuncIr {
                function_index: index,
                signature: sig.clone(),
                value_types: vec![],
                arguments: vec![],
                zeros: vec![],
                entry: 0,
                blocks: vec![],
            },
            layout,
            states: vec![],
            ready: VecDeque::new(),
        };
        b.block();
        for &t in &sig.params {
            let v = b.value(t);
            b.ir.arguments.push(v)
        }
        for &(_, t) in &layout.groups {
            if !b.ir.zeros.iter().any(|&v| b.ir.value_types[v] == t) {
                let v = b.value(t);
                b.ir.zeros.push(v)
            }
        }
        b.states[0].sealed = true;
        b
    }
    pub fn value(&mut self, t: ValType) -> Value {
        let id = self.ir.value_types.len();
        self.ir.value_types.push(t);
        id
    }
    pub fn block(&mut self) -> BlockId {
        let id = self.states.len();
        self.states.push(State::default());
        self.ir.blocks.push(Block {
            parameters: vec![],
            steps: vec![],
            terminator: Terminator::Trap,
        });
        id
    }
    pub fn record_edge(&mut self, src: BlockId, dst: BlockId) -> Result<()> {
        let s = &mut self.states[dst];
        if s.sealed {
            return Err(bad("predecessor arrived after sealing"));
        }
        if s.incoming.last() != Some(&src) {
            s.incoming.push(src)
        }
        Ok(())
    }
    pub fn seal_block(&mut self, b: BlockId) {
        let s = &mut self.states[b];
        if !s.sealed {
            s.sealed = true;
            self.ready.extend(s.layout.iter().map(|&(n, _)| (b, n)))
        }
    }
    pub fn write(&mut self, b: BlockId, n: u32, v: Value) {
        self.states[b].defs.insert(n, v);
    }
    pub fn read_variable(&mut self, b: BlockId, n: u32) -> Result<Value> {
        if let Some(&v) = self.states[b].defs.get(&n) {
            return Ok(v);
        }
        let t = self.layout.ty(&self.ir.signature, n)?;
        if b == self.ir.entry {
            return self
                .ir
                .arguments
                .get(n as usize)
                .copied()
                .or_else(|| {
                    self.ir
                        .zeros
                        .iter()
                        .copied()
                        .find(|&v| self.ir.value_types[v] == t)
                })
                .ok_or_else(|| bad("missing local initializer"));
        }
        // Install the incomplete parameter before traversing any backedge. Sealing
        // queues its predecessor reads. An explicit queue bounds the Rust call stack.
        let v = self.value(t);
        let s = &mut self.states[b];
        s.defs.insert(n, v);
        s.layout.push((n, v));
        if s.sealed {
            self.ready.push_back((b, n))
        }
        Ok(v)
    }
    pub fn finish(mut self) -> Result<FuncIr> {
        while let Some((b, n)) = self.ready.pop_front() {
            let len = self.states[b].incoming.len();
            for i in 0..len {
                let src = self.states[b].incoming[i];
                self.read_variable(src, n)?;
            }
        }
        for (b, s) in self.states.iter().enumerate() {
            if !s.sealed {
                return Err(bad("unsealed block"));
            }
            self.ir.blocks[b]
                .parameters
                .extend(s.layout.iter().map(|&(_, v)| v));
        }
        for src in 0..self.ir.blocks.len() {
            let mut term = std::mem::replace(&mut self.ir.blocks[src].terminator, Terminator::Trap);
            for edge in term.edges_mut() {
                for (n, _) in self.states[edge.target].layout.clone() {
                    edge.arguments.push(self.read_variable(src, n)?);
                }
            }
            self.ir.blocks[src].terminator = term;
        }
        simplify(&mut self.ir)?;
        Ok(self.ir)
    }
}
fn root(alias: &mut [usize], mut v: usize) -> usize {
    while alias[v] != v {
        alias[v] = alias[alias[v]];
        v = alias[v]
    }
    v
}
fn simplify(ir: &mut FuncIr) -> Result<()> {
    let n = ir.value_types.len();
    let mut alias: Vec<_> = (0..n).collect();
    let mut operands = vec![Vec::new(); n];
    let mut users = vec![Vec::new(); n];
    let mut pending: VecDeque<Value> = VecDeque::new();
    for b in &ir.blocks {
        pending.extend(&b.parameters);
        for e in b.terminator.edges() {
            let params = &ir.blocks[e.target].parameters;
            if params.len() != e.arguments.len() {
                return Err(bad("edge/parameter arity mismatch"));
            }
            for (&p, &v) in params.iter().zip(&e.arguments) {
                if ir.value_types[p] != ir.value_types[v] {
                    return Err(bad("edge argument type mismatch"));
                }
                operands[p].push(v);
                users[v].push(p);
            }
        }
    }
    while let Some(p) = pending.pop_front() {
        if alias[p] != p {
            continue;
        }
        let mut unique = None;
        let mut multiple = false;
        for &v in &operands[p] {
            let v = root(&mut alias, v);
            if v != p {
                if unique.is_some_and(|u| u != v) {
                    multiple = true;
                    break;
                }
                unique = Some(v)
            }
        }
        if !multiple {
            if let Some(v) = unique {
                alias[p] = v;
                let affected = std::mem::take(&mut users[p]);
                pending.extend(&affected);
                users[v].extend(affected)
            }
        }
    }
    let keep: Vec<Vec<_>> = ir
        .blocks
        .iter()
        .map(|b| b.parameters.iter().map(|&v| alias[v] == v).collect())
        .collect();
    for b in &mut ir.blocks {
        b.parameters.retain(|&v| alias[v] == v);
        for step in &mut b.steps {
            if let Some(op) = &mut step.op {
                for v in &mut op.inputs {
                    *v = root(&mut alias, *v)
                }
            }
        }
        match &mut b.terminator {
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => *condition = root(&mut alias, *condition),
            Terminator::Return(vs) => {
                for v in vs {
                    *v = root(&mut alias, *v)
                }
            }
            _ => {}
        }
        for e in b.terminator.edges_mut() {
            let mut k = keep[e.target].iter();
            e.arguments.retain_mut(|v| {
                *v = root(&mut alias, *v);
                k.next() == Some(&true)
            })
        }
    }
    Ok(())
}
