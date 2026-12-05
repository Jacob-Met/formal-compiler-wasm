use crate::{Limits, SResult, SolveError};
use std::collections::HashMap;
pub(crate) type Bit = u32;
#[derive(Clone, Copy)]
struct Node {
    var: u32,
    low: Bit,
    high: Bit,
}
type Key = (u8, Bit, Bit);
pub(crate) struct Bdd {
    nodes: Vec<Node>,
    unique: HashMap<(u32, Bit, Bit), Bit>,
    cache: HashMap<Key, Bit>,
    pub steps: usize,
    pub vars: u32,
    limits: Limits,
}
impl Bdd {
    pub fn new(limits: Limits) -> Self {
        Self {
            nodes: vec![
                Node {
                    var: u32::MAX,
                    low: 0,
                    high: 0
                };
                2
            ],
            unique: HashMap::new(),
            cache: HashMap::new(),
            steps: 0,
            vars: 0,
            limits,
        }
    }
    pub fn count(&self) -> usize {
        self.nodes.len() - 2
    }
    fn mk(&mut self, var: u32, low: Bit, high: Bit) -> SResult<Bit> {
        if low == high {
            return Ok(low);
        }
        if let Some(&id) = self.unique.get(&(var, low, high)) {
            return Ok(id);
        }
        if self.count() >= self.limits.nodes || self.nodes.len() >= u32::MAX as usize {
            return Err(SolveError::Budget("BDD nodes"));
        }
        let id = self.nodes.len() as Bit;
        self.nodes.push(Node { var, low, high });
        self.unique.insert((var, low, high), id);
        Ok(id)
    }
    pub fn variable(&mut self, var: u32) -> SResult<Bit> {
        if var >= self.limits.variables {
            return Err(SolveError::Budget("symbolic variables"));
        }
        self.vars = self.vars.max(var + 1);
        self.mk(var, 0, 1)
    }
    fn key(op: u8, a: Bit, b: Bit) -> Key {
        if a <= b {
            (op, a, b)
        } else {
            (op, b, a)
        }
    }
    fn known(&self, k: Key) -> Option<Bit> {
        let (op, a, b) = k;
        match op {
            0 if a == 0 => Some(0),
            0 if a == 1 => Some(b),
            0 if a == b => Some(a),
            1 if a == 0 => Some(b),
            1 if a == 1 || b == 1 => Some(1),
            1 if a == b => Some(a),
            2 if a == 0 => Some(b),
            2 if a == b => Some(0),
            _ => self.cache.get(&k).copied(),
        }
    }
    pub fn apply(&mut self, op: u8, a: Bit, b: Bit) -> SResult<Bit> {
        let root = Self::key(op, a, b);
        let mut stack = vec![root];
        while let Some(k) = stack.pop() {
            if self.known(k).is_some() {
                continue;
            }
            self.steps += 1;
            if self.steps > self.limits.steps {
                return Err(SolveError::Budget("BDD apply steps"));
            }
            let (op, a, b) = k;
            let na = self.nodes[a as usize];
            let nb = self.nodes[b as usize];
            let var = na.var.min(nb.var);
            let (al, ah) = if na.var == var {
                (na.low, na.high)
            } else {
                (a, a)
            };
            let (bl, bh) = if nb.var == var {
                (nb.low, nb.high)
            } else {
                (b, b)
            };
            let low = Self::key(op, al, bl);
            let high = Self::key(op, ah, bh);
            match (self.known(low), self.known(high)) {
                (Some(l), Some(h)) => {
                    let id = self.mk(var, l, h)?;
                    self.cache.insert(k, id);
                }
                (l, h) => {
                    stack.push(k);
                    if l.is_none() {
                        stack.push(low);
                    }
                    if h.is_none() {
                        stack.push(high);
                    }
                }
            }
        }
        self.known(root)
            .ok_or(SolveError::Budget("incomplete BDD construction"))
    }
    pub fn and(&mut self, a: Bit, b: Bit) -> SResult<Bit> {
        self.apply(0, a, b)
    }
    pub fn or(&mut self, a: Bit, b: Bit) -> SResult<Bit> {
        self.apply(1, a, b)
    }
    pub fn xor(&mut self, a: Bit, b: Bit) -> SResult<Bit> {
        self.apply(2, a, b)
    }
    pub fn not(&mut self, a: Bit) -> SResult<Bit> {
        self.xor(a, 1)
    }
    pub fn ite(&mut self, c: Bit, t: Bit, e: Bit) -> SResult<Bit> {
        if t == e {
            return Ok(t);
        }
        if c == 1 {
            return Ok(t);
        }
        if c == 0 {
            return Ok(e);
        }
        let x = self.and(c, t)?;
        let nc = self.not(c)?;
        let y = self.and(nc, e)?;
        self.or(x, y)
    }
    pub fn model(&self, mut root: Bit) -> Option<Vec<bool>> {
        if root == 0 {
            return None;
        }
        let mut result = vec![false; self.vars as usize];
        while root > 1 {
            let n = self.nodes[root as usize];
            if n.low != 0 {
                root = n.low;
            } else {
                result[n.var as usize] = true;
                root = n.high;
            }
        }
        Some(result)
    }
    pub fn evaluate(&self, mut bit: Bit, model: &[bool]) -> bool {
        while bit > 1 {
            let n = self.nodes[bit as usize];
            bit = if model.get(n.var as usize).copied().unwrap_or(false) {
                n.high
            } else {
                n.low
            };
        }
        bit == 1
    }
}
