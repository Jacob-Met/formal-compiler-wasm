//! Sparse conditional constant propagation on verified, block-argument SSA.
//! Wasm instructions charge fuel even after folding. A trap is an observable
//! execution outcome, never an SSA constant or a freely replaceable poison value.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, ValType, WasmVal};
use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_ir_interp::{FuncIr, Opcode, Operation, Program, Terminator};
use fcmp_ssa_ir::{verify, Function};
use std::collections::{BTreeSet, VecDeque};

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Lattice {
    Top,
    Const(WasmVal),
    Overdefined,
}
impl Lattice {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Top, x) | (x, Self::Top) => x,
            (Self::Const(a), Self::Const(b)) if a == b => self,
            _ => Self::Overdefined,
        }
    }
}
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Changes {
    pub blocks_removed: usize,
    pub branches_folded: usize,
    pub selects_eliminated: usize,
    pub constants_materialized: usize,
}
fn zero(t: ValType) -> Lattice {
    use WasmVal as V;
    Lattice::Const(match t {
        ValType::I32 => V::I32(0),
        ValType::I64 => V::I64(0),
        ValType::F32 => V::F32Bits(0),
        ValType::F64 => V::F64Bits(0),
        ValType::V128 => V::V128([0; 16]),
        _ => return Lattice::Overdefined,
    })
}
fn constant(op: &Opcode) -> Option<WasmVal> {
    use WasmVal as V;
    match op {
        Opcode::Scalar(i) => match (i.opcode, &i.immediate) {
            (0x41, Immediate::Bits32(x)) => Some(V::I32(*x)),
            (0x42, Immediate::Bits64(x)) => Some(V::I64(*x)),
            (0x43, Immediate::Bits32(x)) => Some(V::F32Bits(*x)),
            (0x44, Immediate::Bits64(x)) => Some(V::F64Bits(*x)),
            _ => None,
        },
        Opcode::Simd(i) => {
            if let fcmp_instr_simd128::Immediate::Constant(bits) = i.immediate() {
                Some(V::V128(bits))
            } else {
                None
            }
        }
    }
}
fn materialize(value: WasmVal) -> Result<Opcode, CompileError> {
    use WasmVal as V;
    let (opcode, immediate) = match value {
        V::I32(x) => (0x41, Immediate::Bits32(x)),
        V::I64(x) => (0x42, Immediate::Bits64(x)),
        V::F32Bits(x) => (0x43, Immediate::Bits32(x)),
        V::F64Bits(x) => (0x44, Immediate::Bits64(x)),
        V::V128(x) => {
            let mut bytes = vec![0xfd, 12];
            bytes.extend(x);
            return Ok(Opcode::Simd(fcmp_instr_simd128::decode(&bytes)?.0));
        }
    };
    Ok(Opcode::Scalar(Instruction {
        opcode,
        immediate,
        subopcode: None,
    }))
}
fn selected(op: &Operation, values: &[Lattice]) -> Option<usize> {
    if !matches!(&op.opcode,Opcode::Scalar(i) if matches!(i.opcode,0x1b|0x1c)) {
        return None;
    }
    let &[a, b, c] = op.inputs.as_slice() else {
        return None;
    };
    if a == b {
        return Some(a);
    }
    if let Lattice::Const(WasmVal::I32(n)) = values[c] {
        Some(if n != 0 { a } else { b })
    } else {
        None
    }
}
fn evaluate(op: &Operation, values: &[Lattice]) -> Lattice {
    use Lattice::*;
    if let Some(c) = constant(&op.opcode) {
        return Const(c);
    }
    let Opcode::Scalar(i) = &op.opcode else {
        return Overdefined;
    };
    if matches!(i.opcode, 0x1b | 0x1c) {
        if let Some(id) = selected(op, values) {
            return values[id];
        }
        let &[a, b, c] = op.inputs.as_slice() else {
            return Overdefined;
        };
        return if values[c] == Top {
            Top
        } else {
            values[a].meet(values[b])
        };
    }
    if !(matches!(i.opcode, 0x45..=0xc4) || i.opcode == 0xfc && matches!(i.subopcode, Some(0..=7)))
    {
        return Overdefined;
    }
    let mut args = Vec::with_capacity(op.inputs.len());
    for &v in &op.inputs {
        match values[v] {
            Const(c) => args.push(c),
            Overdefined => return Overdefined,
            Top => return Top,
        }
    }
    // Reuse the interpreter's trapping integer, exact-bit float, and conversion semantics.
    match fcmp_interp_alu::evaluate(i, &mut args) {
        Ok(()) if args.len() == 1 => Const(args[0]),
        _ => Overdefined,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Use {
    Step(usize, usize),
    Term(usize),
    Arg(usize, usize, usize),
}

struct Analysis<'a> {
    ir: &'a FuncIr,
    values: Vec<Lattice>,
    live: Vec<bool>,
    edges: Vec<Vec<&'a fcmp_ir_interp::Edge>>,
    edge_live: Vec<Vec<bool>>,
    users: Vec<Vec<Use>>,
    cfg_edges: VecDeque<(usize, usize)>,
    ssa_uses: BTreeSet<Use>,
}
impl<'a> Analysis<'a> {
    fn new(ir: &'a FuncIr) -> Self {
        let edges: Vec<Vec<_>> = ir.blocks.iter().map(|b| b.terminator.edges()).collect();
        let mut users = vec![vec![]; ir.value_types.len()];
        for (b, block) in ir.blocks.iter().enumerate() {
            for (s, step) in block.steps.iter().enumerate() {
                if let Some(op) = &step.op {
                    for &v in &op.inputs {
                        users[v].push(Use::Step(b, s))
                    }
                }
            }
            if let Some(c) = control(&block.terminator) {
                users[c].push(Use::Term(b))
            }
            for (ord, e) in edges[b].iter().enumerate() {
                for (p, &v) in e.arguments.iter().enumerate() {
                    users[v].push(Use::Arg(b, ord, p))
                }
            }
        }
        let mut values = vec![Lattice::Top; users.len()];
        for &v in &ir.arguments {
            values[v] = Lattice::Overdefined
        }
        for &v in &ir.zeros {
            values[v] = zero(ir.value_types[v])
        }
        let edge_live = edges.iter().map(|list| vec![false; list.len()]).collect();
        Self {
            ir,
            users,
            values,
            live: vec![false; ir.blocks.len()],
            edges,
            edge_live,
            cfg_edges: VecDeque::new(),
            ssa_uses: BTreeSet::new(),
        }
    }
    fn merge(&mut self, id: usize, incoming: Lattice) {
        let next = self.values[id].meet(incoming);
        if next != self.values[id] {
            self.values[id] = next;
            self.ssa_uses.extend(self.users[id].iter().copied())
        }
    }
    fn visit(&mut self, b: usize) {
        if std::mem::replace(&mut self.live[b], true) {
            return;
        }
        self.ssa_uses
            .extend((0..self.ir.blocks[b].steps.len()).map(|s| Use::Step(b, s)));
        self.ssa_uses.insert(Use::Term(b));
    }
    fn activate(&mut self, b: usize, ord: usize) {
        if !std::mem::replace(&mut self.edge_live[b][ord], true) {
            self.cfg_edges.push_back((b, ord))
        }
    }
    fn run(mut self) -> (Vec<Lattice>, Vec<bool>) {
        self.visit(self.ir.entry);
        loop {
            if let Some((b, ord)) = self.cfg_edges.pop_front() {
                let e = self.edges[b][ord];
                self.visit(e.target);
                self.ssa_uses
                    .extend((0..e.arguments.len()).map(|p| Use::Arg(b, ord, p)));
                continue;
            }
            match self.ssa_uses.pop_first() {
                Some(Use::Arg(b, o, p)) if self.edge_live[b][o] => {
                    let e = self.edges[b][o];
                    self.merge(
                        self.ir.blocks[e.target].parameters[p],
                        self.values[e.arguments[p]],
                    );
                }
                Some(Use::Step(b, s)) if self.live[b] => {
                    if let Some(op) = &self.ir.blocks[b].steps[s].op {
                        let v = if op.outputs.len() == 1 {
                            evaluate(op, &self.values)
                        } else {
                            Lattice::Overdefined
                        };
                        for &id in &op.outputs {
                            self.merge(id, v)
                        }
                    }
                }
                Some(Use::Term(b)) if self.live[b] => {
                    let t = &self.ir.blocks[b].terminator;
                    if let Some(ord) = chosen(t, &self.values) {
                        self.activate(b, ord)
                    } else if control(t).is_none_or(|v| self.values[v] != Lattice::Top) {
                        for o in 0..self.edges[b].len() {
                            self.activate(b, o)
                        }
                    }
                }
                Some(_) => {}
                None => {
                    // A cyclic, unresolved controlling formal is not proof that both paths are dead.
                    let pending: Vec<_> = self
                        .ir
                        .blocks
                        .iter()
                        .enumerate()
                        .filter(|(b, _)| self.live[*b])
                        .filter_map(|(_, b)| control(&b.terminator))
                        .filter(|&v| self.values[v] == Lattice::Top)
                        .collect();
                    if pending.is_empty() {
                        break;
                    }
                    for id in pending {
                        self.merge(id, Lattice::Overdefined)
                    }
                }
            }
        }
        (self.values, self.live)
    }
}
fn control(t: &Terminator) -> Option<usize> {
    match t {
        Terminator::If { condition, .. } => Some(*condition),
        Terminator::Table { selector, .. } => Some(*selector),
        _ => None,
    }
}
fn chosen(t: &Terminator, v: &[Lattice]) -> Option<usize> {
    let Lattice::Const(WasmVal::I32(n)) = v[control(t)?] else {
        return None;
    };
    match t {
        Terminator::If { .. } => Some(usize::from(n == 0)),
        Terminator::Table { arms, .. } => Some((n as usize).min(arms.len())),
        _ => None,
    }
}

fn visit_uses(t: &mut Terminator, mut val: impl FnMut(&mut usize), blocks: &[usize]) {
    fn edge(e: &mut fcmp_ir_interp::Edge, val: &mut impl FnMut(&mut usize), blocks: &[usize]) {
        e.target = blocks[e.target];
        e.arguments.iter_mut().for_each(val);
    }
    match t {
        Terminator::Jump(e) => edge(e, &mut val, blocks),
        Terminator::If {
            condition,
            taken,
            otherwise,
        } => {
            val(condition);
            edge(taken, &mut val, blocks);
            edge(otherwise, &mut val, blocks)
        }
        Terminator::Table {
            selector,
            arms,
            default,
        } => {
            val(selector);
            for e in arms {
                edge(e, &mut val, blocks)
            }
            edge(default, &mut val, blocks)
        }
        Terminator::Return(v) => v.iter_mut().for_each(val),
        Terminator::Trap => {}
    }
}

/// Verify the input SSA, solve executable edges and values to a fixed point,
/// and return the transformed graph consumed directly by the IR interpreter.
pub fn optimize(f: &Function) -> Result<(FuncIr, Changes), CompileError> {
    let mut ir = verify(f)?.lower();
    let (values, live) = Analysis::new(&ir).run();
    let mut changes = Changes::default();
    let mut ids = vec![0; live.len()];
    let mut count = 0;
    for (b, &on) in live.iter().enumerate() {
        if on {
            ids[b] = count;
            count += 1
        }
    }
    changes.blocks_removed = ir.blocks.len() - count;
    ir.entry = ids[ir.entry];
    let mut idx = 0;
    ir.blocks.retain(|_| {
        let keep = live[idx];
        idx += 1;
        keep
    });
    let mut aliases: Vec<usize> = (0..values.len()).collect();
    for b in &mut ir.blocks {
        if let Some(o) = chosen(&b.terminator, &values) {
            b.terminator = Terminator::Jump(b.terminator.edges()[o].clone());
            changes.branches_folded += 1
        }
        for step in &mut b.steps {
            let Some(op) = &mut step.op else { continue };
            let &[out] = op.outputs.as_slice() else {
                continue;
            };
            if let Some(v) = selected(op, &values) {
                aliases[out] = v;
                step.op = None;
                changes.selects_eliminated += 1;
            } else if let Lattice::Const(v) = values[out] {
                if constant(&op.opcode).is_none() {
                    op.opcode = materialize(v)?;
                    op.inputs.clear();
                    changes.constants_materialized += 1;
                }
            }
        }
    }
    // Aliases target dominating definitions, hence form a forest even across loop backedges.
    for v in 0..aliases.len() {
        let mut root = v;
        while root != aliases[root] {
            root = aliases[root]
        }
        let mut p = v;
        while p != root {
            let n = aliases[p];
            aliases[p] = root;
            p = n
        }
    }
    for b in &mut ir.blocks {
        for step in &mut b.steps {
            if let Some(op) = &mut step.op {
                for v in &mut op.inputs {
                    *v = aliases[*v]
                }
            }
        }
        visit_uses(&mut b.terminator, |v| *v = aliases[*v], &ids);
    }
    Ok((ir, changes))
}

/// Validate the entire module including resource and initializer rules, then
/// install optimized functions in the same program that will instantiate it.
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Vec<Changes>), CompileError> {
    let mut program = Program::compile(bytes)?;
    let transformed = fcmp_ssa_ir::from_wasm(bytes)?
        .iter()
        .map(optimize)
        .collect::<Result<Vec<_>, _>>()?;
    let (functions, changes) = transformed.into_iter().unzip();
    program.functions = functions;
    Ok((program, changes))
}
