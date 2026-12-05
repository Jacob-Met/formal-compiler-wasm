//! Reachability-aware KnownBits and unsigned intervals over verified Wasm SSA.
//! Effects, source fuel steps, traps, and edge argument transfers remain in place.
#![forbid(unsafe_code)]
mod domain;
pub use domain::{Binary, Facts, KnownBits};
use fcmp_abi::{CompileError, ValType};
use fcmp_domtree::DominatorTree;
use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_ir_interp::{Edge, FuncIr, Opcode, Operation, Program, Terminator};
use fcmp_ssa_ir::{from_wasm, verify, Function};
type Result<T> = std::result::Result<T, CompileError>;
fn width(t: ValType) -> Option<u8> {
    match t {
        ValType::I32 => Some(32),
        ValType::I64 => Some(64),
        _ => None,
    }
}
fn binary(code: u8) -> Option<Binary> {
    Some(match code {
        0x71 | 0x83 => Binary::And,
        0x72 | 0x84 => Binary::Or,
        0x73 | 0x85 => Binary::Xor,
        0x6a | 0x7c => Binary::Add,
        0x74 | 0x86 => Binary::Shl,
        0x75 | 0x87 => Binary::ShrS,
        0x76 | 0x88 => Binary::ShrU,
        0x49 | 0x54 => Binary::Ult,
        _ => return None,
    })
}
fn plain(code: u8) -> bool {
    binary(code).is_some()
        || matches!(
            code,
            0x45 | 0x50 | 0xa7 | 0xac | 0xad | 0xc0..=0xc4 | 0x1b | 0x1c
        )
}
fn eval(op: &Operation, w: u8, vals: &[Option<Facts>]) -> Option<Facts> {
    let Opcode::Scalar(i) = &op.opcode else {
        return Facts::unknown(w);
    };
    let arg = |n: usize| op.inputs.get(n).and_then(|&v| vals[v]);
    if let Some(b) = binary(i.opcode) {
        if op.inputs[0] == op.inputs[1] {
            match b {
                Binary::Ult | Binary::Xor => return Facts::constant(w, 0),
                Binary::And | Binary::Or => return arg(0),
                _ => {}
            }
        }
        return arg(0)?.apply(b, arg(1)?);
    }
    match (i.opcode, &i.immediate) {
        (0x41, Immediate::Bits32(x)) => Facts::constant(w, u64::from(*x)),
        (0x42, Immediate::Bits64(x)) => Facts::constant(w, *x),
        (0xa7 | 0xad, _) => arg(0)?.resize(w, false),
        (0xac, _) => arg(0)?.resize(w, true),
        (c @ 0xc0..=0xc4, _) => {
            let n = match c {
                0xc0 | 0xc2 => 8,
                0xc1 | 0xc3 => 16,
                _ => 32,
            };
            arg(0)?.resize(n, false)?.resize(w, true)
        }
        (0x45 | 0x50, _) => {
            let (a, b) = arg(0)?.interval();
            if a > 0 {
                Facts::constant(32, 0)
            } else if b == 0 {
                Facts::constant(32, 1)
            } else {
                Facts::unsigned_interval(32, 0, 1)
            }
        }
        (0x1b | 0x1c, _) => {
            let (lo, hi) = arg(2)?.interval();
            if hi == 0 {
                arg(1)
            } else if lo > 0 {
                arg(0)
            } else {
                let a = arg(0)?;
                a.join(arg(1)?)
            }
        }
        // These loads still execute and trap; only their normal result is constrained.
        (0x2d | 0x31, _) => Facts::unsigned_interval(w, 0, 255),
        (0x2f | 0x33, _) => Facts::unsigned_interval(w, 0, 65535),
        (0x35, _) => Facts::unsigned_interval(w, 0, u64::from(u32::MAX)),
        _ => Facts::unknown(w),
    }
}
fn outgoing<'a>(term: &'a Terminator, v: &[Option<Facts>]) -> Vec<&'a Edge> {
    match term {
        Terminator::If {
            condition,
            taken,
            otherwise,
        } => match v[*condition].map(Facts::interval) {
            None => vec![],
            Some((_, 0)) => vec![otherwise],
            Some((lo, _)) if lo > 0 => vec![taken],
            Some(_) => vec![taken, otherwise],
        },
        Terminator::Table {
            selector,
            arms,
            default,
        } => {
            let Some(f) = v[*selector] else { return vec![] };
            let mut edges: Vec<_> = arms
                .iter()
                .enumerate()
                .filter_map(|(i, e)| f.contains(i as u64).then_some(e))
                .collect();
            if f.interval().1 >= arms.len() as u64 {
                edges.push(default)
            }
            edges
        }
        _ => term.edges(),
    }
}
fn merge(slot: &mut Option<Facts>, next: Option<Facts>, widen: bool) -> bool {
    let Some(n) = next else { return false };
    let value = Some(slot.map_or(n, |s| s.union(n, widen)));
    if value == *slot {
        return false;
    }
    *slot = value;
    true
}
struct Analysis {
    values: Vec<Option<Facts>>,
    reachable: Vec<bool>,
}
fn analyze(ir: &FuncIr) -> Result<Analysis> {
    let dom = DominatorTree::from_function(ir)?;
    let mut v = vec![None; ir.value_types.len()];
    for &id in &ir.arguments {
        v[id] = width(ir.value_types[id]).and_then(Facts::unknown)
    }
    for &id in &ir.zeros {
        v[id] = width(ir.value_types[id]).and_then(|w| Facts::constant(w, 0))
    }
    let mut reached = vec![false; ir.blocks.len()];
    reached[ir.entry] = true;
    let mut visits = vec![0u8; v.len()];
    let mut sweeps = 0usize;
    loop {
        sweeps = sweeps.saturating_add(1);
        let mut change = false;
        for &b in dom.reverse_postorder() {
            if !reached[b] {
                continue;
            }
            let block = &ir.blocks[b];
            for op in block.steps.iter().filter_map(|s| s.op.as_ref()) {
                for &id in &op.outputs {
                    if let Some(w) = width(ir.value_types[id]) {
                        let n = eval(op, w, &v);
                        change |= merge(&mut v[id], n, false)
                    }
                }
            }
            for edge in outgoing(&block.terminator, &v) {
                let d = edge.target;
                // The late fallback also bounds irreducible edited SSA graphs.
                let backedge = dom.dominates(d, b)
                    || dom.loop_depth(d) > 0
                    || sweeps > ir.blocks.len().saturating_add(1);
                if !reached[d] {
                    reached[d] = true;
                    change = true
                }
                // Snapshot incoming arguments before applying simultaneous phi transfers.
                let incoming: Vec<_> = edge.arguments.iter().map(|&i| v[i]).collect();
                for (&p, n) in ir.blocks[d].parameters.iter().zip(incoming) {
                    if merge(&mut v[p], n, visits[p] >= 3 && backedge) {
                        visits[p] = visits[p].saturating_add(1);
                        change = true
                    }
                }
            }
        }
        if !change {
            break;
        }
    }
    Ok(Analysis {
        values: v,
        reachable: reached,
    })
}
#[derive(Default, Debug, Copy, Clone)]
pub struct Changes {
    pub redundant_ops: usize,
    pub constants: usize,
    pub branches: usize,
}
fn root(alias: &[usize], mut v: usize) -> usize {
    while alias[v] != v {
        v = alias[v]
    }
    v
}
fn identity(op: &Operation, code: u8, values: &[Option<Facts>], w: u8) -> Option<usize> {
    let [a, b] = *op.inputs.as_slice() else {
        return None;
    };
    let x = values[a]?;
    let y = values[b]?;
    let m = u64::MAX >> (64 - w);
    let xa = x.known();
    let ya = y.known();
    match binary(code)? {
        Binary::And if !xa.zero_mask & !ya.one_mask & m == 0 => Some(a),
        Binary::And if !ya.zero_mask & !xa.one_mask & m == 0 => Some(b),
        Binary::Or if !ya.zero_mask & !xa.one_mask & m == 0 => Some(a),
        Binary::Or if !xa.zero_mask & !ya.one_mask & m == 0 => Some(b),
        Binary::Add | Binary::Xor if y.singleton() == Some(0) => Some(a),
        Binary::Add | Binary::Xor if x.singleton() == Some(0) => Some(b),
        _ => None,
    }
}
pub fn optimize(f: &Function) -> Result<(FuncIr, Changes)> {
    let mut ir = verify(f)?.lower();
    let a = analyze(&ir)?;
    let mut alias: Vec<_> = (0..ir.value_types.len()).collect();
    let mut stats = Changes::default();
    for (bi, b) in ir.blocks.iter_mut().enumerate() {
        if !a.reachable[bi] {
            continue;
        }
        for s in &mut b.steps {
            let Some(op) = &s.op else { continue };
            let Opcode::Scalar(i) = &op.opcode else {
                continue;
            };
            let [out] = *op.outputs.as_slice() else {
                continue;
            };
            let Some(w) = width(ir.value_types[out]) else {
                continue;
            };
            if !plain(i.opcode) {
                continue;
            }
            if let Some(v) = identity(op, i.opcode, &a.values, w) {
                alias[out] = v;
                s.op = None;
                stats.redundant_ops += 1;
                continue;
            }
            if let Some(x) = a.values[out].and_then(Facts::singleton) {
                let (code, imm) = if w == 32 {
                    (0x41, Immediate::Bits32(x as u32))
                } else {
                    (0x42, Immediate::Bits64(x))
                };
                s.op = Some(Operation {
                    opcode: Opcode::Scalar(Instruction {
                        opcode: code,
                        immediate: imm,
                        subopcode: None,
                    }),
                    inputs: vec![],
                    outputs: vec![out],
                });
                stats.constants += 1;
            }
        }
        if matches!(
            b.terminator,
            Terminator::If { .. } | Terminator::Table { .. }
        ) {
            let choices = outgoing(&b.terminator, &a.values);
            if let [only] = choices.as_slice() {
                b.terminator = Terminator::Jump((*only).clone());
                stats.branches += 1
            }
        }
    }
    let rewrite = |vs: &mut Vec<usize>| {
        for v in vs {
            *v = root(&alias, *v)
        }
    };
    for b in &mut ir.blocks {
        for op in b.steps.iter_mut().filter_map(|s| s.op.as_mut()) {
            rewrite(&mut op.inputs)
        }
        match &mut b.terminator {
            Terminator::Jump(e) => rewrite(&mut e.arguments),
            Terminator::If {
                condition,
                taken,
                otherwise,
            } => {
                *condition = root(&alias, *condition);
                rewrite(&mut taken.arguments);
                rewrite(&mut otherwise.arguments)
            }
            Terminator::Table {
                selector,
                arms,
                default,
            } => {
                *selector = root(&alias, *selector);
                for e in arms {
                    rewrite(&mut e.arguments)
                }
                rewrite(&mut default.arguments)
            }
            Terminator::Return(v) => rewrite(v),
            Terminator::Trap => {}
        }
    }
    Ok((ir, stats))
}
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Changes)> {
    let f = from_wasm(bytes)?;
    let mut p = Program::compile(bytes)?;
    let mut total = Changes::default();
    p.functions = f
        .iter()
        .map(|f| {
            let (ir, s) = optimize(f)?;
            total.constants += s.constants;
            total.redundant_ops += s.redundant_ops;
            total.branches += s.branches;
            Ok(ir)
        })
        .collect::<Result<_>>()?;
    Ok((p, total))
}
