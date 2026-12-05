//! Scalar A64 selection. Leaves use caller-saved X0..X15 and V0. Status in W1
//! (0 = success, 1 = divide by zero, 2 = signed overflow, 3 = fuel exhausted),
//! scalar result in X0. X16 carries remaining Wasm fuel in and out.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ValType};
use fcmp_instr_scalar::Immediate;
use fcmp_ssa_ir::{Function, Opcode, Terminator, ValueId};
pub use fcmp_strength_reduce::Width;
use std::collections::{BTreeMap, BTreeSet};

fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
type Result<T> = std::result::Result<T, CompileError>;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Madd,
    Msub,
    And,
    Or,
    Xor,
    Shl,
    ShrS,
    ShrU,
    DivS,
    DivU,
    RemS,
    RemU,
    Ctz,
    Clz,
    Popcnt,
    ShiftAdd(u8),
    ExtendAdd(u8),
    ExtendU,
    Const(u64),
}
fn rr(base: u32, d: u8, n: u8, m: u8) -> u32 {
    base | u32::from(m) << 16 | u32::from(n) << 5 | u32::from(d)
}
fn branch(base: u32, offset: i32) -> u32 {
    base | (((offset as u32) & 0x7ffff) << 5)
}
fn mov_const(out: &mut Vec<u32>, width: Width, d: u8, value: u64) {
    let sf = if width == Width::I64 { 1 << 31 } else { 0 };
    for k in 0..(width.bits() / 16) {
        let imm = ((value >> (k * 16)) & 0xffff) as u32;
        if k == 0 || imm != 0 {
            out.push(
                sf | if k == 0 { 0x52800000 } else { 0x72800000 }
                    | (k << 21)
                    | (imm << 5)
                    | u32::from(d),
            );
        }
    }
}
/// Emit one operation to D with inputs N, M, A respectively. D may alias any
/// input. X14/X15 and V0 are selector scratch; trap paths terminate the leaf.
pub fn select(op: Op, width: Width, d: u8, n: u8, m: u8, a: u8) -> Result<Vec<u32>> {
    if [d, n, m, a].iter().any(|&r| r > 13) {
        return Err(bad("register outside scalar allocation set"));
    }
    let sf = if width == Width::I64 { 1 << 31 } else { 0 };
    let mut out = vec![];
    match op {
        Op::Const(v) => mov_const(&mut out, width, d, v),
        Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor | Op::Shl | Op::ShrS | Op::ShrU => {
            let base = match op {
                Op::Add => 0x0b000000,
                Op::Sub => 0x4b000000,
                Op::And => 0x0a000000,
                Op::Or => 0x2a000000,
                Op::Xor => 0x4a000000,
                Op::Shl => 0x1ac02000,
                Op::ShrS => 0x1ac02800,
                _ => 0x1ac02400,
            };
            out.push(rr(sf | base, d, n, m));
        }
        Op::Madd | Op::Msub | Op::Mul => {
            let acc = if op == Op::Mul { 31 } else { a };
            out.push(rr(
                sf | 0x1b000000 | (u32::from(acc) << 10) | if op == Op::Msub { 1 << 15 } else { 0 },
                d,
                n,
                m,
            ));
        }
        Op::ShiftAdd(shift) if u32::from(shift) < width.bits() => {
            out.push(rr(sf | 0x0b000000 | (u32::from(shift) << 10), d, n, m))
        }
        Op::ExtendAdd(shift) if width == Width::I64 && shift <= 4 => {
            out.push(rr(0x8b204000 | (u32::from(shift) << 10), d, n, m))
        }
        Op::ExtendU => out.push(rr(0x2a000000, d, 31, n)),
        Op::Ctz | Op::Clz => {
            if op == Op::Ctz {
                out.push(sf | 0x5ac00000 | u32::from(n) << 5 | u32::from(d));
            }
            let src = if op == Op::Ctz { d } else { n };
            out.push(sf | 0x5ac01000 | u32::from(src) << 5 | u32::from(d));
        }
        Op::Popcnt => {
            // FMOV clears the upper D bits for a W input and the entire high lane.
            out.extend([
                if width == Width::I64 {
                    0x9e670000
                } else {
                    0x1e270000
                } | (u32::from(n) << 5),
                0x0e205800,
                0x0e31b800,
                0x0e013c00 | u32::from(d),
            ]);
        }
        Op::DivS | Op::DivU | Op::RemS | Op::RemU => {
            let zero = out.len();
            out.push(0);
            if op == Op::DivS {
                // Compare the divisor with -1, then the dividend with signed MIN.
                out.push(sf | 0x3100041f | u32::from(m) << 5);
                let non_overflow = out.len();
                out.push(0);
                mov_const(&mut out, width, 14, 1u64 << (width.bits() - 1));
                out.push(rr(sf | 0x6b00001f, 31, n, 14));
                out.push(branch(0x54000001, 3));
                out.extend([0x52800041, 0xd65f03c0]); // W1=2; RET
                let normal = out.len();
                out[non_overflow] = branch(0x54000001, (normal - non_overflow) as i32);
            }
            let div = if matches!(op, Op::DivS | Op::RemS) {
                0x1ac00c00
            } else {
                0x1ac00800
            };
            if matches!(op, Op::RemS | Op::RemU) {
                out.push(rr(sf | div, 14, n, m));
                out.push(rr(sf | 0x1b008000 | u32::from(n) << 10, d, 14, m));
            } else {
                out.push(rr(sf | div, d, n, m));
            }
            // B past the local trap stub on normal completion.
            out.push(0x14000003);
            out[zero] = branch(sf | 0x34000000 | u32::from(m), (out.len() - zero) as i32);
            out.extend([0x52800021, 0xd65f03c0]);
        }
        _ => return Err(bad("invalid shift or operation width")),
    }
    Ok(out)
}

pub struct Code {
    pub words: Vec<u32>,
    pub inputs: usize,
    pub result_type: ValType,
}
/// Select verified, straight-line scalar SSA functions with up to eight integer
/// arguments in X0..X7. Return error for control flow or opcodes this slice does
/// not implement. No stack, callee-saved register or linear-memory writes.
pub fn compile(bytes: &[u8]) -> Result<Vec<Code>> {
    fcmp_ir_interp::Program::compile(bytes)?;
    fcmp_ssa_ir::from_wasm(bytes)?.iter().map(lower).collect()
}
#[derive(Clone)]
struct Node {
    op: Op,
    args: Vec<ValueId>,
    width: Width,
}
fn integer(t: ValType) -> Result<Width> {
    match t {
        ValType::I32 => Ok(Width::I32),
        ValType::I64 => Ok(Width::I64),
        _ => Err(bad("expected integer scalar")),
    }
}
fn lower(f: &Function) -> Result<Code> {
    fcmp_ssa_ir::verify(f)?;
    if f.arguments.len() > 8 || f.signature.results.len() != 1 {
        return Err(bad("unsupported leaf signature"));
    }
    let ret = f.signature.results[0];
    integer(ret)?;
    let mut regs = BTreeMap::new();
    for (i, &(id, t)) in f.arguments.iter().enumerate() {
        integer(t)?;
        regs.insert(id, i as u8);
    }
    let mut defs = BTreeMap::new();
    let mut order = vec![];
    for &(id, t) in &f.zeros {
        defs.insert(
            id,
            Node {
                op: Op::Const(0),
                args: vec![],
                width: integer(t)?,
            },
        );
        order.push(id);
    }
    let mut costs = BTreeMap::new();
    let mut steps = 0u64;
    let mut aliases = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut block = f.entry;
    let result = loop {
        if !visited.insert(block) {
            return Err(bad("cyclic scalar leaf"));
        }
        let b = f.blocks.get(block.0).ok_or_else(|| bad("invalid block"))?;
        for ins in &b.instructions {
            steps = steps
                .checked_add(1)
                .ok_or_else(|| bad("source fuel overflow"))?;
            let Some(i) = ins.operation else { continue };
            let operation = f.operation(i).ok_or_else(|| bad("unknown operation"))?;
            let Opcode::Scalar(inst) = operation.opcode() else {
                return Err(bad("SIMD input"));
            };
            if inst.opcode == 0x1a {
                continue;
            }
            let &[(id, t)] = ins.results.as_slice() else {
                return Err(bad("expected one scalar result"));
            };
            let op = match inst.opcode {
                0x41 | 0x42 => match inst.immediate {
                    Immediate::Bits32(v) => Op::Const(v.into()),
                    Immediate::Bits64(v) => Op::Const(v),
                    _ => return Err(bad("integer immediate")),
                },
                0xad => Op::ExtendU,
                0x67 | 0x79 => Op::Clz,
                0x68 | 0x7a => Op::Ctz,
                0x69 | 0x7b => Op::Popcnt,
                0x6a | 0x7c => Op::Add,
                0x6b | 0x7d => Op::Sub,
                0x6c | 0x7e => Op::Mul,
                0x6d | 0x7f => Op::DivS,
                0x6e | 0x80 => Op::DivU,
                0x6f | 0x81 => Op::RemS,
                0x70 | 0x82 => Op::RemU,
                0x71 | 0x83 => Op::And,
                0x72 | 0x84 => Op::Or,
                0x73 | 0x85 => Op::Xor,
                0x74 | 0x86 => Op::Shl,
                0x75 | 0x87 => Op::ShrS,
                0x76 | 0x88 => Op::ShrU,
                _ => return Err(bad("unsupported scalar op")),
            };
            costs.insert(id, steps);
            defs.insert(
                id,
                Node {
                    op,
                    width: integer(t)?,
                    args: ins
                        .args
                        .iter()
                        .map(|x| *aliases.get(x).unwrap_or(x))
                        .collect(),
                },
            );
            order.push(id);
        }
        match &b.terminator {
            Terminator::Return(ids) if ids.len() == 1 => {
                break *aliases.get(&ids[0]).unwrap_or(&ids[0])
            }
            Terminator::Jump(e) => {
                let dest = f.blocks.get(e.block.0).ok_or_else(|| bad("bad jump"))?;
                let copies: Vec<_> = dest
                    .params
                    .iter()
                    .zip(&e.args)
                    .map(|((p, _), a)| (*p, *aliases.get(a).unwrap_or(a)))
                    .collect();
                aliases.extend(copies);
                block = e.block;
            }
            _ => return Err(bad("unsupported scalar control flow")),
        }
    };
    emit(
        order,
        defs,
        regs,
        result,
        ret,
        f.arguments.len(),
        &costs,
        steps,
    )
}
fn combine(defs: &BTreeMap<ValueId, Node>, node: &Node) -> Node {
    if !matches!(node.op, Op::Add | Op::Sub) {
        return node.clone();
    }
    let [left, right] = node.args.as_slice() else {
        return node.clone();
    };
    for (acc, value) in [(*left, *right), (*right, *left)] {
        if node.op == Op::Sub && acc != *left {
            continue;
        }
        let Some(base) = defs.get(&value) else {
            continue;
        };
        if base.op == Op::Mul {
            let mut args = base.args.clone();
            args.push(acc);
            return Node {
                op: if node.op == Op::Sub {
                    Op::Msub
                } else {
                    Op::Madd
                },
                args,
                width: node.width,
            };
        }
        if node.op != Op::Add {
            continue;
        }
        let (index, shift) = if base.op == Op::Shl {
            let [index, imm] = base.args.as_slice() else {
                continue;
            };
            let Some(Node {
                op: Op::Const(v), ..
            }) = defs.get(imm)
            else {
                continue;
            };
            (*index, (v % u64::from(node.width.bits())) as u8)
        } else {
            (value, 0)
        };
        if let Some(Node {
            op: Op::ExtendU,
            args,
            ..
        }) = defs.get(&index)
        {
            if shift <= 4 && node.width == Width::I64 {
                return Node {
                    op: Op::ExtendAdd(shift),
                    args: vec![acc, args[0]],
                    width: node.width,
                };
            }
        }
        if base.op == Op::Shl {
            return Node {
                op: Op::ShiftAdd(shift),
                args: vec![acc, index],
                width: node.width,
            };
        }
    }
    node.clone()
}

// X16 carries the Wasm fuel budget in and out. Batch unobservable pure steps
// up to the next source trap or return, preserving exact trap precedence.
fn charge(out: &mut Vec<u32>, cost: u64) {
    if cost == 0 {
        return;
    }
    mov_const(out, Width::I64, 15, cost);
    out.push(rr(0xeb000000, 16, 16, 15));
    out.extend([branch(0x54000002, 4), 0xd2800010, 0x52800061, 0xd65f03c0]);
}
fn emit(
    order: Vec<ValueId>,
    defs: BTreeMap<ValueId, Node>,
    mut regs: BTreeMap<ValueId, u8>,
    result: ValueId,
    ret: ValType,
    inputs: usize,
    costs: &BTreeMap<ValueId, u64>,
    steps: u64,
) -> Result<Code> {
    let mut uses = BTreeMap::from([(result, 1usize)]);
    let mut sequence = vec![];
    for id in order.into_iter().rev() {
        let n = combine(&defs, &defs[&id]);
        if !uses.contains_key(&id) && !matches!(n.op, Op::DivS | Op::DivU | Op::RemS | Op::RemU) {
            continue;
        }
        for &a in &n.args {
            *uses.entry(a).or_default() += 1;
        }
        sequence.push((id, n));
    }
    regs.retain(|id, _| uses.contains_key(id));
    let mut words = vec![];
    let mut charged = 0;
    for (id, n) in sequence.into_iter().rev() {
        let mut args = [0; 3];
        for (slot, v) in args.iter_mut().zip(&n.args) {
            *slot = *regs.get(v).ok_or_else(|| bad("undefined register input"))?;
            let count = uses.get_mut(v).ok_or_else(|| bad("missing use"))?;
            *count -= 1;
            if *count == 0 {
                regs.remove(v);
            }
        }
        let d = (0..14)
            .find(|r| !regs.values().any(|x| x == r))
            .ok_or_else(|| bad("scalar leaf requires a spill"))?;
        if matches!(n.op, Op::DivS | Op::DivU | Op::RemS | Op::RemU) {
            let now = costs[&id];
            charge(&mut words, now - charged);
            charged = now;
        }
        words.extend(select(n.op, n.width, d, args[0], args[1], args[2])?);
        if uses.get(&id).copied().unwrap_or(0) > 0 {
            regs.insert(id, d);
        }
    }
    charge(&mut words, steps - charged);
    let src = *regs
        .get(&result)
        .ok_or_else(|| bad("missing return register"))?;
    words.push(rr(
        if ret == ValType::I64 {
            0xaa000000
        } else {
            0x2a000000
        },
        0,
        31,
        src,
    ));
    words.extend([0x52800001, 0xd65f03c0]);
    Ok(Code {
        words,
        inputs,
        result_type: ret,
    })
}
