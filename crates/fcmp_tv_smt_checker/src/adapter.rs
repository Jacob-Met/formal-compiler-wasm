use crate::*;
use fcmp_cfg_lifter::{FuncIr, Opcode, Operation, Terminator};
use fcmp_fuel_insert::{CompilerModule, Context, Executable};
use fcmp_instr_scalar::Immediate;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Copy, Debug)]
pub enum FuelMode {
    SourceOffsets,
    ExplicitGlobals,
}
#[derive(Clone, Debug)]
pub struct FunctionReport {
    pub accepted: bool,
    pub blocks: Vec<(usize, Verdict)>,
}
fn unproved(s: impl Into<String>) -> FunctionReport {
    FunctionReport {
        accepted: false,
        blocks: vec![(
            0,
            Verdict::Unproved {
                reason: s.into(),
                statistics: Statistics::default(),
            },
        )],
    }
}
fn integer(t: fcmp_abi::ValType) -> Option<Width> {
    match t {
        fcmp_abi::ValType::I32 => Some(Width::I32),
        fcmp_abi::ValType::I64 => Some(Width::I64),
        _ => None,
    }
}
pub fn validate_wasm(bytes: &[u8]) -> Result<()> {
    fcmp_ir_interp::Program::compile(bytes)?;
    for f in fcmp_ssa_ir::from_wasm(bytes)? {
        fcmp_ssa_ir::verify(&f)?;
    }
    Ok(())
}
fn uses(t: &Terminator) -> Vec<usize> {
    let mut out = t
        .edges()
        .iter()
        .flat_map(|e| e.arguments.iter().copied())
        .collect::<Vec<_>>();
    match t {
        Terminator::If { condition, .. }
        | Terminator::Table {
            selector: condition,
            ..
        } => out.push(*condition),
        Terminator::Return(v) => out.extend(v),
        _ => {}
    }
    out
}
fn shape(t: &Terminator) -> String {
    match t {
        Terminator::Trap => "trap".into(),
        Terminator::Return(v) => format!("return:{}", v.len()),
        Terminator::Jump(e) => format!("jump:{}:{}", e.target, e.arguments.len()),
        Terminator::If {
            taken, otherwise, ..
        } => format!(
            "if:{}:{}:{}:{}",
            taken.target,
            taken.arguments.len(),
            otherwise.target,
            otherwise.arguments.len()
        ),
        Terminator::Table { arms, default, .. } => format!(
            "table:{:?}:{:?}",
            arms.iter()
                .map(|e| (e.target, e.arguments.len()))
                .collect::<Vec<_>>(),
            (default.target, default.arguments.len())
        ),
    }
}
fn definitions(f: &FuncIr, bi: usize) -> BTreeSet<usize> {
    f.blocks[bi]
        .steps
        .iter()
        .filter_map(|s| s.op.as_ref())
        .flat_map(|o| o.outputs.iter().copied())
        .collect()
}
fn live_in(f: &FuncIr, bi: usize) -> BTreeSet<usize> {
    let defs = definitions(f, bi);
    f.blocks[bi]
        .steps
        .iter()
        .filter_map(|s| s.op.as_ref())
        .flat_map(|o| o.inputs.iter().copied())
        .chain(uses(&f.blocks[bi].terminator))
        .chain(f.blocks[bi].parameters.iter().copied())
        .filter(|v| !defs.contains(v) && !f.zeros.contains(v))
        .collect()
}
fn external(f: &FuncIr, bi: usize) -> BTreeSet<usize> {
    let defs = definitions(f, bi);
    let mut values = BTreeSet::new();
    for (i, b) in f.blocks.iter().enumerate() {
        if i != bi {
            for v in b
                .steps
                .iter()
                .filter_map(|s| s.op.as_ref())
                .flat_map(|o| o.inputs.iter().copied())
                .chain(uses(&b.terminator))
            {
                if defs.contains(&v) {
                    values.insert(v);
                }
            }
        }
    }
    values
}
/// Every block must prove. Changed CFG correspondence or unsupported instructions
/// are explicit rejections, never silently omitted proof obligations.
// These total bit-vector identities preserve every source step and its charge.
// Shared typed zero definitions give stable interfaces across producer aliases.
fn normalize_zero_identities(f: &mut FuncIr, z32: usize, z64: usize, common: usize) -> Result<()> {
    let n = f.value_types.len();
    let mut alias = (0..n).collect::<Vec<_>>();
    let mut constants = vec![None; n];
    for &v in &f.zeros {
        constants[v] = Some(0);
    }
    for o in f
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
    {
        if o.outputs.len() == 1 {
            if let Opcode::Scalar(i) = &o.opcode {
                constants[o.outputs[0]] = match (i.opcode, &i.immediate) {
                    (0x41, Immediate::Bits32(v)) => Some(*v as u64),
                    (0x42, Immediate::Bits64(v)) => Some(*v),
                    _ => None,
                };
            }
        }
    }
    for v in 0..n {
        if constants[v] == Some(0) {
            match f.value_types[v] {
                fcmp_abi::ValType::I32 => alias[v] = z32,
                fcmp_abi::ValType::I64 => alias[v] = z64,
                _ => {}
            }
        }
    }
    let root = |table: &[usize], mut v: usize| -> Result<usize> {
        for _ in 0..=table.len() {
            if table[v] == v {
                return Ok(v);
            }
            v = table[v];
        }
        Err(bad("cyclic identity aliases"))
    };
    for _ in 0..n {
        let mut changed = false;
        for o in f
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter_map(|s| s.op.as_ref())
        {
            if o.outputs.len() != 1 || o.inputs.len() != 2 {
                continue;
            }
            let out = o.outputs[0];
            let Opcode::Scalar(i) = &o.opcode else {
                continue;
            };
            let a = root(&alias, o.inputs[0])?;
            let b = root(&alias, o.inputs[1])?;
            let ca = constants[a];
            let cb = constants[b];
            let replacement = match i.opcode {
                0x6b | 0x73 if a == b => Some(z32),
                0x7d | 0x85 if a == b => Some(z64),
                0x6a | 0x7c | 0x72 | 0x84 | 0x73 | 0x85 if cb == Some(0) => Some(a),
                0x6a | 0x7c | 0x72 | 0x84 | 0x73 | 0x85 if ca == Some(0) => Some(b),
                0x6b | 0x7d if cb == Some(0) => Some(a),
                0x6c | 0x7e if cb == Some(1) => Some(a),
                0x6c | 0x7e if ca == Some(1) => Some(b),
                _ => None,
            };
            if let Some(v) = replacement {
                if v >= common && v != z32 && v != z64 {
                    continue;
                }
                if root(&alias, out)? != v {
                    alias[out] = v;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    for b in &mut f.blocks {
        for o in b.steps.iter_mut().filter_map(|s| s.op.as_mut()) {
            for v in &mut o.inputs {
                *v = root(&alias, *v)?;
            }
        }
        match &mut b.terminator {
            Terminator::Return(values) => {
                for v in values {
                    *v = root(&alias, *v)?;
                }
            }
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => *condition = root(&alias, *condition)?,
            _ => {}
        }
        let edges = match &mut b.terminator {
            Terminator::Jump(e) => vec![e],
            Terminator::If {
                taken, otherwise, ..
            } => vec![taken, otherwise],
            Terminator::Table { arms, default, .. } => arms.iter_mut().chain([default]).collect(),
            _ => vec![],
        };
        for e in edges {
            for v in &mut e.arguments {
                *v = root(&alias, *v)?;
            }
        }
    }
    Ok(())
}

pub fn validate_function(
    before: &FuncIr,
    after: &FuncIr,
    ctx: &Context,
    memory_bytes: u64,
    fuel: FuelMode,
    limits: Limits,
) -> Result<FunctionReport> {
    fcmp_opt_pipeline::verify_graph(before, ctx)?;
    fcmp_opt_pipeline::verify_graph(after, ctx)?;
    let mut before = clone_graph(before);
    let mut after = clone_graph(after);
    let common = before.value_types.len().min(after.value_types.len());
    let base = before.value_types.len().max(after.value_types.len());
    for f in [&mut before, &mut after] {
        f.value_types.resize(base + 2, fcmp_abi::ValType::I32);
        f.value_types[base + 1] = fcmp_abi::ValType::I64;
        f.zeros.extend([base, base + 1]);
        normalize_zero_identities(f, base, base + 1, common)?;
    }
    let before = coalesce(&before)?;
    let after = coalesce(&after)?;
    fcmp_opt_pipeline::verify_graph(&before, ctx)?;
    fcmp_opt_pipeline::verify_graph(&after, ctx)?;
    let before = &before;
    let after = &after;
    if before.function_index != after.function_index
        || before.signature != after.signature
        || before.entry != after.entry
        || before.blocks.len() != after.blocks.len()
        || before.arguments != after.arguments
        || before.zeros != after.zeros
    {
        return Ok(unproved("CFG/function correspondence changed"));
    }
    let globals = ctx
        .globals
        .iter()
        .map(|g| {
            integer(g.value).map(|width| Global {
                width,
                mutable: g.mutable,
            })
        })
        .collect::<Option<Vec<_>>>();
    let Some(globals) = globals else {
        return Ok(unproved("noninteger global state"));
    };
    let mut reports = vec![];
    for bi in 0..before.blocks.len() {
        let a = &before.blocks[bi];
        let b = &after.blocks[bi];
        if a.parameters != b.parameters || shape(&a.terminator) != shape(&b.terminator) {
            return Ok(unproved(format!("block {bi}: control interface changed")));
        }
        if matches!(fuel, FuelMode::SourceOffsets)
            && a.steps
                .iter()
                .map(|s| s.offset)
                .ne(b.steps.iter().map(|s| s.offset))
        {
            return Ok(unproved(format!(
                "block {bi}: source fuel schedule changed"
            )));
        }
        let ins = live_in(before, bi)
            .union(&live_in(after, bi))
            .copied()
            .collect::<Vec<_>>();
        let outs = external(before, bi)
            .union(&external(after, bi))
            .copied()
            .collect::<Vec<_>>();
        let mut inputs = vec![];
        for &v in &ins {
            let (Some(&a), Some(&b)) = (before.value_types.get(v), after.value_types.get(v)) else {
                return Ok(unproved(format!("block {bi}: new external value")));
            };
            if a != b {
                return Ok(unproved("external value type changed"));
            }
            let Some(width) = integer(a) else {
                return Ok(unproved("noninteger block input"));
            };
            inputs.push(width);
        }
        let ca = translate(before, bi, &ins, &outs, fuel);
        let cb = translate(after, bi, &ins, &outs, fuel);
        let (a, b) = match (ca, cb) {
            (Ok(a), Ok(b)) => (a, b),
            (Err(e), _) | (_, Err(e)) => return Ok(unproved(format!("block {bi}: {e}"))),
        };
        let contract = Contract {
            inputs,
            globals: globals.clone(),
            memory_bytes,
            assumptions: vec![],
        };
        reports.push((bi, check(&contract, &a, &b, limits)?));
    }
    Ok(FunctionReport {
        accepted: reports.iter().all(|(_, v)| v.is_proved()),
        blocks: reports,
    })
}
struct Builder {
    map: BTreeMap<usize, Reg>,
    next: Reg,
    block: Block,
}
impl Builder {
    fn fresh(&mut self) -> Reg {
        let v = self.next;
        self.next += 1;
        v
    }
    fn get(&self, id: usize) -> std::result::Result<Reg, String> {
        self.map
            .get(&id)
            .copied()
            .ok_or_else(|| format!("unmatched boundary/definition {id}"))
    }
    fn define(&mut self, id: usize) -> Reg {
        let v = self.fresh();
        self.map.insert(id, v);
        v
    }
}
fn translate(
    f: &FuncIr,
    bi: usize,
    ins: &[usize],
    outs: &[usize],
    fuel: FuelMode,
) -> std::result::Result<Block, String> {
    let mut b = Builder {
        map: ins.iter().enumerate().map(|(i, &v)| (v, i)).collect(),
        next: ins.len(),
        block: Block::default(),
    };
    for &v in &f.zeros {
        if let Some(width) = integer(f.value_types[v]) {
            let dst = b.define(v);
            b.block.instructions.push(Inst::Const {
                dst,
                width,
                bits: 0,
            });
        }
    }
    // Literal SSA definitions are immutable facts, including across fuel branches.
    // Materializing them in the proof adds no source step or runtime charge.
    for o in f
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
    {
        if o.outputs.len() != 1 {
            continue;
        }
        let Opcode::Scalar(i) = &o.opcode else {
            continue;
        };
        let value = match (i.opcode, &i.immediate) {
            (0x41, Immediate::Bits32(v)) => Some((Width::I32, *v as u64)),
            (0x42, Immediate::Bits64(v)) => Some((Width::I64, *v)),
            _ => None,
        };
        if let Some((width, bits)) = value {
            let dst = b.define(o.outputs[0]);
            b.block.instructions.push(Inst::Const { dst, width, bits });
        }
    }
    for step in &f.blocks[bi].steps {
        if matches!(fuel, FuelMode::SourceOffsets) {
            let cost = b.fresh();
            b.block.instructions.push(Inst::Const {
                dst: cost,
                width: Width::I64,
                bits: 1,
            });
            b.block.instructions.push(Inst::Charge { cost });
        }
        if let Some(op) = &step.op {
            operation(&mut b, op, f)?;
        }
    }
    let t = &f.blocks[bi].terminator;
    for e in t.edges() {
        for &v in &e.arguments {
            let r = b.get(v)?;
            b.block.outputs.push(r);
        }
    }
    match t {
        Terminator::Return(v) => {
            for &v in v {
                let r = b.get(v)?;
                b.block.outputs.push(r);
            }
        }
        Terminator::If { condition, .. } => {
            let src = b.get(*condition)?;
            let dst = b.fresh();
            b.block.instructions.push(Inst::Unary {
                dst,
                op: Unary::Eqz,
                a: src,
            });
            b.block.outputs.push(dst);
        }
        Terminator::Table { selector, .. } => {
            let r = b.get(*selector)?;
            b.block.outputs.push(r);
        }
        Terminator::Trap => b
            .block
            .instructions
            .push(Inst::Trap(TrapReason::UnreachableExecuted)),
        _ => {}
    }
    for &v in outs {
        let r = b.get(v)?;
        b.block.outputs.push(r);
    }
    Ok(b.block)
}
fn operation(b: &mut Builder, o: &Operation, f: &FuncIr) -> std::result::Result<(), String> {
    let Opcode::Scalar(i) = &o.opcode else {
        return Err("SIMD symbolic semantics unavailable".into());
    };
    if i.subopcode.is_some() {
        return Err("bulk/extended opcode symbolic semantics unavailable".into());
    }
    let args = o
        .inputs
        .iter()
        .map(|&r| b.get(r))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let a = |n: usize| {
        args.get(n)
            .copied()
            .ok_or_else(|| "operation arity".to_string())
    };
    let dst = if o.outputs.len() == 1 {
        Some(b.define(o.outputs[0]))
    } else {
        None
    };
    let d = || dst.ok_or_else(|| "operation result arity".to_string());
    let out_width = || {
        o.outputs
            .first()
            .and_then(|&r| integer(f.value_types[r]))
            .ok_or_else(|| "noninteger result".to_string())
    };
    let instruction = match (i.opcode, &i.immediate) {
        (0x41, Immediate::Bits32(v)) => Inst::Const {
            dst: d()?,
            width: Width::I32,
            bits: *v as u64,
        },
        (0x42, Immediate::Bits64(v)) => Inst::Const {
            dst: d()?,
            width: Width::I64,
            bits: *v,
        },
        (0x23, Immediate::Index(index)) => Inst::GetGlobal {
            dst: d()?,
            index: *index as usize,
        },
        (0x24, Immediate::Index(index)) => Inst::SetGlobal {
            index: *index as usize,
            value: a(0)?,
        },
        (0x1a, _) => return Ok(()),
        (0x1b | 0x1c, _) => Inst::Select {
            dst: d()?,
            condition: a(2)?,
            yes: a(0)?,
            no: a(1)?,
        },
        (0x45 | 0x50, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Eqz,
            a: a(0)?,
        },
        (0x67 | 0x79, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Clz,
            a: a(0)?,
        },
        (0x68 | 0x7a, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Ctz,
            a: a(0)?,
        },
        (0x69 | 0x7b, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Popcnt,
            a: a(0)?,
        },
        (0xa7, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Wrap32,
            a: a(0)?,
        },
        (0xac, _) => Inst::Unary {
            dst: d()?,
            op: Unary::ExtendS64,
            a: a(0)?,
        },
        (0xad, _) => Inst::Unary {
            dst: d()?,
            op: Unary::ExtendU64,
            a: a(0)?,
        },
        (0xc0 | 0xc2, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Sign8,
            a: a(0)?,
        },
        (0xc1 | 0xc3, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Sign16,
            a: a(0)?,
        },
        (0xc4, _) => Inst::Unary {
            dst: d()?,
            op: Unary::Sign32,
            a: a(0)?,
        },
        (0x28 | 0x29 | 0x2c..=0x35, Immediate::Mem(mem)) => {
            let (bytes, signed) = match i.opcode {
                0x28 => (4, false),
                0x29 => (8, false),
                0x2c | 0x30 => (1, true),
                0x2d | 0x31 => (1, false),
                0x2e | 0x32 => (2, true),
                0x2f | 0x33 => (2, false),
                0x34 => (4, true),
                _ => (4, false),
            };
            Inst::Load {
                dst: d()?,
                width: out_width()?,
                bytes,
                signed,
                address: a(0)?,
                offset: mem.offset,
                checked: true,
            }
        }
        (0x36 | 0x37 | 0x3a..=0x3e, Immediate::Mem(mem)) => {
            let bytes = match i.opcode {
                0x36 | 0x3e => 4,
                0x37 => 8,
                0x3a | 0x3c => 1,
                _ => 2,
            };
            Inst::Store {
                value: a(1)?,
                bytes,
                address: a(0)?,
                offset: mem.offset,
                checked: true,
            }
        }
        (code, _) => {
            let op = if (0x46..=0x4f).contains(&code) || (0x51..=0x5a).contains(&code) {
                let n = if code <= 0x4f {
                    code - 0x46
                } else {
                    code - 0x51
                } as usize;
                [
                    Binary::Eq,
                    Binary::Ne,
                    Binary::LtS,
                    Binary::LtU,
                    Binary::GtS,
                    Binary::GtU,
                    Binary::LeS,
                    Binary::LeU,
                    Binary::GeS,
                    Binary::GeU,
                ][n]
            } else {
                let code = if (0x7c..=0x8a).contains(&code) {
                    code - 0x12
                } else {
                    code
                };
                match code {
                    0x6a => Binary::Add,
                    0x6b => Binary::Sub,
                    0x6c => Binary::Mul,
                    0x6d => Binary::DivS,
                    0x6e => Binary::DivU,
                    0x6f => Binary::RemS,
                    0x70 => Binary::RemU,
                    0x71 => Binary::And,
                    0x72 => Binary::Or,
                    0x73 => Binary::Xor,
                    0x74 => Binary::Shl,
                    0x75 => Binary::ShrS,
                    0x76 => Binary::ShrU,
                    0x77 => Binary::Rotl,
                    0x78 => Binary::Rotr,
                    _ => return Err(format!("symbolic opcode 0x{:x} unavailable", i.opcode)),
                }
            };
            Inst::Binary {
                dst: d()?,
                op,
                a: a(0)?,
                b: a(1)?,
            }
        }
    };
    b.block.instructions.push(instruction);
    Ok(())
}
fn clone_graph(f: &FuncIr) -> FuncIr {
    FuncIr {
        function_index: f.function_index,
        signature: f.signature.clone(),
        value_types: f.value_types.clone(),
        arguments: f.arguments.clone(),
        zeros: f.zeros.clone(),
        entry: f.entry,
        blocks: f
            .blocks
            .iter()
            .map(|b| fcmp_cfg_lifter::Block {
                parameters: b.parameters.clone(),
                steps: b.steps.clone(),
                terminator: b.terminator.clone(),
            })
            .collect(),
    }
}
pub enum GuardResult<T> {
    Applied {
        pass_result: T,
        proofs: Vec<FunctionReport>,
    },
    Rejected {
        pass_result: T,
        proofs: Vec<FunctionReport>,
    },
}
/// Proposes a pass on an isolated executable and commits only verified graphs.
/// The original executable is untouched on rejection, error, or unwinding.
/// The module supplies scratch storage; only source-function graphs can be committed.
/// Contexts describe original functions. The memory size is an embedding contract.
pub fn apply_checked<'a, T>(
    exe: &mut Executable<'a>,
    module: &'a CompilerModule,
    contexts: &[Context],
    memory_bytes: u64,
    limits: Limits,
    pass: impl FnOnce(&mut Executable<'a>) -> Result<T>,
) -> Result<GuardResult<T>> {
    let before = exe
        .functions_mut()
        .iter()
        .map(clone_graph)
        .collect::<Vec<_>>();
    if before.len() != contexts.len() {
        return Err(bad("guard context/function count"));
    }
    let mut candidate = module.executable()?;
    if candidate.functions_mut().len() != before.len() {
        return Err(bad("guard scratch function count"));
    }
    for (slot, old) in candidate.functions_mut().iter_mut().zip(&before) {
        *slot = clone_graph(old);
    }
    let pass_result = pass(&mut candidate)?;
    if candidate.functions_mut().len() != before.len() {
        return Err(bad("pass changed function count"));
    }
    let mut proofs = vec![];
    for ((old, new), context) in before.iter().zip(candidate.functions_mut()).zip(contexts) {
        let mut image = context.clone();
        image.globals.push(fcmp_instr_scalar::Global {
            value: fcmp_abi::ValType::I64,
            mutable: true,
        });
        image.globals.push(fcmp_instr_scalar::Global {
            value: fcmp_abi::ValType::I32,
            mutable: true,
        });
        proofs.push(validate_function(
            old,
            new,
            &image,
            memory_bytes,
            FuelMode::ExplicitGlobals,
            limits,
        )?);
    }
    if proofs.iter().all(|p| p.accepted) {
        for (slot, proved) in exe
            .functions_mut()
            .iter_mut()
            .zip(candidate.functions_mut())
        {
            *slot = clone_graph(proved);
        }
        Ok(GuardResult::Applied {
            pass_result,
            proofs,
        })
    } else {
        Ok(GuardResult::Rejected {
            pass_result,
            proofs,
        })
    }
}
// Coalesce straight-line, single-predecessor chains. Preserve source steps and
// simultaneous block arguments, so aliases can reach their actual return.
fn coalesce(f: &FuncIr) -> Result<FuncIr> {
    let mut g = clone_graph(f);
    let n = g.blocks.len();
    let mut pred = vec![0usize; n];
    pred[g.entry] = 1;
    for b in &g.blocks {
        for e in b.terminator.edges() {
            pred[e.target] += 1;
        }
    }
    let mut alive = vec![true; n];
    let mut aliases = (0..g.value_types.len()).collect::<Vec<_>>();
    for bi in 0..n {
        if !alive[bi] {
            continue;
        }
        loop {
            let Terminator::Jump(edge) = &g.blocks[bi].terminator else {
                break;
            };
            let target = edge.target;
            if target == bi || !alive[target] || pred[target] != 1 {
                break;
            }
            let args = edge.arguments.clone();
            let next = std::mem::replace(
                &mut g.blocks[target],
                fcmp_cfg_lifter::Block {
                    parameters: vec![],
                    steps: vec![],
                    terminator: Terminator::Trap,
                },
            );
            for (param, arg) in next.parameters.into_iter().zip(args) {
                aliases[param] = arg;
            }
            g.blocks[bi].steps.extend(next.steps);
            g.blocks[bi].terminator = next.terminator;
            alive[target] = false;
        }
    }
    let resolve = |mut v: usize| -> Result<usize> {
        for _ in 0..=aliases.len() {
            if aliases[v] == v {
                return Ok(v);
            }
            v = aliases[v];
        }
        Err(bad("cyclic block-argument substitution"))
    };
    let mut map = vec![usize::MAX; n];
    let mut count = 0;
    for (i, on) in alive.iter().enumerate() {
        if *on {
            map[i] = count;
            count += 1;
        }
    }
    let mut blocks = vec![];
    for (i, mut b) in g.blocks.into_iter().enumerate() {
        if !alive[i] {
            continue;
        }
        for o in b.steps.iter_mut().filter_map(|s| s.op.as_mut()) {
            for v in &mut o.inputs {
                *v = resolve(*v)?;
            }
        }
        match &mut b.terminator {
            Terminator::Return(v) => {
                for v in v {
                    *v = resolve(*v)?;
                }
            }
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => *condition = resolve(*condition)?,
            _ => {}
        }
        let edges = match &mut b.terminator {
            Terminator::Jump(e) => vec![e],
            Terminator::If {
                taken, otherwise, ..
            } => vec![taken, otherwise],
            Terminator::Table { arms, default, .. } => arms.iter_mut().chain([default]).collect(),
            _ => vec![],
        };
        for e in edges {
            if map[e.target] == usize::MAX {
                return Err(bad("edge to coalesced block"));
            }
            e.target = map[e.target];
            for v in &mut e.arguments {
                *v = resolve(*v)?;
            }
        }
        blocks.push(b);
    }
    g.entry = map[g.entry];
    g.blocks = blocks;
    Ok(g)
}
