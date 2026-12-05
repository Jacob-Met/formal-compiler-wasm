use crate::{bad, Context, FuncSig, Result, ValType};
use fcmp_cfg_lifter::{FuncIr, Opcode, Terminator};
use fcmp_domtree::DominatorTree;
use fcmp_instr_scalar::{Immediate, Instruction};
use std::collections::HashSet;
const GLOBAL: usize = usize::MAX;
fn define(defs: &mut [Option<(usize, usize)>], id: usize, block: usize, at: usize) -> Result<()> {
    let slot = defs
        .get_mut(id)
        .ok_or_else(|| bad("definition outside value table"))?;
    if slot.replace((block, at)).is_some() {
        return Err(bad("duplicate SSA definition"));
    }
    Ok(())
}
fn ty(f: &FuncIr, id: usize) -> Result<ValType> {
    f.value_types
        .get(id)
        .copied()
        .ok_or_else(|| bad("value outside type table"))
}
fn use_value(
    defs: &[Option<(usize, usize)>],
    dom: &DominatorTree,
    id: usize,
    block: usize,
    at: usize,
) -> Result<()> {
    let (owner, pos) = defs
        .get(id)
        .copied()
        .flatten()
        .ok_or_else(|| bad("undefined SSA use"))?;
    if owner == GLOBAL {
        return Ok(());
    }
    if owner == block {
        if pos > at {
            return Err(bad("SSA use before definition"));
        }
    } else if dom.interval(block).is_some() && !dom.dominates(owner, block) {
        return Err(bad("SSA definition does not dominate use"));
    }
    Ok(())
}
/// Check value bounds, unique definitions, dominance, edge arity/types,
/// terminators and actual Wasm operation signatures. Context includes fuel globals.
pub fn verify_graph(f: &FuncIr, ctx: &Context) -> Result<()> {
    if f.blocks.is_empty() || f.entry >= f.blocks.len() {
        return Err(bad("invalid entry block"));
    }
    if !f.blocks[f.entry].parameters.is_empty() {
        return Err(bad("entry has block arguments"));
    }
    let sig_index = *ctx
        .functions
        .get(f.function_index as usize)
        .ok_or_else(|| bad("unknown function index"))? as usize;
    if ctx.types.get(sig_index) != Some(&f.signature) {
        return Err(bad("function signature mismatch"));
    }
    if f.arguments
        .iter()
        .map(|&v| ty(f, v))
        .collect::<Result<Vec<_>>>()?
        != f.signature.params
    {
        return Err(bad("function argument types"));
    }
    let mut defs = vec![None; f.value_types.len()];
    for &v in f.arguments.iter().chain(&f.zeros) {
        define(&mut defs, v, GLOBAL, 0)?;
    }
    for (bi, b) in f.blocks.iter().enumerate() {
        for &v in &b.parameters {
            define(&mut defs, v, bi, 0)?;
        }
        for (i, s) in b.steps.iter().enumerate() {
            if let Some(op) = &s.op {
                for &v in &op.outputs {
                    define(&mut defs, v, bi, i + 1)?;
                }
            }
        }
        for e in b.terminator.edges() {
            let target = f
                .blocks
                .get(e.target)
                .ok_or_else(|| bad("edge target out of range"))?;
            if e.arguments.len() != target.parameters.len() {
                return Err(bad("edge argument arity"));
            }
            for (&a, &p) in e.arguments.iter().zip(&target.parameters) {
                if ty(f, a)? != ty(f, p)? {
                    return Err(bad("edge argument type"));
                }
            }
        }
    }
    let dom = DominatorTree::from_function(f)?;
    let mut checked = HashSet::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        for (i, s) in b.steps.iter().enumerate() {
            if let Some(op) = &s.op {
                for &v in &op.inputs {
                    use_value(&defs, &dom, v, bi, i)?;
                }
                let inputs = op
                    .inputs
                    .iter()
                    .map(|&v| ty(f, v))
                    .collect::<Result<Vec<_>>>()?;
                let outputs = op
                    .outputs
                    .iter()
                    .map(|&v| ty(f, v))
                    .collect::<Result<Vec<_>>>()?;
                let key = format!("{:?}:{inputs:?}:{outputs:?}", op.opcode);
                if checked.insert(key) {
                    match &op.opcode {
                        Opcode::Scalar(i) => {
                            if matches!(i.opcode,0x00..=0x0f|0x20..=0x22) {
                                return Err(bad("control/local opcode in SSA operation"));
                            }
                            let mut body = Vec::new();
                            for n in 0..inputs.len() {
                                body.push(0x20);
                                uleb(n as u64, &mut body);
                            }
                            let mut encoded = Vec::new();
                            encode(i, &mut encoded)?;
                            let (decoded, n) = fcmp_instr_scalar::decode_one(&encoded)?;
                            if decoded != *i || n != encoded.len() {
                                return Err(bad("noncanonical SSA instruction"));
                            }
                            body.extend(encoded);
                            body.push(0x0b);
                            fcmp_instr_scalar::validate_body(
                                &body,
                                ctx,
                                &FuncSig::new(inputs, outputs),
                                &[],
                            )?;
                        }
                        Opcode::Simd(i) => {
                            let (args, result) = i.signature();
                            if inputs != args || outputs != result.into_iter().collect::<Vec<_>>() {
                                return Err(bad("SIMD signature mismatch"));
                            }
                            if i.mnemonic().contains("load") || i.mnemonic().contains("store") {
                                if ctx.memory_count != 1 {
                                    return Err(bad("SIMD memory missing"));
                                }
                            }
                        }
                    }
                }
            }
        }
        let at = b.steps.len();
        for e in b.terminator.edges() {
            for &v in &e.arguments {
                use_value(&defs, &dom, v, bi, at)?;
            }
        }
        match &b.terminator {
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => {
                use_value(&defs, &dom, *condition, bi, at)?;
                if ty(f, *condition)? != ValType::I32 {
                    return Err(bad("branch selector is not i32"));
                }
            }
            Terminator::Return(values) => {
                for &v in values {
                    use_value(&defs, &dom, v, bi, at)?;
                }
                if values
                    .iter()
                    .map(|&v| ty(f, v))
                    .collect::<Result<Vec<_>>>()?
                    != f.signature.results
                {
                    return Err(bad("return type mismatch"));
                }
            }
            _ => {}
        }
    }
    Ok(())
}
fn uleb(mut n: u64, out: &mut Vec<u8>) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(b | if n == 0 { 0 } else { 128 });
        if n == 0 {
            break;
        }
    }
}
fn sleb(mut n: i64, out: &mut Vec<u8>) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        let done = (n == 0 && b & 64 == 0) || (n == -1 && b & 64 != 0);
        out.push(b | if done { 0 } else { 128 });
        if done {
            break;
        }
    }
}
fn type_byte(t: ValType) -> u8 {
    match t {
        ValType::I32 => 0x7f,
        ValType::I64 => 0x7e,
        ValType::F32 => 0x7d,
        ValType::F64 => 0x7c,
        ValType::V128 => 0x7b,
        ValType::FuncRef => 0x70,
        ValType::ExternRef => 0x6f,
    }
}
fn encode(i: &Instruction, out: &mut Vec<u8>) -> Result<()> {
    out.push(i.opcode);
    if let Some(sub) = i.subopcode {
        uleb(sub as u64, out);
    }
    match &i.immediate {
        Immediate::None => {}
        Immediate::Index(v) => uleb(*v as u64, out),
        Immediate::Pair(a, b) => {
            uleb(*a as u64, out);
            uleb(*b as u64, out);
        }
        Immediate::Type(t) => {
            if i.opcode == 0x1c {
                out.push(1);
            }
            out.push(type_byte(*t));
        }
        Immediate::Bits32(v) => {
            if i.opcode == 0x43 {
                out.extend(v.to_le_bytes());
            } else {
                sleb(*v as i32 as i64, out);
            }
        }
        Immediate::Bits64(v) => {
            if i.opcode == 0x44 {
                out.extend(v.to_le_bytes());
            } else {
                sleb(*v as i64, out);
            }
        }
        Immediate::Mem(m) => {
            if m.mem_idx != 0 {
                return Err(bad("nonzero memory index outside Wasm 2.0"));
            }
            uleb(m.align_log2 as u64, out);
            uleb(m.offset as u64, out);
        }
        _ => return Err(bad("structured immediate in SSA operation")),
    }
    Ok(())
}
