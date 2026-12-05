//! One bounded round of module-local inlining, followed by SSA demand propagation.
//! The returned program uses the workspace interpreter and its ordinary store, host
//! functions, start function, fuel schedule and traps. All indices remain Wasm indices.
#![forbid(unsafe_code)]
mod graph;
mod transform;
use fcmp_abi::{CompileError, FuncSig};
use fcmp_cfg_lifter::{FuncIr, Opcode};
use fcmp_ir_interp::Program;
use fcmp_ssa_ir::Effect;
use std::collections::HashMap;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.into())
}

#[derive(Default, Debug, Clone, Copy)]
pub struct Stats {
    pub recursive_functions: usize,
    pub inlined_calls: usize,
    pub retained_for_depth: usize,
    pub dead_operations: usize,
    pub removed_formals: usize,
}
#[derive(Clone)]
enum Call {
    None,
    Direct(u32),
    Indirect(FuncSig),
}
struct Site {
    offset: usize,
    pure: bool,
    call: Call,
}

// The lifter exposes instruction offsets from the end of local declarations but
// keeps the scalar Immediate enum in its decoder crate. Read only the validated
// source span for direct-call indices; avoid a second opcode implementation.
fn take<'a>(s: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (front, rest) = s
        .split_at_checked(n)
        .ok_or_else(|| bad("truncated source span"))?;
    *s = rest;
    Ok(front)
}
fn leb(s: &mut &[u8]) -> Result<u32> {
    let mut value = 0;
    for shift in (0..35).step_by(7) {
        let b = take(s, 1)?[0];
        if shift == 28 && b > 15 {
            return Err(CompileError::InvalidLeb128Encoding);
        }
        value |= u32::from(b & 127) << shift;
        if b & 128 == 0 {
            return Ok(value);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}
fn expressions(bytes: &[u8]) -> Result<Vec<&[u8]>> {
    let mut s = bytes.get(8..).ok_or_else(|| bad("missing Wasm header"))?;
    while !s.is_empty() {
        let id = take(&mut s, 1)?[0];
        let size = leb(&mut s)?;
        let mut section = take(&mut s, size as usize)?;
        if id != 10 {
            continue;
        }
        let count = leb(&mut section)?;
        let mut bodies = Vec::new();
        for _ in 0..count {
            let size = leb(&mut section)?;
            let mut body = take(&mut section, size as usize)?;
            for _ in 0..leb(&mut body)? {
                leb(&mut body)?;
                take(&mut body, 1)?;
            }
            bodies.push(body);
        }
        if !section.is_empty() {
            return Err(bad("trailing code section bytes"));
        }
        return Ok(bodies);
    }
    Ok(vec![])
}
fn call(op: &Opcode, sig: &FuncSig, expr: &[u8], offset: usize) -> Result<Call> {
    let Opcode::Scalar(i) = op else {
        return Ok(Call::None);
    };
    match i.opcode {
        0x10 => {
            let mut source = expr
                .get(offset..)
                .ok_or_else(|| bad("call offset outside body"))?;
            if take(&mut source, 1)? != [0x10] {
                return Err(bad("direct call source mismatch"));
            }
            Ok(Call::Direct(leb(&mut source)?))
        }
        0x11 => {
            let mut signature = sig.clone();
            signature
                .params
                .pop()
                .ok_or_else(|| bad("missing indirect table index"))?;
            Ok(Call::Indirect(signature))
        }
        _ => Ok(Call::None),
    }
}

/// Validate the original module and SSA, optimize its executable graphs, and
/// return the ordinary interpreter entry point together with transformation counts.
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Stats)> {
    let mut program = Program::compile(bytes)?;
    let ssa = fcmp_ssa_ir::from_wasm(bytes)?;
    let bodies = expressions(bytes)?;
    if bodies.len() != ssa.len() {
        return Err(bad("inconsistent code and SSA body counts"));
    }
    let mut sites = Vec::new();
    let mut funcs = Vec::new();
    for (f, source) in ssa.iter().zip(bodies) {
        let mut cfg = fcmp_ssa_ir::verify(f)?.lower();
        for (b, sb) in cfg.blocks.iter_mut().zip(&f.blocks) {
            for (step, ins) in b.steps.iter_mut().zip(&sb.instructions) {
                let op = ins.operation.and_then(|i| f.operation(i));
                let site = Site {
                    offset: step.offset,
                    pure: op.is_some_and(|o| o.effects().contains(Effect::Pure)),
                    call: match op {
                        Some(o) => call(o.opcode(), o.signature(), source, step.offset)?,
                        None => Call::None,
                    },
                };
                step.offset = sites.len();
                sites.push(site);
            }
        }
        funcs.push(cfg);
    }
    let mut stats = Stats::default();
    let index: HashMap<_, _> = funcs
        .iter()
        .enumerate()
        .map(|(k, f)| (f.function_index, k))
        .collect();
    let graph = graph::analyze(&funcs, &sites, &index);
    stats.recursive_functions = (0..funcs.len()).filter(|&i| graph.recursive(i)).count();
    let sizes: Vec<usize> = funcs
        .iter()
        .map(|f| f.blocks.iter().map(|b| b.steps.len()).sum())
        .collect();
    let mut result = Vec::with_capacity(funcs.len());
    for (i, original) in funcs.iter().enumerate() {
        let mut caller = transform::copy(original);
        // Split from the end of each original block. Each original call is visited
        // once, and copied bodies cannot recursively grow this pass.
        for (b, block) in original.blocks.iter().enumerate() {
            for (pos, step) in block.steps.iter().enumerate().rev() {
                if let Call::Direct(target) = sites[step.offset].call {
                    let Some(&j) = index.get(&target) else {
                        continue;
                    };
                    if sizes[j] > 32 || graph.recursive(j) {
                        continue;
                    }
                    if !graph.depth_safe(i, j) {
                        stats.retained_for_depth += 1;
                        continue;
                    }
                    transform::inline(&mut caller, b, pos, &funcs[j])?;
                    stats.inlined_calls += 1;
                }
            }
        }
        transform::sweep(&mut caller, &sites, &mut stats);
        for step in caller.blocks.iter_mut().flat_map(|b| &mut b.steps) {
            step.offset = sites[step.offset].offset;
        }
        result.push(caller);
    }
    program.functions = result;
    Ok((program, stats))
}
