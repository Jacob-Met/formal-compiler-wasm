use super::*;
use crate::dominance::Dominance;
use std::collections::{HashMap, HashSet};
pub struct Verified<'a>(&'a Function);
impl Verified<'_> {
    pub fn function(&self) -> &Function {
        self.0
    }
}
#[derive(Clone, Copy)]
struct Def {
    ty: ValType,
    location: Option<(usize, usize)>,
}

pub fn verify(f: &Function) -> Result<Verified<'_>> {
    let entry = f
        .blocks
        .get(f.entry.0)
        .ok_or_else(|| bad("missing entry block"))?;
    if !entry.params.is_empty() {
        return Err(bad("entry block has unsupplied formal parameters"));
    }
    if !f
        .arguments
        .iter()
        .map(|x| x.1)
        .eq(f.signature.params.iter().copied())
    {
        return Err(bad("invocation arguments differ from function signature"));
    }
    let dom = Dominance::build(f)?;
    let mut defs = HashMap::new();
    let mut inst_ids = HashSet::new();
    let mut define = |&(v, ty): &Formal, location| -> Result<()> {
        if defs.insert(v, Def { ty, location }).is_some() {
            return Err(bad(format!("multiple definitions of {v:?}")));
        }
        Ok(())
    };
    for x in f.arguments.iter().chain(&f.zeros) {
        define(x, None)?
    }
    for (b, block) in f.blocks.iter().enumerate() {
        for x in &block.params {
            define(x, Some((b, 0)))?
        }
        for (i, inst) in block.instructions.iter().enumerate() {
            if !inst_ids.insert(inst.id) {
                return Err(bad(format!("duplicate instruction {:?}", inst.id)));
            }
            for x in &inst.results {
                define(x, Some((b, i + 1)))?
            }
        }
    }
    for (b, block) in f.blocks.iter().enumerate() {
        let use_value = |v: ValueId, ty: ValType, pos: usize| -> Result<()> {
            let d = defs
                .get(&v)
                .ok_or_else(|| bad(format!("undefined {v:?} in block {b}")))?;
            if d.ty != ty {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected: ty,
                    actual: Some(d.ty),
                });
            }
            if let Some((owner, at)) = d.location {
                if (owner == b && at >= pos) || !dom.dominates(owner, b) {
                    return Err(bad(format!("{v:?} does not dominate block {b} step {pos}")));
                }
            }
            Ok(())
        };
        let uses = |args: &[ValueId], types: &[ValType], pos| -> Result<()> {
            if args.len() != types.len() {
                return Err(bad(format!("operand arity mismatch in block {b}")));
            }
            for (&v, &ty) in args.iter().zip(types) {
                use_value(v, ty, pos)?
            }
            Ok(())
        };
        for (i, inst) in block.instructions.iter().enumerate() {
            if let Some(k) = inst.operation {
                let sig = &f
                    .operation(k)
                    .ok_or_else(|| bad("unknown Wasm operation"))?
                    .signature;
                uses(&inst.args, &sig.params, i + 1)?;
                if !inst
                    .results
                    .iter()
                    .map(|x| x.1)
                    .eq(sig.results.iter().copied())
                {
                    return Err(bad("incorrect operation result signature"));
                }
            } else if !inst.args.is_empty() || !inst.results.is_empty() {
                return Err(bad("empty source step has operands or results"));
            }
        }
        let pos = block.instructions.len() + 1;
        match &block.terminator {
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => use_value(*condition, ValType::I32, pos)?,
            Terminator::Return(v) => uses(v, &f.signature.results, pos)?,
            _ => {}
        }
        for edge in block.terminator.edges() {
            let params = &f.blocks[edge.block.0].params;
            if edge.args.len() != params.len() {
                return Err(bad(format!(
                    "edge {b} -> {:?} supplies {} of {} arguments",
                    edge.block,
                    edge.args.len(),
                    params.len()
                )));
            }
            for (&v, &(_, t)) in edge.args.iter().zip(params) {
                use_value(v, t, pos)?
            }
        }
    }
    Ok(Verified(f))
}
