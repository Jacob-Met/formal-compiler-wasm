//! Single-memory alias queries for one valuation of a function's SSA values.
//! Wasm evaluates the dynamic i32 address (including any wrapping arithmetic)
//! before adding the *unsigned* memarg offset without address truncation.
#![forbid(unsafe_code)]
mod binary;
mod forward;
use fcmp_abi::CompileError;
use fcmp_ssa_ir::{Effect, Function, InstId, Opcode, ValueId};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alias {
    NoAlias,
    MustAlias,
    MayAlias,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Access {
    /// Value IDs are scoped to one invocation of one function.
    pub base: Option<ValueId>,
    pub offset: Option<u64>,
    pub width: Option<u64>,
}
impl Access {
    pub fn known(base: ValueId, offset: u64, width: u64) -> Self {
        Self {
            base: Some(base),
            offset: Some(offset),
            width: Some(width),
        }
    }
}
/// Exact descriptor equality includes zero-width requests. Distinct empty
/// intervals from the same base touch no bytes. An overflowing endpoint cannot
/// establish disjointness. No proof depends on the order of SSA value IDs.
pub fn classify(a: Access, b: Access) -> Alias {
    let (Some(x), Some(y), Some(p), Some(q), Some(m), Some(n)) =
        (a.base, b.base, a.offset, b.offset, a.width, b.width)
    else {
        return Alias::MayAlias;
    };
    if x != y {
        return Alias::MayAlias;
    }
    if p == q && m == n {
        return Alias::MustAlias;
    }
    let (Some(end_a), Some(end_b)) = (p.checked_add(m), q.checked_add(n)) else {
        return Alias::MayAlias;
    };
    if m == 0 || n == 0 || end_a <= q || end_b <= p {
        Alias::NoAlias
    } else {
        Alias::MayAlias
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryEffect {
    Load(Access),
    Store(Access),
    OtherWrite,
    OtherRead,
    None,
}
struct MemoryOp {
    effect: MemoryEffect,
    scalar_load: Option<u8>,
}
pub struct Analysis {
    function: Function,
    ops: BTreeMap<InstId, MemoryOp>,
}
impl Analysis {
    pub fn function(&self) -> &Function {
        &self.function
    }
    pub fn effect(&self, id: InstId) -> Option<MemoryEffect> {
        self.ops.get(&id).map(|o| o.effect)
    }
    /// Takes a fresh verified copy; instruction fuel steps and control edges survive.
    pub fn forward_redundant_loads(&self) -> Result<(Function, usize), CompileError> {
        forward::optimize(self)
    }
}
fn bad(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.to_owned())
}
/// The workspace Wasm 2.0 type validator and lifter run before any memory
/// metadata is attached. The input bytes and the corresponding SSA stay paired.
pub fn analyze(bytes: &[u8]) -> Result<Vec<Analysis>, CompileError> {
    let functions = fcmp_ssa_ir::from_wasm(bytes)?;
    let bodies = binary::bodies(bytes)?;
    if bodies.len() != functions.len() {
        return Err(bad("code and SSA function counts disagree"));
    }
    functions
        .into_iter()
        .zip(bodies)
        .map(|(function, body)| {
            let mut ops = BTreeMap::new();
            for inst in function.blocks.iter().flat_map(|b| &b.instructions) {
                let mut entry = MemoryOp {
                    effect: MemoryEffect::None,
                    scalar_load: None,
                };
                if let Some(k) = inst.operation {
                    let op = function
                        .operation(k)
                        .ok_or_else(|| bad("missing operation"))?;
                    if let Some((offset, width, store)) =
                        binary::fixed_access(op.opcode(), body, inst.offset)?
                    {
                        let base = *inst
                            .args
                            .first()
                            .ok_or_else(|| bad("missing address operand"))?;
                        let access = Access::known(base, u64::from(offset), width);
                        entry.effect = if store {
                            MemoryEffect::Store(access)
                        } else {
                            MemoryEffect::Load(access)
                        };
                        if !store {
                            if let Opcode::Scalar(i) = op.opcode() {
                                entry.scalar_load = Some(i.opcode);
                            }
                        }
                    } else if op.effects().contains(Effect::WritesMem) {
                        entry.effect = MemoryEffect::OtherWrite;
                    } else if op.effects().contains(Effect::ReadsMem) {
                        entry.effect = MemoryEffect::OtherRead;
                    }
                }
                ops.insert(inst.id, entry);
            }
            Ok(Analysis { function, ops })
        })
        .collect()
}
