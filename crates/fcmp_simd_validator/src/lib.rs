//! Wasm 2.0 SIMD128 validation at a structured control-frame boundary.
//! The instruction decoder owns opcode assignments and immediate rules. A
//! statically typed operand above an unreachable frame's floor still has to
//! match; only underflow at that floor produces the polymorphic unknown.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ValType};
pub use fcmp_instr_simd128::{Immediate, Instruction};
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Frame {
    pub height: usize,
    pub unreachable: bool,
}
/// Decode and apply one prefixed instruction. On failure the operand stack is
/// unchanged. On success return the decoded instruction and exactly the bytes
/// it consumed, leaving subsequent instructions to the expression reader.
pub fn validate_one(
    bytes: &[u8],
    has_memory: bool,
    frame: Frame,
    stack: &mut Vec<Option<ValType>>,
) -> Result<(Instruction, usize), CompileError> {
    let (inst, consumed) = fcmp_instr_simd128::decode(bytes)?;
    if matches!(inst.immediate(), Immediate::Memory { .. }) && !has_memory {
        return Err(CompileError::UnknownIndex {
            kind: "memory",
            index: 0,
        });
    }
    let available = stack.get(frame.height..).ok_or_else(|| {
        CompileError::TranslationValidationFailure(
            "operand stack is below the current frame floor".into(),
        )
    })?;
    let (types, result) = inst.stack_effect();
    let inputs = types.as_slice();
    for (index, &expected) in inputs.iter().rev().enumerate() {
        match available.iter().rev().nth(index) {
            Some(Some(actual)) if *actual != expected => {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected,
                    actual: Some(*actual),
                })
            }
            None if !frame.unreachable => {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected,
                    actual: None,
                })
            }
            _ => {}
        }
    }
    let n = available.len().min(inputs.len());
    stack.truncate(stack.len() - n);
    if let Some(t) = result {
        stack.push(Some(t));
    }
    Ok((inst, consumed))
}
