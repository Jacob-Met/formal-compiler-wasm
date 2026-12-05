//! WebAssembly 2.0 scalar opcode decoding and function-expression validation.
//! SIMD-prefixed instructions belong to the separate SIMD decoder. Value types
//! may still include v128 (for locals, block signatures and typed select).
#![forbid(unsafe_code)]
mod decode;
mod validate;
pub use decode::{decode_one, BlockType, Immediate, Instruction, MemArg};
pub use fcmp_abi::{CompileError, FuncSig, ValType};
pub use validate::{validate_body, Context, Global};
type Result<T> = std::result::Result<T, CompileError>;
fn invalid(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}
