//! Constant div/rem lowering for the real source-metered SSA executable.
//! The source module is validated by fcmp_ssa_ir and the existing loader before
//! arithmetic is expanded. Source charge barriers and trap edges stay observable.
//! A 64-bit high product uses four 32-bit limb products in scalar Wasm SSA;
//! native consumers can use Plan's multiplier descriptor for a hardware mulhi.
//! Normal signed /-1 paths negate; only the MIN exception path retains a divide.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
pub use fcmp_fuel_insert::{Context, Executable};
pub use fcmp_ir_interp::{Linker, State};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
mod plan;
pub use plan::{Kind, Plan, Sequence, Width};

mod lower;
pub use lower::{reduce_executable, Stats};
/// Validated module owner. Executables borrow its loader image.
pub struct Compiler {
    inner: fcmp_fuel_insert::CompilerModule,
}
impl Compiler {
    pub fn compile(bytes: &[u8], contexts: &[Context]) -> Result<Self> {
        for function in fcmp_ssa_ir::from_wasm(bytes)? {
            fcmp_ssa_ir::verify(&function)?;
        }
        Ok(Self {
            inner: fcmp_fuel_insert::CompilerModule::compile(bytes, contexts)?,
        })
    }
    pub fn executable(&self) -> Result<(Executable<'_>, Stats)> {
        let mut executable = self.inner.executable()?;
        let stats = reduce_executable(&mut executable)?;
        Ok((executable, stats))
    }
}
