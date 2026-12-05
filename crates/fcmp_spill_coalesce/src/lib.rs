//! Frame packing and parallel assignment legalization for validated machine IR.
#![forbid(unsafe_code)]
mod color;
mod moves;
pub use color::{pack, Frame};
pub use fcmp_abi::{CompileError, TargetIsa, ValType};
pub use fcmp_mach_ir::{Location, MachFunc, PReg, RegClass, StackSlotId, VReg};
pub use moves::{resolve, resolve_sites, Move, Schedule, Scratch, SiteSchedules};
pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.to_string())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub offset: u32,
    pub size: u32,
}
fn align(n: u32, a: u32) -> Result<u32> {
    let rem = n % a;
    if rem == 0 {
        Ok(n)
    } else {
        n.checked_add(a - rem)
            .ok_or_else(|| bad("spill frame overflow"))
    }
}
pub fn pack_module(bytes: &[u8], target: TargetIsa, spills: &[Vec<VReg>]) -> Result<Vec<Frame>> {
    let fs = fcmp_mach_ir::from_wasm(bytes, target)?;
    if spills.len() != fs.len() {
        return Err(bad("spill list/function arity"));
    }
    fs.iter().zip(spills).map(|(f, s)| pack(f, s)).collect()
}
