#[path = "support/physical.rs"]
mod physical;
mod support;
// These names are also used by the IRC producer's independent execution test.
use fcmp_abi::TargetIsa;
pub use fcmp_abi::TrapReason;
pub use fcmp_mach_ir::MachFunc;
pub use fcmp_regalloc_checker::Plan;
#[allow(unused_imports)]
pub(crate) use physical::execute;
#[test]
fn physical_execution_matches_stack_vm_and_memory() {
    let bytes = support::module();
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = fcmp_mach_ir::from_wasm(&bytes, target).unwrap();
        for keep in [false, true] {
            let plans: Vec<_> = fs.iter().map(|f| support::schedule(f, keep)).collect();
            physical::compare(&bytes, target, &fs, &plans);
        }
    }
}
