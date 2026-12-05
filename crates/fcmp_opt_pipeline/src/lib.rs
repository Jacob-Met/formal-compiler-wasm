//! Iterative optimization of the actual source-metered executable.
//! All passes see the preceding pass's graph. Fuel updates remain ordinary
//! observable global operations. Every pass is followed by typed SSA verification.
//! The older SCCP/GVN/LICM entry points rebuild source-only SSA from Wasm and
//! cannot accept this lowered graph; graph-native counterparts live in passes.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_cfg_lifter::FuncIr;
pub use fcmp_fuel_insert::{Context, Executable};
pub use fcmp_ir_interp::{Linker, State};
mod constant;
mod graph;
mod passes;
pub use graph::verify_graph;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    #[default]
    O1,
    O2,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    FuelInsert,
    Sccp,
    InstCombine,
    Gvn,
    StrengthReduce,
    Licm,
    CriticalEdgeRpo,
}
#[derive(Clone, Debug)]
pub struct Checkpoint {
    pub round: usize,
    pub pass: Pass,
    pub functions: usize,
    pub blocks: usize,
    pub operations: usize,
    pub changed: bool,
}
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub level: OptLevel,
    pub rounds: usize,
    pub converged: bool,
    pub checkpoints: Vec<Checkpoint>,
    pub constants: usize,
    pub branches: usize,
    pub removed_blocks: usize,
    pub combined: usize,
    pub commoned: usize,
    pub strength_reduced: usize,
    pub hoisted: usize,
    pub split_edges: usize,
}
/// Owns the validated module image; executables borrow it and retain real loader state.
pub struct Compiler {
    inner: fcmp_fuel_insert::CompilerModule,
    contexts: Vec<Context>,
    level: OptLevel,
}
impl Compiler {
    /// Contexts are in defined-function order. Complete module validation is
    /// independent of these contexts, so permissive contexts cannot admit invalid Wasm.
    pub fn compile(bytes: &[u8], contexts: &[Context], level: OptLevel) -> Result<Self> {
        for f in fcmp_ssa_ir::from_wasm(bytes)? {
            fcmp_ssa_ir::verify(&f)?;
        }
        let inner = fcmp_fuel_insert::CompilerModule::compile(bytes, contexts)?;
        let contexts = contexts
            .iter()
            .cloned()
            .map(|mut c| {
                c.globals.push(fcmp_instr_scalar::Global {
                    value: ValType::I64,
                    mutable: true,
                });
                c.globals.push(fcmp_instr_scalar::Global {
                    value: ValType::I32,
                    mutable: true,
                });
                c
            })
            .collect();
        Ok(Self {
            inner,
            contexts,
            level,
        })
    }
    pub fn executable(&self) -> Result<(Executable<'_>, Report)> {
        let mut exe = self.inner.executable()?;
        let mut report = Report {
            level: self.level,
            ..Report::default()
        };
        checkpoint(
            &mut exe,
            &self.contexts,
            &mut report,
            0,
            Pass::FuelInsert,
            "",
        )?;
        let limit = match self.level {
            OptLevel::O0 => 0,
            OptLevel::O1 => 1,
            OptLevel::O2 => 3,
        };
        for round in 1..=limit {
            let start = fingerprint(exe.functions_mut());
            let before = fingerprint(exe.functions_mut());
            for f in exe.functions_mut() {
                let (c, b, d) = passes::sccp(f)?;
                report.constants += c;
                report.branches += b;
                report.removed_blocks += d;
            }
            checkpoint(
                &mut exe,
                &self.contexts,
                &mut report,
                round,
                Pass::Sccp,
                &before,
            )?;
            let before = fingerprint(exe.functions_mut());
            let s = fcmp_instcombine::combine_executable(&mut exe)?;
            report.combined += s.dead_operations + s.rewrites.values().sum::<usize>();
            checkpoint(
                &mut exe,
                &self.contexts,
                &mut report,
                round,
                Pass::InstCombine,
                &before,
            )?;
            let before = fingerprint(exe.functions_mut());
            for f in exe.functions_mut() {
                report.commoned += passes::gvn(f)?;
            }
            checkpoint(
                &mut exe,
                &self.contexts,
                &mut report,
                round,
                Pass::Gvn,
                &before,
            )?;
            let before = fingerprint(exe.functions_mut());
            let s = fcmp_strength_reduce::reduce_executable(&mut exe)?;
            report.strength_reduced += s.divisions + s.remainders + s.shifts_reduced;
            checkpoint(
                &mut exe,
                &self.contexts,
                &mut report,
                round,
                Pass::StrengthReduce,
                &before,
            )?;
            let before = fingerprint(exe.functions_mut());
            for f in exe.functions_mut() {
                report.hoisted += passes::licm(f)?;
            }
            checkpoint(
                &mut exe,
                &self.contexts,
                &mut report,
                round,
                Pass::Licm,
                &before,
            )?;
            let before = fingerprint(exe.functions_mut());
            for f in exe.functions_mut() {
                report.split_edges += passes::critical_rpo(f, true)?;
            }
            checkpoint(
                &mut exe,
                &self.contexts,
                &mut report,
                round,
                Pass::CriticalEdgeRpo,
                &before,
            )?;
            report.rounds = round;
            if fingerprint(exe.functions_mut()) == start {
                report.converged = true;
                break;
            }
        }
        Ok((exe, report))
    }
}
fn fingerprint(fs: &[FuncIr]) -> String {
    format!("{fs:?}")
}
fn checkpoint(
    exe: &mut Executable<'_>,
    contexts: &[Context],
    r: &mut Report,
    round: usize,
    pass: Pass,
    before: &str,
) -> Result<()> {
    let fs = exe.functions_mut();
    if fs.len() != contexts.len() {
        return Err(bad("pipeline context/function count"));
    }
    for (f, c) in fs.iter().zip(contexts) {
        verify_graph(f, c)?;
    }
    r.checkpoints.push(Checkpoint {
        round,
        pass,
        functions: fs.len(),
        blocks: fs.iter().map(|f| f.blocks.len()).sum(),
        operations: fs
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.steps)
            .filter(|s| s.op.is_some())
            .count(),
        changed: fingerprint(fs) != before,
    });
    Ok(())
}
