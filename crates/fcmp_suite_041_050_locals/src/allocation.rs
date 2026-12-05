use fcmp_abi::{CompileError, TargetIsa, ValType};
use fcmp_mach_ir::{Location, MachFunc, Opcode};
use fcmp_regalloc_checker as check;

pub struct Allocation {
    pub functions: Vec<MachFunc>,
    pub irc: Vec<check::Plan>,
    pub linear: Vec<check::Plan>,
    pub call_pressure: Vec<(usize, usize)>,
    pub diamond_pressure: Vec<(usize, usize)>,
    pub packed_bytes: u32,
}

// Upstream allocator plan structs are distinct nominal types with the same
// physical edit format. This conversion preserves every scheduled operation.
macro_rules! project {
    ($p:expr) => {{
        let p = $p;
        macro_rules! edits {
            ($items:expr) => {
                $items
                    .into_iter()
                    .map(|m| check::Copy {
                        from: m.from,
                        to: m.to,
                        ty: m.ty,
                    })
                    .collect()
            };
        }
        check::Plan {
            slots: p
                .slots
                .into_iter()
                .map(|s| check::Slot {
                    offset: s.offset,
                    size: s.size,
                })
                .collect(),
            zero_locals: p.zero_locals,
            prologue: edits!(p.prologue),
            blocks: p
                .blocks
                .into_iter()
                .map(|b| check::Block {
                    parameters: b.parameters,
                    selector: b.selector,
                    exit_moves: edits!(b.exit_moves),
                    edges: b.edges.into_iter().map(|e| edits!(e)).collect(),
                    steps: b
                        .steps
                        .into_iter()
                        .map(|s| check::Step {
                            before: edits!(s.before),
                            operands: s.operands,
                            after: edits!(s.after),
                        })
                        .collect(),
                })
                .collect(),
        }
    }};
}

pub fn compile(bytes: &[u8]) -> Result<Allocation, CompileError> {
    fcmp_shadow_vm::Module::compile(bytes)?;
    let functions = fcmp_mach_ir::from_wasm(bytes, TargetIsa::X86_64Avx2)?;
    let mut irc = Vec::new();
    let mut linear = Vec::new();
    let mut packed_bytes = 0;
    let mut call_pressure = Vec::new();
    let mut diamond_pressure = Vec::new();
    for f in &functions {
        let live = fcmp_liveness::analyze(f)?;
        for (block, analysis) in f.blocks.iter().zip(&live.blocks) {
            if matches!(block.term, fcmp_mach_ir::MachTerm::If { .. }) {
                let live_values = &live.points[analysis.terminator_point].occupied;
                let counts = |ty| live_values.iter().filter(|v| f.types[v] == ty).count();
                diamond_pressure.push((counts(ValType::I32), counts(ValType::V128)));
            }
            for (i, step) in block.insts.iter().zip(&analysis.steps) {
                if matches!(i.operation.and_then(|n|f.opcode(n)),Some(Opcode::Scalar(s)) if s.opcode==0x10)
                {
                    let crossing = live.points[step.input]
                        .occupied
                        .intersection(&live.points[step.output].occupied);
                    let mut banks = (0, 0);
                    for v in crossing {
                        match f.types[v] {
                            ValType::I32 => banks.0 += 1,
                            ValType::V128 => banks.1 += 1,
                            _ => {}
                        }
                    }
                    call_pressure.push(banks);
                }
            }
        }
        let colored = fcmp_irc_regalloc::allocate(f)?;
        let spilled = colored
            .homes
            .iter()
            .filter_map(|(v, l)| matches!(l, Location::Stack(_)).then_some(*v))
            .collect::<Vec<_>>();
        let packed = fcmp_spill_coalesce::pack(f, &spilled)?;
        packed_bytes = packed_bytes.max(packed.frame_bytes);
        let p = project!(colored);
        check::verify(f, &p)?;
        irc.push(p);
        let p = project!(fcmp_linear_scan::allocate(f)?);
        check::verify(f, &p)?;
        linear.push(p);
    }
    Ok(Allocation {
        functions,
        irc,
        linear,
        call_pressure,
        diamond_pressure,
        packed_bytes,
    })
}
