//! Register allocation for verified Wasm machine IR. Physical operand locations
//! and ordered transfers are returned in machine block and instruction order.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, TargetIsa, ValType};
use fcmp_mach_ir::{
    Edge, Location, MachBlock, MachFunc, MachInst, MachTerm, Operand, OperandPos, PReg, RegClass,
    Role, StackSlotId, VReg,
};
use std::collections::{BTreeMap, BTreeSet};
mod layout;
mod ranges;
mod scan;
use layout::{registers, storage, Frame};
pub use layout::{Block, Copy, Plan, Slot, Step};
use scan::Scan;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn edges(term: &MachTerm) -> Vec<&Edge> {
    match term {
        MachTerm::Jump(e) => vec![e],
        MachTerm::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        MachTerm::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
        _ => vec![],
    }
}
pub fn allocate(f: &MachFunc) -> Result<Plan> {
    f.verify()?;
    let incoming = storage(f.target, &f.signature().params, false);
    let returns = storage(f.target, &f.signature().results, true);
    let abi_slots = incoming
        .iter()
        .chain(&returns)
        .filter_map(|l| {
            if let Location::Stack(s) = l {
                Some(s.0)
            } else {
                None
            }
        })
        .chain(
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .flat_map(|mi| &mi.operands)
                .filter_map(|op| {
                    if let OperandPos::FixedStack(s) = op.pos {
                        Some(s.0)
                    } else {
                        None
                    }
                }),
        )
        .max();
    let mut frame = Frame::new(f.target);
    if let Some(last) = abi_slots {
        for _ in 0..=last {
            frame.push()?;
        }
    }
    let ranges = ranges::build(f, &mut frame)?;
    let mut plan = Plan::default();
    for (bi, b) in f.blocks.iter().enumerate() {
        plan.blocks.push(Block {
            parameters: b.params.iter().map(|v| ranges.incoming[bi][v]).collect(),
            ..Block::default()
        });
    }
    for (bi, b) in f.blocks.iter().enumerate() {
        let mut scan = Scan::new(f, b, &ranges.outgoing[bi]);
        if bi == f.entry.0 {
            for (v, &abi) in f.arguments().zip(&incoming) {
                if matches!(abi, Location::Stack(_)) {
                    let to = frame.home(v)?;
                    frame.emit(
                        &mut plan.prologue,
                        Copy {
                            from: abi,
                            to,
                            ty: f.types[&v],
                        },
                    );
                    scan.bind(v, to);
                } else {
                    scan.bind(v, abi);
                }
            }
            for v in f.zero_locals() {
                let loc = frame.home(v)?;
                plan.zero_locals.push(loc);
                scan.bind(v, loc);
            }
        }
        for (&v, &loc) in &ranges.incoming[bi] {
            scan.bind(v, loc);
        }
        let mut steps = Vec::with_capacity(b.insts.len());
        for (i, mi) in b.insts.iter().enumerate() {
            steps.push(scan.step(&mut frame, i, mi)?);
        }
        let mut exit_moves = vec![];
        let selector = match &b.term {
            MachTerm::If { condition, .. } => Some(scan.source(*condition, &mut frame)?),
            MachTerm::Table { selector, .. } => Some(scan.source(*selector, &mut frame)?),
            MachTerm::Return(values) => {
                let mut copies = vec![];
                for (&v, &to) in values.iter().zip(&returns) {
                    copies.push(Copy {
                        from: scan.source(v, &mut frame)?,
                        to,
                        ty: f.types[&v],
                    });
                }
                frame.parallel(&mut exit_moves, copies)?;
                None
            }
            _ => None,
        };
        let mut transfers = vec![];
        for e in edges(&b.term) {
            let mut copies = vec![];
            for (&v, &to) in e.args.iter().zip(&plan.blocks[e.target.0].parameters) {
                copies.push(Copy {
                    from: scan.source(v, &mut frame)?,
                    to,
                    ty: f.types[&v],
                });
            }
            for &v in &ranges.live[e.target.0] {
                copies.push(Copy {
                    from: scan.source(v, &mut frame)?,
                    to: ranges.incoming[e.target.0][&v],
                    ty: f.types[&v],
                });
            }
            let mut scheduled = vec![];
            frame.parallel(&mut scheduled, copies)?;
            transfers.push(scheduled);
        }
        let block = &mut plan.blocks[bi];
        block.steps = steps;
        block.exit_moves = exit_moves;
        block.selector = selector;
        block.edges = transfers;
    }
    plan.slots = frame.slots;
    Ok(plan)
}
pub fn allocate_module(bytes: &[u8], target: TargetIsa) -> Result<Vec<Plan>> {
    fcmp_mach_ir::from_wasm(bytes, target)?
        .iter()
        .map(allocate)
        .collect()
}
