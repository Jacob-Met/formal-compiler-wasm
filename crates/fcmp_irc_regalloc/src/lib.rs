//! Banked iterated register coalescing with precolored target constraints,
//! typed spill-frame homes and explicit, ordered copies at each machine site.
use fcmp_abi::{CompileError, TargetIsa, ValType};
use fcmp_mach_ir::{
    Edge, Location, MachFunc, MachTerm, OperandPos, PReg, RegClass, StackSlotId, VReg,
};
use std::collections::{BTreeMap, BTreeSet};
mod build;
mod emit;
mod graph;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Slot {
    pub offset: u32,
    pub size: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Copy {
    pub from: Location,
    pub to: Location,
    pub ty: ValType,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Step {
    pub before: Vec<Copy>,
    pub operands: Vec<Location>,
    pub after: Vec<Copy>,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Block {
    pub parameters: Vec<Location>,
    pub steps: Vec<Step>,
    pub exit_moves: Vec<Copy>,
    pub selector: Option<Location>,
    pub edges: Vec<Vec<Copy>>,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Statistics {
    pub rounds: usize,
    pub george_merges: usize,
    pub briggs_merges: usize,
    pub freezes: usize,
    pub optimistic_removals: usize,
    pub rewritten_homes: usize,
    pub cycle_breaks: usize,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Allocation {
    pub slots: Vec<Slot>,
    pub zero_locals: Vec<Location>,
    pub prologue: Vec<Copy>,
    pub blocks: Vec<Block>,
    pub homes: BTreeMap<VReg, Location>,
    pub stats: Statistics,
}

fn edges(t: &MachTerm) -> Vec<&Edge> {
    match t {
        MachTerm::Jump(e) => vec![e],
        MachTerm::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        MachTerm::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
        _ => Vec::new(),
    }
}
fn scratch(t: TargetIsa, c: RegClass) -> PReg {
    PReg {
        class: c,
        number: match (t, c) {
            (TargetIsa::X86_64Avx2, _) => 15,
            (TargetIsa::AArch64Neon, RegClass::Gpr) => 28,
            (TargetIsa::AArch64Neon, RegClass::Simd) => 31,
        },
    }
}
fn bank(t: TargetIsa, c: RegClass) -> Vec<PReg> {
    (0..32)
        .map(|number| PReg { class: c, number })
        .filter(|r| r.allocatable(t) && *r != scratch(t, c))
        .collect()
}
fn abi(t: TargetIsa, types: impl IntoIterator<Item = ValType>, returns: bool) -> Vec<Location> {
    let gp: &[u8] = match (t, returns) {
        (TargetIsa::X86_64Avx2, false) => &[7, 6, 2, 1, 8, 9],
        (TargetIsa::AArch64Neon, false) => &[0, 1, 2, 3, 4, 5, 6, 7],
        (TargetIsa::X86_64Avx2, true) => &[0, 2],
        (TargetIsa::AArch64Neon, true) => &[0, 1],
    };
    let (mut g, mut v, mut stack) = (0, 0, 0);
    types
        .into_iter()
        .map(|ty| {
            let class = RegClass::of(ty);
            let number = match class {
                RegClass::Gpr => {
                    let n = gp.get(g).copied();
                    g += 1;
                    n
                }
                RegClass::Simd => {
                    let n = (v < if returns { 2 } else { 8 }).then_some(v as u8);
                    v += 1;
                    n
                }
            };
            number
                .map(|number| Location::Reg(PReg { class, number }))
                .unwrap_or_else(|| {
                    let s = StackSlotId(stack);
                    stack += 1;
                    Location::Stack(s)
                })
        })
        .collect()
}
fn slot(frame: &mut Vec<Slot>) -> Result<Location> {
    let offset = u32::try_from(frame.len())
        .ok()
        .and_then(|x| x.checked_mul(16))
        .filter(|x| x.checked_add(16).is_some())
        .ok_or_else(|| bad("spill frame overflow"))?;
    let id = StackSlotId(frame.len());
    frame.push(Slot { offset, size: 16 });
    Ok(Location::Stack(id))
}
pub fn allocate(f: &MachFunc) -> Result<Allocation> {
    f.verify()?;
    let mut result = Allocation::default();
    let mut fixed_slots = abi(f.target, f.signature().params.clone(), false);
    fixed_slots.extend(abi(f.target, f.signature().results.clone(), true));
    for b in &f.blocks {
        for i in &b.insts {
            fixed_slots.extend(i.operands.iter().filter_map(|o| match o.pos {
                OperandPos::FixedStack(s) => Some(Location::Stack(s)),
                _ => None,
            }));
        }
    }
    for loc in fixed_slots {
        if let Location::Stack(s) = loc {
            while result.slots.len() <= s.0 {
                slot(&mut result.slots)?;
            }
        }
    }
    let live = build::liveness(f);
    let mut spills = BTreeMap::new();
    loop {
        result.stats.rounds += 1;
        let program = build::program(f, &live, &spills)?;
        match graph::color(&program.graph, f.target, &mut result.stats)? {
            graph::Coloring::Complete(colors) => {
                return emit::finish(f, program, &live, colors, result);
            }
            graph::Coloring::Rewrite(vs) => {
                for v in vs {
                    if spills.contains_key(&v) {
                        return Err(bad("non-progressing spill rewrite"));
                    }
                    let location = slot(&mut result.slots)?;
                    spills.insert(v, location);
                    result.stats.rewritten_homes += 1;
                }
            }
        }
    }
}
pub fn allocate_module(bytes: &[u8], target: TargetIsa) -> Result<Vec<Allocation>> {
    fcmp_mach_ir::from_wasm(bytes, target)?
        .iter()
        .map(allocate)
        .collect()
}
