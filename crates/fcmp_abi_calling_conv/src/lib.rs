//! Physical Wasm call frames for SysV x86-64 and AAPCS64 (frame-chain omission).
//! Wasm multi-value uses two registers per bank and a caller-owned overflow
//! result area overlaid on consumed stack arguments. This is an internal ABI.
#![forbid(unsafe_code)]
mod layout;
use fcmp_abi::{CompileError, TargetIsa, ValType};
use fcmp_mach_ir::{from_wasm, Location, MachFunc, Opcode, PReg, RegClass, Role};
pub use layout::*;
use std::collections::BTreeSet;
pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn plus(a: u32, b: u32) -> Result<u32> {
    a.checked_add(b).ok_or_else(|| bad("stack extent overflow"))
}
#[derive(Clone, Copy, Debug)]
pub enum Allocator {
    Irc,
    LinearScan,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    /// Indirect dispatch reads the saved table index after argument preparation.
    pub table_index: Option<Place>,
    pub prepare: Vec<Transfer>,
    pub receive: Vec<Transfer>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub before: Vec<Transfer>,
    pub operands: Vec<Place>,
    pub call: Option<Call>,
    pub after: Vec<Transfer>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub steps: Vec<Step>,
    pub exit_moves: Vec<Transfer>,
    pub selector: Option<Place>,
    pub edges: Vec<Vec<Transfer>>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub subtract: u32,
    pub outgoing_bytes: u32,
    pub spill_bytes: u32,
    pub incoming_bytes: u32,
    pub temporary_bytes: u32,
    pub private_bytes: u32,
    pub target: TargetIsa,
}
impl Frame {
    /// All displacements are measured from SP after prologue subtraction.
    pub fn displacement(&self, p: Place, ty: ValType) -> Result<u32> {
        let Mem(a, i) = p else {
            return Err(bad("expected stack operand"));
        };
        let local = align(self.outgoing_bytes, 16)?;
        let temp = align(plus(local, self.spill_bytes)?, 16)?;
        let private = align(plus(temp, self.temporary_bytes)?, 16)?;
        let (base, size) = match a {
            Area::Outgoing => (0, self.outgoing_bytes),
            Area::Local => (local, self.spill_bytes),
            Area::Temporary => (temp, self.temporary_bytes),
            Area::Private => (private, self.private_bytes),
            Area::Incoming => (
                plus(
                    self.subtract,
                    if self.target == TargetIsa::X86_64Avx2 {
                        8
                    } else {
                        0
                    },
                )?,
                self.incoming_bytes,
            ),
        };
        let len = ty.byte_width() as u32;
        if i % len != 0 || plus(i, len)? > size {
            return Err(bad("stack operand outside region"));
        }
        plus(base, i)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
/// Subtract the frame before entry, initialize zero locals, then run the
/// allocator prologue. At call steps execute before, prepare, call, receive,
/// and after in that order. Returns run leave; trap propagation runs unwind.
/// In either case add frame.subtract back to SP before transferring control.
pub struct Function {
    pub frame: Frame,
    pub entry: Vec<Transfer>,
    pub zero_locals: Vec<(Place, ValType)>,
    pub prologue: Vec<Transfer>,
    pub blocks: Vec<Block>,
    pub leave: Vec<Transfer>,
    pub unwind: Vec<Transfer>,
}
pub const CONTEXT_HOME: Place = Mem(Area::Private, 0);
const INDEX_HOME: Place = Mem(Area::Private, 8);
struct Map {
    target: TargetIsa,
    slots: Vec<(u32, u32)>,
    used: BTreeSet<PReg>,
    temporary: u32,
}
impl Map {
    fn loc(&mut self, l: Location, ty: ValType) -> Result<Place> {
        match l {
            Location::Reg(r) => {
                if !r.allocatable(self.target) || r.class != RegClass::of(ty) {
                    return Err(bad("bad allocator register"));
                }
                let r = body_reg(self.target, r);
                self.used.insert(r);
                Ok(Reg(r))
            }
            Location::Stack(i) => {
                let &(off, size) = self
                    .slots
                    .get(i.0)
                    .ok_or_else(|| bad("missing allocator spill"))?;
                let n = ty.byte_width() as u32;
                if off % n != 0 || size < n {
                    return Err(bad("short allocator spill"));
                }
                Ok(Mem(Area::Local, off))
            }
        }
    }
    fn schedule(&mut self, m: &[Transfer]) -> Result<Vec<Transfer>> {
        let (out, extra) = parallel(self.target, m)?;
        self.temporary = self.temporary.max(extra);
        Ok(out)
    }
    fn storage(&mut self, tys: &[ValType], ret: bool) -> Result<Vec<Place>> {
        let (places, _) = positions(self.target, tys, ret, Area::Local, false)?;
        places
            .into_iter()
            .zip(tys)
            .map(|(p, &ty)| match p {
                Reg(r) => {
                    self.used.insert(r);
                    Ok(p)
                }
                Mem(_, off) => self.loc(
                    Location::Stack(fcmp_mach_ir::StackSlotId((off / 16) as usize)),
                    ty,
                ),
            })
            .collect()
    }
}
fn assignments(from: &[Place], to: &[Place], tys: &[ValType]) -> Result<Vec<Transfer>> {
    if from.len() != tys.len() || to.len() != tys.len() {
        return Err(bad("boundary arity"));
    }
    Ok(from
        .iter()
        .zip(to)
        .zip(tys)
        .map(|((&from, &to), &ty)| Transfer { from, to, ty })
        .collect())
}
fn preserved(t: TargetIsa, r: PReg) -> bool {
    match (t, r.class) {
        (TargetIsa::X86_64Avx2, RegClass::Gpr) => matches!(r.number, 3 | 5 | 12..=15),
        (TargetIsa::AArch64Neon, RegClass::Gpr) => (19..=30).contains(&r.number),
        (TargetIsa::AArch64Neon, RegClass::Simd) => (8..=15).contains(&r.number),
        _ => false,
    }
}
pub fn compile(bytes: &[u8], target: TargetIsa, a: Allocator) -> Result<Vec<Function>> {
    from_wasm(bytes, target)?
        .iter()
        .map(|f| lower(f, a))
        .collect()
}
pub fn lower(f: &MachFunc, a: Allocator) -> Result<Function> {
    let p = match a {
        Allocator::LinearScan => fcmp_linear_scan::allocate(f)?,
        Allocator::Irc => adapt_irc(fcmp_irc_regalloc::allocate(f)?),
    };
    let mut map = Map {
        target: f.target,
        slots: p.slots.iter().map(|s| (s.offset, s.size)).collect(),
        used: BTreeSet::new(),
        temporary: 0,
    };
    let copies = |map: &mut Map, c: &[fcmp_linear_scan::Copy]| -> Result<Vec<Transfer>> {
        c.iter()
            .map(|m| {
                Ok(Transfer {
                    from: map.loc(m.from, m.ty)?,
                    to: map.loc(m.to, m.ty)?,
                    ty: m.ty,
                })
            })
            .collect()
    };
    let prologue = copies(&mut map, &p.prologue)?;
    let zero_locals = f
        .zero_locals()
        .zip(&p.zero_locals)
        .map(|(v, &l)| {
            let ty = f.types[&v];
            Ok((map.loc(l, ty)?, ty))
        })
        .collect::<Result<_>>()?;
    let mut blocks = vec![];
    let mut outgoing = 0;
    let mut nonleaf = false;
    for (source, b) in f.blocks.iter().zip(&p.blocks) {
        let mut steps = vec![];
        for (mi, s) in source.insts.iter().zip(&b.steps) {
            let before = copies(&mut map, &s.before)?;
            let after = copies(&mut map, &s.after)?;
            let operands = mi
                .operands
                .iter()
                .zip(&s.operands)
                .map(|(o, &l)| map.loc(l, o.ty))
                .collect::<Result<Vec<_>>>()?;
            let call = match mi.operation.and_then(|i| f.opcode(i)) {
                Some(Opcode::Scalar(op)) if matches!(op.opcode, 0x10 | 0x11) => {
                    let indirect = op.opcode == 0x11;
                    let n = mi
                        .operands
                        .iter()
                        .take_while(|o| o.role == Role::Use)
                        .count();
                    let args = n
                        .checked_sub(usize::from(indirect))
                        .ok_or_else(|| bad("missing indirect selector"))?;
                    let types: Vec<_> = mi.operands.iter().map(|o| o.ty).collect();
                    let abi = Convention::for_site(
                        f.target,
                        &types[..args],
                        &types[n..],
                        Area::Outgoing,
                    )?;
                    outgoing = outgoing.max(abi.stack_bytes);
                    nonleaf = true;
                    let mut prepare = vec![];
                    if indirect {
                        emit(
                            f.target,
                            Transfer {
                                from: operands[args],
                                to: INDEX_HOME,
                                ty: ValType::I32,
                            },
                            &mut prepare,
                        );
                    }
                    let mut send = assignments(&operands[..args], &abi.parameters, &types[..args])?;
                    let reload = Transfer {
                        from: CONTEXT_HOME,
                        to: Reg(context(f.target)),
                        ty: ValType::I64,
                    };
                    send.push(reload);
                    prepare.extend(map.schedule(&send)?);
                    let mut recv = assignments(&abi.results, &operands[n..], &types[n..])?;
                    recv.push(reload);
                    Some(Call {
                        prepare,
                        receive: map.schedule(&recv)?,
                        table_index: indirect.then_some(INDEX_HOME),
                    })
                }
                _ => None,
            };
            steps.push(Step {
                before,
                operands,
                call,
                after,
            });
        }
        blocks.push(Block {
            steps,
            exit_moves: copies(&mut map, &b.exit_moves)?,
            selector: b.selector.map(|l| map.loc(l, ValType::I32)).transpose()?,
            edges: b
                .edges
                .iter()
                .map(|e| copies(&mut map, e))
                .collect::<Result<_>>()?,
        });
    }
    finish(f, map, blocks, prologue, zero_locals, outgoing, nonleaf)
}
// Keep producer conversion structural. Instruction order, edge order and typed
// copy widths are already fixed by the independently verified allocator.
fn adapt_irc(p: fcmp_irc_regalloc::Allocation) -> fcmp_linear_scan::Plan {
    use fcmp_linear_scan::{Block, Copy, Plan, Slot, Step};
    fn copies(v: Vec<fcmp_irc_regalloc::Copy>) -> Vec<Copy> {
        v.into_iter()
            .map(|m| Copy {
                from: m.from,
                to: m.to,
                ty: m.ty,
            })
            .collect()
    }
    Plan {
        slots: p
            .slots
            .into_iter()
            .map(|s| Slot {
                offset: s.offset,
                size: s.size,
            })
            .collect(),
        zero_locals: p.zero_locals,
        prologue: copies(p.prologue),
        blocks: p
            .blocks
            .into_iter()
            .map(|b| Block {
                parameters: b.parameters,
                steps: b
                    .steps
                    .into_iter()
                    .map(|s| Step {
                        before: copies(s.before),
                        operands: s.operands,
                        after: copies(s.after),
                    })
                    .collect(),
                exit_moves: copies(b.exit_moves),
                selector: b.selector,
                edges: b.edges.into_iter().map(copies).collect(),
            })
            .collect(),
    }
}
impl Function {
    /// Check a persisted or edited plan against a fresh allocation of its source.
    pub fn verify(&self, f: &MachFunc, a: Allocator) -> Result<()> {
        if *self != lower(f, a)? {
            return Err(bad("call frame differs from validated source allocation"));
        }
        Ok(())
    }
}
fn finish(
    f: &MachFunc,
    mut map: Map,
    blocks: Vec<Block>,
    prologue: Vec<Transfer>,
    zero_locals: Vec<(Place, ValType)>,
    outgoing: u32,
    nonleaf: bool,
) -> Result<Function> {
    let sig = f.signature();
    let t = f.target;
    let incoming = Convention::for_site(t, &sig.params, &sig.results, Area::Incoming)?;
    let internal = map.storage(&sig.params, false)?;
    let ret = map.storage(&sig.results, true)?;
    let entry_args = map.schedule(&assignments(&incoming.parameters, &internal, &sig.params)?)?;
    let mut leave = map.schedule(&assignments(&ret, &incoming.results, &sig.results)?)?;
    if nonleaf && t == TargetIsa::AArch64Neon {
        map.used.insert(gp(30));
    }
    let mut private = 16;
    let mut entry = vec![];
    let mut unwind = vec![Transfer {
        from: CONTEXT_HOME,
        to: Reg(context(t)),
        ty: ValType::I64,
    }];
    for &r in &map.used {
        if !preserved(t, r) {
            continue;
        }
        let ty = if r.class == RegClass::Simd {
            ValType::F64
        } else {
            ValType::I64
        };
        let save = Mem(Area::Private, private);
        private = plus(private, 8)?;
        entry.push(Transfer {
            from: Reg(r),
            to: save,
            ty,
        });
        let restore = Transfer {
            from: save,
            to: Reg(r),
            ty,
        };
        leave.push(restore);
        unwind.push(restore);
    }
    entry.push(Transfer {
        from: Reg(context(t)),
        to: CONTEXT_HOME,
        ty: ValType::I64,
    });
    entry.extend(entry_args);
    let mut spill = 0;
    for (off, size) in map.slots {
        spill = spill.max(plus(off, size)?);
    }
    let top = plus(
        align(
            plus(
                align(plus(align(outgoing, 16)?, spill)?, 16)?,
                map.temporary,
            )?,
            16,
        )?,
        private,
    )?;
    let pc = if t == TargetIsa::X86_64Avx2 { 8 } else { 0 };
    let subtract = align(plus(top, pc)?, 16)? - pc;
    let frame = Frame {
        target: t,
        subtract,
        outgoing_bytes: outgoing,
        spill_bytes: spill,
        incoming_bytes: incoming.stack_bytes,
        temporary_bytes: map.temporary,
        private_bytes: private,
    };
    Ok(Function {
        frame,
        entry,
        zero_locals,
        prologue,
        blocks,
        leave,
        unwind,
    })
}
