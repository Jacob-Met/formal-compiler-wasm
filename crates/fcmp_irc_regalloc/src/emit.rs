use super::build::{Live, Program};
use super::*;
struct Edits {
    target: TargetIsa,
    cycle: Option<Location>,
    count: usize,
}
impl Edits {
    fn push(&self, out: &mut Vec<Copy>, m: Copy) {
        if matches!((m.from, m.to), (Location::Stack(_), Location::Stack(_))) {
            let tmp = Location::Reg(scratch(self.target, RegClass::of(m.ty)));
            out.push(Copy { to: tmp, ..m });
            out.push(Copy { from: tmp, ..m });
        } else {
            out.push(m)
        }
    }
    fn parallel(&mut self, moves: Vec<Copy>, slots: &mut Vec<Slot>) -> Result<Vec<Copy>> {
        let mut todo: Vec<Copy> = Vec::new();
        for m in moves {
            if m.from == m.to {
                continue;
            }
            if let Some(old) = todo.iter().find(|old| old.to == m.to) {
                if old != &m {
                    return Err(bad("parallel copy has conflicting destinations"));
                }
            } else {
                todo.push(m)
            }
        }
        let mut out = Vec::new();
        while !todo.is_empty() {
            if let Some(i) = todo
                .iter()
                .position(|m| !todo.iter().any(|other| other.from == m.to))
            {
                self.push(&mut out, todo.remove(i));
                continue;
            }
            let m = todo[0];
            let tmp = match self.cycle {
                Some(l) => l,
                None => {
                    let l = slot(slots)?;
                    self.cycle = Some(l);
                    l
                }
            };
            self.push(&mut out, Copy { to: tmp, ..m });
            self.count += 1;
            for other in &mut todo {
                if other.from == m.from {
                    if other.ty != m.ty {
                        return Err(bad("cycle mixes source widths"));
                    }
                    other.from = tmp;
                }
            }
        }
        Ok(out)
    }
}
pub(super) fn finish(
    f: &MachFunc,
    program: Program,
    live: &Live,
    colors: Vec<PReg>,
    mut result: Allocation,
) -> Result<Allocation> {
    let homes: BTreeMap<_, _> = program
        .homes
        .iter()
        .map(|(&v, &s)| (v, s.location(&colors)))
        .collect();
    let mut edits = Edits {
        target: f.target,
        cycle: None,
        count: 0,
    };
    let mut prologue = Vec::new();
    let entry = &live.entry[f.entry.0];
    let arguments = abi(f.target, f.signature().params.clone(), false);
    for (v, loc) in f.arguments().zip(arguments.iter().copied()) {
        if entry.contains(&v) {
            prologue.push(Copy {
                from: loc,
                to: homes[&v],
                ty: f.types[&v],
            });
        }
    }
    // Zero initialization precedes relocation of incoming ABI arguments.
    let mut initialized = Vec::new();
    for v in f.zero_locals() {
        let home = homes[&v];
        let loc = if arguments.contains(&home) || initialized.contains(&home) || !entry.contains(&v)
        {
            slot(&mut result.slots)?
        } else {
            home
        };
        result.zero_locals.push(loc);
        initialized.push(loc);
        if entry.contains(&v) {
            prologue.push(Copy {
                from: loc,
                to: home,
                ty: f.types[&v],
            });
        }
    }
    result.prologue = edits.parallel(prologue, &mut result.slots)?;
    for (bidx, b) in f.blocks.iter().enumerate() {
        let mut block = Block {
            parameters: b.params.iter().map(|v| homes[v]).collect(),
            ..Block::default()
        };
        for (i, mi) in b.insts.iter().enumerate() {
            let operands: Vec<_> = program.sites[bidx][i]
                .iter()
                .map(|s| s.location(&colors))
                .collect();
            f.check_allocation(fcmp_mach_ir::BlockId(bidx), i, &operands, &[])?;
            let mut before = vec![];
            let mut after = vec![];
            for (op, &l) in mi.operands.iter().zip(&operands) {
                let home = homes[&op.value];
                match op.role {
                    fcmp_mach_ir::Role::Use => before.push(Copy {
                        from: home,
                        to: l,
                        ty: op.ty,
                    }),
                    fcmp_mach_ir::Role::Def => after.push(Copy {
                        from: l,
                        to: home,
                        ty: op.ty,
                    }),
                }
            }
            block.steps.push(Step {
                before: edits.parallel(before, &mut result.slots)?,
                operands,
                after: edits.parallel(after, &mut result.slots)?,
            });
        }
        match &b.term {
            MachTerm::If { condition, .. } => block.selector = Some(homes[condition]),
            MachTerm::Table { selector, .. } => block.selector = Some(homes[selector]),
            MachTerm::Return(vs) => {
                let returns = abi(f.target, f.signature().results.clone(), true);
                block.exit_moves = edits.parallel(
                    vs.iter()
                        .zip(returns)
                        .map(|(&v, to)| Copy {
                            from: homes[&v],
                            to,
                            ty: f.types[&v],
                        })
                        .collect(),
                    &mut result.slots,
                )?;
            }
            _ => {}
        }
        for e in edges(&b.term) {
            let moves = e
                .args
                .iter()
                .zip(&f.blocks[e.target.0].params)
                .map(|(&a, p)| Copy {
                    from: homes[&a],
                    to: homes[p],
                    ty: f.types[&a],
                })
                .collect();
            block.edges.push(edits.parallel(moves, &mut result.slots)?);
        }
        result.blocks.push(block);
    }
    result.stats.cycle_breaks = edits.count;
    result.homes = homes;
    Ok(result)
}
