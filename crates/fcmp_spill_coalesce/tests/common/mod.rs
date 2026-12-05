use fcmp_mach_ir::{MachTerm, OperandPos, Role};
use fcmp_regalloc_checker as check;
use fcmp_spill_coalesce::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
pub fn wasm() -> Vec<u8> {
    let text = r#"(module (memory (export "mem") 1)
    (func $nine (param i32 i32 i32 i32 i32 i32 i32 i32 i32)(result i32) local.get 0 local.get 8 i32.add)
    (func (export "calc") (param i32 i32 i32)(result i32) local.get 2 local.get 0 local.get 1 i32.mul
        local.get 1 i32.add i32.store local.get 2 i32.load)
    (func (export "call") (param i32)(result i32)
        local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 call $nine)
    (func (export "loop") (param i32 i32 i32)(result i32 i32)(local $tmp i32)
        block $done loop $again local.get 2 i32.eqz br_if $done
        local.get 0 local.set $tmp local.get 1 local.set 0 local.get $tmp local.get 1 i32.add local.set 1
        local.get 2 i32.const 1 i32.sub local.set 2 br $again end end local.get 0 local.get 1)
    (func (export "mixed")(param v128 i64 i64)(result i64)
        local.get 0 v128.any_true i64.extend_i32_u local.get 1 i64.add local.get 2 i64.xor))"#;
    let mut cmd = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    cmd.stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    let r = cmd.wait_with_output().unwrap();
    assert!(r.status.success());
    r.stdout
}
// The only local allocation choice here is instruction registers. Spill homes,
// ABI-area reservation, edge copies and emergency locations all come from W9D.
pub fn plan(f: &MachFunc, frame: &Frame) -> check::Plan {
    let home = |v: &VReg| Location::Stack(frame.homes[v]);
    let scratch = Scratch::for_target(f.target);
    let mut groups: Vec<Vec<Move>> = vec![f
        .arguments()
        .zip(check::abi_locations(
            f.target,
            f.signature().params.clone(),
            false,
        ))
        .map(|(v, from)| Move {
            from,
            to: home(&v),
            ty: f.types[&v],
        })
        .collect()];
    let mut result = check::Plan {
        zero_locals: f.zero_locals().map(|v| home(&v)).collect(),
        ..Default::default()
    };
    for block in &f.blocks {
        let mut item = check::Block {
            parameters: block.params.iter().map(home).collect(),
            ..Default::default()
        };
        for inst in &block.insts {
            let mut used: Vec<_> = inst
                .operands
                .iter()
                .filter_map(|p| match p.pos {
                    OperandPos::FixedReg(r) => Some(r),
                    _ => None,
                })
                .collect();
            used.extend([scratch.gpr, scratch.simd]);
            let mut operands = vec![];
            let mut input = vec![];
            let mut output = vec![];
            for op in &inst.operands {
                let l = match op.pos {
                    OperandPos::FixedReg(r) => Location::Reg(r),
                    OperandPos::FixedStack(s) => Location::Stack(s),
                    OperandPos::TiedDefUse(k) => operands[k],
                    _ => {
                        let r = (0..32)
                            .map(|number| PReg {
                                number,
                                class: op.class(),
                            })
                            .find(|r| {
                                r.allocatable(f.target)
                                    && !used.contains(r)
                                    && !(op.pos == OperandPos::LateUse
                                        && inst.clobbers.early.contains(r))
                            })
                            .unwrap();
                        used.push(r);
                        Location::Reg(r)
                    }
                };
                operands.push(l);
                if op.role == Role::Use {
                    input.push(Move {
                        from: home(&op.value),
                        to: l,
                        ty: op.ty,
                    })
                } else {
                    output.push(Move {
                        from: l,
                        to: home(&op.value),
                        ty: op.ty,
                    })
                }
            }
            groups.push(input);
            groups.push(output);
            item.steps.push(check::Step {
                operands,
                ..Default::default()
            });
        }
        let mut end = vec![];
        let edges = match &block.term {
            MachTerm::Trap => vec![],
            MachTerm::Jump(e) => vec![e],
            MachTerm::If {
                condition,
                taken,
                otherwise,
            } => {
                item.selector = Some(home(condition));
                vec![taken, otherwise]
            }
            MachTerm::Table {
                selector,
                arms,
                default,
            } => {
                item.selector = Some(home(selector));
                arms.iter().chain([default]).collect()
            }
            MachTerm::Return(vs) => {
                for (v, l) in vs.iter().zip(check::abi_locations(
                    f.target,
                    f.signature().results.clone(),
                    true,
                )) {
                    end.push(Move {
                        from: home(v),
                        to: l,
                        ty: f.types[v],
                    });
                }
                vec![]
            }
        };
        groups.push(end);
        for e in edges {
            groups.push(
                e.args
                    .iter()
                    .zip(&f.blocks[e.target.0].params)
                    .map(|(v, w)| Move {
                        from: home(v),
                        to: home(w),
                        ty: f.types[v],
                    })
                    .collect(),
            );
            item.edges.push(vec![]);
        }
        result.blocks.push(item);
    }
    let refs: Vec<(&[Move], &[PReg])> = groups.iter().map(|g| (&g[..], &[][..])).collect();
    let sites = resolve_sites(f.target, &frame.slots, &refs, scratch).unwrap();
    result.slots = sites
        .slots
        .iter()
        .map(|s| check::Slot {
            offset: s.offset,
            size: s.size,
        })
        .collect();
    let mut codes = sites.copies.into_iter().map(|g| {
        g.into_iter()
            .map(|m| check::Copy {
                from: m.from,
                to: m.to,
                ty: m.ty,
            })
            .collect()
    });
    result.prologue = codes.next().unwrap();
    for b in &mut result.blocks {
        for s in &mut b.steps {
            s.before = codes.next().unwrap();
            s.after = codes.next().unwrap();
        }
        b.exit_moves = codes.next().unwrap();
        for e in &mut b.edges {
            *e = codes.next().unwrap();
        }
    }
    assert!(codes.next().is_none());
    result
}
