use fcmp_abi::{TargetIsa, ValType};
use fcmp_mach_ir::*;
use fcmp_regalloc_checker::{abi_locations, Block, Copy, Plan, Slot, Step};
use std::collections::BTreeMap;

fn reg(class: RegClass, number: u8) -> Location {
    Location::Reg(PReg { class, number })
}
fn scratch(t: TargetIsa, ty: ValType) -> Location {
    reg(
        RegClass::of(ty),
        match (t, RegClass::of(ty)) {
            (TargetIsa::X86_64Avx2, RegClass::Gpr) => 11,
            (TargetIsa::X86_64Avx2, RegClass::Simd) => 15,
            (TargetIsa::AArch64Neon, RegClass::Gpr) => 17,
            (TargetIsa::AArch64Neon, RegClass::Simd) => 31,
        },
    )
}
fn movement(t: TargetIsa, ms: &mut Vec<Copy>, from: Location, to: Location, ty: ValType) {
    if from == to {
        return;
    }
    if matches!((from, to), (Location::Stack(_), Location::Stack(_))) {
        let tmp = scratch(t, ty);
        ms.push(Copy { from, to: tmp, ty });
        ms.push(Copy { from: tmp, to, ty });
    } else {
        ms.push(Copy { from, to, ty });
    }
}
fn stack(id: usize) -> Location {
    Location::Stack(StackSlotId(id))
}
/// Two explicit schedules exercise spill-only homes and persistent
/// callee-saved homes. They are independent of the production allocators.
pub fn schedule(f: &MachFunc, keep: bool) -> Plan {
    schedule_with(f, keep, None)
}
pub fn schedule_with(f: &MachFunc, keep: bool, forced: Option<(VReg, Location)>) -> Plan {
    let mut out = Plan::default();
    let abi = 16;
    let mut homes = BTreeMap::new();
    let mut nr = 0;
    let bank = match f.target {
        TargetIsa::X86_64Avx2 => [12, 13, 14],
        TargetIsa::AArch64Neon => [19, 20, 21],
    };
    for (i, (&v, &ty)) in f.types.iter().enumerate() {
        let h = if keep && RegClass::of(ty) == RegClass::Gpr && nr < bank.len() {
            let r = bank[nr];
            nr += 1;
            reg(RegClass::Gpr, r)
        } else {
            stack(abi + i)
        };
        homes.insert(
            v,
            forced
                .filter(|(key, _)| *key == v)
                .map(|(_, l)| l)
                .unwrap_or(h),
        );
    }
    let tmp_base = abi + homes.len();
    let max_params = f
        .blocks
        .iter()
        .map(|b| b.params.len())
        .max()
        .unwrap_or_default();
    out.slots = (0..tmp_base + max_params)
        .map(|i| Slot {
            offset: 16 * i as u32,
            size: 16,
        })
        .collect();
    out.zero_locals = f.zero_locals().map(|v| homes[&v]).collect();
    for (v, loc) in f
        .arguments()
        .zip(abi_locations(f.target, f.signature().params.clone(), false))
    {
        movement(f.target, &mut out.prologue, loc, homes[&v], f.types[&v]);
    }
    for b in &f.blocks {
        let mut block = Block {
            parameters: b.params.iter().map(|v| homes[v]).collect(),
            ..Default::default()
        };
        for mi in &b.insts {
            let mut step = Step::default();
            let mut used: Vec<Location> = mi
                .operands
                .iter()
                .filter_map(|op| match op.pos {
                    OperandPos::FixedReg(r) => Some(Location::Reg(r)),
                    _ => None,
                })
                .collect();
            used.extend(
                homes
                    .values()
                    .copied()
                    .filter(|v| matches!(v, Location::Reg(_))),
            );
            for op in &mi.operands {
                let loc = match op.pos {
                    OperandPos::FixedReg(r) => Location::Reg(r),
                    OperandPos::FixedStack(id) => Location::Stack(id),
                    OperandPos::TiedDefUse(j) => step.operands[j],
                    _ => (0..32)
                        .map(|i| PReg {
                            class: op.class(),
                            number: i,
                        })
                        .find(|r| {
                            let l = Location::Reg(*r);
                            r.allocatable(f.target)
                                && l != scratch(f.target, op.ty)
                                && !used.contains(&l)
                                && !(op.pos == OperandPos::LateUse && mi.clobbers.early.contains(r))
                        })
                        .map(Location::Reg)
                        .expect("test instruction fits target register bank"),
                };
                used.push(loc);
                step.operands.push(loc);
                if op.role == Role::Use {
                    movement(f.target, &mut step.before, homes[&op.value], loc, op.ty)
                } else {
                    movement(f.target, &mut step.after, loc, homes[&op.value], op.ty)
                }
            }
            block.steps.push(step);
        }
        let edges = match &b.term {
            MachTerm::If {
                condition,
                taken,
                otherwise,
            } => {
                block.selector = Some(homes[condition]);
                vec![taken, otherwise]
            }
            MachTerm::Table {
                selector,
                arms,
                default,
            } => {
                block.selector = Some(homes[selector]);
                arms.iter().chain([default]).collect()
            }
            MachTerm::Jump(e) => vec![e],
            MachTerm::Trap => vec![],
            MachTerm::Return(v) => {
                for (&v, loc) in
                    v.iter()
                        .zip(abi_locations(f.target, f.signature().results.clone(), true))
                {
                    movement(f.target, &mut block.exit_moves, homes[&v], loc, f.types[&v]);
                }
                vec![]
            }
        };
        for e in edges {
            let mut m = vec![];
            for (j, &v) in e.args.iter().enumerate() {
                movement(
                    f.target,
                    &mut m,
                    homes[&v],
                    stack(tmp_base + j),
                    f.types[&v],
                );
            }
            for (j, &v) in f.blocks[e.target.0].params.iter().enumerate() {
                movement(
                    f.target,
                    &mut m,
                    stack(tmp_base + j),
                    homes[&v],
                    f.types[&v],
                );
            }
            block.edges.push(m);
        }
        out.blocks.push(block);
    }
    out
}
pub fn module() -> Vec<u8> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let s = r#"(module (memory (export "mem") 1)
     (func $double (param i32) (result i32) local.get 0 i32.const 2 i32.mul)
     (func (export "run") (param i32 i32 i32 i32) (result i32) (local $tmp i32)
       block $out loop $next
         local.get 2 i32.eqz br_if $out
         local.get 0 local.set $tmp local.get 1 local.set 0
         local.get $tmp local.get 1 i32.add local.set 1
         local.get 2 i32.const 1 i32.sub local.set 2 br $next
       end end
       local.get 3 local.get 1 call $double local.get 0 i32.add i32.store
       local.get 3 i32.load)
     (func (export "call") (param i32 i32) (result i32)
       local.get 0 local.get 1 call $double i32.add)
     (func (export "inside") (param i32) (result i32) local.get 0
       if (result i32) i32.const 17 else i32.const 23 end)
     (func (export "mixed") (param i64 i32) (result i64) local.get 0 local.get 1 i64.extend_i32_u i64.add))"#;
    let mut s = s.strip_suffix(')').unwrap().to_owned();
    s.push_str("(func (export \"press\") (param i32) (result i32) ");
    for i in 1..=33 {
        s.push_str(&format!("local.get 0 i32.const {i} i32.add "));
    }
    s.push_str("call $double ");
    for _ in 0..32 {
        s.push_str("i32.add ");
    }
    s.push_str("))");
    let mut child = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(s.as_bytes()).unwrap();
    let r = child.wait_with_output().unwrap();
    assert!(r.status.success());
    r.stdout
}
