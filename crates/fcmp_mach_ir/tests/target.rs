use fcmp_mach_ir::*;
use std::io::Write;
use std::process::{Command, Stdio};

fn wat(source: &str) -> Vec<u8> {
    let mut child = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}
fn locate(f: &MachFunc, byte: u8) -> (BlockId, usize) {
    for (b, blk) in f.blocks.iter().enumerate() {
        for (i, inst) in blk.insts.iter().enumerate() {
            if let Some(Opcode::Scalar(s)) = inst.operation.and_then(|ix| f.opcode(ix)) {
                if s.opcode == byte {
                    return (BlockId(b), i);
                }
            }
        }
    }
    panic!("opcode {byte:#x}")
}
fn reg(n: u8) -> PReg {
    PReg {
        class: RegClass::Gpr,
        number: n,
    }
}
fn g(n: u8) -> Location {
    Location::Reg(reg(n))
}
fn q(n: u8) -> Location {
    Location::Reg(PReg {
        class: RegClass::Simd,
        number: n,
    })
}
#[test]
fn destructive_shift_implicit_dividend_and_remainder_scratch() {
    let bytes=wat("(module (func (param i64 i64) (result i64) local.get 0 local.get 1 i64.shl local.get 1 i64.rem_s))");
    let mut x = from_wasm(&bytes, TargetIsa::X86_64Avx2).unwrap().remove(0);
    let (b, i) = locate(&x, 0x86);
    x.check_allocation(b, i, &[g(3), g(1), g(3)], &[reg(12)])
        .unwrap();
    for bad in [
        [g(3), g(2), g(3)],
        [g(3), g(1), g(8)],
        [g(1), g(1), g(1)],
        [q(3), g(1), q(3)],
        [g(4), g(1), g(4)],
    ] {
        assert!(x.check_allocation(b, i, &bad, &[]).is_err());
    }
    assert!(x
        .check_allocation(b, i, &[g(3), g(1), g(3)], &[reg(3)])
        .is_err());
    let (b, i) = locate(&x, 0x81);
    let inst = &x.blocks[b.0].insts[i];
    assert!(inst.operands.iter().all(|o| o.width_bits() == 64));
    assert_eq!(
        inst.trap.as_ref().unwrap().wasm_offset,
        Some(inst.wasm_offset)
    );
    x.check_allocation(b, i, &[g(0), g(3), g(2)], &[]).unwrap();
    assert!(x.check_allocation(b, i, &[g(0), g(2), g(2)], &[]).is_err());
    assert!(x
        .check_allocation(b, i, &[g(0), g(3), g(2)], &[reg(0)])
        .is_err());
    x.blocks[b.0].insts[i].clobbers.early.clear();
    assert!(x.verify().is_err());
    let a = from_wasm(&bytes, TargetIsa::AArch64Neon).unwrap().remove(0);
    let (b, i) = locate(&a, 0x86);
    a.check_allocation(b, i, &[g(3), g(1), g(8)], &[]).unwrap();
    let (b, i) = locate(&a, 0x81);
    a.check_allocation(b, i, &[g(3), g(1), g(8)], &[]).unwrap();
    assert!(a.check_allocation(b, i, &[g(3), g(1), g(1)], &[]).is_err());
    assert!(a.check_allocation(b, i, &[g(3), g(1), g(18)], &[]).is_err());
}
#[test]
fn call_banks_overflow_slots_aliases_and_widths() {
    let bytes = wat("(module
      (func $f (param i32 i32 i32 i32 i32 i32 i32 i64 f32 f64 v128) (result i32 f64 v128)
        local.get 0 local.get 9 local.get 10)
      (func (param i32 f32 f64 v128) (result i32 f64 v128)
        local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 local.get 0 local.get 0
        i64.const 9 local.get 1 local.get 2 local.get 3 call $f))");
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let f = from_wasm(&bytes, target).unwrap().remove(1);
        let (b, i) = locate(&f, 0x10);
        let inst = &f.blocks[b.0].insts[i];
        let assigned = inst
            .operands
            .iter()
            .map(|o| match o.pos {
                OperandPos::FixedReg(r) => Location::Reg(r),
                OperandPos::FixedStack(s) => Location::Stack(s),
                _ => panic!("unassigned call bank"),
            })
            .collect::<Vec<_>>();
        assert_eq!(assigned[8..11], [q(0), q(1), q(2)]);
        assert_eq!(
            inst.operands[8..11]
                .iter()
                .map(|o| o.width_bits())
                .collect::<Vec<_>>(),
            [32, 64, 128]
        );
        assert_eq!(assigned[11..], [g(0), q(0), q(1)]);
        if target == TargetIsa::X86_64Avx2 {
            assert_eq!(
                assigned[6..8],
                [
                    Location::Stack(StackSlotId(0)),
                    Location::Stack(StackSlotId(1))
                ]
            );
        } else {
            assert_eq!(assigned[6..8], [g(6), g(7)])
        }
        f.check_allocation(
            b,
            i,
            &assigned,
            &[if target == TargetIsa::X86_64Avx2 {
                reg(12)
            } else {
                reg(19)
            }],
        )
        .unwrap();
        assert!(f.check_allocation(b, i, &assigned, &[reg(1)]).is_err());
        let mut wrong = assigned.clone();
        wrong.swap(9, 10);
        assert!(f.check_allocation(b, i, &wrong, &[]).is_err());
    }
}
#[test]
fn use_identity_drives_alias_rules_and_corrupt_edges_fail_closed() {
    let bytes = wat("(module (func (param i32) (result i32) local.get 0 local.get 0 i32.add))");
    let mut f = from_wasm(&bytes, TargetIsa::X86_64Avx2).unwrap().remove(0);
    let (b, i) = locate(&f, 0x6a);
    f.check_allocation(b, i, &[g(3), g(3), g(3)], &[]).unwrap();
    f.blocks[b.0].insts[i].operands[1].ty = ValType::I64;
    assert!(f.to_ssa().is_err());
    let mut f = from_wasm(&bytes, TargetIsa::X86_64Avx2).unwrap().remove(0);
    f.blocks[b.0].term = MachTerm::Jump(Edge {
        target: BlockId(usize::MAX),
        args: vec![],
    });
    assert!(f.to_ssa().is_err());
    f.blocks[b.0].term = MachTerm::Return(vec![VReg(usize::MAX)]);
    assert!(f.to_ssa().is_err());
}

#[test]
fn remainder_allocation_matches_register_file_execution() {
    let bytes =
        wat("(module (func (param i32 i32) (result i32) local.get 0 local.get 1 i32.rem_u))");
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let f = from_wasm(&bytes, target).unwrap().remove(0);
        let (block, step) = locate(&f, 0x70);
        for a in 0usize..4 {
            for b in 0usize..4 {
                for dest in 0usize..4 {
                    let valid = f
                        .check_allocation(
                            block,
                            step,
                            &[g(a as u8), g(b as u8), g(dest as u8)],
                            &[],
                        )
                        .is_ok();
                    let correct = a != b
                        && [(91u32, 13u32), (203, 17), (31, 7), (u32::MAX, 211)]
                            .into_iter()
                            .all(|(lhs, rhs)| {
                                let mut regfile = [0x6389c21; 4];
                                regfile[a] = lhs;
                                regfile[b] = rhs;
                                match target {
                                    TargetIsa::X86_64Avx2 => {
                                        regfile[2] = 0;
                                        let divisor = regfile[b];
                                        if divisor == 0 {
                                            return false;
                                        }
                                        let dividend = regfile[0];
                                        regfile[0] = dividend / divisor;
                                        regfile[2] = dividend % divisor;
                                    }
                                    TargetIsa::AArch64Neon => {
                                        regfile[dest] = regfile[a] / regfile[b];
                                        regfile[dest] = regfile[a]
                                            .wrapping_sub(regfile[dest].wrapping_mul(regfile[b]));
                                    }
                                }
                                regfile[dest] == lhs % rhs
                            });
                    assert_eq!(valid, correct, "{target:?} input {a},{b} output {dest}");
                }
            }
        }
    }
}
#[test]
fn parallel_edge_copies_preserve_cycles_and_conditional_uses() {
    let bytes = wat("(module (func (param i32 i32) (result i32) local.get 0 local.get 1 i32.add))");
    let mut f = from_wasm(&bytes, TargetIsa::AArch64Neon).unwrap().remove(0);
    let args = f.arguments().collect::<Vec<_>>();
    f.blocks[0].params = args.clone();
    let edge = Edge {
        target: BlockId(0),
        args: vec![args[1], args[0]],
    };
    assert_eq!(
        f.edge_copies(&edge).unwrap(),
        vec![(args[1], args[0]), (args[0], args[1])]
    );
    let term = MachTerm::Table {
        selector: args[0],
        arms: vec![edge.clone()],
        default: Edge {
            target: BlockId(0),
            args: args.clone(),
        },
    };
    let mut uses = vec![];
    term.visit_uses(|v| uses.push(v));
    assert_eq!(uses, [args[0], args[1], args[0], args[0], args[1]]);
    f.types.insert(args[0], ValType::F32);
    assert!(f.edge_copies(&edge).is_err());
}
