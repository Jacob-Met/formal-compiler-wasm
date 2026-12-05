mod common;
use fcmp_abi::TargetIsa;
use fcmp_linear_scan::{allocate, allocate_module};
use fcmp_mach_ir::{from_wasm, Location, OperandPos, RegClass, Role};
use fcmp_regalloc_checker::verify;
use std::io::Write;
use std::process::{Command, Stdio};
const TARGETS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];
fn wat(source: &str) -> Vec<u8> {
    let mut p = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let o = p.wait_with_output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    o.stdout
}
#[test]
fn call_split_caller_saved_simd_and_prefer_preserved_gpr() {
    let bytes=wat("(module (func $call) (func (param f64) (result f64) local.get 0 call $call f64.neg)
        (func (param i32) (result i32) local.get 0 i32.const 7 i32.add call $call i32.const 3 i32.sub))");
    for isa in TARGETS {
        let functions = from_wasm(&bytes, isa).unwrap();
        for (fi, f) in functions.iter().enumerate().skip(1) {
            let plan = common::certified_view(allocate(f).unwrap());
            verify(f, &plan).unwrap();
            let mut calls = 0;
            for (bi, b) in f.blocks.iter().enumerate() {
                for (i, mi) in b.insts.iter().enumerate() {
                    if mi.clobbers.late.len() <= 2 {
                        continue;
                    }
                    calls += 1;
                    let before = &plan.blocks[bi].steps[i].before;
                    if fi == 1 {
                        let saved=before.iter().find(|m|matches!((m.from,m.to),(Location::Reg(r),Location::Stack(_)) if r.class==RegClass::Simd)).unwrap();
                        let reloaded = plan.blocks[bi].steps[i + 1..].iter().any(|s| {
                            s.before
                                .iter()
                                .any(|m| m.from == saved.to && matches!(m.to, Location::Reg(_)))
                        });
                        assert!(reloaded);
                        let mut broken = plan.clone();
                        broken.blocks[bi].steps[i].before.clear();
                        assert!(verify(f, &broken).is_err());
                    } else if isa == TargetIsa::AArch64Neon {
                        assert!(
                            before.is_empty(),
                            "preserved GPR already holds the arithmetic result"
                        );
                    }
                }
            }
            assert_eq!(calls, 1);
        }
    }
}
#[test]
fn fixed_tied_early_operands_and_pressure() {
    let pieces = (0..42)
        .map(|i| format!("local.get 0 i32.const {i} i32.add "))
        .collect::<String>();
    let bytes=wat(&format!("(module (func (param i32 i32) (result i32) {pieces} {} local.get 1 i32.shl local.get 1 i32.rem_s))","i32.sub ".repeat(41)));
    for isa in TARGETS {
        let f = from_wasm(&bytes, isa).unwrap().remove(0);
        let plan = common::certified_view(allocate(&f).unwrap());
        verify(&f, &plan).unwrap();
        assert!(!plan.slots.is_empty());
        let mut spills = 0;
        let mut tied = 0;
        let mut early = 0;
        for (b, block) in f.blocks.iter().zip(&plan.blocks) {
            for (mi, step) in b.insts.iter().zip(&block.steps) {
                spills += step
                    .before
                    .iter()
                    .filter(|m| matches!(m.to, Location::Stack(_)))
                    .count();
                for (k, op) in mi.operands.iter().enumerate() {
                    match op.pos {
                        OperandPos::TiedDefUse(j) => {
                            assert_eq!(step.operands[k], step.operands[j]);
                            tied += 1
                        }
                        OperandPos::FixedReg(r) => assert_eq!(step.operands[k], Location::Reg(r)),
                        OperandPos::EarlyDef => {
                            early += 1;
                            for (j, o) in mi
                                .operands
                                .iter()
                                .enumerate()
                                .filter(|(_, o)| o.role == Role::Use)
                            {
                                assert_ne!(step.operands[k], step.operands[j], "{o:?}")
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        assert!(spills > 0);
        assert!(match isa {
            TargetIsa::X86_64Avx2 => tied > 0,
            TargetIsa::AArch64Neon => early > 0,
        });
    }
}
#[test]
fn repeated_values_stack_abi_and_malformed_wasm() {
    let params = "i32 ".repeat(19);
    let args = "local.get 0 ".repeat(19);
    let valid = wat(&format!(
        "(module (func $many (param {params}) (result i32) local.get 18)
        (func (param i32) (result i32) {args} call $many local.get 0 i32.add))"
    ));
    for isa in TARGETS {
        let fs = from_wasm(&valid, isa).unwrap();
        for (f, p) in fs.iter().zip(allocate_module(&valid, isa).unwrap()) {
            verify(f, &common::certified_view(p)).unwrap();
        }
        let mut wrong_type = wat("(module (func (result i32) i32.const 0))");
        let end = wrong_type.len();
        assert_eq!(wrong_type[end - 3], 0x41);
        wrong_type[end - 3] = 0x42;
        for broken in [
            &wrong_type[..],
            &valid[..valid.len() - 1],
            b"not wasm".as_slice(),
            b"\0asm\x02\0\0\0".as_slice(),
        ] {
            assert!(allocate_module(broken, isa).is_err())
        }
    }
}
#[test]
fn joins_and_backedges_are_real_transfers() {
    let bytes = wat("(module (func (param i32 i32 i32) (result i32) (local i32)
        block $end loop $again local.get 2 i32.eqz br_if $end
        local.get 0 local.set 3 local.get 1 local.set 0 local.get 3 local.set 1
        local.get 2 i32.const 1 i32.sub local.set 2 br $again end end
        local.get 0 local.get 1 i32.sub))");
    for isa in TARGETS {
        let f = from_wasm(&bytes, isa).unwrap().remove(0);
        let p = common::certified_view(allocate(&f).unwrap());
        let c = verify(&f, &p).unwrap();
        assert!(c.reachable_blocks >= 3);
        let mut caught = false;
        for (bi, b) in p.blocks.iter().enumerate() {
            for (ei, copies) in b.edges.iter().enumerate() {
                for ci in 0..copies.len() {
                    let mut alias = p.clone();
                    alias.blocks[bi].edges[ei].remove(ci);
                    caught |= verify(&f, &alias).is_err();
                }
            }
        }
        assert!(caught);
    }
}

#[test]
fn fixed_width_scan_growth() {
    use std::time::Instant;
    for n in [64, 128, 256, 512, 1024] {
        let chain = "local.get 0 i32.add ".repeat(n);
        let bytes = wat(&format!(
            "(module (func (param i32) (result i32) i32.const 1 {chain}))"
        ));
        let f = from_wasm(&bytes, TARGETS[0]).unwrap().remove(0);
        let mut samples = vec![];
        for _ in 0..7 {
            let start = Instant::now();
            let p = allocate(&f).unwrap();
            samples.push(start.elapsed().as_nanos());
            assert!(p.slots.is_empty(), "two live GPR values fit");
        }
        samples.sort_unstable();
        eprintln!(
            "scan variable_count={} instructions={} median_ns={}",
            f.types.len(),
            f.blocks.iter().map(|b| b.insts.len()).sum::<usize>(),
            samples[3]
        );
    }
}
