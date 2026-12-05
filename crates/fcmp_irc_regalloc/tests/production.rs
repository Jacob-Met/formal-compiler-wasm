use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TargetIsa, WasmVal};
use fcmp_irc_regalloc::{allocate, allocate_module, Allocation};
use fcmp_mach_ir::{from_wasm, Location, RegClass, Role};
use fcmp_regalloc_checker as validator;
use fcmp_shadow_vm::{Limits, Module, Vm};
// Reuse the checker team's concrete physical interpreter and its real Wasm
// module. It reads register bits and stack bytes independently of IRC homes.
mod independent {
    include!("../../fcmp_regalloc_checker/tests/parity.rs");
    pub(super) fn bytes() -> Vec<u8> {
        support::module()
    }
    pub(super) fn run(
        fs: &[MachFunc],
        p: &[Plan],
        which: usize,
        args: &[u32],
        mem: &mut [u8],
        fuel: &mut u64,
    ) -> Result<Vec<u32>, TrapReason> {
        execute(fs, p, which, args, mem, fuel)
    }
}
fn copies(m: &[fcmp_irc_regalloc::Copy]) -> Vec<validator::Copy> {
    m.iter()
        .map(|c| validator::Copy {
            from: c.from,
            to: c.to,
            ty: c.ty,
        })
        .collect()
}
fn plan(a: &Allocation) -> validator::Plan {
    validator::Plan {
        slots: a
            .slots
            .iter()
            .map(|s| validator::Slot {
                offset: s.offset,
                size: s.size,
            })
            .collect(),
        zero_locals: a.zero_locals.clone(),
        prologue: copies(&a.prologue),
        blocks: a
            .blocks
            .iter()
            .map(|b| validator::Block {
                parameters: b.parameters.clone(),
                selector: b.selector,
                exit_moves: copies(&b.exit_moves),
                edges: b.edges.iter().map(|e| copies(e)).collect(),
                steps: b
                    .steps
                    .iter()
                    .map(|s| validator::Step {
                        before: copies(&s.before),
                        operands: s.operands.clone(),
                        after: copies(&s.after),
                    })
                    .collect(),
            })
            .collect(),
    }
}
const TARGETS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];
#[test]
fn production_schedules_match_execution_traps_fuel_and_all_memory() {
    let bytes = independent::bytes();
    for target in TARGETS {
        let fs = from_wasm(&bytes, target).unwrap();
        let a = allocate_module(&bytes, target).unwrap();
        assert_eq!(a, allocate_module(&bytes, target).unwrap());
        let plans: Vec<_> = a.iter().map(plan).collect();
        let cert = validator::verify_module(&bytes, target, &plans).unwrap();
        assert!(cert.iter().any(|c| c.reachable_blocks >= 4));
        assert!(a.iter().map(|a| a.stats.george_merges).sum::<usize>() > 0);
        assert!(a.iter().map(|a| a.stats.briggs_merges).sum::<usize>() > 0);
        let mut mem = vec![0; 65536];
        let mut vm = Vm::new(Limits::default());
        vm.instantiate("m", Module::compile(&bytes).unwrap(), 150)
            .unwrap();
        let mut rng = SplitMix64::new(0xf1890a7);
        for trial in 0..96 {
            let a = rng.next_u64() as u32;
            let b = rng.next_u64() as u32;
            let addr = if trial % 7 == 0 {
                65534
            } else {
                (rng.next_u64() % 65000) as u32
            };
            let (name, which, args) = match trial % 4 {
                0 => ("call", 2, vec![a, b]),
                1 => ("inside", 3, vec![trial % 3]),
                _ => ("run", 1, vec![a, b, trial % 6, addr]),
            };
            for initial in [trial as u64 % 11, 400] {
                let mut fuel = initial;
                let actual = match independent::run(&fs, &plans, which, &args, &mut mem, &mut fuel)
                {
                    Ok(vals) => ExecutionOutcome::Values {
                        results: vals.into_iter().map(WasmVal::I32).collect(),
                        remaining_fuel: fuel,
                    },
                    Err(reason) => ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel: fuel,
                    },
                };
                let input = args.iter().copied().map(WasmVal::I32).collect::<Vec<_>>();
                assert_eq!(actual, vm.invoke("m", name, &input, initial).unwrap());
                assert_eq!(fnv1a64(&mem), vm.memory_digest("m", "mem").unwrap());
            }
        }
        // A single edit to a genuine generated return schedule changes the
        // available value or violates the target result ABI.
        let mut found = false;
        'blocks: for (i, b) in fs[0].blocks.iter().enumerate() {
            for (j, mi) in b.insts.iter().enumerate() {
                let inputs: Vec<_> = mi
                    .operands
                    .iter()
                    .enumerate()
                    .filter(|(_, o)| o.role == Role::Use)
                    .map(|(k, _)| k)
                    .collect();
                if inputs.len() >= 2 && mi.operands[inputs[0]].value != mi.operands[inputs[1]].value
                {
                    let mut broken = plans[0].clone();
                    let s = &mut broken.blocks[i].steps[j];
                    s.operands[inputs[1]] = s.operands[inputs[0]];
                    assert!(validator::verify(&fs[0], &broken).is_err());
                    found = true;
                    break 'blocks;
                }
            }
        }
        assert!(found);
    }
}
fn uleb(mut n: usize) -> Vec<u8> {
    let mut out = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(if n != 0 { b | 128 } else { b });
        if n == 0 {
            return out;
        }
    }
}
fn section(out: &mut Vec<u8>, id: u8, body: Vec<u8>) {
    out.push(id);
    out.extend(uleb(body.len()));
    out.extend(body)
}
// Generate many simultaneously live typed parameters, then reduce them.
// An ordinary local.get has zero machine operands; the arithmetic really must
// use every incoming parameter, including the incoming stack ABI area.
fn pressure(n: usize, float: bool) -> Vec<u8> {
    let mut wat = b"\0asm\x01\0\0\0".to_vec();
    let ty = if float { 0x7c } else { 0x7f };
    let mut sig = vec![1, 0x60];
    sig.extend(uleb(n));
    sig.extend(std::iter::repeat_n(ty, n));
    sig.extend([1, ty]);
    section(&mut wat, 1, sig);
    section(&mut wat, 3, vec![1, 0]);
    let mut body = vec![0, 0x20, 0];
    for j in 1..n {
        body.push(0x20);
        body.extend(uleb(j));
        body.push(if float { 0xa0 } else { 0x6a });
    }
    body.push(0x0b);
    let mut code = vec![1];
    code.extend(uleb(body.len()));
    code.extend(body);
    section(&mut wat, 10, code);
    wat
}
#[test]
fn spills_are_rewritten_and_reloaded_in_both_banks() {
    for target in TARGETS {
        for float in [false, true] {
            let bytes = pressure(37, float);
            let fs = from_wasm(&bytes, target).unwrap();
            let a = allocate(&fs[0]).unwrap();
            let p = plan(&a);
            validator::verify(&fs[0], &p).unwrap();
            if !float {
                for trial in 1..=16u32 {
                    let args: Vec<u32> = (0..37u32)
                        .map(|i| {
                            (i ^ trial.wrapping_mul(0x9e3779b9))
                                .wrapping_mul(0x85ebca6b)
                                .rotate_left(i)
                        })
                        .collect();
                    let expected = args.iter().copied().fold(0u32, u32::wrapping_add);
                    let actual = independent::run(
                        &fs,
                        std::slice::from_ref(&p),
                        0,
                        &args,
                        &mut vec![],
                        &mut 1000,
                    )
                    .unwrap();
                    assert_eq!(actual, [expected]);
                }
            }
            eprintln!("{target:?} float={float} {:?}", a.stats);
            assert!(a.stats.rounds > 1 && a.stats.rewritten_homes > 0);
            assert!(a.homes.values().any(|l| matches!(l, Location::Stack(_))));
            let class = if float { RegClass::Simd } else { RegClass::Gpr };
            let reload=p.blocks.iter().enumerate().find_map(|(i,b)|b.steps.iter().enumerate().find_map(|(j,s)|
            s.before.iter().position(|m|matches!((m.from,m.to),(Location::Stack(_),Location::Reg(r)) if r.class==class)).map(|k|(i,j,k)))).unwrap();
            let mut broken = p;
            broken.blocks[reload.0].steps[reload.1]
                .before
                .remove(reload.2);
            assert!(validator::verify(&fs[0], &broken).is_err());
        }
    }
}
#[test]
fn invalid_wasm_never_enters_the_colorer() {
    let b = pressure(3, false);
    for t in TARGETS {
        for k in [0, 1, 4, 7, b.len() - 1] {
            assert!(allocate_module(&b[..k], t).is_err());
        }
        let mut bad = b.clone();
        let at = bad.iter().rposition(|&v| v == 0x6a).unwrap();
        bad[at] = 0xa0;
        assert!(allocate_module(&bad, t).is_err());
    }
}

fn wat(text: &str) -> Vec<u8> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut child = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    let r = child.wait_with_output().unwrap();
    assert!(r.status.success());
    r.stdout
}
#[test]
fn rotating_phi_cycle_survives_backedge_and_caller_saved_homes_are_excluded() {
    let bytes = wat(r#"(module (memory (export "mem") 1)
      (func (export "rotate") (param i32 i32 i32 i32) (result i32) (local i32)
        block $done loop $again local.get 3 i32.eqz br_if $done
          local.get 0 local.set 4 local.get 1 local.set 0 local.get 2 local.set 1 local.get 4 local.set 2
          local.get 3 i32.const 1 i32.sub local.set 3 br $again end end local.get 0))"#);
    for target in TARGETS {
        let fs = from_wasm(&bytes, target).unwrap();
        let a = allocate(&fs[0]).unwrap();
        let p = plan(&a);
        validator::verify(&fs[0], &p).unwrap();
        let mut saw = false;
        for (b, blk) in fs[0].blocks.iter().enumerate() {
            if let fcmp_mach_ir::MachTerm::Jump(e) = &blk.term {
                if e.target.0 > b {
                    continue;
                }
                let moves = &p.blocks[b].edges[0];
                let k = moves.iter().position(|m| {
                    matches!(m.to, Location::Stack(_)) && moves.iter().any(|s| s.from == m.to)
                });
                if let Some(k) = k {
                    let mut broken = p.clone();
                    broken.blocks[b].edges[0].remove(k);
                    assert!(validator::verify(&fs[0], &broken).is_err());
                    saw = true;
                }
            }
        }
        assert!(
            saw,
            "three-way rotating phi must preserve a cycle temporary on {target:?}: {a:?}"
        );
        for n in 0..11 {
            let mut fuel = 1000;
            let actual = independent::run(
                &fs,
                std::slice::from_ref(&p),
                0,
                &[11, 22, 33, n],
                &mut vec![0; 65536],
                &mut fuel,
            )
            .unwrap();
            assert_eq!(actual, [11 * (1 + n % 3)]);
        }
        let fs = from_wasm(&independent::bytes(), target).unwrap();
        let f = &fs[2];
        let a = allocate(f).unwrap();
        let call = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find(|m| {
                m.operation.and_then(|i| f.opcode(i)).is_some_and(
                    |op| matches!(op,fcmp_mach_ir::Opcode::Scalar(s) if s.opcode==0x10),
                )
            })
            .unwrap();
        let held = a.homes[&f.arguments().next().unwrap()];
        if let Location::Reg(r) = held {
            assert!(!call.clobbers.late.contains(&r));
        }
        eprintln!("{target:?}: surviving caller value {held:?}, three-way backedge cycle verified");
    }
}
