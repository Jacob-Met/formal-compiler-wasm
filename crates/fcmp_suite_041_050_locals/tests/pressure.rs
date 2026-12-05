#[path = "support/native.rs"]
mod native;
use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_regalloc_checker as cert;
use fcmp_shadow_vm::{Limits, Module, Vm};
use fcmp_suite_041_050_locals::{allocation, Suite, SUITES};
use std::{
    fmt::Write as _,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn native_run(dir: &Path, source: &str, input: &str) -> (Vec<(ExecutionOutcome, u64)>, [u64; 4]) {
    fs::write(dir.join("session.S"), source).unwrap();
    let p = Command::new("cc")
        .current_dir(dir)
        .args(["-O2", "-mavx2", "session.S", "driver.c", "-o", "session"])
        .output()
        .unwrap();
    assert!(p.status.success(), "{}", String::from_utf8_lossy(&p.stderr));
    let mut p = Command::new(dir.join("session"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let output = p.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "native run {:?}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let mut counts = [0; 4];
    let outcomes = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|l| {
            let n: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
            let out = match n[0] {
                0 => ExecutionOutcome::Values {
                    results: vec![WasmVal::I32(n[1] as u32)],
                    remaining_fuel: n[2],
                },
                tag => ExecutionOutcome::Trapped {
                    reason: match tag {
                        1 => TrapReason::FuelExhausted,
                        2 => TrapReason::OutOfBoundsMemoryAccess,
                        _ => panic!("unknown harness trap"),
                    },
                    remaining_fuel: n[2],
                },
            };
            counts.copy_from_slice(&n[4..]);
            (out, n[3])
        })
        .collect();
    (outcomes, counts)
}
fn trials(bytes: &[u8], seed: u64, suite: Suite) -> (String, Vec<(ExecutionOutcome, u64)>) {
    let mut input = String::new();
    let mut want = vec![];
    let mut rng = SplitMix64::new(seed);
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("m", Module::compile(bytes).unwrap(), 100)
        .unwrap();
    for (i, budget) in [0, 7, 100_000, 100_000, 100_000, 70, 100_000, 100_000]
        .into_iter()
        .enumerate()
    {
        let branch = (i % 2) as u32;
        let addr = if i == 4 {
            65530
        } else {
            rng.next_u64() as u32 % 17
        };
        let mut args = vec![WasmVal::I32(branch), WasmVal::I32(addr)];
        args.extend((0..suite.scalars).map(|_| WasmVal::I32(rng.next_u64() as u32)));
        for _ in 0..suite.vectors {
            let mut v = [0; 16];
            for lane in v.chunks_exact_mut(4) {
                lane.copy_from_slice(&(rng.next_u64() as u32).to_le_bytes());
            }
            args.push(WasmVal::V128(v));
        }
        write!(input, "{budget} {}", args.len()).unwrap();
        for arg in &args {
            match arg {
                WasmVal::I32(n) => write!(input, " {n} 0 0 0").unwrap(),
                WasmVal::V128(v) => {
                    for chunk in v.chunks_exact(4) {
                        write!(input, " {}", u32::from_le_bytes(chunk.try_into().unwrap()))
                            .unwrap();
                    }
                }
                _ => unreachable!(),
            }
        }
        input.push('\n');
        let out = vm.invoke("m", "run", &args, budget).unwrap();
        want.push((out, vm.memory_digest("m", "memory").unwrap()));
    }
    (input, want)
}
fn exercise(s: Suite) {
    let seed = SplitMix64::new(28_177 ^ u64::from(s.id)).next_u64();
    let bytes = s.encode(seed).unwrap();
    let raw = allocation::compile(&bytes).unwrap();
    assert_eq!(raw.call_pressure.len(), if s.id == 42 { 3 } else { 2 });
    assert_eq!(raw.diamond_pressure.len(), 1);
    for &(g, v) in raw.call_pressure.iter().chain(&raw.diamond_pressure) {
        assert!(
            g >= s.scalars && v >= s.vectors,
            "expected {s:?}, got ({g},{v})"
        );
    }
    assert!(raw.packed_bytes >= 16 * s.vectors as u32);
    let d =
        Scratch(std::env::temp_dir().join(format!("fcmp-spills-{}-{}", std::process::id(), s.id)));
    fs::create_dir(&d.0).unwrap();
    fs::write(d.0.join("driver.c"), include_str!("support/driver.c")).unwrap();
    let (input, want) = trials(&bytes, seed, s);
    for (name, plans) in [("IRC", &raw.irc), ("LinearScan", &raw.linear)] {
        let (got, counts) = native_run(&d.0, &native::assembly(&raw.functions, plans), &input);
        assert_eq!(got, want, "{} {name}", s.id);
        assert!(
            counts.into_iter().all(|n| n > 0),
            "{} {name} must spill/reload both classes beyond incoming ABI slots: {counts:?}",
            s.id
        );
        eprintln!(
            "{} {name} executed extra-frame scalar/vector stores/loads {counts:?}",
            s.id
        );
        if s.id == 41 {
            let p = &plans[1];
            let mut found = false;
            'blocks: for (bi, b) in p.blocks.iter().enumerate() {
                for (si, step) in b.steps.iter().enumerate() {
                    for (before, moves) in [(true, &step.before), (false, &step.after)] {
                        for (k, m) in moves.iter().enumerate() {
                            if !matches!(m.to, fcmp_mach_ir::Location::Stack(_))
                                && !matches!(m.from, fcmp_mach_ir::Location::Stack(_))
                            {
                                continue;
                            }
                            let mut changed = plans.clone();
                            let site = &mut changed[1].blocks[bi].steps[si];
                            (if before {
                                &mut site.before
                            } else {
                                &mut site.after
                            })
                            .remove(k);
                            if cert::verify(&raw.functions[1], &changed[1]).is_err()
                                && native_run(
                                    &d.0,
                                    &native::assembly(&raw.functions, &changed),
                                    &input,
                                )
                                .0 != want
                            {
                                found = true;
                                break 'blocks;
                            }
                        }
                    }
                }
            }
            assert!(found, "no observed consequential dropped spill in {name}");
        }
    }
    eprintln!(
        "suite={} pressure={:?} packed_bytes={}",
        s.id, raw.call_pressure, raw.packed_bytes
    );
}
macro_rules! suites {($(($name:ident,$index:expr)),*)=>{$(
  #[cfg(all(target_arch="x86_64",target_os="linux"))]
  #[test] fn $name(){assert!(std::is_x86_feature_detected!("avx2"));exercise(SUITES[$index]);}
)*}}
suites!(
    (suite_041, 0),
    (suite_042, 1),
    (suite_043, 2),
    (suite_044, 3),
    (suite_045, 4),
    (suite_046, 5),
    (suite_047, 6),
    (suite_048, 7),
    (suite_049, 8),
    (suite_050, 9)
);
#[test]
fn rejects_invalid_binaries() {
    let b = SUITES[0].encode(11).unwrap();
    for cut in [0, 3, 7, b.len() / 2, b.len() - 1] {
        assert!(allocation::compile(&b[..cut]).is_err());
    }
    let mut wrong = b.clone();
    let i = wrong.windows(3).position(|w| w == [0xfd, 0x0b, 2]).unwrap();
    wrong[i + 2] = 5;
    assert!(allocation::compile(&wrong).is_err());
    let mut ty = b;
    let i = ty.windows(3).position(|w| w == [0x20, 2, 0x20]).unwrap();
    ty[i + 1] = (SUITES[0].scalars + 2) as u8;
    assert!(allocation::compile(&ty).is_err());
    let mut no_end = SUITES[1].encode(37).unwrap();
    *no_end.last_mut().unwrap() = 0x1a;
    assert!(allocation::compile(&no_end).is_err());
}
