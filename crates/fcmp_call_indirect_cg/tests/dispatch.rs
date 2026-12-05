use fcmp_abi::{fnv1a64, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, ValType::*, WasmVal};
use fcmp_arm64_emu::{Image, Machine, TEXT, VM};
use fcmp_call_indirect_cg::*;
use fcmp_instr_scalar::Context;
use fcmp_interp_mem::LinearMemory;
use std::process::Command;

#[test]
fn structurally_equal_distinct_type_indices_share_canonical_id() {
    let t = FuncSig::new(vec![I32], vec![I32]);
    let ctx = Context {
        types: vec![t.clone(), t.clone()],
        tables: vec![ExternRef, FuncRef],
        ..Default::default()
    };
    let mut ids = Signatures::default();
    let prime = ids.intern(&FuncSig::new(vec![I64], vec![I32])).unwrap();
    let id = ids.intern(&t).unwrap();
    assert_ne!(prime, id);
    let expr = [0x20, 0, 0x41, 0, 0x11, 1, 1, 0x0b];
    let sites = lower(&expr, &ctx, &t, &[], &mut ids).unwrap();
    assert_eq!(
        sites,
        vec![CallSite {
            instruction: 2,
            table: 1,
            signature: id
        }]
    );
    let mut alternate = expr;
    alternate[5] = 0;
    assert_eq!(lower(&alternate, &ctx, &t, &[], &mut ids).unwrap(), sites);
    for i in 0..expr.len() {
        assert!(lower(&expr[..i], &ctx, &t, &[], &mut ids).is_err());
    }
    for bad in [
        [0x20, 0, 0x41, 0, 0x11, 0, 0, 0xb],
        [0x20, 0, 0x42, 0, 0x11, 1, 1, 0xb],
        [0x20, 0, 0x41, 0, 0x11, 2, 1, 0xb],
    ] {
        assert!(lower(&bad, &ctx, &t, &[], &mut ids).is_err());
    }
}

fn cases() -> Vec<(u32, u32, u32)> {
    let mut rng = SplitMix64::new(0xc51a_9142_3057_ba71);
    (0..40)
        .map(|i| {
            (
                match i % 5 {
                    0 => 0,
                    1 => 1,
                    2 => 2,
                    3 => u32::MAX,
                    _ => (rng.next_u64() % 6) as u32,
                },
                if i < 5 {
                    4
                } else {
                    (rng.next_u64() % 5) as u32
                },
                rng.next_u64() as u32,
            )
        })
        .collect()
}
fn expected(idx: u32, len: u32, x: u32) -> (ExecutionOutcome, u64) {
    let mut bytes = vec![0; 65536];
    bytes[..4].copy_from_slice(&x.to_le_bytes());
    let result = if idx >= len || idx == 1 {
        ExecutionOutcome::Trapped {
            reason: TrapReason::UndefinedTableElement,
            remaining_fuel: 37,
        }
    } else if idx == 2 {
        ExecutionOutcome::Trapped {
            reason: TrapReason::IndirectCallSignatureMismatch,
            remaining_fuel: 37,
        }
    } else {
        let y = x.wrapping_add(1);
        bytes[..4].copy_from_slice(&y.to_le_bytes());
        ExecutionOutcome::Values {
            results: vec![WasmVal::I32(y)],
            remaining_fuel: 37,
        }
    };
    (result, fnv1a64(&bytes))
}
const SIG: u32 = 0xea31_11ba;
fn site() -> CallSite {
    CallSite {
        instruction: 0,
        table: 0,
        signature: SIG,
    }
}
#[test]
fn a64_executes_guards_then_calls_through_frame() {
    let mut code = site().arm64().unwrap();
    let callee = TEXT + code.len() as u64 * 4;
    // ldr w4,[x0]; add w4,w4,#1; str w4,[x0]; mov w0,#0; ret.
    code.extend([0xb9400004, 0x11000484, 0xb9000004, 0x52800000, 0xd65f03c0]);
    let text = code
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let mut image = Image::raw(TEXT, &text).unwrap();
    let mut entries = vec![];
    for (addr, id) in [
        (callee, SIG),
        (0, SIG + 1),
        (callee, SIG ^ (1 << 24)),
        (callee, SIG),
    ] {
        entries.extend(addr.to_le_bytes());
        entries.extend(id.to_le_bytes());
        entries.extend([0; 4]);
    }
    let table = TEXT + 0x10000;
    image.data(table, &entries, entries.len(), false).unwrap();
    for (idx, len, x) in cases() {
        let mut linear = LinearMemory::new(1, Some(1)).unwrap();
        let mut machine = Machine::new(image.clone(), &mut linear, 4096).unwrap();
        machine.write(VM, &x.to_le_bytes()).unwrap();
        machine.x[..4].copy_from_slice(&[table, len as u64, idx as u64 | 1u64 << 44, VM]);
        machine.run(50).unwrap();
        let mut result = [0; 4];
        machine.read(VM, &mut result).unwrap();
        let out = outcome(
            machine.x[0] as u32,
            37,
            &[I32],
            &[u32::from_le_bytes(result) as u64],
        )
        .unwrap();
        assert_eq!((out, machine.linear_hash()), expected(idx, len, x));
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_x64_parity_with_null_mismatch_and_unsigned_indices() {
    use std::fs;
    use std::io::Write;
    use std::process::Stdio;
    let dir = std::env::temp_dir().join(format!("fcmp-call-indirect-test-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("check.s"),
        format!(
            ".text\n.globl dispatch\ndispatch:\n{}\n.section .note.GNU-stack,\"\",@progbits\n",
            site().x64()
        ),
    )
    .unwrap();
    fs::write(dir.join("driver.c"), include_str!("driver.c")).unwrap();
    let build = Command::new("cc")
        .current_dir(&dir)
        .args(["driver.c", "check.s", "-o", "test"])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let mut child = Command::new(dir.join("test"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let cases = cases();
    let mut stdin = child.stdin.take().unwrap();
    for &(idx, len, x) in &cases {
        writeln!(stdin, "{} {} {} {}", idx, len, x, SIG).unwrap();
    }
    drop(stdin);
    let run = child.wait_with_output().unwrap();
    fs::remove_dir_all(&dir).unwrap();
    assert!(run.status.success());
    let output = String::from_utf8(run.stdout).unwrap();
    assert_eq!(output.lines().count(), cases.len());
    for (line, (idx, len, x)) in output.lines().zip(cases) {
        let v = line
            .split_whitespace()
            .map(|s| s.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            (outcome(v[0] as u32, 37, &[I32], &[v[1]]).unwrap(), v[2]),
            expected(idx, len, x)
        );
    }
}
