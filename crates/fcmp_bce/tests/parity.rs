use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_bce::{compile, compile_after, Access, Annotated, Guard, Proof};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{
    io::Write,
    path::Path,
    process::{Command, Stdio},
};
fn assemble(wat: &str) -> Vec<u8> {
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
        .write_all(wat.as_bytes())
        .unwrap();
    let r = child.wait_with_output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    r.stdout
}
fn fixture() -> Vec<u8> {
    assemble(
        &std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/bounds.wat"))
            .unwrap(),
    )
}
fn rows(p: &Annotated<'_>, f: u32) -> Vec<Access> {
    let mut a: Vec<_> = p
        .accesses()
        .filter(|a| a.site.function == f)
        .copied()
        .collect();
    a.sort_by_key(|a| a.source_offset);
    a
}
fn requires(p: &Annotated<'_>, f: u32) -> Vec<bool> {
    rows(p, f).iter().map(|a| a.guard == Guard::Check).collect()
}
#[test]
fn scoped_proofs_on_the_lowered_accesses() {
    let bytes = fixture();
    let p = compile(&bytes).unwrap();
    for (f, expected) in [
        (0, vec![true, false]),
        (1, vec![true, false]),
        (2, vec![true, true]),
        (3, vec![false]),
        (4, vec![true]),
        (5, vec![false]),
        (6, vec![true, true, false]),
        (7, vec![true, false]),
        (8, vec![true, true]),
        (9, vec![true, false, false]),
        (11, vec![true, false]),
        (12, vec![true]),
        (13, vec![true, false]),
        (14, vec![true]),
    ] {
        assert_eq!(requires(&p, f), expected, "function {f}");
    }
    let mask = rows(&p, 5)[0];
    assert_eq!(mask.maximum_base, 1023);
    assert_eq!(mask.guard, Guard::Proven(Proof::DeclaredMinimum));
    let r = rows(&p, 0);
    assert!(r[1].offset < r[0].offset);
    assert_eq!(r[1].guard, Guard::Proven(Proof::EarlierAccess(r[0].site)));
    assert_eq!(rows(&p, 8)[1].relative_end(), 4294967299);
    let mut visited = 0;
    let mut proven = 0;
    p.visit_accesses(|a, op| {
        visited += 1;
        assert!(!op.inputs.is_empty());
        if let Guard::Proven(r) = a.guard {
            proven += 1;
            assert!(p.accepts(a.site, r));
        }
    });
    assert_eq!(visited, p.accesses().count());
    let native = fcmp_mem_table_valid::validate(&bytes).unwrap();
    assert_eq!(visited, native.memory_accesses.len());
    for f in 0..16 {
        let decoded: Vec<_> = native
            .memory_accesses
            .iter()
            .filter(|a| a.function_index == f)
            .map(|a| (a.arg.offset, a.width))
            .collect();
        let annotated: Vec<_> = rows(&p, f as u32)
            .iter()
            .map(|a| (a.offset, a.width))
            .collect();
        assert_eq!(decoded, annotated);
    }
    println!("{proven}/{visited} fixed-width accesses proven; native interpreter remains checked");
}
#[test]
fn stale_proofs_rejected_after_operand_or_resource_changes() {
    let bytes = fixture();
    let old = compile(&bytes).unwrap();
    let r = rows(&old, 0);
    let proof = Proof::EarlierAccess(r[0].site);
    assert!(old.accepts(r[1].site, proof));
    let edited = compile_after(&bytes, |f| {
        if f.function_index == 0 {
            let q = f.arguments[1].0;
            let victim = f
                .blocks
                .iter_mut()
                .flat_map(|b| &mut b.instructions)
                .filter(|i| i.operation.is_some() && i.args.len() == 1 && i.results.len() == 1)
                .last()
                .unwrap();
            victim.args[0] = q;
        }
        Ok(())
    })
    .unwrap();
    assert_eq!(requires(&edited, 0), [true, true]);
    assert!(!edited.accepts(r[1].site, proof));
    // Reverse the prior/current inequality: the shorter access proves nothing
    // about the final bytes of the longer one, even in this straight-line block.
    let wider = rows(&old, 15);
    assert_eq!(wider[0].base, wider[1].base);
    assert_eq!((wider[0].relative_end(), wider[1].relative_end()), (1, 2));
    assert_eq!(wider[1].guard, Guard::Check);
    assert!(!old.accepts(wider[1].site, Proof::EarlierAccess(wider[0].site)));
    let same = rows(&old, 8);
    assert!(!old.accepts(same[1].site, Proof::EarlierAccess(same[0].site)));
    assert!(!old.accepts(r[0].site, Proof::EarlierAccess(r[1].site)));
    assert!(!old.accepts(r[1].site, Proof::EarlierAccess(rows(&old, 1)[0].site)));
    let min = |pages: u32| {
        assemble(&format!("(module (import \"h\" \"m\" (memory {pages})) (func (result i32) i32.const 65536 i32.load8_u))"))
    };
    let two = min(2);
    let one = min(1);
    let large = compile(&two).unwrap();
    let small = compile(&one).unwrap();
    let site = rows(&large, 0)[0].site;
    assert!(large.accepts(site, Proof::DeclaredMinimum));
    assert!(!small.accepts(site, Proof::DeclaredMinimum));
    let full=assemble("(module (memory 65536) (func (result i32) i32.const -1 i32.load8_u) (func (result i32) i32.const -1 i32.load16_u))");
    let full = compile(&full).unwrap();
    assert_eq!(requires(&full, 0), [false]);
    assert_eq!(requires(&full, 1), [true]);
}
#[test]
fn checked_reference_matches_bytecode_through_growth_and_traps() {
    let bytes = fixture();
    let p = compile(&bytes).unwrap();
    let (mut state, init) = p.instantiate(100).unwrap();
    let st = state.as_mut().unwrap();
    let mut vm = Vm::new(Limits::default());
    assert_eq!(
        init,
        vm.instantiate("m", Module::compile(&bytes).unwrap(), 100)
            .unwrap()
    );
    let mut rng = SplitMix64::new(0xef5905);
    let mut probes = 0;
    for i in 0..48 {
        let n = rng.next_u64() as u32;
        let pages = st.memory_pages().unwrap();
        let boundary = pages * 65536;
        let ptr = [
            0,
            9,
            boundary - 20,
            boundary - 3,
            boundary - 1,
            boundary,
            u32::MAX,
            n % boundary,
        ][i % 8];
        let v = WasmVal::I32;
        for (id, name, args) in [
            (0, "dom", vec![v(ptr), v(n)]),
            (1, "grow", vec![v(ptr), v((i % 3 == 1) as u32)]),
            (2, "join", vec![v(ptr), v((i % 2) as u32)]),
            (3, "constant", vec![]),
            (4, "partial", vec![]),
            (5, "masked", vec![v(n)]),
            (6, "loop", vec![v(ptr), v(3)]),
            (7, "store", vec![v(ptr), v(n)]),
            (8, "wideend", vec![v(ptr)]),
            (9, "branchdom", vec![v(ptr), v(n % 2)]),
            (11, "call", vec![v(ptr)]),
            (12, "wrap", vec![v(ptr)]),
            (13, "simd", vec![v(ptr)]),
            (14, "bulk", vec![v(ptr), v(n % 15)]),
        ] {
            for fuel in [i as u64 % 15, 160] {
                let expected = vm.invoke("m", name, &args, fuel).unwrap();
                let actual = p.invoke(st, id, &args, fuel).unwrap();
                assert_eq!(actual, expected, "{name} row={i} fuel={fuel}");
                assert_eq!(
                    st.memory_digest(),
                    Some(vm.memory_digest("m", "mem").unwrap())
                );
                if name == "wideend" && fuel == 160 {
                    assert!(matches!(
                        actual,
                        ExecutionOutcome::Trapped {
                            reason: TrapReason::OutOfBoundsMemoryAccess,
                            ..
                        }
                    ));
                }
                probes += 1
            }
        }
    }
    assert_eq!(probes, 1344);
    assert_eq!(st.memory_pages(), Some(3));
}
#[test]
fn width_inequality_mutation_fails_finite_memory_oracle() {
    let mut good = 0usize;
    let mut bad = 0usize;
    for len in 0u64..16 {
        for base in 0..16 {
            for earlier in 1..=8 {
                for later in 1..=8 {
                    let prior_ok = base + earlier <= len;
                    let valid = base + later <= len;
                    if prior_ok && later <= earlier && !valid {
                        good += 1
                    }
                    if prior_ok && later >= earlier && !valid {
                        bad += 1
                    }
                }
            }
        }
    }
    assert_eq!(good, 0);
    assert!(bad > 0);
    let bytes = fixture();
    for cut in [0, 1, 7, 9, bytes.len() - 1] {
        assert!(compile(&bytes[..cut]).is_err())
    }
    let mut invalid = bytes.clone();
    let needle = [0x20, 0, 0x29, 3, 12];
    let i = invalid
        .windows(needle.len())
        .position(|w| w == needle)
        .unwrap();
    invalid[i + 3] = 4;
    assert!(compile(&invalid).is_err());
}
