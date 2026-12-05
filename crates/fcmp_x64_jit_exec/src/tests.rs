use super::*;
use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_strength_reduce::{Compiler, Linker};
use std::{fs, process::Command};

fn leb(mut n: usize) -> Vec<u8> {
    let mut out = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return out;
        }
    }
}
fn section(m: &mut Vec<u8>, id: u8, data: &[u8]) {
    m.push(id);
    m.extend(leb(data.len()));
    m.extend(data);
}
type Entry = (Vec<ValType>, Vec<ValType>, Vec<u8>);
fn fixture(entries: &[Entry], data: &[u8]) -> (Vec<u8>, Context) {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut types = leb(entries.len());
    let mut funcs = leb(entries.len());
    let mut code = leb(entries.len());
    let mut exports = leb(entries.len());
    let mut sigs = vec![];
    for (i, (p, r, expr)) in entries.iter().enumerate() {
        types.push(0x60);
        forv(&mut types, p);
        forv(&mut types, r);
        funcs.extend(leb(i));
        sigs.push(FuncSig::new(p.clone(), r.clone()));
        let name = format!("f{i}");
        exports.extend(leb(name.len()));
        exports.extend(name.as_bytes());
        exports.push(0);
        exports.extend(leb(i));
        let mut b = vec![0];
        b.extend(expr);
        b.push(0x0b);
        code.extend(leb(b.len()));
        code.extend(b);
    }
    section(&mut m, 1, &types);
    section(&mut m, 3, &funcs);
    section(&mut m, 5, &[1, 0, 1]);
    section(&mut m, 7, &exports);
    section(&mut m, 10, &code);
    if !data.is_empty() {
        section(&mut m, 11, data)
    }
    let ctx = Context {
        types: sigs,
        functions: (0..entries.len() as u32).collect(),
        memory_count: 1,
        ..Default::default()
    };
    (m, ctx)
}
fn forv(out: &mut Vec<u8>, types: &[ValType]) {
    out.extend(leb(types.len()));
    out.extend(types.iter().map(|t| match t {
        ValType::I32 => 0x7f,
        ValType::I64 => 0x7e,
        _ => panic!("test type"),
    }));
}
fn entry(p: &[ValType], r: &[ValType], bytes: &[u8]) -> Entry {
    (p.to_vec(), r.to_vec(), bytes.to_vec())
}

#[test]
fn live_integer_memory_and_trap_parity() {
    use ValType::{I32, I64};
    let mut entries = vec![
        entry(&[I32, I32], &[I32], &[0x20, 0, 0x20, 1, 0x6a]),
        entry(&[I64, I64], &[I64], &[0x20, 0, 0x20, 1, 0x7f]),
        entry(&[I64, I64], &[I64], &[0x20, 0, 0x20, 1, 0x81]),
        entry(
            &[I32, I32],
            &[I32],
            &[0x20, 0, 0x20, 1, 0x36, 2, 0, 0x20, 0, 0x28, 2, 4],
        ),
        entry(&[], &[], &[0]),
        entry(
            &[I32],
            &[I32],
            &[0x20, 0, 0x04, 0x7f, 0x41, 11, 0x05, 0x41, 22, 0x0b],
        ),
    ];
    let types = vec![I64, I32, I64, I32, I64, I32, I64, I32, I64];
    let order = [8usize, 1, 6, 7, 2, 0, 3, 5, 4];
    let mut expr = Vec::new();
    for i in order {
        expr.extend([0x20, i as u8]);
    }
    entries.push((
        types.clone(),
        order.iter().map(|&i| types[i]).collect(),
        expr,
    ));
    // Two active segments overwrite one another in module order.
    let (bytes, c) = fixture(
        &entries,
        &[2, 0, 0x41, 7, 0x0b, 3, 12, 13, 14, 0, 0x41, 8, 0x0b, 1, 99],
    );
    let jit = JitModule::compile(&bytes).unwrap();
    let mut vm = jit.instantiate().unwrap();
    assert_eq!(&vm.memory()[7..10], &[12, 99, 14]);
    let compiler = Compiler::compile(&bytes, &vec![c; entries.len()]).unwrap();
    let (ex, _) = compiler.executable().unwrap();
    let mut state = ex.instantiate(Linker::default(), 500).unwrap().0.unwrap();
    let mut rng = SplitMix64::new(0x77cc_ad10);
    let mut count = 0;
    for (index, (params, _, _)) in entries.iter().enumerate() {
        assert_eq!(jit.export(&format!("f{index}")), Some(index as u32));
        for k in 0..64 {
            let (a, b) = match k % 8 {
                0 => (0, 0),
                1 => (1 << 63, u64::MAX),
                2 => (65532, 0x11223344),
                3 => (65535, 1),
                4 => (u32::MAX as u64, 0),
                5 => (3, 12),
                _ => (rng.next_u64(), rng.next_u64()),
            };
            let args: Vec<_> = params
                .iter()
                .enumerate()
                .map(|(j, t)| {
                    let n = if j == 0 {
                        a
                    } else if j == 1 {
                        b
                    } else {
                        rng.next_u64()
                    };
                    if *t == I32 {
                        WasmVal::I32(n as u32)
                    } else {
                        WasmVal::I64(n)
                    }
                })
                .collect();
            let fuel = if k < 16 { k as u64 } else { 99 };
            let expected = ex.invoke(&mut state, index as u32, &args, fuel).unwrap();
            let actual = vm.invoke(index as u32, &args, fuel).unwrap();
            assert_eq!(actual, expected, "function {index}, row {k}, fuel {fuel}");
            assert_eq!(
                fnv1a64(vm.memory()),
                state.memory.as_ref().unwrap().fnv1a64()
            );
            count += 1;
        }
    }
    let old = fnv1a64(vm.memory());
    assert!(vm
        .invoke(3, &[WasmVal::I64(1), WasmVal::I32(2)], 100)
        .is_err());
    assert!(vm.invoke(3, &[], 100).is_err());
    assert!(vm.invoke(99, &[], 100).is_err());
    assert_eq!(fnv1a64(vm.memory()), old);
    println!("{count} native/interpreter outcome, fuel and whole-memory comparisons");
}

#[test]
fn shared_code_keeps_effects_private_across_traps() {
    use ValType::I32;
    let (bytes, _) = fixture(
        &[entry(
            &[I32, I32],
            &[I32],
            &[0x20, 0, 0x20, 1, 0x36, 2, 0, 0x20, 0, 0x28, 2, 4],
        )],
        &[],
    );
    let module = JitModule::compile(&bytes).unwrap();
    std::thread::scope(|scope| {
        for value in [0x3322_1100u32, 0xae09_2255, u32::MAX, 1] {
            let module = &module;
            scope.spawn(move || {
                let mut instance = module.instantiate().unwrap();
                let args = [WasmVal::I32(65532), WasmVal::I32(value)];
                assert_eq!(
                    instance.invoke(0, &args, 0).unwrap(),
                    ExecutionOutcome::Trapped {
                        reason: TrapReason::FuelExhausted,
                        remaining_fuel: 0
                    }
                );
                assert_eq!(&instance.memory()[65532..], &[0; 4]);
                let outcome = instance.invoke(0, &args, 100).unwrap();
                assert!(matches!(
                    outcome,
                    ExecutionOutcome::Trapped {
                        reason: TrapReason::OutOfBoundsMemoryAccess,
                        remaining_fuel: 95
                    }
                ));
                assert_eq!(&instance.memory()[65532..], &value.to_le_bytes());
            });
        }
    });
}

#[test]
fn compressed_locals_are_bounded_before_native_lowering() {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    section(&mut m, 1, &[1, 0x60, 0, 0]);
    section(&mut m, 3, &[1, 0]);
    let mut body = vec![1];
    body.extend(leb(8193));
    body.extend([0x7f, 0x0b]);
    let mut code = vec![1];
    code.extend(leb(body.len()));
    code.extend(body);
    section(&mut m, 10, &code);
    assert!(fcmp_module_sections::parse_module(&m).is_ok());
    assert!(
        matches!(JitModule::compile(&m),Err(CompileError::TranslationValidationFailure(reason)) if reason.contains("8192"))
    );
}

fn perms(addr: usize) -> Option<String> {
    fs::read_to_string("/proc/self/maps")
        .unwrap()
        .lines()
        .find_map(|line| {
            let mut fields = line.split_whitespace();
            let (a, b) = fields.next()?.split_once('-')?;
            (usize::from_str_radix(a, 16).ok()? <= addr
                && addr < usize::from_str_radix(b, 16).ok()?)
            .then(|| fields.next().unwrap().to_owned())
        })
}
#[test]
fn permissions_and_cleanup() {
    if std::env::var_os("FCMP_PRIVATE_MAP_TEST").is_none() {
        let status = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "tests::permissions_and_cleanup",
                "--test-threads=1",
            ])
            .env("FCMP_PRIVATE_MAP_TEST", "1")
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }
    let (m, _) = fixture(&[entry(&[], &[ValType::I32], &[0x41, 37])], &[]);
    let mut states = vec![];
    let mut base = 0;
    let mut ro = 0;
    let j = JitModule::compile_observed(&m, |phase, p, k| {
        base = p;
        ro = p + k;
        assert_eq!(ro % 16, 0);
        states.push((phase, perms(base).unwrap(), perms(ro).unwrap()));
        Ok(())
    })
    .unwrap();
    assert_eq!(
        states,
        vec![
            (image::Phase::Writable, "rw-p".into(), "rw-p".into()),
            (image::Phase::Sealed, "r-xp".into(), "r--p".into())
        ]
    );
    assert!(matches!(j.instantiate().unwrap().invoke(0,&[],10).unwrap(),
        ExecutionOutcome::Values{results,..} if results==vec![WasmVal::I32(37)]));
    drop(j);
    assert_eq!(perms(base), None);
    assert_eq!(perms(ro), None);
    for stage in [image::Phase::Writable, image::Phase::Sealed] {
        let result = JitModule::compile_observed(&m, |phase, p, k| {
            base = p;
            ro = p + k;
            if phase == stage {
                Err(error("injected publication failure"))
            } else {
                Ok(())
            }
        });
        assert!(result.is_err());
        assert_eq!(perms(base), None);
        assert_eq!(perms(ro), None);
    }
}

#[test]
fn rejects_bad_modules_and_distinguishes_a_single_opcode() {
    use ValType::I32;
    let plus = [0x20, 0, 0x20, 1, 0x6a];
    let (m, _) = fixture(&[entry(&[I32, I32], &[I32], &plus)], &[]);
    for end in 0..m.len() {
        if fcmp_module_sections::parse_module(&m[..end]).is_err() {
            assert!(JitModule::compile(&m[..end]).is_err())
        }
    }
    let mut bad = m.clone();
    let idx = m.len() - 2;
    bad[idx] = 0x7c;
    assert!(JitModule::compile(&bad).is_err());
    bad[idx] = 0x6b;
    let args = [WasmVal::I32(17), WasmVal::I32(3)];
    let run = |b: &[u8]| {
        JitModule::compile(b)
            .unwrap()
            .instantiate()
            .unwrap()
            .invoke(0, &args, 100)
            .unwrap()
    };
    assert_ne!(run(&m), run(&bad));
    let mut rng = SplitMix64::new(0xbad1eb);
    let mut rejected = 0;
    for _ in 0..96 {
        let mut x = m.clone();
        let pos = rng.next_u64() as usize % x.len();
        x[pos] ^= 1 << (rng.next_u64() % 8);
        if fcmp_module_sections::parse_module(&x).is_err() {
            assert!(JitModule::compile(&x).is_err());
            rejected += 1
        }
    }
    assert!(rejected > 40);
    let (oob, _) = fixture(&[entry(&[], &[], &[])], &[1, 0, 0x41, 0x7f, 0x0b, 1, 9]);
    assert!(matches!(
        JitModule::compile(&oob).unwrap().instantiate(),
        Err(InstanceError::Trap(TrapReason::OutOfBoundsMemoryAccess))
    ));
}
