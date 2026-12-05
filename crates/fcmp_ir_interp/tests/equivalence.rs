use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_ir_interp::*;
use fcmp_shadow_vm::{Limits as VmLimits, Module, Vm};
use std::path::Path;
use std::process::Command;
fn module() -> Vec<u8> {
    assemble("reference.wat")
}
fn assemble(file: &str) -> Vec<u8> {
    let r = Command::new("wat2wasm")
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests")
                .join(file),
        )
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    r.stdout
}
fn setup<'a>(b: &'a [u8]) -> (Program<'a>, State<'a>, Vm<'a>) {
    let p = Program::compile(b).unwrap();
    let (s, start) = p.instantiate(100).unwrap();
    let mut vm = Vm::new(VmLimits::default());
    assert_eq!(
        start,
        vm.instantiate("m", Module::compile(b).unwrap(), 100)
            .unwrap()
    );
    (p, s.unwrap(), vm)
}
fn compare<'a>(
    p: &Program<'a>,
    s: &mut State<'a>,
    vm: &mut Vm<'_>,
    i: u32,
    name: &str,
    args: &[WasmVal],
    fuel: u64,
) -> ExecutionOutcome {
    let r = p.invoke(s, i, args, fuel).unwrap();
    assert_eq!(
        r,
        vm.invoke("m", name, args, fuel).unwrap(),
        "{name} {args:?} fuel={fuel}"
    );
    r
}
fn ints(a: &[u32]) -> Vec<WasmVal> {
    a.iter().copied().map(WasmVal::I32).collect()
}
#[test]
fn bytecode_oracle_matches_control_flow_traps_and_remaining_fuel() {
    let b = module();
    let (p, mut s, mut vm) = setup(&b);
    let mut rng = SplitMix64::new(251101);
    for n in 0..128 {
        let a = rng.next_u64() as u32;
        let z = rng.next_u64() as u32;
        let loops = (a >> 20) % 9;
        for fuel in [n % 7, 19, 500] {
            compare(&p, &mut s, &mut vm, 3, "mix", &ints(&[a, z, loops]), fuel);
        }
        compare(
            &p,
            &mut s,
            &mut vm,
            4,
            "branch",
            &ints(&[n as u32 % 4, z]),
            20,
        );
        compare(&p, &mut s, &mut vm, 5, "div", &ints(&[a, z]), 20);
    }
    for (a, z) in [(0, 0), (u32::MAX, 1), (1 << 31, u32::MAX), (1 << 31, 1)] {
        for f in 0..6 {
            compare(&p, &mut s, &mut vm, 5, "div", &ints(&[a, z]), f);
        }
    }
    for n in [
        f64::NAN,
        f64::INFINITY,
        -0.0,
        0.999,
        -2147483648.99,
        2147483647.9,
        2147483648.0,
    ] {
        compare(
            &p,
            &mut s,
            &mut vm,
            6,
            "truncate",
            &[WasmVal::F64Bits(n.to_bits())],
            99,
        );
    }
    for k in 0..4 {
        compare(&p, &mut s, &mut vm, 11, "indirect", &ints(&[k, 51]), 20);
    }
    assert_eq!(
        p.invoke_values(&mut s, 13, &[Value::Extern(Some(42))], 10)
            .unwrap(),
        Outcome::Values(vec![Value::Extern(Some(42))], 8)
    );
}
#[test]
fn observable_memory_fuel_and_mutations_match_independent_byte_image() {
    let b = module();
    let (p, mut s, mut vm) = setup(&b);
    let mut image = vec![0; 65536];
    image[23..26].copy_from_slice(b"ABC");
    let mut rng = SplitMix64::new(3);
    for _ in 0..96 {
        let k = rng.next_u64() as u32 % 65000;
        let v = rng.next_u64() as u32;
        compare(&p, &mut s, &mut vm, 7, "memop", &ints(&[k, v]), 40);
        image[k as usize + 1..k as usize + 5].copy_from_slice(&v.to_le_bytes());
    }
    compare(&p, &mut s, &mut vm, 9, "init", &ints(&[100]), 100);
    image[100..104].copy_from_slice(b"abcd");
    compare(&p, &mut s, &mut vm, 9, "init", &ints(&[101]), 100);
    for (dst, src, n, f) in [
        (101, 100, 3, 99),
        (99, 100, 4, 99),
        (100, 120, 128, 5),
        (100, 120, 128, 16),
        (65535, 0, 5, 40),
        (0, 65535, 5, 40),
    ] {
        let out = compare(&p, &mut s, &mut vm, 8, "bulk", &ints(&[dst, src, n]), f);
        if matches!(out, ExecutionOutcome::Values { .. }) {
            image.copy_within(src as usize..(src + n) as usize, dst as usize);
        }
    }
    for (addr, n) in [
        (320, 0x12345678u32),
        (65518, 43),
        (65519, 44),
        (u32::MAX, 5),
    ] {
        let out = compare(&p, &mut s, &mut vm, 10, "simd", &ints(&[addr, n]), 99);
        if matches!(out, ExecutionOutcome::Values { .. }) {
            for j in 0..4 {
                let k = addr as usize + 3 + j * 4;
                image[k..k + 4].copy_from_slice(&n.to_le_bytes());
            }
        }
    }
    for k in [65530, 65531, 65532, u32::MAX] {
        let out = compare(&p, &mut s, &mut vm, 7, "memop", &ints(&[k, 0x80000180]), 50);
        if matches!(out, ExecutionOutcome::Values { .. }) {
            image[k as usize + 1..k as usize + 5].copy_from_slice(&0x80000180u32.to_le_bytes());
        }
    }
    assert_eq!(s.memory.as_ref().unwrap().fnv1a64(), fnv1a64(&image));
    assert_eq!(vm.memory_digest("m", "mem").unwrap(), fnv1a64(&image));
    for n in [1, 1, u32::MAX] {
        compare(&p, &mut s, &mut vm, 12, "grow", &ints(&[n]), 8);
    }
    assert_eq!(
        s.memory.as_ref().unwrap().fnv1a64(),
        vm.memory_digest("m", "mem").unwrap()
    );
}
#[test]
fn transformed_ir_is_executed_and_invalid_references_return_errors() {
    let bytes = module();
    let (mut p, mut s, mut vm) = setup(&bytes);
    let original = compare(&p, &mut s, &mut vm, 0, "twice", &ints(&[12]), 30);
    let f = &mut p.functions[0];
    let op = f
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.steps)
        .filter_map(|s| s.op.as_mut())
        .find(|o| matches!(&o.opcode,Opcode::Scalar(i) if i.opcode==0x6c))
        .unwrap();
    let Opcode::Scalar(i) = &mut op.opcode else {
        unreachable!()
    };
    i.opcode = 0x6a;
    let changed = p.invoke(&mut s, 0, &ints(&[12]), 30).unwrap();
    assert_ne!(original, changed);
    assert!(matches!(changed,ExecutionOutcome::Values{results,..} if results==ints(&[14])));
    p.functions[0].blocks[0].terminator = Terminator::Jump(Edge {
        target: usize::MAX,
        arguments: vec![],
    });
    assert!(p.invoke(&mut s, 0, &ints(&[12]), 30).is_err());
    for n in [0, 3, 7, bytes.len() - 1] {
        assert!(Program::compile(&bytes[..n]).is_err())
    }
}

#[test]
fn v8_matches_translated_execution_and_final_byte_digest() {
    use std::{io::Write, process::Stdio};
    let bytes = module();
    let (p, mut s, _) = setup(&bytes);
    let mut expected = Vec::new();
    for n in 0..128u32 {
        let a = n.wrapping_mul(0x87654321);
        let b = 33 ^ n;
        let out = p.invoke(&mut s, 3, &ints(&[a, b, n % 9]), 500).unwrap();
        let ExecutionOutcome::Values { results, .. } = out else {
            panic!("unexpected loop trap")
        };
        let [WasmVal::I32(u), WasmVal::I32(v)] = results[..] else {
            panic!("wrong result")
        };
        let addr = n * 3;
        let mem = p.invoke(&mut s, 7, &ints(&[addr, u ^ v]), 50).unwrap();
        let ExecutionOutcome::Values { results, .. } = mem else {
            panic!("unexpected memory trap")
        };
        let [WasmVal::I32(m)] = results[..] else {
            panic!("wrong memory result")
        };
        expected.push(format!("{u},{v},{m}"));
    }
    expected.push(format!("{:016x}", s.memory.as_ref().unwrap().fnv1a64()));
    let js = r#"const fs=require('fs');const e=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(0))).exports;
 for(let n=0;n<128;n++){const [u,v]=e.mix(Math.imul(n,0x87654321),33^n,n%9);const m=e.memop(n*3,u^v);console.log([u>>>0,v>>>0,m>>>0].join(','));}
 let h=0xcbf29ce484222325n;for(const b of new Uint8Array(e.mem.buffer))h=BigInt.asUintN(64,(h^BigInt(b))*0x100000001b3n);
 console.log(h.toString(16).padStart(16,'0'));"#;
    let mut child = Command::new("node")
        .args(["-e", js])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&bytes).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8(out.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        expected
    );
}
#[test]
fn block_arguments_swap_in_parallel_on_self_edge() {
    let bytes = module();
    let (mut p, mut s, _) = setup(&bytes);
    let f = &mut p.functions[3];
    // Two incoming registers swap each trip. The first body iteration branches back, the second exits.
    f.value_types = vec![ValType::I32; 7];
    f.arguments = vec![0, 1, 2];
    f.zeros = vec![6];
    f.entry = 0;
    let tick = || Step {
        offset: 0,
        op: None,
    };
    f.blocks = vec![
        Block {
            parameters: vec![],
            steps: vec![tick()],
            terminator: Terminator::Jump(Edge {
                target: 1,
                arguments: vec![0, 1, 2],
            }),
        },
        Block {
            parameters: vec![3, 4, 5],
            steps: vec![tick()],
            terminator: Terminator::If {
                condition: 5,
                taken: Edge {
                    target: 1,
                    arguments: vec![4, 3, 6],
                },
                otherwise: Edge {
                    target: 2,
                    arguments: vec![],
                },
            },
        },
        Block {
            parameters: vec![],
            steps: vec![],
            terminator: Terminator::Return(vec![3, 4]),
        },
    ];
    assert_eq!(
        p.invoke(&mut s, 3, &ints(&[7, 13, 1]), 9).unwrap(),
        ExecutionOutcome::Values {
            results: ints(&[13, 7]),
            remaining_fuel: 6
        }
    );
}

#[test]
fn linked_import_aliases_start_offsets_and_external_table_function() {
    let bytes = assemble("imports.wat");
    let p = Program::compile(&bytes).unwrap();
    let sig = FuncSig::new(vec![ValType::I32], vec![ValType::I32]);
    let mut link = Linker::default();
    let callback = |k: u32| {
        move |args: &[Value]| {
            let [Value::Bits(WasmVal::I32(n))] = args else {
                panic!("wrong signature")
            };
            Ok(vec![Value::Bits(WasmVal::I32(n.wrapping_add(k)))])
        }
    };
    let external = link
        .function("e", "only_in_table", sig.clone(), 3, callback(7))
        .unwrap();
    link.function("e", "inc", sig, 2, callback(1)).unwrap();
    let tab = link
        .table(
            "e",
            "tab",
            ValType::FuncRef,
            Limits {
                min: 2,
                max: Some(2),
            },
        )
        .unwrap();
    let Address::Func(addr) = external else {
        unreachable!()
    };
    link.set_element(tab, 1, Value::Func(Some(addr))).unwrap();
    link.global(
        "e",
        "base",
        GlobalType {
            value: ValType::I32,
            mutable: false,
        },
        Value::Bits(WasmVal::I32(12)),
    )
    .unwrap();
    link.memory(
        "e",
        "mem",
        Limits {
            min: 2,
            max: Some(3),
        },
        &[(9, &[11])],
    )
    .unwrap();
    let (s, start) = p.instantiate_with(link, 100).unwrap();
    assert_eq!(
        start,
        ExecutionOutcome::Values {
            results: vec![],
            remaining_fuel: 92
        }
    );
    let mut s = s.unwrap();
    let out = p.invoke(&mut s, 3, &[], 100).unwrap();
    assert!(matches!(out, ExecutionOutcome::Values{results,..} if results==ints(&[81+3+11+1+7])));
    assert_eq!(
        p.invoke(&mut s, 0, &ints(&[4]), 2).unwrap(),
        ExecutionOutcome::Values {
            results: ints(&[5]),
            remaining_fuel: 0
        }
    );
    assert_eq!(
        p.invoke(&mut s, 0, &ints(&[4]), 1).unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::FuelExhausted,
            remaining_fuel: 0
        }
    );
    assert_eq!(s.memory.as_mut().unwrap().grow(1), 2);
    assert_eq!(s.memory.as_mut().unwrap().grow(1), u32::MAX);
    let second = Program::compile(&bytes).unwrap();
    assert!(second.invoke(&mut s, 0, &ints(&[4]), 20).is_err());
}
