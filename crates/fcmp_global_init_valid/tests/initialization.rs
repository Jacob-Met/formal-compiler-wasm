use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_global_init_valid::*;
use fcmp_instr_scalar::{decode_one, Immediate};
use std::io::Write;
use std::process::{Command, Stdio};

fn leb(mut n: u32) -> Vec<u8> {
    let mut b = vec![];
    loop {
        let v = (n & 127) as u8;
        n >>= 7;
        b.push(if n == 0 { v } else { v | 128 });
        if n == 0 {
            return b;
        }
    }
}
fn name(s: &str) -> Vec<u8> {
    let mut b = leb(s.len() as u32);
    b.extend(s.bytes());
    b
}
fn module(sections: Vec<(u8, Vec<u8>)>) -> Vec<u8> {
    let mut b = b"\0asm\x01\0\0\0".to_vec();
    for (id, s) in sections {
        b.push(id);
        b.extend(leb(s.len() as u32));
        b.extend(s);
    }
    b
}
fn decl(v: &mut Vec<u8>, n: &str, desc: &[u8]) {
    v.extend(name("m"));
    v.extend(name(n));
    v.extend(desc);
}
fn export(v: &mut Vec<u8>, n: &str, kind: u8, i: u8) {
    v.extend(name(n));
    v.extend([kind, i]);
}
fn program(data: &[u8], late: bool) -> Vec<u8> {
    let mut imports = vec![4];
    decl(&mut imports, "off", &[3, 0x7f, 0]);
    decl(&mut imports, "out", &[3, 0x7f, 1]);
    decl(&mut imports, "memory", &[2, 1, 1, 2]);
    decl(&mut imports, "observe", &[0, 0]);
    let mut globals = vec![2, 0x7f, 0, 0x23, 0, 0x0b, 0x70, 0, 0xd2, 0, 0x0b];
    let mut exports = vec![3];
    export(&mut exports, "copy", 3, 2);
    export(&mut exports, "ref", 3, 3);
    export(&mut exports, "mem", 2, 0);
    let mut data_section = vec![2, 0, 0x23, 0, 0x0b];
    data_section.extend(leb(data.len() as u32));
    data_section.extend(data);
    if late {
        data_section.extend([0, 0x41, 0x7f, 0x0b, 1, 0xaa]);
    } else {
        data_section.extend([0, 0x23, 0, 0x0b, 2, 0, 0xbb]);
    }
    let body = vec![0, 0x23, 2, 0x24, 1, 0x10, 0, 0x0b];
    let mut code = vec![1, body.len() as u8];
    code.extend(body);
    module(vec![
        (1, vec![1, 0x60, 0, 0]),
        (2, imports),
        (3, vec![1, 0]),
        (6, std::mem::take(&mut globals)),
        (7, exports),
        (8, vec![1]),
        (10, code),
        (11, data_section),
    ])
}
fn host(offset: u32) -> (Store, [Address; 4]) {
    let mut s = Store::default();
    let global = |mutable| GlobalType {
        value: ValType::I32,
        mutable,
    };
    let off = s
        .add_global(global(false), Value::Bits(WasmVal::I32(offset)))
        .unwrap();
    let out = s
        .add_global(global(true), Value::Bits(WasmVal::I32(0)))
        .unwrap();
    let mem = s
        .add_memory(Limits {
            min: 1,
            max: Some(2),
        })
        .unwrap();
    let observe = s.add_function(FuncSig::new(vec![], vec![]));
    (s, [off, out, mem, observe])
}
fn resolve(i: &Import<'_>, a: [Address; 4]) -> Option<Address> {
    if i.module != "m" {
        return None;
    }
    Some(match i.name {
        "off" => a[0],
        "out" => a[1],
        "memory" => a[2],
        "observe" => a[3],
        _ => return None,
    })
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn never(_: StartCall<'_>, _: &Instance<'_>, _: &mut Store, _: u64) -> ExecutionOutcome {
    panic!("start called before successful initialization")
}
#[test]
fn paired_native_instances_and_exact_outcomes() {
    let mut rng = SplitMix64::new(0xa91c_87fe_0cca);
    let mut feed = String::new();
    let mut expected = String::new();
    for idx in 0..64 {
        let offset = (rng.next_u64() % 61000) as u32;
        let length = 3 + (rng.next_u64() % 81) as usize;
        let data = (0..length)
            .map(|_| rng.next_u64() as u8)
            .collect::<Vec<_>>();
        let bytes = program(&data, false);
        let plan = validate_module(&bytes).unwrap();
        let (store, a) = host(offset);
        let mut store = store;
        let mut observer = 0;
        let result = plan
            .instantiate(
                &mut store,
                |i| resolve(i, a),
                800,
                |call, instance, store, mut fuel| {
                    let body = call.body.unwrap();
                    assert_eq!(call.index, 1);
                    assert_eq!(body[0], 0);
                    let mut code = &body[1..];
                    let mut stack = vec![];
                    while !code.is_empty() {
                        let (op, n) = decode_one(code).unwrap();
                        code = &code[n..];
                        fuel -= 1;
                        match (op.opcode, op.immediate) {
                            (0x23, Immediate::Index(i)) => {
                                stack.push(store.global(instance.global(i).unwrap()).unwrap())
                            }
                            (0x24, Immediate::Index(i)) => store
                                .set_global(instance.global(i).unwrap(), stack.pop().unwrap())
                                .unwrap(),
                            (0x10, Immediate::Index(i)) => {
                                assert_eq!(instance.function(i).unwrap(), a[3]);
                                assert_eq!(
                                    store.global(a[1]).unwrap(),
                                    Value::Bits(WasmVal::I32(offset))
                                );
                                assert_eq!(store.memory_byte(a[2], offset + 1).unwrap(), 0xbb);
                                observer += 1;
                            }
                            (0x0b, Immediate::None) => assert!(code.is_empty()),
                            _ => panic!("unexpected start op"),
                        }
                    }
                    ExecutionOutcome::Values {
                        results: vec![],
                        remaining_fuel: fuel,
                    }
                },
            )
            .unwrap();
        assert_eq!(
            result.outcome,
            ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: 796
            }
        );
        assert_eq!(observer, 1);
        let inst = result.instance.unwrap();
        assert_eq!(inst.export("mem"), Some(a[2]));
        assert_eq!(
            store.global(inst.export("copy").unwrap()).unwrap(),
            Value::Bits(WasmVal::I32(offset))
        );
        let Address::Func(addr) = a[3] else {
            unreachable!()
        };
        assert_eq!(
            store.global(inst.export("ref").unwrap()).unwrap(),
            Value::Func(Some(addr))
        );
        let mem = (0..65536)
            .map(|i| store.memory_byte(a[2], i).unwrap())
            .collect::<Vec<_>>();
        let mut reference = vec![0; 65536];
        reference[offset as usize..offset as usize + length].copy_from_slice(&data);
        reference[offset as usize..offset as usize + 2].copy_from_slice(&[0, 0xbb]);
        assert_eq!(mem, reference);
        let hash = fnv1a64(&mem);
        feed.push_str(&format!("{offset} {}\n", hex(&bytes)));
        expected.push_str(&format!("{idx} {offset} 1 {hash:016x}\n"));
    }
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", include_str!("reference.mjs")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("Node WebAssembly reference engine");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(feed.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    eprintln!("64 paired native Wasm instances matched imported observer, exact outcomes, global values and 4 MiB of FNV-1a memory");
}
#[test]
fn link_errors_and_late_segment_or_start_traps() {
    let good = program(&[0x7e, 0xcd, 0x99], false);
    let invalid = program(&[0x7e, 0xcd, 0x99], true);
    let (mut s, a) = host(127);
    let original = s.clone();
    let plan = validate_module(&good).unwrap();
    assert!(plan
        .instantiate(
            &mut s,
            |i| if i.name == "observe" {
                Some(a[1])
            } else {
                resolve(i, a)
            },
            23,
            never
        )
        .is_err());
    assert_eq!(s, original);
    let bad = validate_module(&invalid).unwrap();
    let failed = bad
        .instantiate_atomic(&mut s, |i| resolve(i, a), 23, never)
        .unwrap();
    assert!(failed.instance.is_none());
    assert_eq!(
        failed.outcome,
        ExecutionOutcome::Trapped {
            reason: TrapReason::OutOfBoundsMemoryAccess,
            remaining_fuel: 23
        }
    );
    assert_eq!(s, original);
    let failed = bad
        .instantiate(&mut s, |i| resolve(i, a), 23, never)
        .unwrap();
    assert!(failed.instance.is_none());
    assert_eq!(s.memory_byte(a[2], 127).unwrap(), 0x7e);
    let trap = |_: StartCall<'_>, _: &Instance<'_>, s: &mut Store, _| {
        s.set_global(a[1], Value::Bits(WasmVal::I32(91))).unwrap();
        ExecutionOutcome::Trapped {
            reason: TrapReason::UnreachableExecuted,
            remaining_fuel: 17,
        }
    };
    let mut s = original.clone();
    assert!(plan
        .instantiate_atomic(&mut s, |i| resolve(i, a), 23, trap)
        .unwrap()
        .instance
        .is_none());
    assert_eq!(s, original);
    assert!(plan
        .instantiate(&mut s, |i| resolve(i, a), 23, trap)
        .unwrap()
        .instance
        .is_none());
    assert_eq!(s.global(a[1]).unwrap(), Value::Bits(WasmVal::I32(91)));
}
