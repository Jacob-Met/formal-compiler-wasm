use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_mem_table_valid::{validate, Limits, MemArg, ValType};
use std::io::Write;
use std::process::{Command, Stdio};
fn uleb(mut n: u32) -> Vec<u8> {
    let mut out = vec![];
    loop {
        let b = n as u8 & 127;
        n >>= 7;
        out.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return out;
        }
    }
}
fn piece(id: u8, payload: &[u8], out: &mut Vec<u8>) {
    out.push(id);
    out.extend(uleb(payload.len() as u32));
    out.extend(payload);
}
fn wasm(sections: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    for (id, payload) in sections {
        piece(*id, payload, &mut out);
    }
    out
}
fn code(body: Vec<u8>) -> Vec<u8> {
    let mut c = vec![1];
    c.extend(uleb(body.len() as u32));
    c.extend(body);
    c
}
fn fixture(decls: &[(u8, Vec<u8>)], op: &[u8], data: bool) -> Vec<u8> {
    let mut s = vec![(1, vec![1, 0x60, 0, 0]), (3, vec![1, 0])];
    s.extend_from_slice(decls);
    let mut b = vec![0, 0];
    b.extend(op);
    b.extend([0, 0x0b]);
    s.push((10, code(b)));
    if data {
        s.push((11, vec![1, 1, 0]));
    }
    wasm(&s)
}
fn node(script: &str, input: &str) -> String {
    let mut p = Command::new("node")
        .args(["-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Node WebAssembly engine");
    p.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let out = p.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}
fn hex(v: &[u8]) -> String {
    v.iter().map(|x| format!("{x:02x}")).collect()
}
#[test]
fn binary_pairs_agree_with_independent_engine() {
    let mut cases: Vec<(Vec<u8>, bool)> = vec![];
    let mem = (5, vec![1, 0, 1]);
    for op in 0x28..=0x3e {
        let log = [
            2, 3, 2, 3, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 2, 3, 2, 3, 0, 1, 0, 1, 2,
        ][op as usize - 0x28];
        for a in [log, log + 1] {
            cases.push((
                fixture(&[mem.clone()], &[op, a, 0xff, 0xff, 0xff, 0xff, 15], false),
                a == log,
            ));
        }
    }
    for (op, log) in [
        (0, 4),
        (1, 3),
        (6, 3),
        (7, 0),
        (8, 1),
        (9, 2),
        (10, 3),
        (11, 4),
        (84, 0),
        (85, 1),
        (86, 2),
        (87, 3),
        (88, 0),
        (89, 1),
        (90, 2),
        (91, 3),
        (92, 2),
        (93, 3),
    ] {
        for a in [log, log + 1] {
            let mut ins = vec![0xfd, op, a, 0];
            if (84..=91).contains(&op) {
                ins.push(0);
            }
            cases.push((fixture(&[mem.clone()], &ins, false), a == log));
        }
    }
    for (min, max, ok) in [
        (65536, 65536, true),
        (65536, 65535, false),
        (0, 65536, true),
        (0, 65537, false),
    ] {
        let mut p = vec![1, 1];
        p.extend(uleb(min));
        p.extend(uleb(max));
        cases.push((wasm(&[(5, p)]), ok));
    }
    for op in [vec![0xfc, 8, 0, 0], vec![0xfc, 9, 0]] {
        for (count, ok) in [
            (None, false),
            (Some(0), false),
            (Some(1), true),
            (Some(2), false),
        ] {
            let mut ds = vec![mem.clone()];
            if let Some(n) = count {
                ds.push((12, vec![n]));
            }
            cases.push((fixture(&ds, &op, true), ok));
        }
    }
    let elem = (9, vec![1, 3, 0, 1, 0]);
    let exp = (7, vec![1, 1, b'f', 0, 0]);
    let glob = (6, vec![1, 0x70, 0, 0xd2, 0, 11]);
    for (ds, declared) in [
        (vec![], false),
        (vec![(8, vec![0])], false),
        (vec![exp], true),
        (vec![elem], true),
        (vec![glob], true),
    ] {
        cases.push((fixture(&ds, &[0xd2, 0], false), declared));
        cases.push((fixture(&ds, &[0xd2, 1], false), false));
    }
    let t = (4, vec![2, 0x70, 0, 0, 0x6f, 0, 0]);
    let e = (9, vec![1, 5, 0x6f, 1, 0xd0, 0x6f, 11]);
    for (op, ok) in [
        (vec![0xfc, 12, 0, 1], true),
        (vec![0xfc, 12, 0, 0], false),
        (vec![0xfc, 14, 0, 1], false),
        (vec![0xfc, 14, 1, 1], true),
    ] {
        cases.push((fixture(&[t.clone(), e.clone()], &op, false), ok));
    }
    let data = cases
        .iter()
        .map(|(b, _)| hex(b))
        .collect::<Vec<_>>()
        .join("\n");
    let result=node("const fs=require('fs');for(const h of fs.readFileSync(0,'utf8').split('\\n'))console.log(+WebAssembly.validate(Buffer.from(h,'hex')))",&data);
    let answers: Vec<_> = result.lines().collect();
    assert_eq!(answers.len(), cases.len());
    for (i, (bytes, valid)) in cases.iter().enumerate() {
        assert_eq!(answers[i] == "1", *valid, "engine fixture {i}");
        assert_eq!(
            validate(bytes).is_ok(),
            *valid,
            "resource validator fixture {i}"
        );
    }
}
#[test]
fn module_context_includes_imports_and_all_segment_modes() {
    let imports = vec![
        2, 1, b'x', 1, b't', 1, 0x70, 1, 1, 2, 1, b'x', 1, b'm', 2, 1, 0, 2,
    ];
    let mut elements = vec![8];
    for mode in 0..8 {
        elements.push(mode);
        if mode % 2 == 0 {
            if mode & 2 != 0 {
                elements.push(0)
            }
            elements.extend([0x41, 0, 11]);
        }
        if (1..=3).contains(&mode) {
            elements.push(0);
        }
        if mode > 4 {
            elements.push(0x70);
        }
        elements.push(1);
        if mode < 4 {
            elements.push(0);
        } else {
            elements.extend([0xd2, 0, 11]);
        }
    }
    let bytes = wasm(&[
        (1, vec![1, 0x60, 0, 0]),
        (2, imports),
        (3, vec![1, 0]),
        (4, vec![1, 0x6f, 0, 0]),
        (9, elements),
        (12, vec![0]),
        (10, code(vec![0, 0xd2, 0, 0x1a, 11])),
    ]);
    let m = validate(&bytes).unwrap();
    assert!(validate(&m.module.encode()).is_ok());
    let r = m.resources;
    assert_eq!(
        r.memories(),
        &[Limits {
            min: 0,
            max: Some(2)
        }]
    );
    assert_eq!(
        r.tables()[0].limits,
        Limits {
            min: 1,
            max: Some(2)
        }
    );
    assert_eq!(r.tables()[1].element, ValType::ExternRef);
    assert_eq!(r.element_types(), &[ValType::FuncRef; 8]);
    assert_eq!(r.data_count(), Some(0));
    assert!(r.check_data_index(0).is_err());
    assert!(r.check_table_init(7, 0).is_ok());
    assert!(r.check_table_init(7, 1).is_err());
    assert!(r.check_table_copy(0, 1).is_err());
    assert!(r.check_ref_func(0).is_ok());
    assert!(r.check_ref_func(1).is_err());
    let private_function = fixture(&[], &[], false);
    let private = validate(&private_function).unwrap();
    assert!(private.resources.check_ref_func(0).is_err());
    assert!(private.resources.check_data_index(0).is_err());
    for (w, align, ok) in [
        (1, 0, true),
        (1, 1, false),
        (16, 4, true),
        (16, 5, false),
        (3, 0, false),
        (8, u32::MAX, false),
    ] {
        assert_eq!(
            r.check_memarg(
                MemArg {
                    align_log2: align,
                    mem_idx: 0,
                    offset: u32::MAX
                },
                w
            )
            .is_ok(),
            ok
        );
    }
    assert!(r
        .check_memarg(
            MemArg {
                align_log2: 0,
                mem_idx: 1,
                offset: 0
            },
            1
        )
        .is_err());
    assert!(Limits {
        min: 65537,
        max: None
    }
    .check(65536)
    .is_err());
    assert!(Limits {
        min: 65537,
        max: Some(u32::MAX)
    }
    .check(u32::MAX)
    .is_ok());
    // Test truncations only for prefixes that cut a section payload.
    for n in [1, 4, 7, 9, bytes.len() - 1] {
        assert!(validate(&bytes[..n]).is_err());
    }
}

fn executable(payload: [u8; 4]) -> Vec<u8> {
    // Function 0 is an imported instruction fuel tick. Function 1 takes a
    // destination, copies four passive bytes, drops the segment, then loads them.
    let ops: &[&[u8]] = &[
        &[0x20, 0],
        &[0x41, 0],
        &[0x41, 4],
        &[0xfc, 8, 0, 0],
        &[0xfc, 9, 0],
        &[0x20, 0],
        &[0x28, 2, 0],
        &[11],
    ];
    let mut b = vec![0];
    for op in ops {
        b.extend([0x10, 0]);
        b.extend(*op);
    }
    let mut data = vec![1, 1, 4];
    data.extend(payload);
    wasm(&[
        (1, vec![2, 0x60, 0, 0, 0x60, 1, 0x7f, 1, 0x7f]),
        (2, vec![1, 1, b'x', 1, b't', 0, 0]),
        (3, vec![1, 1]),
        (5, vec![1, 0, 1]),
        (7, vec![2, 1, b'f', 0, 1, 1, b'm', 2, 0]),
        (12, vec![1]),
        (10, code(b)),
        (11, data),
    ])
}
#[test]
fn passive_data_execution_and_memory_parity() {
    let script = r#"const fs=require('fs');
for (const row of fs.readFileSync(0,'utf8').trim().split('\n')){
 const [h,a,f]=row.split(' ');let fuel=Number(f);
 const mod=new WebAssembly.Module(Buffer.from(h,'hex'));
 const i=new WebAssembly.Instance(mod,{x:{t(){if(fuel===0)throw Error('fuel');fuel--}}});
 let result;try{result='v'+(i.exports.f(Number(a))>>>0)}catch(e){if(e.message==='fuel')result='fuel';else if(e instanceof WebAssembly.RuntimeError)result='bounds';else throw e}
 let hash=0xcbf29ce484222325n;for(const byte of new Uint8Array(i.exports.m.buffer))hash=BigInt.asUintN(64,(hash^BigInt(byte))*0x100000001b3n);
 console.log(result+' '+fuel+' '+hash);
}"#;
    let mut rand = SplitMix64::new(88023);
    let mut input = String::new();
    let mut expected = Vec::new();
    for dest in [0u32, 1, 65531, 65532, 65533, u32::MAX] {
        for budget in [0u64, 3, 4, 5, 7, 8, 12] {
            let data = (rand.next_u64() as u32).to_le_bytes();
            let raw = executable(data);
            let checked = validate(&raw).unwrap();
            assert_eq!(checked.memory_accesses.len(), 1);
            let access = checked.memory_accesses[0];
            assert_eq!(access.function_index, 1);
            assert_eq!(access.width, 4);
            assert_eq!(access.arg.align_log2, 2);
            assert_eq!(checked.module.bodies()[0][access.instruction_offset], 0x28);
            input.push_str(&format!(
                "{} {dest} {budget}\n",
                hex(&checked.module.encode())
            ));
            let mut memory = vec![0u8; 65536];
            let mut fuel = budget;
            let result = (|| {
                for ip in 0..8 {
                    if fuel == 0 {
                        return Err(TrapReason::FuelExhausted);
                    }
                    fuel -= 1;
                    if ip == 3 {
                        let offset = dest as u64;
                        if offset + 4 > 65536 {
                            return Err(TrapReason::OutOfBoundsMemoryAccess);
                        }
                        memory[offset as usize..offset as usize + 4].copy_from_slice(&data);
                    }
                }
                Ok(WasmVal::I32(u32::from_le_bytes(data)))
            })();
            let out = match result {
                Ok(v) => ExecutionOutcome::Values {
                    results: vec![v],
                    remaining_fuel: fuel,
                },
                Err(reason) => ExecutionOutcome::Trapped {
                    reason,
                    remaining_fuel: fuel,
                },
            };
            expected.push((out, fnv1a64(&memory)));
        }
    }
    let actual = node(script, &input);
    let rows: Vec<_> = actual.lines().collect();
    assert_eq!(rows.len(), expected.len());
    for (row, want) in rows.into_iter().zip(expected) {
        let parts: Vec<_> = row.split_whitespace().collect();
        let fuel = parts[1].parse().unwrap();
        let out = match parts[0] {
            "fuel" => ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: fuel,
            },
            "bounds" => ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel: fuel,
            },
            s => ExecutionOutcome::Values {
                results: vec![WasmVal::I32(s.strip_prefix('v').unwrap().parse().unwrap())],
                remaining_fuel: fuel,
            },
        };
        assert_eq!((out, parts[2].parse().unwrap()), want);
    }
}
