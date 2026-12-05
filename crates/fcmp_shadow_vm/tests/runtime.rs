use fcmp_shadow_vm::*;
use std::cell::Cell;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::rc::Rc;
fn assemble(file: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(file);
    let out = Command::new("wat2wasm")
        .arg(path)
        .arg("--output=-")
        .output()
        .expect("WABT is required for independent fixture assembly");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}
fn val(n: u32) -> WasmVal {
    WasmVal::I32(n)
}
fn host<'a>(calls: Rc<Cell<usize>>) -> Vm<'a> {
    let mut vm = Vm::new(Limits {
        memory_pages: 2,
        table_elements: 12,
    });
    vm.register_host(
        "env",
        "tick",
        FuncSig::new(vec![ValType::I32], vec![ValType::I32]),
        5,
        move |args| {
            calls.set(calls.get() + 1);
            let [Value::Bits(WasmVal::I32(n))] = args else {
                panic!("VM delivered wrong host signature")
            };
            Ok(vec![Value::Bits(val(n.wrapping_add(4)))])
        },
    )
    .unwrap();
    vm
}
fn ok(xs: Vec<WasmVal>, gas: u64) -> ExecutionOutcome {
    ExecutionOutcome::Values {
        results: xs,
        remaining_fuel: gas,
    }
}
fn trap(t: TrapReason, gas: u64) -> ExecutionOutcome {
    ExecutionOutcome::Trapped {
        reason: t,
        remaining_fuel: gas,
    }
}
fn results(vm: &mut Vm, name: &str, args: &[u32]) -> Vec<WasmVal> {
    match vm
        .invoke(
            "core",
            name,
            &args.iter().copied().map(val).collect::<Vec<_>>(),
            100000,
        )
        .unwrap()
    {
        ExecutionOutcome::Values { results, .. } => results,
        t => panic!("{t:?}"),
    }
}
#[test]
fn linking_start_host_costs_and_guards() {
    let raw = assemble("program.wat");
    let consumer = assemble("consumer.wat");
    let count = Rc::new(Cell::new(0));
    let mut vm = host(count.clone());
    assert_eq!(
        vm.instantiate("failed", Module::compile(&raw).unwrap(), 7)
            .unwrap(),
        trap(TrapReason::FuelExhausted, 0)
    );
    assert_eq!(count.get(), 0);
    assert!(vm.export("failed", "mem").is_none());
    assert_eq!(
        vm.instantiate("core", Module::compile(&raw).unwrap(), 10)
            .unwrap(),
        ok(vec![], 0)
    );
    assert_eq!(count.get(), 1);
    assert_eq!(results(&mut vm, "state", &[]), [val(7)]);
    vm.instantiate("client", Module::compile(&consumer).unwrap(), 0)
        .unwrap();
    assert_eq!(
        vm.invoke("client", "indirect", &[val(11)], 9).unwrap(),
        ok(vec![val(22)], 0)
    );
    assert_eq!(
        vm.invoke("core", "dispatch", &[val(2), val(3)], 15)
            .unwrap(),
        trap(TrapReason::IndirectCallSignatureMismatch, 11)
    );
    for idx in [3, 4, u32::MAX] {
        assert_eq!(
            vm.invoke("core", "dispatch", &[val(idx), val(3)], 15)
                .unwrap(),
            trap(TrapReason::UndefinedTableElement, 11)
        );
    }
    assert_eq!(
        vm.invoke("core", "dispatch", &[val(0), val(3)], 8).unwrap(),
        trap(TrapReason::FuelExhausted, 0)
    );
    assert_eq!(count.get(), 1);
    assert_eq!(
        vm.invoke("core", "dispatch", &[val(0), val(3)], 10)
            .unwrap(),
        ok(vec![val(7)], 0)
    );
    assert_eq!(
        vm.invoke_values("core", "setref", &[Value::Extern(Some(u64::MAX))], 6)
            .unwrap(),
        Outcome::Values {
            results: vec![Value::Extern(Some(u64::MAX))],
            remaining_fuel: 0
        }
    );
    results(&mut vm, "mix", &[19, 16]);
    assert_eq!(
        vm.invoke("client", "read", &[val(16)], 3).unwrap(),
        ok(vec![val((19 * 17) ^ 16)], 0)
    );
}
#[test]
fn resource_and_trap_boundaries() {
    let raw = assemble("program.wat");
    let mut vm = host(Default::default());
    vm.instantiate("core", Module::compile(&raw).unwrap(), 100)
        .unwrap();
    assert_eq!(results(&mut vm, "choose", &[0]), [val(21)]);
    assert_eq!(results(&mut vm, "choose", &[1]), [val(8)]);
    assert_eq!(results(&mut vm, "depth", &[1023]), [val(9)]);
    assert!(matches!(
        vm.invoke("core", "depth", &[val(1024)], 100000).unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::CallStackExhausted,
            ..
        }
    ));
    assert_eq!(
        vm.invoke("core", "spin", &[], 10000).unwrap(),
        trap(TrapReason::FuelExhausted, 0)
    );
    let digest = vm.memory_digest("core", "mem").unwrap();
    assert_eq!(
        vm.invoke("core", "fill", &[val(0), val(42), val(65536)], 1027)
            .unwrap(),
        trap(TrapReason::FuelExhausted, 0)
    );
    assert_eq!(vm.memory_digest("core", "mem").unwrap(), digest);
    assert_eq!(
        vm.invoke("core", "fill", &[val(65535), val(42), val(2)], 5)
            .unwrap(),
        trap(TrapReason::OutOfBoundsMemoryAccess, 1)
    );
    assert_eq!(vm.memory_digest("core", "mem").unwrap(), digest);
    assert_eq!(results(&mut vm, "grow", &[1]), [val(1)]);
    assert_eq!(results(&mut vm, "grow", &[1]), [val(u32::MAX)]);
    assert_eq!(
        results(&mut vm, "vec", &[65530, 0xaaccee12]),
        [val(0xaaccee12)]
    );
    assert!(matches!(
        vm.invoke("core", "vec", &[val(u32::MAX), val(0)], 99)
            .unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::OutOfBoundsMemoryAccess,
            ..
        }
    ));
    assert_eq!(
        results(&mut vm, "bulk", &[7]),
        [val(u32::from_le_bytes(*b"wwxy"))]
    );
    results(&mut vm, "drop", &[]);
    assert!(matches!(
        vm.invoke("core", "bulk", &[val(7)], 20).unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::OutOfBoundsMemoryAccess,
            ..
        }
    ));
    assert_eq!(
        vm.invoke("core", "divide", &[val(3), val(0)], 12).unwrap(),
        trap(TrapReason::IntegerDivideByZero, 9)
    );
}
#[test]
fn splitmix_v8_outcomes_and_memory_snapshots() {
    let raw = assemble("program.wat");
    let mut vm = host(Default::default());
    vm.instantiate("core", Module::compile(&raw).unwrap(), 100)
        .unwrap();
    let js = r#"const fs=require('node:fs');const [hex,...calls]=fs.readFileSync(0,'utf8').trim().split('\n');
 const instance=new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(hex,'hex')),{env:{tick:x=>x+4}});
 const e=instance.exports;
 for(const call of calls){const [name,x,y]=call.split(' ');let result;
 try{result=(e[name](Number(x),Number(y))>>>0).toString()}catch(err){if(!(err instanceof WebAssembly.RuntimeError))throw err;result='trap'}
 let digest=0xcbf29ce484222325n;for(const byte of new Uint8Array(e.mem.buffer)){digest=BigInt.asUintN(64,(digest^BigInt(byte))*1099511628211n)}
 console.log(result+' '+digest.toString(16));}"#;
    let mut input = raw.iter().map(|b| format!("{b:02x}")).collect::<String>();
    input.push('\n');
    let mut expected = Vec::new();
    let mut rand = fcmp_abi::SplitMix64::new(0x571dd2);
    for seq in 0..64 {
        let x = rand.next_u64() as u32;
        let y = rand.next_u64() as u32;
        let (name, args, spent) = match seq % 4 {
            0 => ("mix", [x, y], 14),
            1 => (
                "vec",
                [if seq % 8 == 1 { 65530 } else { x % 65515 }, y],
                if seq % 8 == 1 { 4 } else { 8 },
            ),
            2 => (
                "divide",
                [x, if seq % 8 == 2 { 0 } else { y | 1 }],
                if seq % 8 == 2 { 3 } else { 4 },
            ),
            _ => (
                "dispatch",
                [if seq % 8 == 3 { 2 } else { 1 }, y],
                if seq % 8 == 3 { 4 } else { 9 },
            ),
        };
        input.push_str(&format!("{name} {} {}\n", args[0], args[1]));
        let result = match vm.invoke("core", name, &args.map(val), 80).unwrap() {
            ExecutionOutcome::Values {
                results,
                remaining_fuel,
            } => {
                assert_eq!(remaining_fuel, 80 - spent, "{name}");
                let [WasmVal::I32(x)] = results.as_slice() else {
                    panic!("unexpected result")
                };
                x.to_string()
            }
            ExecutionOutcome::Trapped {
                reason,
                remaining_fuel,
            } => {
                assert_eq!(remaining_fuel, 80 - spent, "{name}");
                assert_eq!(
                    reason,
                    match name {
                        "divide" => TrapReason::IntegerDivideByZero,
                        "vec" => TrapReason::OutOfBoundsMemoryAccess,
                        _ => TrapReason::IndirectCallSignatureMismatch,
                    }
                );
                "trap".into()
            }
        };
        expected.push(format!(
            "{result} {:x}",
            vm.memory_digest("core", "mem").unwrap()
        ));
    }
    let mut child = Command::new("node")
        .args(["-e", js])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        expected
    );
}
#[test]
fn passive_tables_growth_multivalue_and_loop_floors() {
    let raw = assemble("program.wat");
    let mut vm = host(Default::default());
    vm.instantiate("core", Module::compile(&raw).unwrap(), 100)
        .unwrap();
    assert_eq!(results(&mut vm, "tables", &[11]), [val(15)]);
    results(&mut vm, "dropelems", &[]);
    assert!(matches!(
        vm.invoke("core", "tables", &[val(11)], 100).unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::UndefinedTableElement,
            ..
        }
    ));
    let value = Value::Extern(Some(900));
    assert_eq!(
        vm.invoke_values("core", "refgrow", &[value, Value::Bits(val(5))], 4)
            .unwrap(),
        Outcome::Values {
            results: vec![Value::Bits(val(3))],
            remaining_fuel: 0
        }
    );
    assert_eq!(
        vm.invoke_values("core", "refat", &[Value::Bits(val(7))], 3)
            .unwrap(),
        Outcome::Values {
            results: vec![value],
            remaining_fuel: 0
        }
    );
    assert_eq!(
        vm.invoke_values("core", "refgrow", &[value, Value::Bits(val(1))], 4)
            .unwrap(),
        Outcome::Values {
            results: vec![Value::Bits(val(u32::MAX))],
            remaining_fuel: 0
        }
    );
    assert_eq!(results(&mut vm, "loop", &[99]), [val(4950), val(0)]);
}
#[test]
fn four_billion_locals_stay_sparse() {
    // One run of 2^32-1 i32 locals, then set/read its last valid index.
    let mut raw = b"\0asm\x01\0\0\0".to_vec();
    raw.extend([
        1, 5, 1, 0x60, 0, 1, 0x7f, 3, 2, 1, 0, 7, 5, 1, 1, b'f', 0, 0,
    ]);
    let mut body = vec![1, 255, 255, 255, 255, 15, 0x7f, 0x41, 13, 0x21];
    body.extend([254, 255, 255, 255, 15, 0x20, 254, 255, 255, 255, 15, 11]);
    raw.extend([10, body.len() as u8 + 2, 1, body.len() as u8]);
    raw.extend(body);
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("m", Module::compile(&raw).unwrap(), 0)
        .unwrap();
    assert_eq!(vm.invoke("m", "f", &[], 4).unwrap(), ok(vec![val(13)], 0));
}
#[test]
fn malformed_input_is_rejected_before_link_effects() {
    let raw = assemble("program.wat");
    let mut oracle=Command::new("node").args(["-e",r#"const b=require('node:fs').readFileSync(0);let s='';for(let n=0;n<b.length;n++)s+=WebAssembly.validate(b.subarray(0,n))?'1':'0';process.stdout.write(s)"#]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    oracle.stdin.take().unwrap().write_all(&raw).unwrap();
    let out = oracle.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(out.stdout.len(), raw.len());
    for (end, &valid) in out.stdout.iter().enumerate() {
        assert_eq!(
            Module::compile(&raw[..end]).is_ok(),
            valid == b'1',
            "prefix {end}"
        );
    }
    let mut invalid = raw.clone();
    let end = invalid
        .windows(6)
        .position(|bytes| bytes == [0x20, 0, 0x20, 1, 0x6d, 0x0b])
        .unwrap()
        + 4;
    invalid[end] = 0x7f;
    assert!(Module::compile(&invalid).is_err());
    let mut changed = raw;
    changed[end] = 0x6e;
    let mut vm = host(Default::default());
    vm.instantiate("core", Module::compile(&changed).unwrap(), 100)
        .unwrap();
    assert_eq!(
        results(&mut vm, "divide", &[u32::MAX, 2]),
        [val(0x7fffffff)]
    );
}
