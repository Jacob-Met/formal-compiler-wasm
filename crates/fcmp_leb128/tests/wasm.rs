use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, WasmVal};
use fcmp_leb128::{encode_i32, encode_i64, encode_u32, Cursor};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn section(output: &mut Vec<u8>, id: u8, data: &[u8]) {
    output.push(id);
    output.extend(encode_u32(data.len() as u32).as_bytes());
    output.extend(data);
}

fn module(body: &[u8]) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    section(&mut out, 1, &[1, 0x60, 0, 1, 0x7e]); // () -> i64
    section(&mut out, 3, &[1, 0]);
    section(&mut out, 5, &[1, 0, 1]); // one 64 KiB page
    section(&mut out, 7, &[2, 1, b'f', 0, 0, 1, b'm', 2, 0]);
    let mut code = vec![1];
    code.extend(encode_u32(body.len() as u32 + 1).as_bytes());
    code.push(0); // zero local declarations
    code.extend(body);
    section(&mut out, 10, &code);
    out
}

#[test]
fn cursor_in_store_load_function() {
    let mut gen = SplitMix64::new(0x74b3);
    let mut body = Vec::new();
    let mut expected_memory = vec![0; 65536];
    let mut last = 0;
    for n in 0..192 {
        last = gen.next_u64() as i64;
        body.push(0x41); // i32.const base
        body.extend(encode_i32(8 * n).as_bytes());
        body.push(0x42); // i64.const value
        body.extend(encode_i64(last).as_bytes());
        body.extend([0x37, 0x83, 0x80, 0, 0x80, 0]); // i64.store align=3, offset=0
        expected_memory[8 * n as usize..8 * n as usize + 8].copy_from_slice(&last.to_le_bytes());
    }
    body.push(0x41);
    body.extend(encode_i32(8 * 191).as_bytes());
    body.extend([0x29, 3, 0, 0x0b]); // i64.load, end
    let fuel = 4096u64;
    let mut remaining_fuel = fuel;
    let mut stack = Vec::new();
    let mut memory = vec![0u8; 65536];
    let mut stream = body.as_slice();
    while let Some((&op, rest)) = stream.split_first() {
        let mut c = Cursor::new(rest);
        remaining_fuel -= 1;
        match op {
            0x41 => stack.push(WasmVal::I32(c.read_i32().unwrap() as u32)),
            0x42 => stack.push(WasmVal::I64(c.read_i64().unwrap() as u64)),
            0x37 | 0x29 => {
                assert_eq!(c.read_u32().unwrap(), 3);
                let offset = c.read_u32().unwrap();
                let value = if op == 0x37 {
                    let Some(WasmVal::I64(value)) = stack.pop() else {
                        panic!("store type");
                    };
                    Some(value)
                } else {
                    None
                };
                let Some(WasmVal::I32(address)) = stack.pop() else {
                    panic!("address type");
                };
                let i = (address + offset) as usize;
                let cell: &mut [u8; 8] = (&mut memory[i..i + 8]).try_into().unwrap();
                if let Some(v) = value {
                    *cell = v.to_le_bytes();
                } else {
                    stack.push(WasmVal::I64(u64::from_le_bytes(*cell)));
                }
            }
            0x0b => assert!(rest.is_empty()),
            _ => panic!("unexpected opcode {op:#x}"),
        }
        stream = c.remaining();
    }
    assert_eq!(
        ExecutionOutcome::Values {
            results: stack,
            remaining_fuel
        },
        ExecutionOutcome::Values {
            results: vec![WasmVal::I64(last as u64)],
            remaining_fuel: fuel - 192 * 3 - 3
        }
    );
    assert_eq!(fnv1a64(&memory), fnv1a64(&expected_memory));
    assert_eq!(memory, expected_memory);

    // Enable the independent engine check explicitly on hosts with Node.
    if let Some(node) = std::env::var_os("FCMP_WASM_NODE") {
        let runner = r#"
const b=require('fs').readFileSync(0);
const m=new WebAssembly.Module(b);
const {f,m:mem}=new WebAssembly.Instance(m).exports;
const value=BigInt.asUintN(64,f());
let hash=0xcbf29ce484222325n;
for(const x of new Uint8Array(mem.buffer)) hash=BigInt.asUintN(64,(hash^BigInt(x))*0x100000001b3n);
process.stdout.write(value+' '+hash);
"#;
        let mut child = Command::new(node)
            .args(["-e", runner])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(&module(&body))
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            format!("{} {}", last as u64, fnv1a64(&memory))
        );
    }
}
