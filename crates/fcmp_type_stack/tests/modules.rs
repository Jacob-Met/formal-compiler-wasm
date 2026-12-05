use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_type_stack::{validate_module, ValType};
use std::io::Write;
use std::process::{Command, Stdio};

fn leb(mut x: usize) -> Vec<u8> {
    let mut v = Vec::new();
    while x >= 128 {
        v.push(x as u8 | 128);
        x >>= 7;
    }
    v.push(x as u8);
    v
}
fn seq(v: &[u8]) -> Vec<u8> {
    let mut out = leb(v.len());
    out.extend(v);
    out
}
fn sec(out: &mut Vec<u8>, id: u8, p: &[u8]) {
    out.push(id);
    out.extend(seq(p));
}
fn functype(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut t = vec![0x60];
    t.extend(seq(a));
    t.extend(seq(b));
    t
}
fn module(types: &[Vec<u8>], expr: &[u8], tick: bool) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    let mut ts = leb(types.len());
    for t in types {
        ts.extend(t);
    }
    sec(&mut out, 1, &ts);
    if tick {
        sec(&mut out, 2, &[1, 1, b'x', 1, b't', 0, 2]);
    }
    sec(&mut out, 3, &[1, 0]);
    sec(&mut out, 5, &[1, 0, 1]);
    sec(&mut out, 7, &[2, 1, b'f', 0, u8::from(tick), 1, b'm', 2, 0]);
    let mut body = vec![0];
    body.extend(expr);
    let mut code = vec![1];
    code.extend(seq(&body));
    sec(&mut out, 10, &code);
    out
}
fn hex(v: &[u8]) -> String {
    use std::fmt::Write;
    let mut h = String::new();
    for b in v {
        write!(&mut h, "{b:02x}").unwrap();
    }
    h
}
fn node(script: &str, input: &str) -> String {
    let mut p = Command::new("node")
        .args(["-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Node WebAssembly oracle");
    p.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let r = p.wait_with_output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    String::from_utf8(r.stdout).unwrap()
}
const I: u8 = 0x7f;
const L: u8 = 0x7e;

#[test]
fn native_validation_and_mutations() {
    let types = [
        functype(&[], &[]),
        functype(&[I], &[L]),
        functype(&[I, L], &[I, L]),
    ];
    let hetero = [
        2, I, 2, L, 0, 0x41, 0, 14, 1, 0, 1, 11, 26, 0x41, 2, 11, 26, 11,
    ];
    let fixtures: Vec<(bool, Vec<u8>)> = vec![
        (true, hetero.to_vec()),
        (
            false,
            vec![2, I, 2, 0x40, 0, 14, 1, 0, 1, 11, 0x41, 0, 11, 26, 11],
        ),
        (false, vec![0x42, 7, 2, 0x40, 26, 11, 26, 11]),
        (true, vec![0x42, 7, 2, 0x40, 0, 26, 26, 11, 26, 11]),
        (false, vec![0, 2, 0x40, 26, 11, 11]),
        (true, vec![0, 27, 26, 11]),
        (false, vec![0, 0xd0, 0x70, 0x41, 1, 27, 26, 11]),
        (
            true,
            vec![0x41, 9, 3, 1, 0x41, 0, 13, 0, 26, 0x42, 1, 11, 26, 11],
        ),
        (
            false,
            vec![0x41, 9, 3, 1, 26, 0x42, 0, 0x41, 1, 13, 0, 11, 26, 11],
        ),
        (true, vec![0x41, 4, 0x42, 9, 0x41, 1, 4, 2, 11, 26, 26, 11]),
        (false, vec![0x41, 1, 0x41, 1, 4, 1, 26, 0x42, 1, 11, 26, 11]),
        (false, vec![2, L, 0, 0x41, 0, 13, 0, 0x45, 26, 11, 26, 11]),
    ];
    let mut cases = Vec::new();
    let mut rng = SplitMix64::new(0x5461a03e);
    for (valid, expr) in fixtures {
        let raw = module(&types, &expr, false);
        assert_eq!(validate_module(&raw).is_ok(), valid, "fixture {expr:x?}");
        cases.push(raw.clone());
        // V8 also implements later Wasm editions. Mutate within Core 2
        // instruction shapes so a new exception opcode cannot change the oracle.
        let mut boundaries = Vec::new();
        let mut at = 0;
        while at < expr.len() {
            let (_, n) = fcmp_instr_scalar::decode_one(&expr[at..]).unwrap();
            boundaries.push((at, n));
            at += n;
        }
        for _ in 0..24 {
            let mut mutant = expr.clone();
            let (pc, n) = boundaries[rng.next_u64() as usize % boundaries.len()];
            let op = expr[pc];
            if n > 1 && rng.next_u64() % 2 == 0 {
                let pos = match op {
                    14 => pc + 2 + (rng.next_u64() as usize % (n - 2)),
                    _ => pc + 1,
                };
                mutant[pos] = match op {
                    2..=4 => {
                        if expr[pos] == I {
                            L
                        } else {
                            I
                        }
                    }
                    0xd0 => {
                        if expr[pos] == 0x70 {
                            0x6f
                        } else {
                            0x70
                        }
                    }
                    _ => expr[pos] ^ 1,
                };
            } else {
                mutant[pc] = match op {
                    2 => 3,
                    3 => 4,
                    4 => 2,
                    12 => 13,
                    13 => 12,
                    0x41 => 0x42,
                    0x42 => 0x41,
                    26 => 27,
                    27 => 26,
                    0x45 => 0x50,
                    0 => 1,
                    1 => 0,
                    // A reserved byte is invalid for every Core 2 instruction.
                    _ => 0xff,
                };
            }
            assert_eq!(mutant.iter().zip(&expr).filter(|(a, b)| a != b).count(), 1);
            cases.push(module(&types, &mutant, false));
        }
    }
    let mut simd = vec![0xfd, 12];
    simd.extend([0x0b; 16]);
    simd.extend([0xfd, 21, 15, 26, 11]);
    cases.push(module(&types, &simd, false));
    simd[20] = 16;
    cases.push(module(&types, &simd, false));
    let input = cases.iter().map(|v| hex(v)).collect::<Vec<_>>().join("\n");
    let flags=node("const rows=require('fs').readFileSync(0,'utf8').trim().split('\\n');for(const h of rows)console.log(+WebAssembly.validate(Buffer.from(h,'hex')));",&input);
    assert_eq!(flags.lines().count(), cases.len());
    for (index, (raw, ok)) in cases.iter().zip(flags.lines()).enumerate() {
        assert_eq!(
            validate_module(raw).is_ok(),
            ok == "1",
            "native mismatch at case {index}: {}",
            hex(raw)
        );
    }
    let report = validate_module(&module(&types, &hetero, false)).unwrap();
    let br = report[0].points.iter().find(|p| p.offset == 7).unwrap();
    assert!(br.unreachable);
    assert_eq!(
        (br.top, br.operand_height, br.frame_height, br.control_depth),
        (Some(ValType::I32), 1, 0, 3)
    );
}

fn fixture_expected(address: u32, flag: u32, mut fuel: u64) -> (ExecutionOutcome, u64) {
    let mut memory = vec![0u8; 65536];
    let result = (|| {
        let mut tick = || {
            if fuel == 0 {
                Err(TrapReason::FuelExhausted)
            } else {
                fuel -= 1;
                Ok(())
            }
        };
        tick()?;
        let addr = address as usize;
        let dst = memory
            .get_mut(addr..)
            .and_then(|s| s.get_mut(..4))
            .ok_or(TrapReason::OutOfBoundsMemoryAccess)?;
        dst.copy_from_slice(&flag.to_le_bytes());
        tick()?;
        let pair = if flag != 0 {
            (address, 5)
        } else {
            (address.wrapping_add(1), 7)
        };
        tick()?;
        Ok(vec![WasmVal::I32(pair.0), WasmVal::I64(pair.1)])
    })();
    let outcome = match result {
        Ok(results) => ExecutionOutcome::Values {
            results,
            remaining_fuel: fuel,
        },
        Err(reason) => ExecutionOutcome::Trapped {
            reason,
            remaining_fuel: fuel,
        },
    };
    (outcome, fnv1a64(&memory))
}
#[test]
fn imported_function_and_multivalue_join_execution() {
    let types = [
        functype(&[I, I], &[I, L]),
        functype(&[I, L], &[I, L]),
        functype(&[], &[]),
    ];
    let expr = [
        16, 0, 32, 0, 32, 1, 54, 2, 0, // tick and store flag at address
        32, 0, 66, 5, 32, 1, 4, 1, // two block parameters and an i32 condition
        16, 0, 12, 0, 5, 16, 0, 26, 65, 1, 0x6a, 66, 7,
        11, // both branch paths return i32,i64
        16, 0, 15, 11,
    ];
    let bytes = module(&types, &expr, true);
    let f = &validate_module(&bytes).unwrap()[0];
    assert_eq!(f.function_index, 1);
    let join = f.points.iter().find(|p| p.offset == 31).unwrap();
    assert_eq!(
        (join.operand_height, join.frame_height, join.top),
        (2, 0, Some(ValType::I64))
    );
    let mut rng = SplitMix64::new(0xd112a0c315);
    let mut rows = vec![
        (0, 0, 0),
        (65532, 0, 3),
        (65533, 31, 10),
        (0, 1, 1),
        (2, 19, 2),
        (2, 0, 4),
    ];
    for i in 0..32 {
        rows.push((
            if i % 5 == 0 {
                u32::MAX
            } else {
                (rng.next_u64() % 65536) as u32
            },
            if i % 3 == 0 { 0 } else { rng.next_u64() as u32 },
            rng.next_u64() % 6,
        ));
    }
    let mut input = format!("{}\n", hex(&bytes));
    for (a, b, fuel) in &rows {
        input.push_str(&format!("{a} {b} {fuel}\n"));
    }
    let js = r#"
const lines=require('fs').readFileSync(0,'utf8').trim().split('\n');
const m=new WebAssembly.Module(Buffer.from(lines.shift(),'hex'));
for(const line of lines){
 const [a,b,f]=line.split(' ').map(Number);let fuel=f;
 const i=new WebAssembly.Instance(m,{x:{t(){if(!fuel)throw Error('fuel');fuel--;}}});
 let out;try{const [x,y]=i.exports.f(a,b);out='v '+(x>>>0)+' '+y;}
 catch(e){if(e.message==='fuel')out='f';else if(String(e).toLowerCase().includes('bounds'))out='b';else throw e;}
 let hash=0xcbf29ce484222325n;for(const byte of new Uint8Array(i.exports.m.buffer))hash=BigInt.asUintN(64,(hash^BigInt(byte))*0x100000001b3n);
 console.log(out+' '+fuel+' '+hash);
}"#;
    let out = node(js, &input);
    assert_eq!(out.lines().count(), rows.len());
    for ((a, b, fuel), line) in rows.into_iter().zip(out.lines()) {
        let (expect, h) = fixture_expected(a, b, fuel);
        let fields: Vec<_> = line.split_whitespace().collect();
        let remain = fields[fields.len() - 2].parse().unwrap();
        let got = match fields[0] {
            "v" => ExecutionOutcome::Values {
                results: vec![
                    WasmVal::I32(fields[1].parse().unwrap()),
                    WasmVal::I64(fields[2].parse().unwrap()),
                ],
                remaining_fuel: remain,
            },
            "f" => ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: remain,
            },
            "b" => ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel: remain,
            },
            other => panic!("{other}"),
        };
        assert_eq!(got, expect);
        assert_eq!(fields.last().unwrap().parse::<u64>().unwrap(), h);
    }
}

#[test]
fn imported_and_defined_index_spaces_reach_stack_maps() {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    sec(&mut out, 1, &[1, 0x60, 0, 1, 0x7b]);
    sec(
        &mut out,
        2,
        &[
            2, 1, b'x', 1, b't', 1, 0x6f, 0, 1, 1, b'x', 1, b'g', 3, L, 0,
        ],
    );
    sec(&mut out, 3, &[1, 0]);
    sec(&mut out, 4, &[1, 0x70, 0, 1]);
    let mut globals = vec![1, 0x7b, 0, 0xfd, 12];
    globals.extend([0x0b; 16]);
    globals.push(11);
    sec(&mut out, 6, &globals);
    let expr = [
        0, 0x23, 0, 26, 0x41, 0, 0x25, 0, 0xd1, 26, 0x41, 0, 0x25, 1, 0xd1, 26, 0x23, 1, 11,
    ];
    let mut code = vec![1];
    code.extend(seq(&expr));
    sec(&mut out, 10, &code);
    let reports = validate_module(&out).unwrap();
    let tops: Vec<_> = reports[0].points.iter().map(|p| p.top).collect();
    assert!(tops.contains(&Some(ValType::ExternRef)));
    assert!(tops.contains(&Some(ValType::FuncRef)));
    assert_eq!(tops.last(), Some(&Some(ValType::V128)));
    assert_eq!(node("console.log(+WebAssembly.validate(Buffer.from(require('fs').readFileSync(0,'utf8'),'hex')))",&hex(&out)).trim(),"1");
}
