use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_instr_scalar::{validate_body, Context, FuncSig, Immediate, Instruction, ValType::I32};
use std::process::Command;

// Independent native execution instruments a tick before each original opcode.
// Fuel is charged for an instruction even when it traps, including the final end.
const NATIVE: &str = r#"
const rows=JSON.parse(process.argv[1]);const piece=(id,bytes)=>[id,bytes.length,...bytes];
const modules=[];
for(let mode=0;mode<3;mode++){
  const ops=[[32,0],[32,1],[54,2,0],[32,0],[40,2,mode===2?1:0],[32,2],[mode===1?110:109],[11]];
  const body=[0,...ops.flatMap(op=>[16,0,...op])];
  const mod=[0,97,115,109,1,0,0,0,...piece(1,[2,96,0,0,96,3,127,127,127,1,127]),
    ...piece(2,[1,1,120,1,116,0,0]),...piece(3,[1,1]),...piece(5,[1,0,1]),
    ...piece(7,[2,1,102,0,1,1,109,2,0]),...piece(10,[1,body.length,...body])];
  modules.push(new WebAssembly.Module(new Uint8Array(mod)));
}
for(const [a,b,c,initial,mode] of rows){
  let fuel=initial;
  const instance=new WebAssembly.Instance(modules[mode],{x:{t(){if(!fuel)throw Error("fuel");fuel--}}});
  let out;
  try{out="v"+(instance.exports.f(a,b,c)>>>0)}catch(e){
    const m=e.message.toLowerCase();
    if(m==="fuel")out="fuel";else if(m.includes("bounds"))out="bounds";
    else if(m.includes("zero"))out="zero";else if(m.includes("overflow")||m.includes("unrepresentable"))out="overflow";
    else throw e;
  }
  let h=0xcbf29ce484222325n;
  for(const x of new Uint8Array(instance.exports.m.buffer))h=BigInt.asUintN(64,(h^BigInt(x))*0x100000001b3n);
  console.log(out+" "+fuel+" "+h);
}"#;

fn execute_fixture(ins: &[Instruction], args: [u32; 3], mut fuel: u64) -> (ExecutionOutcome, u64) {
    let mut memory = vec![0u8; 65536];
    let mut stack = Vec::new();
    let result = (|| -> std::result::Result<u32, TrapReason> {
        for i in ins {
            if fuel == 0 {
                return Err(TrapReason::FuelExhausted);
            }
            fuel -= 1;
            match (i.opcode, &i.immediate) {
                (0x20, Immediate::Index(n)) => stack.push(args[*n as usize]),
                (0x28 | 0x36, Immediate::Mem(m)) => {
                    let value = if i.opcode == 0x36 { stack.pop() } else { None };
                    let address = u64::from(stack.pop().unwrap()) + u64::from(m.offset);
                    let bytes = memory
                        .get_mut(address as usize..address as usize + 4)
                        .ok_or(TrapReason::OutOfBoundsMemoryAccess)?;
                    if let Some(v) = value {
                        bytes.copy_from_slice(&v.to_le_bytes())
                    } else {
                        stack.push(u32::from_le_bytes(bytes.try_into().unwrap()))
                    }
                }
                (0x6d | 0x6e, _) => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    if b == 0 {
                        return Err(TrapReason::IntegerDivideByZero);
                    }
                    let v = if i.opcode == 0x6d {
                        (a as i32)
                            .checked_div(b as i32)
                            .ok_or(TrapReason::IntegerConversionOverflow)?
                            as u32
                    } else {
                        a / b
                    };
                    stack.push(v)
                }
                (0x0b, _) => return Ok(stack.pop().unwrap()),
                _ => panic!("unexpected validated fixture operation"),
            }
        }
        panic!("function did not end")
    })();
    let out = match result {
        Ok(x) => ExecutionOutcome::Values {
            results: vec![WasmVal::I32(x)],
            remaining_fuel: fuel,
        },
        Err(reason) => ExecutionOutcome::Trapped {
            reason,
            remaining_fuel: fuel,
        },
    };
    (out, fnv1a64(&memory))
}
#[test]
fn native_value_trap_fuel_and_full_page_hash_agree_after_decode() {
    let ctx = Context {
        memory_count: 1,
        ..Context::default()
    };
    let sig = FuncSig::new(vec![I32; 3], vec![I32]);
    let mut programs = Vec::new();
    for mode in 0..3 {
        let b = [
            32,
            0,
            32,
            1,
            54,
            2,
            0,
            32,
            0,
            40,
            2,
            u8::from(mode == 2),
            32,
            2,
            if mode == 1 { 110 } else { 109 },
            11,
        ];
        programs.push(validate_body(&b, &ctx, &sig, &[]).unwrap())
    }
    let mut cases = vec![];
    let mut rng = SplitMix64::new(971);
    for mode in 0..3 {
        for &(a, b, c, f) in &[
            (0, 0x80000000, u32::MAX, 10),
            (65532, 27, 3, 8),
            (65533, 7, 1, 12),
            (u32::MAX, 0, 1, 9),
            (0, 5, 0, 12),
            (2, 0xfffffff9, 2, 15),
            (1, 88, 2, 2),
            (1, 88, 2, 3),
            (1, 88, 2, 7),
            (63, 22, 1, 0),
        ] {
            cases.push((a, b, c, f, mode));
        }
        for _ in 0..12 {
            cases.push((
                (rng.next_u64() % 65532) as u32,
                rng.next_u64() as u32,
                (rng.next_u64() as u32) | 1,
                9,
                mode,
            ))
        }
    }
    let payload = format!(
        "[{}]",
        cases
            .iter()
            .map(|(a, b, c, f, m)| format!("[{a},{b},{c},{f},{m}]"))
            .collect::<Vec<_>>()
            .join(",")
    );
    let got = Command::new("node")
        .args(["-e", NATIVE, &payload])
        .output()
        .unwrap();
    assert!(
        got.status.success(),
        "{}",
        String::from_utf8_lossy(&got.stderr)
    );
    let native = String::from_utf8(got.stdout).unwrap();
    let lines: Vec<_> = native.lines().collect();
    assert_eq!(lines.len(), cases.len());
    for ((a, b, c, f, m), line) in cases.into_iter().zip(lines) {
        let (out, hash) = execute_fixture(&programs[m], [a, b, c], f);
        let (s, fuel) = match out {
            ExecutionOutcome::Values {
                results,
                remaining_fuel,
            } => {
                let WasmVal::I32(v) = results[0] else {
                    panic!()
                };
                (format!("v{v}"), remaining_fuel)
            }
            ExecutionOutcome::Trapped {
                reason,
                remaining_fuel,
            } => (
                match reason {
                    TrapReason::FuelExhausted => "fuel",
                    TrapReason::OutOfBoundsMemoryAccess => "bounds",
                    TrapReason::IntegerDivideByZero => "zero",
                    TrapReason::IntegerConversionOverflow => "overflow",
                    _ => panic!(),
                }
                .to_string(),
                remaining_fuel,
            ),
        };
        assert_eq!(format!("{s} {fuel} {hash}"), line);
    }
    let controls = [2, 0xfffffff9, 2];
    assert_ne!(
        execute_fixture(&programs[0], controls, 12),
        execute_fixture(&programs[1], controls, 12)
    );
    assert_ne!(
        execute_fixture(&programs[0], controls, 12),
        execute_fixture(&programs[2], controls, 12)
    );
}
