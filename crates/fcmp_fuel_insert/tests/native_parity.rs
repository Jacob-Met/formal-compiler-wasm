use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_fuel_insert::*;
use fcmp_fuel_model::{FuelPlan, NativeBody};
use fcmp_instr_scalar::Immediate;
use std::io::Write;
use std::process::{Command, Stdio};

fn leb(mut n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return out;
        }
    }
}
fn section(id: u8, body: Vec<u8>, out: &mut Vec<u8>) {
    out.push(id);
    out.extend(leb(body.len()));
    out.extend(body);
}
fn module(expr: &[u8], params: usize, locals: &[ValType], metered: bool) -> Vec<u8> {
    multi_module(&[expr.to_vec()], &[params], &[locals.to_vec()], metered)
}
fn multi_module(
    exprs: &[Vec<u8>],
    params: &[usize],
    locals: &[Vec<ValType>],
    metered: bool,
) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    let mut types = leb(params.len());
    for &p in params {
        types.push(0x60);
        types.extend(leb(p));
        types.extend(vec![0x7f; p]);
        types.extend([1, 0x7f]);
    }
    section(1, types, &mut out);
    let mut functions = leb(exprs.len());
    for i in 0..exprs.len() {
        functions.extend(leb(i));
    }
    section(3, functions, &mut out);
    section(5, vec![1, 0, 1], &mut out);
    if metered {
        section(
            6,
            vec![2, 0x7e, 1, 0x42, 0, 0x0b, 0x7f, 1, 0x41, 0, 0x0b],
            &mut out,
        );
    }
    let mut exports = vec![if metered { 4 } else { 2 }];
    let names = if metered {
        vec![("run", 0, 0), ("mem", 2, 0), ("fuel", 3, 0), ("flag", 3, 1)]
    } else {
        vec![("run", 0, 0), ("mem", 2, 0)]
    };
    for (name, kind, index) in names {
        exports.extend(leb(name.len()));
        exports.extend(name.as_bytes());
        exports.extend([kind, index]);
    }
    section(7, exports, &mut out);
    let mut code = leb(exprs.len());
    for (expr, locals) in exprs.iter().zip(locals) {
        let mut body = leb(locals.len());
        for local in locals {
            body.extend([
                1,
                match local {
                    ValType::I32 => 0x7f,
                    ValType::I64 => 0x7e,
                    ValType::V128 => 0x7b,
                    _ => panic!("test local"),
                },
            ]);
        }
        body.extend(expr);
        code.extend(leb(body.len()));
        code.extend(body);
    }
    section(10, code, &mut out);
    out
}

fn context(params: usize) -> Context {
    Context {
        types: vec![FuncSig::new(vec![ValType::I32; params], vec![ValType::I32])],
        functions: vec![0],
        memory_count: 1,
        ..Default::default()
    }
}
fn native(
    expr: &[u8],
    params: usize,
    locals: &[ValType],
    cases: &[(u64, Vec<u32>)],
) -> Vec<String> {
    let plan = FuelPlan::compile(
        expr,
        &context(params),
        &FuncSig::new(vec![ValType::I32; params], vec![ValType::I32]),
        locals,
    )
    .unwrap();
    let NativeBody {
        expression,
        extra_locals,
        ..
    } = plan.instrument_native().unwrap();
    let mut all = locals.to_vec();
    all.extend(extra_locals);
    let wasm = module(&expression, params, &all, true);
    run_native_wasm(&wasm, cases)
}
fn run_native_wasm(wasm: &[u8], cases: &[(u64, Vec<u32>)]) -> Vec<String> {
    let mut input = wasm.iter().map(|b| format!("{b:02x}")).collect::<String>();
    for (fuel, args) in cases {
        input.push_str(&format!("\n{fuel}"));
        for arg in args {
            input.push_str(&format!(" {arg}"));
        }
    }
    input.push('\n');
    // Independent native WebAssembly engine and the existing fuel model emitter.
    let mut child = Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            include_str!("../../fcmp_fuel_model/tests/native.mjs"),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect()
}
struct Machine {
    memory: Vec<u8>,
    functions: Vec<std::rc::Rc<MeteredFunction>>,
}
impl Machine {
    fn new() -> Self {
        Self {
            memory: (0..65536).map(|i| (i * 13 + 7) as u8).collect(),
            functions: Vec::new(),
        }
    }
}
fn i32v(value: &WasmVal) -> u32 {
    if let WasmVal::I32(v) = value {
        *v
    } else {
        panic!("test backend expected i32")
    }
}
impl Backend for Machine {
    type Value = WasmVal;
    fn value_type(&self, v: &WasmVal) -> ValType {
        v.val_type()
    }
    fn zero(&self, t: ValType) -> Result<WasmVal, CompileError> {
        Ok(match t {
            ValType::I32 => WasmVal::I32(0),
            ValType::I64 => WasmVal::I64(0),
            _ => {
                return Err(CompileError::TranslationValidationFailure(
                    "fixture zero".into(),
                ))
            }
        })
    }
    fn i32(&self, v: &WasmVal) -> Result<u32, CompileError> {
        if let WasmVal::I32(v) = v {
            Ok(*v)
        } else {
            Err(CompileError::TranslationValidationFailure(
                "fixture i32".into(),
            ))
        }
    }
    fn operation(
        &mut self,
        op: &Opcode,
        args: &[WasmVal],
        fuel: &mut Fuel,
    ) -> Result<Vec<WasmVal>, OperationError> {
        let Opcode::Scalar(i) = op else {
            return Err(OperationError::Compile(
                CompileError::TranslationValidationFailure(
                    "fixture SIMD execution unsupported".into(),
                ),
            ));
        };
        if let (0x10, Immediate::Index(index)) = (i.opcode, &i.immediate) {
            let function = self
                .functions
                .get(*index as usize)
                .cloned()
                .ok_or_else(|| {
                    OperationError::Compile(CompileError::UnknownIndex {
                        kind: "function",
                        index: *index,
                    })
                })?;
            return match function
                .execute_with_fuel(self, args, fuel)
                .map_err(OperationError::Compile)?
            {
                Outcome::Values { results, .. } => Ok(results),
                Outcome::Trapped { reason, .. } => Err(OperationError::Trap(reason)),
            };
        }
        let u: Vec<_> = args.iter().map(i32v).collect();
        let trap = |t| Err(OperationError::Trap(t));
        let result = match (i.opcode, &i.immediate) {
            (0x41, Immediate::Bits32(v)) => Some(*v),
            (0x1a, _) => None,
            (0x45, _) => Some(u32::from(u[0] == 0)),
            (0x46, _) => Some(u32::from(u[0] == u[1])),
            (0x6a, _) => Some(u[0].wrapping_add(u[1])),
            (0x6b, _) => Some(u[0].wrapping_sub(u[1])),
            (0x6c, _) => Some(u[0].wrapping_mul(u[1])),
            (0x71, _) => Some(u[0] & u[1]),
            (0x72, _) => Some(u[0] | u[1]),
            (0x73, _) => Some(u[0] ^ u[1]),
            (0x6e, _) => {
                if u[1] == 0 {
                    return trap(TrapReason::IntegerDivideByZero);
                }
                Some(u[0] / u[1])
            }
            (0x2d, Immediate::Mem(m)) => {
                let address = u64::from(u[0]) + u64::from(m.offset);
                let Some(&b) = self.memory.get(address as usize) else {
                    return trap(TrapReason::OutOfBoundsMemoryAccess);
                };
                Some(u32::from(b))
            }
            (0x3a, Immediate::Mem(m)) => {
                let address = u64::from(u[0]) + u64::from(m.offset);
                let Some(b) = self.memory.get_mut(address as usize) else {
                    return trap(TrapReason::OutOfBoundsMemoryAccess);
                };
                *b = u[1] as u8;
                None
            }
            (0xfc, _) if i.subopcode == Some(11) => {
                let end = u64::from(u[0]) + u64::from(u[2]);
                if end > self.memory.len() as u64 {
                    return trap(TrapReason::OutOfBoundsMemoryAccess);
                }
                self.memory[u[0] as usize..end as usize].fill(u[1] as u8);
                None
            }
            (0xfc, _) if i.subopcode == Some(10) => {
                let end = u64::from(u[0]) + u64::from(u[2]);
                let source_end = u64::from(u[1]) + u64::from(u[2]);
                if end > self.memory.len() as u64 || source_end > self.memory.len() as u64 {
                    return trap(TrapReason::OutOfBoundsMemoryAccess);
                }
                self.memory
                    .copy_within(u[1] as usize..source_end as usize, u[0] as usize);
                None
            }
            (0x00, _) => return trap(TrapReason::UnreachableExecuted),
            _ => {
                return Err(OperationError::Compile(
                    CompileError::TranslationValidationFailure(format!(
                        "unhandled fixture opcode {i:?}"
                    )),
                ))
            }
        };
        Ok(result.map(|v| vec![WasmVal::I32(v)]).unwrap_or_default())
    }
}
fn record(out: ExecutionOutcome, memory: &[u8]) -> String {
    record_digest(out, fnv1a64(memory))
}
fn record_digest(out: ExecutionOutcome, digest: u64) -> String {
    let (value, fuel) = match out {
        ExecutionOutcome::Values {
            results,
            remaining_fuel,
        } => (format!("v{}", i32v(&results[0])), remaining_fuel),
        ExecutionOutcome::Trapped {
            reason,
            remaining_fuel,
        } => (
            (match reason {
                TrapReason::FuelExhausted => "fuel",
                TrapReason::IntegerDivideByZero => "div",
                TrapReason::OutOfBoundsMemoryAccess => "oob",
                TrapReason::UnreachableExecuted => "unreachable",
                _ => panic!("fixture trap"),
            })
            .into(),
            remaining_fuel,
        ),
    };
    format!("{value} {fuel} {digest:016x}")
}
fn compare_lowered(
    bytes: &[u8],
    contexts: &[Context],
    cases: &[(u64, Vec<u32>)],
    expected: &[String],
) {
    let mut module = CompilerModule::compile(bytes, contexts).unwrap();
    let image = Machine::new().memory;
    eprintln!(
        "{} V8 trajectories on each of two lowered SSA variants",
        cases.len()
    );
    for opt in [false, true] {
        if opt {
            module.optimize_constants();
        }
        let exe = module.executable().unwrap();
        for ((fuel, args), want) in cases.iter().zip(expected) {
            let (state, _) = exe
                .instantiate(fcmp_ir_interp::Linker::default(), 0)
                .unwrap();
            let mut state = state.unwrap();
            state.memory.as_mut().unwrap().write(0, 0, &image).unwrap();
            let args: Vec<_> = args.iter().copied().map(WasmVal::I32).collect();
            let actual = exe.invoke(&mut state, 0, &args, *fuel).unwrap();
            assert_eq!(
                record_digest(actual, state.memory.as_ref().unwrap().fnv1a64()),
                *want,
                "lowered SSA, optimized={opt}, fuel={fuel}, args={args:?}"
            );
        }
    }
}
fn compare(
    expr: &[u8],
    params: usize,
    locals: &[ValType],
    cases: &[(u64, Vec<u32>)],
    must_optimize: bool,
) {
    let expected = native(expr, params, locals, cases);
    let wasm = module(expr, params, locals, false);
    compare_lowered(&wasm, &[context(params)], cases, &expected);
    let mut functions = instrument_module(&wasm, &[context(params)]).unwrap();
    let mut function = functions.pop().unwrap();
    let charges: Vec<_> = function
        .blocks()
        .iter()
        .flat_map(|b| b.steps().iter().map(|s| (s.source_offset, s.charge())))
        .collect();
    for optimized in [false, true] {
        if optimized {
            let before = function.operation_count();
            let changed = function.optimize_constants();
            if must_optimize {
                assert!(changed > 0 && function.operation_count() < before);
            }
            let after: Vec<_> = function
                .blocks()
                .iter()
                .flat_map(|b| b.steps().iter().map(|s| (s.source_offset, s.charge())))
                .collect();
            assert_eq!(charges, after, "optimization moved source fuel events");
        }
        for ((fuel, args), expected) in cases.iter().zip(&expected) {
            let mut machine = Machine::new();
            let args: Vec<_> = args.iter().map(|&a| WasmVal::I32(a)).collect();
            let outcome = function.execute(&mut machine, &args, *fuel).unwrap().into();
            assert_eq!(
                record(outcome, &machine.memory),
                *expected,
                "optimized={optimized}, fuel={fuel}, args={args:?}"
            );
        }
    }
}
#[test]
fn native_effect_order_and_constant_elimination() {
    let expr = [
        0x41, 0, 0x41, 7, 0x41, 9, 0x6a, 0x3a, 0, 0, 0x41, 13, 0x41, 3, 0x6c, 0x1a, 0x41, 0, 0x2d,
        0, 0, 0x0b,
    ];
    compare(
        &expr,
        0,
        &[],
        &(0..=20).map(|f| (f, vec![])).collect::<Vec<_>>(),
        true,
    );
    // An unused trapping division cannot be optimized away.
    let division = [0x41, 7, 0x20, 0, 0x6e, 0x1a, 0x41, 42, 0x0b];
    let cases = (0..=10)
        .flat_map(|f| [0, 1, 2].map(move |x| (f, vec![x])))
        .collect::<Vec<_>>();
    compare(&division, 1, &[], &cases, false);
}
#[test]
fn native_loop_reentry_phi_arguments_and_skipped_branch() {
    let loop_body = [
        0x41, 0, 0x21, 1, 0x02, 0x40, 0x03, 0x40, 0x20, 0, 0x45, 0x0d, 1, 0x41, 0, 0x20, 0, 0x3a,
        0, 0, 0x20, 1, 0x20, 0, 0x6a, 0x21, 1, 0x20, 0, 0x41, 1, 0x6b, 0x21, 0, 0x0c, 0, 0x0b,
        0x0b, 0x20, 1, 0x0b,
    ];
    let cases = (0..90)
        .flat_map(|fuel| [0, 1, 4, 7].map(move |n| (fuel, vec![n])))
        .collect::<Vec<_>>();
    compare(&loop_body, 1, &[ValType::I32], &cases, false);
    let conditional = [
        0x20, 0, 0x04, 0x7f, 0x41, 5, 0x41, 7, 0x6a, 0x05, 0x41, 9, 0x0b, 0x0b,
    ];
    let cases = (0..12)
        .flat_map(|f| [0, 1].map(move |n| (f, vec![n])))
        .collect::<Vec<_>>();
    compare(&conditional, 1, &[], &cases, true);
}
#[test]
fn native_bulk_unsigned_lengths_and_exact_trap_parity() {
    let fill = [
        0x20, 0, 0x20, 1, 0x20, 2, 0xfc, 11, 0, 0x41, 0, 0x2d, 0, 0, 0x0b,
    ];
    let copy = [
        0x20, 0, 0x20, 1, 0x20, 2, 0xfc, 10, 0, 0, 0x41, 0, 0x2d, 0, 0, 0x0b,
    ];
    let mut cases = Vec::new();
    let mut rng = SplitMix64::new(0xa14fa4a937dae77b);
    for &n in &[0, 1, 63, 64, 65, 128, u32::MAX] {
        for &fuel in &[0, 2, 3, 4, 5, 6, 20, u64::MAX] {
            cases.push((fuel, vec![0, (rng.next_u64() % 32) as u32, n]));
            cases.push((fuel, vec![65535, 0, n]));
        }
    }
    compare(&fill, 3, &[], &cases, false);
    compare(&copy, 3, &[], &cases, false);
}
#[test]
fn validated_simd_and_malformed_modules_return_errors() {
    let mut expr = vec![0xfd, 12];
    expr.extend([0; 16]);
    expr.extend([0xfd, 27, 0, 0x0b]);
    assert!(instrument_module(&module(&expr, 0, &[], false), &[context(0)]).is_ok());
    let mut bad_lane = expr.clone();
    let n = bad_lane.len();
    bad_lane[n - 2] = 4;
    assert!(instrument_module(&module(&bad_lane, 0, &[], false), &[context(0)]).is_err());
    for bytes in [
        vec![],
        b"not wasm".to_vec(),
        module(&[0x41, 0], 0, &[], false),
        module(&[0x20, 9, 0x0b], 0, &[], false),
        module(&[0x43, 0, 0, 0, 0, 0x41, 1, 0x6a, 0x0b], 0, &[], false),
        module(
            &[0x41, 0x80, 0x80, 0x80, 0x80, 0x80, 0, 0x0b],
            0,
            &[],
            false,
        ),
    ] {
        let result = std::panic::catch_unwind(|| instrument_module(&bytes, &[context(0)]));
        assert!(result.is_ok());
        assert!(result.unwrap().is_err());
    }
}

#[test]
fn native_calls_share_one_fuel_counter_and_preserve_callee_effects() {
    let bodies = vec![
        vec![0x20, 0, 0x41, 3, 0x6a, 0x10, 1, 0x0b],
        vec![0x41, 0, 0x20, 0, 0x3a, 0, 0, 0x41, 12, 0x20, 0, 0x6e, 0x0b],
    ];
    let ctx = Context {
        types: vec![FuncSig::new(vec![ValType::I32], vec![ValType::I32]); 2],
        functions: vec![0, 1],
        memory_count: 1,
        ..Default::default()
    };
    let native: Vec<_> = bodies
        .iter()
        .enumerate()
        .map(|(i, b)| {
            FuelPlan::compile(b, &ctx, &ctx.types[i], &[])
                .unwrap()
                .instrument_native()
                .unwrap()
        })
        .collect();
    let native_bodies: Vec<_> = native.iter().map(|b| b.expression.clone()).collect();
    let native_locals: Vec<_> = native.iter().map(|b| b.extra_locals.clone()).collect();
    let reference_wasm = multi_module(&native_bodies, &[1, 1], &native_locals, true);
    let cases: Vec<_> = (0..=24)
        .flat_map(|f| [0, 1, 7, u32::MAX - 2].map(move |x| (f, vec![x])))
        .collect();
    let expected = run_native_wasm(&reference_wasm, &cases);
    let original = multi_module(&bodies, &[1, 1], &[vec![], vec![]], false);
    compare_lowered(&original, &[ctx.clone(), ctx.clone()], &cases, &expected);
    for optimized in [false, true] {
        let mut functions = instrument_module(&original, &[ctx.clone(), ctx.clone()]).unwrap();
        if optimized {
            for f in &mut functions {
                f.optimize_constants();
            }
        }
        let functions: Vec<_> = functions.into_iter().map(std::rc::Rc::new).collect();
        for ((fuel, args), expected) in cases.iter().zip(&expected) {
            let mut machine = Machine::new();
            machine.functions = functions.clone();
            let entry = functions[0].clone();
            let outcome = entry
                .execute(&mut machine, &[WasmVal::I32(args[0])], *fuel)
                .unwrap()
                .into();
            assert_eq!(
                record(outcome, &machine.memory),
                *expected,
                "nested call, fuel={fuel}, arg={}",
                args[0]
            );
        }
    }
}
