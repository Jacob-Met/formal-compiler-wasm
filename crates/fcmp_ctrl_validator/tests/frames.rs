use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, WasmVal};
use fcmp_ctrl_validator::{
    validate_expression, validate_module, Context, ControlPlan, FuncSig, Transfer, ValType::*,
};
use fcmp_instr_scalar::{decode_one, Immediate};

#[test]
fn loop_backedge_carries_its_two_inputs_and_exits_with_one_output() {
    let typ = FuncSig::new(vec![I32, I64], vec![I64]);
    let ctx = Context {
        types: vec![typ],
        ..Context::default()
    };
    let expr = [
        0x41, 5, 0x42, 7, 3, 0, 0x41, 0, 0x0d, 0, 0x21, 0, 0x1a, 0x20, 0, 11, 11,
    ];
    let sig = FuncSig::new(vec![], vec![I64]);
    let p = validate_expression(&expr, &ctx, &sig, &[I64]).unwrap();
    let d = p.destination(4, 1).unwrap();
    assert_eq!((d.pc, d.transfer), (3, Transfer::LoopBack));
    assert_eq!(d.carried, &[I32, I64]);
    assert_ne!(d.carried, p.frames()[1].end_types());
    assert_eq!(p.destination(4, 0).unwrap().pc, 5);
    assert!(p.destination(10, 0).is_err());
}
#[test]
fn implicit_else_preserves_parameters_and_table_compares_full_type_vector() {
    let identity = FuncSig::new(vec![I32, I64], vec![I32, I64]);
    let ctx = Context {
        types: vec![identity.clone()],
        ..Context::default()
    };
    let base = [0x41, 1, 0x42, 2, 0x41, 0, 4, 0, 1, 11, 11];
    let p = validate_expression(
        &base,
        &ctx,
        &FuncSig::new(vec![], identity.results.clone()),
        &[],
    )
    .unwrap();
    let d = p.destination(3, 0).unwrap();
    assert_eq!((d.pc, d.transfer), (6, Transfer::Exit));
    assert_eq!(d.carried, &[I32, I64]);
    let both = [0x41, 1, 0x42, 2, 0x41, 0, 4, 0, 1, 5, 1, 11, 11];
    let p = validate_expression(
        &both,
        &ctx,
        &FuncSig::new(vec![], identity.results.clone()),
        &[],
    )
    .unwrap();
    assert_eq!(p.destination(3, 0).unwrap().transfer, Transfer::EnterElse);
    assert_eq!(p.destination(3, 0).unwrap().pc, 6);
    assert_eq!(p.destination(5, 0).unwrap().pc, 8);
    let sig = FuncSig::new(vec![], vec![I32]);
    let incompatible = [0x41, 1, 4, 0x7f, 0x41, 2, 11, 11];
    assert!(validate_expression(&incompatible, &Context::default(), &sig, &[]).is_err());
    // Equal arity with i64 and i32 labels is not a homogeneous target vector,
    // even when the operand stack is polymorphic.
    let mixed = [2, 0x7f, 2, 0x7e, 0, 14, 1, 0, 1, 11, 0x1a, 0x41, 0, 11, 11];
    assert!(validate_expression(&mixed, &Context::default(), &sig, &[]).is_err());
}

fn leb(mut n: usize) -> Vec<u8> {
    let mut out = vec![];
    loop {
        let low = (n & 127) as u8;
        n >>= 7;
        if n == 0 {
            out.push(low);
            break;
        }
        out.push(low | 128);
    }
    out
}
fn section(module: &mut Vec<u8>, id: u8, body: &[u8]) {
    module.push(id);
    module.extend(leb(body.len()));
    module.extend(body);
}
fn module(expr: &[u8]) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    section(&mut m, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    section(&mut m, 3, &[1, 0]);
    section(&mut m, 5, &[1, 0, 1]);
    let mut f = vec![1, 1, 0x7f];
    f.extend(expr);
    let mut code = vec![1];
    code.extend(leb(f.len()));
    code.extend(f);
    section(&mut m, 10, &code);
    m
}
// Execute the fixture's small scalar vocabulary with production branch
// destinations. Compare it to a direct arithmetic model independent of PCs.
fn run(expr: &[u8], p: &ControlPlan, selector: u32, memory: &mut [u8]) -> ExecutionOutcome {
    let mut ops = vec![];
    let mut bytes = expr;
    while !bytes.is_empty() {
        let (ins, n) = decode_one(bytes).unwrap();
        ops.push(ins);
        bytes = &bytes[n..];
    }
    let mut pc = 0;
    let mut fuel = 64;
    let mut stack = vec![];
    let mut locals = [selector, 0];
    while pc < ops.len() {
        fuel -= 1;
        let i = &ops[pc];
        match (i.opcode, &i.immediate) {
            (0x02 | 0x0b, _) => {}
            (0x41, Immediate::Bits32(v)) => stack.push(*v),
            (0x20, Immediate::Index(j)) => stack.push(locals[*j as usize]),
            (0x21, Immediate::Index(j)) => locals[*j as usize] = stack.pop().unwrap(),
            (0x6a, _) => {
                let b = stack.pop().unwrap();
                let a = stack.pop().unwrap();
                stack.push(a + b);
            }
            (0x3a, Immediate::Mem(arg)) => {
                let v = stack.pop().unwrap();
                let at = stack.pop().unwrap() + arg.offset;
                memory[at as usize] = v as u8;
            }
            (0x0e, _) => {
                let ix = stack.pop().unwrap();
                let d = p.destination(pc, ix).unwrap();
                assert_eq!(d.carried, &[I32]);
                pc = d.pc;
                continue;
            }
            _ => panic!("new fixture opcode"),
        }
        pc += 1;
    }
    ExecutionOutcome::Values {
        results: vec![WasmVal::I32(stack.pop().unwrap())],
        remaining_fuel: fuel,
    }
}
#[test]
fn live_module_branch_destinations_match_results_fuel_and_memory_digest() {
    let expr = [
        2, 0x7f, 2, 0x7f, 0x41, 10, 0x20, 0, 0x0e, 2, 0, 1, 2, 11, 0x41, 1, 0x6a, 11, 0x41, 2,
        0x6a, 0x21, 1, 0x41, 0, 0x20, 1, 0x3a, 0, 4, 0x20, 1, 11,
    ];
    let m = module(&expr);
    let plans = validate_module(&m).unwrap();
    let p = &plans[0].control;
    assert_eq!(plans[0].function_index, 0);
    let mut rng = SplitMix64::new(771);
    for i in 0..64 {
        let selector = if i < 3 { i } else { rng.next_u64() as u32 };
        let (value, steps, store) = match selector {
            0 => (13, 16, true),
            1 => (12, 13, true),
            _ => (10, 5, false),
        };
        let mut actual = vec![0; 65536];
        let mut expected = actual.clone();
        if store {
            expected[4] = value as u8;
        }
        assert_eq!(
            run(&expr, p, selector, &mut actual),
            ExecutionOutcome::Values {
                results: vec![WasmVal::I32(value)],
                remaining_fuel: 64 - steps
            }
        );
        assert_eq!(fnv1a64(&actual), fnv1a64(&expected));
    }
    assert!(validate_module(&m[..m.len() - 1]).is_err());
}
#[test]
fn simd_immediate_control_bytes_are_not_instructions() {
    let mut expr = vec![0xfd, 12];
    expr.extend([0x0e, 5, 11, 2, 3, 4, 0x0c, 1, 0x40, 1, 2, 3, 4, 5, 6, 7]);
    expr.extend([0x1a, 0x41, 9, 11]);
    let plans = validate_module(&module(&expr)).unwrap();
    assert_eq!(plans[0].control.edges().len(), 4);
    assert_eq!(plans[0].control.frames().len(), 1);
}
