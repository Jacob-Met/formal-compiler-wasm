use fcmp_abi::{ExecutionOutcome as Outcome, TrapReason as Trap, WasmVal as W};
use fcmp_cfg_lifter::*;
use fcmp_instr_scalar::Immediate;
use std::collections::{HashMap, HashSet};
fn leb(mut n: usize) -> Vec<u8> {
    let mut v = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        v.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return v;
        }
    }
}
pub fn module(types: &[(&[u8], &[u8])], locals: &[u8], expr: &[u8]) -> Vec<u8> {
    let mut wasm = b"\0asm\x01\0\0\0".to_vec();
    let mut section = |id: u8, payload: Vec<u8>| {
        wasm.push(id);
        wasm.extend(leb(payload.len()));
        wasm.extend(payload)
    };
    let mut ts = leb(types.len());
    for (p, r) in types {
        ts.push(0x60);
        ts.extend(leb(p.len()));
        ts.extend_from_slice(p);
        ts.extend(leb(r.len()));
        ts.extend_from_slice(r);
    }
    section(1, ts);
    section(3, vec![1, 0]);
    section(5, vec![1, 0, 1]);
    section(
        7,
        vec![2, 3, b'r', b'u', b'n', 0, 0, 3, b'm', b'e', b'm', 2, 0],
    );
    let mut body = locals.to_vec();
    body.extend_from_slice(expr);
    let mut code = vec![1];
    code.extend(leb(body.len()));
    code.extend(body);
    section(10, code);
    wasm
}
pub fn i32v(w: W) -> u32 {
    match w {
        W::I32(n) => n,
        _ => panic!("expected i32"),
    }
}
pub fn execute(ir: &FuncIr, args: &[W], memory: &mut [u8], mut fuel: u64) -> Outcome {
    let mut regs = vec![None; ir.value_types.len()];
    for (&v, &a) in ir.arguments.iter().zip(args) {
        regs[v] = Some(a)
    }
    for &v in &ir.zeros {
        regs[v] = Some(match ir.value_types[v] {
            fcmp_abi::ValType::I32 => W::I32(0),
            _ => panic!("unhandled fixture local"),
        })
    }
    macro_rules! trap {
        ($reason:expr) => {
            return Outcome::Trapped {
                reason: $reason,
                remaining_fuel: fuel,
            }
        };
    }
    let mut id = ir.entry;
    loop {
        let block = &ir.blocks[id];
        for step in &block.steps {
            if fuel == 0 {
                trap!(Trap::FuelExhausted)
            }
            fuel -= 1;
            let Some(op) = &step.op else { continue };
            let mut vs: Vec<_> = op.inputs.iter().map(|&v| regs[v].unwrap()).collect();
            let Opcode::Scalar(i) = &op.opcode else {
                panic!("unexpected SIMD in execution fixture")
            };
            match (i.opcode, &i.immediate) {
                (0x41, Immediate::Bits32(n)) => vs.push(W::I32(*n)),
                (0x42, Immediate::Bits64(n)) => vs.push(W::I64(*n)),
                (0x1a, _) => {
                    vs.pop().unwrap();
                }
                (0x36, Immediate::Mem(m)) => {
                    let a = u64::from(i32v(vs[0])) + u64::from(m.offset);
                    let val = i32v(vs[1]);
                    if a + 4 > memory.len() as u64 {
                        trap!(Trap::OutOfBoundsMemoryAccess)
                    }
                    memory[a as usize..a as usize + 4].copy_from_slice(&val.to_le_bytes());
                    vs.clear()
                }
                _ => match fcmp_interp_alu::evaluate(i, &mut vs) {
                    Ok(()) => {}
                    Err(fcmp_interp_alu::AluError::Trap(t)) => trap!(t),
                    Err(e) => panic!("{e:?}"),
                },
            }
            assert_eq!(vs.len(), op.outputs.len());
            for (&v, w) in op.outputs.iter().zip(vs) {
                regs[v] = Some(w)
            }
        }
        let e = match &block.terminator {
            Terminator::Trap => trap!(Trap::UnreachableExecuted),
            Terminator::Return(ret) => {
                return Outcome::Values {
                    results: ret.iter().map(|&v| regs[v].unwrap()).collect(),
                    remaining_fuel: fuel,
                }
            }
            Terminator::Jump(e) => e,
            Terminator::If {
                condition,
                taken,
                otherwise,
            } => {
                if i32v(regs[*condition].unwrap()) != 0 {
                    taken
                } else {
                    otherwise
                }
            }
            Terminator::Table {
                selector,
                arms,
                default,
            } => arms
                .get(i32v(regs[*selector].unwrap()) as usize)
                .unwrap_or(default),
        };
        let incoming: Vec<_> = e.arguments.iter().map(|&v| regs[v].unwrap()).collect();
        id = e.target;
        for (&v, w) in ir.blocks[id].parameters.iter().zip(incoming) {
            regs[v] = Some(w)
        }
    }
}
pub fn invariants(ir: &FuncIr) {
    let n = ir.blocks.len();
    let mut pred = vec![HashSet::new(); n];
    let mut defs = HashMap::new();
    for &v in ir.arguments.iter().chain(&ir.zeros) {
        assert!(defs.insert(v, (ir.entry, 0)).is_none())
    }
    for (i, b) in ir.blocks.iter().enumerate() {
        for &v in &b.parameters {
            assert!(defs.insert(v, (i, 0)).is_none())
        }
        for (j, s) in b.steps.iter().enumerate() {
            if let Some(op) = &s.op {
                for &v in &op.outputs {
                    assert!(defs.insert(v, (i, j + 1)).is_none())
                }
            }
        }
        for e in b.terminator.edges() {
            pred[e.target].insert(i);
            let ps = &ir.blocks[e.target].parameters;
            assert_eq!(ps.len(), e.arguments.len());
            for (&a, &p) in e.arguments.iter().zip(ps) {
                assert_eq!(ir.value_types[a], ir.value_types[p])
            }
        }
    }
    let all: HashSet<_> = (0..n).collect();
    let mut dom = vec![all.clone(); n];
    dom[ir.entry] = HashSet::from([ir.entry]);
    loop {
        let mut changed = false;
        for b in 0..n {
            if b == ir.entry {
                continue;
            }
            assert!(!pred[b].is_empty());
            let mut d = all.clone();
            for &p in &pred[b] {
                d.retain(|i| dom[p].contains(i));
            }
            d.insert(b);
            if dom[b] != d {
                changed = true;
                dom[b] = d;
            }
        }
        if !changed {
            break;
        }
    }
    for (b, block) in ir.blocks.iter().enumerate() {
        if pred[b].len() == 1 {
            assert!(
                block.parameters.is_empty(),
                "trivial single-predecessor params"
            )
        }
        let check = |v: &Value, pos| {
            let &(db, dp) = defs.get(v).expect("undefined SSA value");
            assert!(dom[b].contains(&db));
            assert!(db != b || dp <= pos);
        };
        for (j, s) in block.steps.iter().enumerate() {
            if let Some(op) = &s.op {
                for v in &op.inputs {
                    check(v, j)
                }
            }
        }
        for e in block.terminator.edges() {
            for v in &e.arguments {
                check(v, usize::MAX)
            }
        }
        match &block.terminator {
            Terminator::Return(vs) => {
                for v in vs {
                    check(v, usize::MAX)
                }
            }
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => check(condition, usize::MAX),
            _ => {}
        }
    }
}
