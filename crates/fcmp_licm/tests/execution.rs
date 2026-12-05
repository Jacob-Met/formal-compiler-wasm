use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_ir_interp::Program;
use fcmp_licm::{compile, optimize};
use fcmp_ssa_ir::{from_wasm, verify, Effect, Opcode, Terminator};
fn leb(mut n: usize) -> Vec<u8> {
    let mut out = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return out;
        }
    }
}
fn module(expr: &[u8]) -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    let mut section = |id, b: &[u8]| {
        w.push(id);
        w.extend(leb(b.len()));
        w.extend(b);
    };
    section(1, &[1, 0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f]);
    section(3, &[1, 0]);
    section(5, &[1, 0, 1]);
    let mut body = vec![1, 3, 0x7f];
    body.extend(expr);
    let mut code = vec![1];
    code.extend(leb(body.len()));
    code.extend(body);
    section(10, &code);
    w
}
fn fixture() -> Vec<u8> {
    module(&[
        0x02, 0x40, 0x03, 0x40, // Variant add must still execute on every iteration.
        0x20, 0, 0x41, 2, 0x6a, 0x21, 6,
        // Invariant chain involving a forwarded loop formal and constants.
        0x20, 1, 0x41, 7, 0x6a, 0x41, 3, 0x6c, 0x21, 5, 0x20, 0, 0x45, 0x0d, 1,
        // This division/store must never execute on a zero-trip body.
        0x20, 4, 0x20, 5, 0x20, 2, 0x6d, 0x6a, 0x20, 6, 0x6a, 0x21, 4, 0x20, 3, 0x20, 4, 0x36, 2, 0,
        0x20, 0, 0x41, 1, 0x6b, 0x21, 0, 0x0c, 0, 0x0b, 0x0b, 0x20, 4, 0x0b,
    ])
}
fn execute(p: &Program<'_>, a: [u32; 4], fuel: u64) -> (ExecutionOutcome, u64) {
    let (mut state, _) = p.instantiate(100).unwrap();
    let s = state.as_mut().unwrap();
    let result = p.invoke(s, 0, &a.map(WasmVal::I32), fuel).unwrap();
    (result, s.memory.as_ref().unwrap().fnv1a64())
}
#[test]
fn real_preheader_reuses_values_and_preserves_mixed_variant_prefix() {
    let f = from_wasm(&fixture()).unwrap().remove(0);
    let out = optimize(&f).unwrap();
    verify(&out.function).unwrap();
    assert_eq!(out.changes.len(), 1);
    let c = &out.changes[0];
    let first = &out.function.blocks[c.preheader.0];
    let again = &out.function.blocks[c.backedge_prefix.0];
    assert_eq!(
        first
            .instructions
            .iter()
            .map(|i| i.offset)
            .collect::<Vec<_>>(),
        again
            .instructions
            .iter()
            .map(|i| i.offset)
            .collect::<Vec<_>>()
    );
    let ops: Vec<_> = c
        .hoisted
        .iter()
        .map(|h| {
            let a = first
                .instructions
                .iter()
                .find(|x| x.id == h.preheader_inst)
                .unwrap();
            let b = again
                .instructions
                .iter()
                .find(|x| x.id == h.original)
                .unwrap();
            assert_eq!((a.offset, b.offset), (h.source_offset, h.source_offset));
            assert!(b.operation.is_none() && b.args.is_empty() && b.results.is_empty());
            let op = f.operation(a.operation.unwrap()).unwrap();
            assert!(op.effects().contains(Effect::Pure));
            let Opcode::Scalar(i) = op.opcode() else {
                panic!()
            };
            i.opcode
        })
        .collect();
    assert!(ops.contains(&0x6c) && ops.contains(&0x6a));
    assert!(again.instructions.iter().any(|i| i.operation.is_some()));
    assert!(matches!(&first.terminator,Terminator::Jump(e) if e.block==c.header));
    assert!(matches!(&again.terminator,Terminator::Jump(e) if e.block==c.header));
    println!(
        "{} computations hoisted; {} source charges preserved per header visit",
        ops.len(),
        first.instructions.len()
    );
}
#[test]
fn conditional_traps_fuel_boundaries_and_native_memory_match() {
    let bytes = fixture();
    let base = Program::compile(&bytes).unwrap();
    let (opt, changes) = compile(&bytes).unwrap();
    assert!(!changes.is_empty());
    let mut rng = SplitMix64::new(811239);
    let mut count = 0;
    for fuel in 0..120 {
        for n in [0, 1, 3] {
            let a = [n, 4, 2, 4];
            assert_eq!(execute(&opt, a, fuel), execute(&base, a, fuel));
            count += 1;
        }
    }
    for i in 0..240 {
        let n = (rng.next_u64() % 13) as u32;
        let seed = rng.next_u64() as u32;
        let den = if i % 5 == 0 {
            0
        } else {
            (rng.next_u64() % 11 + 1) as u32
        };
        let addr = if i % 7 == 0 {
            65534
        } else {
            (rng.next_u64() % 64) as u32
        };
        let fuel = if i % 3 == 0 {
            1000
        } else {
            rng.next_u64() % 120
        };
        let a = [n, seed, den, addr];
        assert_eq!(execute(&opt, a, fuel), execute(&base, a, fuel));
        count += 1;
    }
    let zero = execute(&opt, [0, 9, 0, 65535], 1000);
    assert!(
        matches!(zero.0,ExecutionOutcome::Values{ref results,..}if results==&[WasmVal::I32(0)])
    );
    let positive = execute(&opt, [2, 9, 0, 4], 1000);
    assert!(matches!(
        positive.0,
        ExecutionOutcome::Trapped {
            reason: TrapReason::IntegerDivideByZero,
            ..
        }
    ));
    let good = execute(&opt, [3, 4, 1, 4], 1000);
    assert!(
        matches!(good.0,ExecutionOutcome::Values{ref results,..}if results==&[WasmVal::I32(111)])
    );
    assert_ne!(good.1, zero.1);
    println!("{count} exact fuel/outcome/digest pairs");
}
#[test]
fn dropping_one_recurring_source_charge_changes_real_fuel() {
    let bytes = fixture();
    let original = Program::compile(&bytes).unwrap();
    let (mut opt, c) = compile(&bytes).unwrap();
    let b = c[0].backedge_prefix.0;
    let at = opt.functions[0].blocks[b]
        .steps
        .iter()
        .position(|s| s.op.is_none())
        .unwrap();
    opt.functions[0].blocks[b].steps.remove(at);
    let a = [3, 5, 2, 0];
    let got = execute(&opt, a, 200);
    let want = execute(&original, a, 200);
    assert_ne!(got.0, want.0);
    assert_eq!(got.1, want.1);
}
#[test]
fn malformed_input_and_bad_edges_return_errors() {
    let mut rng = SplitMix64::new(9347);
    let bytes = fixture();
    for i in 0..bytes.len() {
        let mut b = bytes.clone();
        b.truncate(i);
        let _ = compile(&b);
    }
    for _ in 0..128 {
        let mut b = bytes.clone();
        let j = rng.next_u64() as usize % b.len();
        b[j] ^= 1 << (rng.next_u64() % 8);
        let _ = compile(&b);
    }
    assert!(compile(b"not a Wasm module").is_err());
    let mut bad = from_wasm(&bytes).unwrap().remove(0);
    bad.entry = fcmp_ssa_ir::BlockId(usize::MAX);
    assert!(optimize(&bad).is_err());
}

#[test]
fn straight_line_body_block_and_multiple_external_entries() {
    use fcmp_ssa_ir::{Block, BlockId, JumpTarget};
    let bytes = fixture();
    let mut f = from_wasm(&bytes).unwrap().remove(0);
    let base = optimize(&f).unwrap();
    let h = base.changes[0].header.0;
    // Split a genuine loop header ahead of its invariant multiply, making the
    // multiply a non-header operation with a single unconditional predecessor.
    let n = BlockId(f.blocks.len());
    let term = std::mem::replace(
        &mut f.blocks[h].terminator,
        Terminator::Jump(JumpTarget {
            block: n,
            args: vec![],
        }),
    );
    let instructions = f.blocks[h].instructions.split_off(2);
    f.blocks.push(Block {
        params: vec![],
        instructions,
        terminator: term,
    });
    // Find the actual external edge that the baseline pass routed to the
    // preheader. Split this edge into two independent entries with identical
    // original branch arguments, including the loop locals.
    let ext = base
        .function
        .blocks
        .iter()
        .position(
            |b| matches!(&b.terminator,Terminator::Jump(e) if e.block==base.changes[0].preheader),
        )
        .unwrap();
    let Terminator::Jump(original_edge) = f.blocks[ext].terminator.clone() else {
        panic!()
    };
    let appended = BlockId(f.blocks.len());
    f.blocks[ext].terminator = Terminator::If {
        condition: f.arguments[0].0,
        taken: original_edge.clone(),
        otherwise: JumpTarget {
            block: appended,
            args: vec![],
        },
    };
    f.blocks.push(Block {
        params: vec![],
        instructions: vec![],
        terminator: Terminator::Jump(original_edge),
    });
    let original = verify(&f).unwrap().lower();
    let out = optimize(&f).unwrap();
    let change = &out.changes[0];
    let pre = &out.function.blocks[change.preheader.0];
    assert!(pre
        .instructions
        .iter()
        .filter_map(|i| i.operation)
        .any(|i| matches!(f.operation(i).unwrap().opcode(),Opcode::Scalar(s) if s.opcode==0x6c)));
    let mut a = Program::compile(&bytes).unwrap();
    a.functions[0] = original;
    let mut b = Program::compile(&bytes).unwrap();
    b.functions[0] = verify(&out.function).unwrap().lower();
    for n in [0, 1, 5] {
        for fuel in [0, 12, 33, 67, 110, 1000] {
            assert_eq!(
                execute(&a, [n, 5, 1, 8], fuel),
                execute(&b, [n, 5, 1, 8], fuel)
            );
        }
    }
}

#[test]
fn changed_carried_formal_prevents_hoisting_its_dependency_chain() {
    // Use an actual varying seed rather than the unchanged loop-carried local
    // in the primary fixture. The multiply must remain on the recurring path.
    let bytes = module(&[
        0x03, 0x40, 0x20, 1, 0x41, 3, 0x6c, 0x21, 4, 0x20, 1, 0x41, 1, 0x6a, 0x21, 1, 0x20, 0,
        0x41, 1, 0x6b, 0x22, 0, 0x0d, 0, 0x0b, 0x20, 4, 0x0b,
    ]);
    let f = from_wasm(&bytes).unwrap().remove(0);
    let o = optimize(&f).unwrap();
    assert_eq!(o.changes.len(), 1);
    let c = &o.changes[0];
    assert!(c.hoisted.iter().all(|h|{
  let src=f.blocks[c.header.0].instructions.iter().find(|i|i.id==h.original).unwrap();
  !matches!(f.operation(src.operation.unwrap()).unwrap().opcode(),Opcode::Scalar(s) if s.opcode==0x6c)
 }));
    let p = Program::compile(&bytes).unwrap();
    let (q, _) = compile(&bytes).unwrap();
    for n in 1..8 {
        let got = execute(&q, [n, 6, 0, 0], 1000);
        assert_eq!(got, execute(&p, [n, 6, 0, 0], 1000));
        assert!(
            matches!(got.0,ExecutionOutcome::Values{ref results,..}if results==&[WasmVal::I32(3*(6+n-1))])
        );
    }
}
