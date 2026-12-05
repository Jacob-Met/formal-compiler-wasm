use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_cfg_lifter::{lift_module, Block, FuncIr, Terminator};
use fcmp_domtree::{analyze_module, DominatorTree};
// Reuse the workspace interpreter used to qualify the SSA lifter. This oracle
// executes source steps individually, including fuel and committed memory writes.
#[path = "../../fcmp_cfg_lifter/tests/support/mod.rs"]
mod support;
fn module(value: u8) -> Vec<u8> {
    // if cond { store_i32(addr, value); 3 } else { 5 }
    let expr = [
        0x20, 0, 0x04, 0x7f, 0x20, 1, 0x41, value, 0x36, 2, 0, 0x41, 3, 0x05, 0x41, 5, 0x0b, 0x0b,
    ];
    support::module(&[(&[0x7f, 0x7f], &[0x7f])], &[0], &expr)
}
// Layout downstream code in the analysis's RPO. Rewrite actual jump/table
// destinations as a consumer would. A stale block ID changes executable behavior.
fn layout(ir: &mut FuncIr, d: &DominatorTree) {
    let order = d.reverse_postorder();
    assert_eq!(order.len(), ir.blocks.len());
    let mut new_id = vec![usize::MAX; order.len()];
    for (k, &v) in order.iter().enumerate() {
        new_id[v] = k;
    }
    let mut blocks: Vec<Option<Block>> = std::mem::take(&mut ir.blocks)
        .into_iter()
        .map(Some)
        .collect();
    ir.entry = new_id[ir.entry];
    for &v in order {
        let mut b = blocks[v].take().unwrap();
        let remap = |e: &mut fcmp_cfg_lifter::Edge| e.target = new_id[e.target];
        match &mut b.terminator {
            Terminator::Jump(e) => remap(e),
            Terminator::If {
                taken, otherwise, ..
            } => {
                remap(taken);
                remap(otherwise);
            }
            Terminator::Table { arms, default, .. } => {
                for e in arms {
                    remap(e);
                }
                remap(default);
            }
            _ => {}
        }
        ir.blocks.push(b);
    }
}
#[test]
fn executable_layout_preserves_outcome_fuel_and_memory() {
    let bytes = module(17);
    let original = lift_module(&bytes).unwrap().remove(0);
    let (mut laid, tree) = analyze_module(&bytes).unwrap().remove(0);
    assert!(tree.reverse_postorder().len() >= 4);
    layout(&mut laid, &tree);
    support::invariants(&laid);
    let mut rng = SplitMix64::new(0xcc79f);
    let mut saw = [false; 3];
    for i in 0..256 {
        let yes = (rng.next_u64() % 2) as u32;
        let addr = if i % 5 == 0 {
            65535
        } else {
            (rng.next_u64() % 65533) as u32
        };
        let w = [WasmVal::I32(yes), WasmVal::I32(addr)];
        let fuel = if i % 4 == 0 { 100 } else { rng.next_u64() % 14 };
        let mut a = vec![i as u8; 65536];
        let mut b = a.clone();
        let before = fnv1a64(&a);
        let x = support::execute(&original, &w, &mut a, fuel);
        let y = support::execute(&laid, &w, &mut b, fuel);
        assert_eq!(y, x);
        assert_eq!(fnv1a64(&b), fnv1a64(&a));
        assert_eq!(a, b);
        match &y {
            ExecutionOutcome::Values { results, .. } => {
                saw[0] = true;
                assert_eq!(results, &[WasmVal::I32(if yes != 0 { 3 } else { 5 })]);
                if yes != 0 {
                    assert_eq!(&b[addr as usize..addr as usize + 4], &17u32.to_le_bytes());
                } else {
                    assert_eq!(before, fnv1a64(&b));
                }
            }
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                ..
            } => saw[1] = true,
            ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                ..
            } => saw[2] = true,
            other => panic!("unexpected {other:?}"),
        }
    }
    assert_eq!(saw, [true; 3]);
    let mut diff = module(18);
    assert_eq!(bytes.iter().zip(&diff).filter(|(a, b)| a != b).count(), 1);
    let (mut changed, tree) = analyze_module(&diff).unwrap().remove(0);
    layout(&mut changed, &tree);
    let mut a = [0; 32];
    let mut b = a;
    let args = [WasmVal::I32(1), WasmVal::I32(9)];
    assert_eq!(
        support::execute(&original, &args, &mut a, 100),
        support::execute(&changed, &args, &mut b, 100)
    );
    assert_ne!(fnv1a64(&a), fnv1a64(&b));
    // i32.const -> i64.const changes the store operand type using one byte.
    let pos = diff.windows(2).position(|x| x == [0x41, 18]).unwrap();
    diff[pos] = 0x42;
    assert!(analyze_module(&diff).is_err());
}
#[test]
fn malformed_and_dead_polymorphic_bodies() {
    for expr in [
        &[0x41, 0x80][..],
        &[0x0c, 4, 0x0b],
        &[0x05, 0x0b],
        &[0x42, 1, 0x0b],
        &[0x20, 2, 0x0b],
        &[0x41, 1, 0x41, 4, 0x36, 3, 0, 0x41, 2, 0x0b],
        &[0x41, 1, 0x0b, 0x0b],
    ] {
        let b = support::module(&[(&[], &[0x7f])], &[0], expr);
        assert!(analyze_module(&b).is_err(), "{expr:?}");
    }
    let good = module(17);
    for cut in good.len() - 16..good.len() {
        assert!(analyze_module(&good[..cut]).is_err());
    }
    let dead = support::module(&[(&[], &[0x7f])], &[0], &[0x00, 0x6a, 0x0b]);
    assert!(analyze_module(&dead).is_ok());
}
