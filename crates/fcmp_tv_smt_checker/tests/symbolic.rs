use fcmp_tv_smt_checker::*;
fn con(dst: Reg, width: Width, bits: u64) -> Inst {
    Inst::Const { dst, width, bits }
}
fn bin(dst: Reg, op: Binary, a: Reg, b: Reg) -> Inst {
    Inst::Binary { dst, op, a, b }
}
fn proved(c: &Contract, a: &Block, b: &Block) {
    let v = check(c, a, b, Limits::default()).unwrap();
    assert!(v.is_proved(), "{v:?}");
}
fn difference(c: &Contract, a: &Block, b: &Block) -> Counterexample {
    match check(c, a, b, Limits::default()).unwrap() {
        Verdict::Different { counterexample, .. } => counterexample,
        v => panic!("expected countermodel: {v:?}"),
    }
}
#[test]
fn universal_integer_identities_and_signed_strength_reduction() {
    for width in [Width::I32, Width::I64] {
        let c = Contract {
            inputs: vec![width, width],
            ..Contract::default()
        };
        let a = Block {
            instructions: vec![bin(2, Binary::Add, 0, 1), bin(3, Binary::Sub, 2, 1)],
            outputs: vec![3],
        };
        let b = Block {
            instructions: vec![],
            outputs: vec![0],
        };
        proved(&c, &a, &b);
        let c = Contract {
            inputs: vec![width],
            ..Contract::default()
        };
        let a = Block {
            instructions: vec![con(1, width, 8), bin(2, Binary::DivS, 0, 1)],
            outputs: vec![2],
        };
        let b = Block {
            instructions: vec![
                con(1, width, width.bits() as u64 - 1),
                bin(2, Binary::ShrS, 0, 1),
                con(3, width, 7),
                bin(4, Binary::And, 2, 3),
                bin(5, Binary::Add, 0, 4),
                con(6, width, 3),
                bin(7, Binary::ShrS, 5, 6),
            ],
            outputs: vec![7],
        };
        proved(&c, &a, &b);
    }
}
#[test]
fn signed_overflow_and_fuel_are_observable() {
    let width = Width::I64;
    let c = Contract {
        inputs: vec![width],
        ..Contract::default()
    };
    let a = Block {
        instructions: vec![con(1, width, u64::MAX), bin(2, Binary::DivS, 0, 1)],
        outputs: vec![2],
    };
    let b = Block {
        instructions: vec![con(1, width, 0), bin(2, Binary::Sub, 1, 0)],
        outputs: vec![2],
    };
    let witness = difference(&c, &a, &b);
    assert_eq!(witness.inputs, [1u64 << 63]);
    assert_eq!(
        witness.before.trap,
        Some(TrapReason::IntegerConversionOverflow)
    );
    assert_eq!(witness.after.trap, None);
    let a = Block {
        instructions: vec![con(1, width, 3), Inst::Charge { cost: 1 }],
        outputs: vec![0],
    };
    let b = Block {
        instructions: vec![con(1, width, 2), Inst::Charge { cost: 1 }],
        outputs: vec![0],
    };
    let witness = difference(&c, &a, &b);
    assert!(
        witness.before.trap != witness.after.trap
            || witness.before.remaining_fuel != witness.after.remaining_fuel
    );
}
fn load(dst: Reg, address: Reg, bytes: u8, checked: bool) -> Inst {
    Inst::Load {
        dst,
        width: Width::I32,
        bytes,
        signed: false,
        address,
        offset: 0,
        checked,
    }
}
fn store(value: Reg, address: Reg, bytes: u8) -> Inst {
    Inst::Store {
        value,
        bytes,
        address,
        offset: 0,
        checked: true,
    }
}
#[test]
fn array_read_over_write_and_conditional_bounds_checks() {
    let c = Contract {
        inputs: vec![Width::I32, Width::I32],
        memory_bytes: 64,
        ..Contract::default()
    };
    for bytes in [1, 2, 4] {
        let a = Block {
            instructions: vec![store(1, 0, bytes), load(2, 0, bytes, true)],
            outputs: vec![2],
        };
        let mask = if bytes == 4 {
            u32::MAX as u64
        } else {
            (1u64 << (bytes * 8)) - 1
        };
        let b = Block {
            instructions: vec![
                store(1, 0, bytes),
                con(2, Width::I32, mask),
                bin(3, Binary::And, 1, 2),
            ],
            outputs: vec![3],
        };
        proved(&c, &a, &b);
    }
    let a = Block {
        instructions: vec![load(2, 0, 4, true)],
        outputs: vec![2],
    };
    let b = Block {
        instructions: vec![load(2, 0, 4, false)],
        outputs: vec![2],
    };
    let witness = difference(&c, &a, &b);
    assert!(witness.inputs[0] > 60);
    assert_ne!(witness.before.trap, witness.after.trap);
    let mut bounded = c.clone();
    bounded.assumptions.push(Assumption::InputRange {
        index: 0,
        low: 0,
        high: 60,
    });
    proved(&bounded, &a, &b);
}
#[test]
fn partial_overwrites_and_memory_at_traps_return_replayable_counterexamples() {
    let c = Contract {
        inputs: vec![Width::I32, Width::I32],
        memory_bytes: 64,
        ..Contract::default()
    };
    let a = Block {
        instructions: vec![con(2, Width::I32, 0), store(0, 2, 4), store(1, 2, 2)],
        outputs: vec![],
    };
    let b = Block {
        instructions: vec![con(2, Width::I32, 0), store(1, 2, 2)],
        outputs: vec![],
    };
    let witness = difference(&c, &a, &b);
    let address = witness.memory_witness.unwrap() as usize;
    assert!((2..4).contains(&address));
    let mut initial = vec![0u8; 64];
    for &(a, v) in &witness.initial_memory {
        if a < 64 {
            initial[a as usize] = v;
        }
    }
    let mut before = initial.clone();
    let mut after = initial;
    before[..4].copy_from_slice(&(witness.inputs[0] as u32).to_le_bytes());
    before[..2].copy_from_slice(&(witness.inputs[1] as u16).to_le_bytes());
    after[..2].copy_from_slice(&(witness.inputs[1] as u16).to_le_bytes());
    assert_eq!(Some(before[address]), witness.before.witness_byte);
    assert_eq!(Some(after[address]), witness.after.witness_byte);
    assert_ne!(fcmp_abi::fnv1a64(&before), fcmp_abi::fnv1a64(&after));
    let a = Block {
        instructions: vec![
            con(2, Width::I32, 0),
            con(3, Width::I32, 9),
            store(3, 2, 4),
            Inst::Trap(TrapReason::IntegerDivideByZero),
        ],
        outputs: vec![],
    };
    let b = Block {
        instructions: vec![Inst::Trap(TrapReason::IntegerDivideByZero)],
        outputs: vec![],
    };
    let witness = difference(&c, &a, &b);
    assert_eq!(witness.before.trap, witness.after.trap);
    assert_ne!(witness.before.witness_byte, witness.after.witness_byte);
}
#[test]
fn initial_memory_is_one_array_and_address_addition_does_not_wrap() {
    let c = Contract {
        inputs: vec![Width::I32, Width::I32],
        memory_bytes: 64,
        assumptions: vec![
            Assumption::InputRange {
                index: 0,
                low: 0,
                high: 63,
            },
            Assumption::InputRange {
                index: 1,
                low: 0,
                high: 63,
            },
        ],
        ..Contract::default()
    };
    let a = Block {
        instructions: vec![
            load(2, 0, 1, true),
            load(3, 1, 1, true),
            bin(4, Binary::Eq, 0, 1),
            Inst::Select {
                dst: 5,
                condition: 4,
                yes: 2,
                no: 3,
            },
        ],
        outputs: vec![5],
    };
    let b = Block {
        instructions: vec![load(2, 1, 1, true)],
        outputs: vec![2],
    };
    proved(&c, &a, &b);
    let c = Contract {
        inputs: vec![Width::I32],
        memory_bytes: 64,
        ..Contract::default()
    };
    let a = Block {
        instructions: vec![Inst::Load {
            dst: 1,
            width: Width::I32,
            bytes: 1,
            signed: false,
            address: 0,
            offset: 1,
            checked: true,
        }],
        outputs: vec![1],
    };
    let b = Block {
        instructions: vec![
            con(1, Width::I32, 1),
            bin(2, Binary::Add, 0, 1),
            load(3, 2, 1, true),
        ],
        outputs: vec![3],
    };
    let witness = difference(&c, &a, &b);
    assert_eq!(witness.inputs, [u32::MAX as u64]);
    assert_eq!(
        witness.before.trap,
        Some(TrapReason::OutOfBoundsMemoryAccess)
    );
    assert_eq!(witness.after.trap, None);
}
#[test]
fn mutable_globals_invalid_ir_and_proof_budgets_fail_closed() {
    let c = Contract {
        inputs: vec![Width::I32],
        globals: vec![Global {
            width: Width::I32,
            mutable: true,
        }],
        ..Contract::default()
    };
    let a = Block {
        instructions: vec![
            Inst::GetGlobal { dst: 1, index: 0 },
            Inst::SetGlobal { index: 0, value: 0 },
            Inst::GetGlobal { dst: 2, index: 0 },
        ],
        outputs: vec![2],
    };
    let b = Block {
        instructions: vec![
            Inst::GetGlobal { dst: 1, index: 0 },
            Inst::SetGlobal { index: 0, value: 0 },
        ],
        outputs: vec![1],
    };
    let witness = difference(&c, &a, &b);
    assert_ne!(witness.inputs[0], witness.globals[0]);
    let v = check(
        &c,
        &a,
        &b,
        Limits {
            nodes: 1,
            ..Limits::default()
        },
    )
    .unwrap();
    assert!(matches!(v, Verdict::Unproved { .. }));
    for invalid in [
        Block {
            instructions: vec![con(0, Width::I32, 1)],
            outputs: vec![0],
        },
        Block {
            instructions: vec![bin(1, Binary::Add, 0, 999)],
            outputs: vec![1],
        },
        Block {
            instructions: vec![load(1, 0, 8, true)],
            outputs: vec![1],
        },
    ] {
        let r = std::panic::catch_unwind(|| check(&c, &invalid, &b, Limits::default()));
        assert!(r.is_ok());
        assert!(r.unwrap().is_err());
    }
}
