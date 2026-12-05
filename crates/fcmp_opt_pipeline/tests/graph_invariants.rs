use fcmp_cfg_lifter::{Block, Edge, FuncIr, Opcode, Operation, Step, Terminator};
use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_opt_pipeline::{verify_graph, Context, FuncSig, ValType};
fn op(code: u8, imm: Immediate, inputs: Vec<usize>, out: usize) -> Step {
    Step {
        offset: 0,
        op: Some(Operation {
            opcode: Opcode::Scalar(Instruction {
                opcode: code,
                subopcode: None,
                immediate: imm,
            }),
            inputs,
            outputs: vec![out],
        }),
    }
}
fn graph() -> (FuncIr, Context) {
    let sig = FuncSig::new(vec![ValType::I32], vec![ValType::I32]);
    let ctx = Context {
        types: vec![sig.clone()],
        functions: vec![0],
        ..Context::default()
    };
    let f = FuncIr {
        function_index: 0,
        signature: sig,
        value_types: vec![ValType::I32; 4],
        arguments: vec![0],
        zeros: vec![],
        entry: 0,
        blocks: vec![
            Block {
                parameters: vec![],
                steps: vec![op(0x41, Immediate::Bits32(7), vec![], 1)],
                terminator: Terminator::If {
                    condition: 0,
                    taken: Edge {
                        target: 1,
                        arguments: vec![],
                    },
                    otherwise: Edge {
                        target: 2,
                        arguments: vec![],
                    },
                },
            },
            Block {
                parameters: vec![],
                steps: vec![op(0x6a, Immediate::None, vec![0, 1], 2)],
                terminator: Terminator::Return(vec![2]),
            },
            Block {
                parameters: vec![],
                steps: vec![op(0x6a, Immediate::None, vec![0, 1], 3)],
                terminator: Terminator::Return(vec![3]),
            },
        ],
    };
    (f, ctx)
}
fn reject(edit: impl FnOnce(&mut FuncIr)) {
    let (mut f, c) = graph();
    edit(&mut f);
    assert!(verify_graph(&f, &c).is_err());
}
#[test]
fn verifier_rejects_bounds_dominance_types_aliasing_and_noncanonical_opcodes() {
    let (f, c) = graph();
    verify_graph(&f, &c).unwrap();
    reject(|f| f.entry = 99);
    reject(|f| f.blocks[1].steps[0].op.as_mut().unwrap().inputs[0] = 99);
    reject(|f| f.blocks[1].steps[0].op.as_mut().unwrap().inputs[0] = 2);
    reject(|f| f.blocks[1].steps[0].op.as_mut().unwrap().inputs[0] = 3);
    reject(|f| f.blocks[1].steps[0].op.as_mut().unwrap().outputs[0] = 1);
    reject(|f| f.value_types[2] = ValType::I64);
    reject(|f| f.blocks[0].terminator = Terminator::Return(vec![2]));
    reject(|f| f.blocks[1].terminator = Terminator::Return(vec![]));
    reject(|f| {
        f.blocks[0].terminator = Terminator::Jump(Edge {
            target: 99,
            arguments: vec![],
        })
    });
    reject(|f| {
        f.blocks[0].terminator = Terminator::Jump(Edge {
            target: 1,
            arguments: vec![0],
        })
    });
    reject(|f| {
        f.blocks[1].steps[0].op.as_mut().unwrap().opcode = Opcode::Scalar(Instruction {
            opcode: 0x23,
            subopcode: None,
            immediate: Immediate::Index(0),
        })
    });
    reject(|f| {
        if let Opcode::Scalar(i) = &mut f.blocks[0].steps[0].op.as_mut().unwrap().opcode {
            i.subopcode = Some(7);
        }
    });
    reject(|f| {
        if let Opcode::Scalar(i) = &mut f.blocks[1].steps[0].op.as_mut().unwrap().opcode {
            i.opcode = 0x7c;
        }
    });
}
