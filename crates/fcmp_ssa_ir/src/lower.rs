use super::*;
use fcmp_cfg_lifter as cfg;
use std::collections::BTreeMap;

fn ids(values: Vec<usize>) -> Vec<ValueId> {
    values.into_iter().map(ValueId).collect()
}
fn import_edge(e: cfg::Edge) -> JumpTarget {
    JumpTarget {
        block: BlockId(e.target),
        args: ids(e.arguments),
    }
}
fn import_term(t: cfg::Terminator) -> Terminator {
    match t {
        cfg::Terminator::Trap => Terminator::Trap,
        cfg::Terminator::Return(v) => Terminator::Return(ids(v)),
        cfg::Terminator::Jump(e) => Terminator::Jump(import_edge(e)),
        cfg::Terminator::If {
            condition,
            taken,
            otherwise,
        } => Terminator::If {
            condition: ValueId(condition),
            taken: import_edge(taken),
            otherwise: import_edge(otherwise),
        },
        cfg::Terminator::Table {
            selector,
            arms,
            default,
        } => Terminator::Table {
            selector: ValueId(selector),
            arms: arms.into_iter().map(import_edge).collect(),
            default: import_edge(default),
        },
    }
}
/// The existing binary parser, control validator and operand-stack validator
/// run before the Wasm CFG lifter. Validate every resulting graph before return.
pub fn from_wasm(bytes: &[u8]) -> Result<Vec<Function>> {
    cfg::lift_module(bytes)?.into_iter().map(import).collect()
}
fn import(f: cfg::FuncIr) -> Result<Function> {
    let formals = |vs: &[usize]| -> Result<Vec<Formal>> {
        vs.iter()
            .map(|&v| {
                f.value_types
                    .get(v)
                    .map(|&t| (ValueId(v), t))
                    .ok_or_else(|| bad("unknown lifted value"))
            })
            .collect()
    };
    let mut ops = vec![];
    let mut blocks = vec![];
    let mut next_inst = 0;
    for block in f.blocks {
        let mut instructions = vec![];
        for s in block.steps {
            let (operation, args, results) = if let Some(op) = s.op {
                let results = formals(&op.outputs)?;
                let inputs = formals(&op.inputs)?.into_iter().map(|(_, t)| t).collect();
                let signature = FuncSig::new(inputs, results.iter().map(|(_, t)| *t).collect());
                if let Opcode::Simd(ref simd) = op.opcode {
                    let (args, result) = simd.signature();
                    if args != signature.params
                        || !result.into_iter().eq(signature.results.iter().copied())
                    {
                        return Err(bad("SIMD signature disagrees with Wasm validation"));
                    }
                }
                let index = ops.len();
                ops.push(Operation {
                    opcode: op.opcode,
                    signature,
                });
                (Some(index), ids(op.inputs), results)
            } else {
                (None, vec![], vec![])
            };
            instructions.push(Instruction {
                id: InstId(next_inst),
                offset: s.offset,
                operation,
                args,
                results,
            });
            next_inst += 1;
        }
        blocks.push(Block {
            params: formals(&block.parameters)?,
            instructions,
            terminator: import_term(block.terminator),
        })
    }
    let ir = Function {
        function_index: f.function_index,
        signature: f.signature,
        arguments: formals(&f.arguments)?,
        zeros: formals(&f.zeros)?,
        entry: BlockId(f.entry),
        blocks,
        operations: ops,
    };
    verify(&ir)?;
    Ok(ir)
}

impl Verified<'_> {
    /// Lower edits to the existing workspace CFG representation. Dense register
    /// allocation depends on the number of definitions, never the largest ID.
    pub fn lower(&self) -> cfg::FuncIr {
        let f = self.function();
        let mut map = BTreeMap::new();
        let mut types = vec![];
        for &(v, t) in f
            .arguments
            .iter()
            .chain(&f.zeros)
            .chain(f.blocks.iter().flat_map(|b| {
                b.params
                    .iter()
                    .chain(b.instructions.iter().flat_map(|i| i.results.iter()))
            }))
        {
            map.insert(v, types.len());
            types.push(t);
        }
        // The immutable borrow held by Verified guarantees every use maps to
        // a unique definition throughout this lowering.
        let values = |vs: &[ValueId]| vs.iter().map(|v| map[v]).collect::<Vec<_>>();
        let defs = |fs: &[Formal]| fs.iter().map(|(v, _)| map[v]).collect::<Vec<_>>();
        let edge = |e: &JumpTarget| cfg::Edge {
            target: e.block.0,
            arguments: values(&e.args),
        };
        let blocks = f
            .blocks
            .iter()
            .map(|b| {
                let steps = b
                    .instructions
                    .iter()
                    .map(|i| cfg::Step {
                        offset: i.offset,
                        op: i.operation.map(|k| cfg::Operation {
                            opcode: f.operations[k].opcode.clone(),
                            inputs: values(&i.args),
                            outputs: defs(&i.results),
                        }),
                    })
                    .collect();
                let terminator = match &b.terminator {
                    Terminator::Trap => cfg::Terminator::Trap,
                    Terminator::Jump(e) => cfg::Terminator::Jump(edge(e)),
                    Terminator::If {
                        condition,
                        taken,
                        otherwise,
                    } => cfg::Terminator::If {
                        condition: map[condition],
                        taken: edge(taken),
                        otherwise: edge(otherwise),
                    },
                    Terminator::Table {
                        selector,
                        arms,
                        default,
                    } => cfg::Terminator::Table {
                        selector: map[selector],
                        arms: arms.iter().map(edge).collect(),
                        default: edge(default),
                    },
                    Terminator::Return(v) => cfg::Terminator::Return(values(v)),
                };
                cfg::Block {
                    parameters: defs(&b.params),
                    steps,
                    terminator,
                }
            })
            .collect();
        cfg::FuncIr {
            function_index: f.function_index,
            signature: f.signature.clone(),
            value_types: types,
            arguments: defs(&f.arguments),
            zeros: defs(&f.zeros),
            entry: f.entry.0,
            blocks,
        }
    }
}
