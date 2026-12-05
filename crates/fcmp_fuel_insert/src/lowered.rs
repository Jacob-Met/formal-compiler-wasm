//! Lower charge barriers into ordinary typed SSA comparisons, branches, global updates and traps.
use super::*;
use fcmp_cfg_lifter::{Block, Scalar, Step};
use fcmp_ir_interp::{Linker, Program, State};
use module_image::Image;

pub struct CompilerModule {
    image: Image,
    source: Vec<MeteredFunction>,
}
impl CompilerModule {
    pub fn compile(bytes: &[u8], contexts: &[Context]) -> Result<Self> {
        let source = instrument_module(bytes, contexts)?;
        Ok(Self {
            image: Image::make(bytes)?,
            source,
        })
    }
    pub fn optimize_constants(&mut self) -> usize {
        self.source
            .iter_mut()
            .map(MeteredFunction::optimize_constants)
            .sum()
    }
    pub fn executable(&self) -> Result<Executable<'_>> {
        let mut program = Program::compile(&self.image.bytes)?;
        for (slot, source) in program.functions.iter_mut().zip(&self.source) {
            if slot.function_index != source.function_index {
                return Err(bad("lowered module changed function indices"));
            }
            *slot = lower(source, self.image.remaining)?;
        }
        Ok(Executable {
            program,
            reset: self.image.reset,
            start: self.image.start,
        })
    }
}
/// Holds real compiler graphs. Downstream SSA passes may transform the source functions;
/// the ordinary global stores and trap edges are part of their observable semantics.
pub struct Executable<'a> {
    program: Program<'a>,
    reset: u32,
    start: Option<u32>,
}
impl<'a> Executable<'a> {
    pub fn functions_mut(&mut self) -> &mut [FuncIr] {
        let count = self.program.functions.len() - 2;
        &mut self.program.functions[..count]
    }
    pub fn instantiate(
        &self,
        linker: Linker,
        fuel: u64,
    ) -> Result<(Option<State<'a>>, ExecutionOutcome)> {
        let (s, out) = self.program.instantiate_with(linker, u64::MAX)?;
        let Some(mut s) = s else {
            return match out {
                ExecutionOutcome::Trapped { reason, .. } => Ok((
                    None,
                    ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel: fuel,
                    },
                )),
                _ => Err(bad("missing instantiated state")),
            };
        };
        let start = if let Some(i) = self.start {
            self.invoke(&mut s, i, &[], fuel)?
        } else {
            ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: fuel,
            }
        };
        if matches!(start, ExecutionOutcome::Trapped { .. }) {
            Ok((None, start))
        } else {
            Ok((Some(s), start))
        }
    }
    pub fn invoke(
        &self,
        state: &mut State<'a>,
        index: u32,
        args: &[WasmVal],
        fuel: u64,
    ) -> Result<ExecutionOutcome> {
        self.invoke_values(
            state,
            index,
            &args
                .iter()
                .copied()
                .map(fcmp_ir_interp::Value::Bits)
                .collect::<Vec<_>>(),
            fuel,
        )?
        .numeric()
    }
    pub fn invoke_values(
        &self,
        state: &mut State<'a>,
        index: u32,
        args: &[fcmp_ir_interp::Value],
        fuel: u64,
    ) -> Result<fcmp_ir_interp::Outcome> {
        if index >= self.reset {
            return Err(bad("private fuel helper is not a source function"));
        }
        if !matches!(
            self.program
                .invoke(state, self.reset, &[WasmVal::I64(fuel)], u64::MAX)?,
            ExecutionOutcome::Values { .. }
        ) {
            return Err(bad("cannot initialize source fuel"));
        }
        let out = self.program.invoke_values(state, index, args, u64::MAX)?;
        // The IR interpreter has an independent instruction limit. Only our private flag proves
        // that the inserted source debit exhausted its budget.
        let ExecutionOutcome::Values { results, .. } =
            self.program.invoke(state, self.reset + 1, &[], u64::MAX)?
        else {
            return Err(bad("cannot inspect source fuel"));
        };
        let [WasmVal::I64(left), WasmVal::I32(exhausted)] = results.as_slice() else {
            return Err(bad("invalid fuel inspector results"));
        };
        use fcmp_ir_interp::Outcome as O;
        match (out, *exhausted) {
            (O::Trapped(TrapReason::UnreachableExecuted, _), 1) => {
                Ok(O::Trapped(TrapReason::FuelExhausted, *left))
            }
            (O::Trapped(TrapReason::FuelExhausted, 0), 0) => {
                Err(bad("IR executor exhausted its own instruction limit"))
            }
            (O::Values(v, _), 0) => Ok(O::Values(v, *left)),
            (O::Trapped(t, _), 0) => Ok(O::Trapped(t, *left)),
            _ => Err(bad("fuel trap marker inconsistent with execution")),
        }
    }
}
fn empty() -> Block {
    Block {
        parameters: vec![],
        steps: vec![],
        terminator: Terminator::Trap,
    }
}
fn edge(target: usize) -> Edge {
    Edge {
        target,
        arguments: vec![],
    }
}
struct Emit<'a> {
    types: &'a mut Vec<ValType>,
    steps: &'a mut Vec<Step>,
    at: usize,
}
impl Emit<'_> {
    fn op(&mut self, opc: u8, imm: Immediate, inputs: &[Value], outputs: Vec<Value>) {
        self.steps.push(Step {
            offset: self.at,
            op: Some(Operation {
                opcode: Opcode::Scalar(Scalar {
                    opcode: opc,
                    subopcode: None,
                    immediate: imm,
                }),
                inputs: inputs.to_vec(),
                outputs,
            }),
        })
    }
    fn value(&mut self, ty: ValType, opc: u8, imm: Immediate, inputs: &[Value]) -> Value {
        let id = self.types.len();
        self.types.push(ty);
        self.op(opc, imm, inputs, vec![id]);
        id
    }
    fn cost(&mut self, charge: Charge, count: Option<Value>) -> Result<Value> {
        Ok(match (charge, count) {
            (Charge::BulkBytes, Some(n)) => {
                let six = self.value(ValType::I32, 0x41, Immediate::Bits32(6), &[]);
                let chunks = self.value(ValType::I32, 0x76, Immediate::None, &[n, six]);
                let wide = self.value(ValType::I64, 0xad, Immediate::None, &[chunks]);
                let one = self.value(ValType::I64, 0x42, Immediate::Bits64(1), &[]);
                self.value(ValType::I64, 0x7c, Immediate::None, &[wide, one])
            }
            (Charge::Fixed(n), _) => self.value(ValType::I64, 0x42, Immediate::Bits64(n), &[]),
            // attach validates that a bulk charge has an i32 source value.
            _ => return Err(bad("internal bulk charge lacks its source length")),
        })
    }
}
fn lower(source: &MeteredFunction, global: u32) -> Result<FuncIr> {
    let mut graph = FuncIr {
        function_index: source.function_index,
        signature: source.signature.clone(),
        value_types: source.value_types.clone(),
        arguments: source.arguments.clone(),
        zeros: source.zeros.clone(),
        entry: source.entry,
        blocks: source.blocks.iter().map(|_| empty()).collect(),
    };
    let trap = graph.blocks.len();
    let mut failure = empty();
    let mut e = Emit {
        types: &mut graph.value_types,
        steps: &mut failure.steps,
        at: 0,
    };
    let zero = e.value(ValType::I64, 0x42, Immediate::Bits64(0), &[]);
    e.op(0x24, Immediate::Index(global), &[zero], vec![]);
    let flag = e.value(ValType::I32, 0x41, Immediate::Bits32(1), &[]);
    e.op(0x24, Immediate::Index(global + 1), &[flag], vec![]);
    graph.blocks.push(failure);
    for (b, original) in source.blocks.iter().enumerate() {
        let mut current = b;
        graph.blocks[b].parameters = original.parameters.clone();
        for step in &original.steps {
            if let Some(charge) = step.charge {
                let mut make = Emit {
                    types: &mut graph.value_types,
                    steps: &mut graph.blocks[current].steps,
                    at: step.source_offset,
                };
                let amount = make.cost(charge, step.bulk_length)?;
                let balance = make.value(ValType::I64, 0x23, Immediate::Index(global), &[]);
                let insufficient =
                    make.value(ValType::I32, 0x54, Immediate::None, &[balance, amount]);
                let continuation = graph.blocks.len();
                graph.blocks[current].terminator = Terminator::If {
                    condition: insufficient,
                    taken: edge(trap),
                    otherwise: edge(continuation),
                };
                graph.blocks.push(empty());
                current = continuation;
                let mut pay = Emit {
                    types: &mut graph.value_types,
                    steps: &mut graph.blocks[current].steps,
                    at: step.source_offset,
                };
                let next = pay.value(ValType::I64, 0x7d, Immediate::None, &[balance, amount]);
                pay.op(0x24, Immediate::Index(global), &[next], vec![]);
            }
            if let Some(op) = &step.op {
                graph.blocks[current].steps.push(Step {
                    offset: step.source_offset,
                    op: Some(op.clone()),
                });
            }
        }
        graph.blocks[current].terminator = original.terminator.clone();
    }
    Ok(graph)
}
