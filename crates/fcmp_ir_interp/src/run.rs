use super::*;
use fcmp_fuel_model::Charge;
use std::collections::HashMap;

struct Frame<'a> {
    ir: &'a FuncIr,
    regs: HashMap<usize, Value>,
    block: usize,
    next: usize,
    silent: usize,
    outputs: &'a [usize],
}
impl<'a> Frame<'a> {
    fn new(ir: &'a FuncIr, args: &[Value], outputs: &'a [usize]) -> Result<Self> {
        types(args, &ir.signature.params)?;
        let mut frame = Self {
            ir,
            regs: HashMap::new(),
            block: ir.entry,
            next: 0,
            silent: 0,
            outputs,
        };
        frame.assign(&ir.arguments, args)?;
        for &id in &ir.zeros {
            let t = *ir
                .value_types
                .get(id)
                .ok_or_else(|| bad("invalid local initializer"))?;
            frame.assign(&[id], &[zero(t)])?;
        }
        Ok(frame)
    }
    fn get(&self, id: usize) -> Result<Value> {
        self.regs
            .get(&id)
            .copied()
            .ok_or_else(|| bad("SSA use without a definition"))
    }
    fn read(&self, ids: &[usize]) -> Result<Vec<Value>> {
        ids.iter().map(|&i| self.get(i)).collect()
    }
    fn assign(&mut self, ids: &[usize], values: &[Value]) -> Result<()> {
        if ids.len() != values.len() {
            return Err(bad("SSA argument/result arity mismatch"));
        }
        for (&id, &v) in ids.iter().zip(values) {
            if self.ir.value_types.get(id) != Some(&v.ty()) {
                return Err(bad("SSA assignment type mismatch"));
            }
            self.regs.insert(id, v);
        }
        Ok(())
    }
    fn jump(&mut self, edge: &Edge) -> Result<()> {
        let target = self
            .ir
            .blocks
            .get(edge.target)
            .ok_or_else(|| bad("invalid SSA edge"))?;
        // Phi copies are simultaneous, including self-edges whose destinations are also inputs.
        let incoming = self.read(&edge.arguments)?;
        self.assign(&target.parameters, &incoming)?;
        self.block = edge.target;
        self.next = 0;
        Ok(())
    }
}

fn charge(op: Option<&Opcode>, inputs: &[Value]) -> Result<u64> {
    let cost = match op {
        Some(Opcode::Scalar(i)) if matches!(i.opcode, 0x10 | 0x11) => Charge::Fixed(2),
        Some(Opcode::Scalar(i))
            if i.opcode == 0xfc && matches!(i.subopcode, Some(8 | 10..=12 | 14 | 15 | 17)) =>
        {
            Charge::BulkBytes
        }
        _ => Charge::Fixed(1),
    };
    let top = if cost == Charge::BulkBytes {
        i32val(*inputs.last().ok_or_else(|| bad("missing bulk length"))?)?
    } else {
        0
    };
    Ok(cost.cost(|| top))
}
pub(super) fn execute(
    program: &Program<'_>,
    state: &mut State<'_>,
    index: u32,
    args: &[Value],
    fuel: &mut u64,
) -> Eval<Vec<Value>> {
    let Address::Func(id) = state.instance.function(index)? else {
        return Err(bad("invalid function address").into());
    };
    if let Some(results) = state.call_host(id, args, fuel)? {
        return Ok(results);
    }
    let mut frames = vec![Frame::new(program.function(index)?, args, &[])?];
    loop {
        let call_limit = frames.len() >= 1024;
        let fr = frames.last_mut().ok_or_else(|| bad("missing SSA frame"))?;
        let block = fr
            .ir
            .blocks
            .get(fr.block)
            .ok_or_else(|| bad("invalid SSA block"))?;
        if let Some(step) = block.steps.get(fr.next) {
            fr.next += 1;
            fr.silent = 0;
            let inputs = match &step.op {
                Some(op) => fr.read(&op.inputs)?,
                None => vec![],
            };
            let cost = charge(step.op.as_ref().map(|op| &op.opcode), &inputs)?;
            if *fuel < cost {
                *fuel = 0;
                return Err(TrapReason::FuelExhausted.into());
            }
            *fuel -= cost;
            let Some(op) = &step.op else { continue };
            if let Opcode::Scalar(i) = &op.opcode {
                let call = match (&i.immediate, i.opcode) {
                    (I::Index(n), 0x10) => {
                        let Address::Func(id) = state.instance.function(*n)? else {
                            return Err(bad("invalid call address").into());
                        };
                        Some((id, inputs.as_slice()))
                    }
                    (I::Pair(ty, tab), 0x11) => {
                        let (&key, args) = inputs
                            .split_last()
                            .ok_or_else(|| bad("missing indirect index"))?;
                        let table = state.instance.table(*tab)?;
                        let key = i32val(key)?;
                        let Value::Func(Some(addr)) = state
                            .store
                            .table_value(table, key)
                            .map_err(|_| TrapReason::UndefinedTableElement)?
                        else {
                            return Err(TrapReason::UndefinedTableElement.into());
                        };
                        let actual = if let Some(host) = state.hosts.get(&addr) {
                            &host.sig
                        } else {
                            let n = *state
                                .by_address
                                .get(&addr)
                                .ok_or_else(|| bad("unlinked function address"))?;
                            &program.function(n)?.signature
                        };
                        let sig = program
                            .init
                            .module()
                            .types()
                            .get(*ty as usize)
                            .ok_or_else(|| bad("invalid indirect signature"))?;
                        if actual != sig {
                            return Err(TrapReason::IndirectCallSignatureMismatch.into());
                        }
                        Some((addr, args))
                    }
                    _ => None,
                };
                if let Some((addr, args)) = call {
                    if call_limit {
                        return Err(TrapReason::CallStackExhausted.into());
                    }
                    if let Some(results) = state.call_host(addr, args, fuel)? {
                        fr.assign(&op.outputs, &results)?;
                        continue;
                    }
                    let n = *state
                        .by_address
                        .get(&addr)
                        .ok_or_else(|| bad("unlinked callee"))?;
                    frames.push(Frame::new(program.function(n)?, args, &op.outputs)?);
                    continue;
                }
            }
            let values = ops::apply(&op.opcode, &inputs, state)?;
            fr.assign(&op.outputs, &values)?;
            continue;
        }
        if block.steps.is_empty() {
            fr.silent += 1;
            if fr.silent > fr.ir.blocks.len() {
                return Err(bad("cycle without a metered source step").into());
            }
        }
        let edge = match &block.terminator {
            Terminator::Trap => return Err(TrapReason::UnreachableExecuted.into()),
            Terminator::Jump(e) => e,
            Terminator::If {
                condition,
                taken,
                otherwise,
            } => {
                if i32val(fr.get(*condition)?)? != 0 {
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
                .get(i32val(fr.get(*selector)?)? as usize)
                .unwrap_or(default),
            Terminator::Return(ids) => {
                let v = fr.read(ids)?;
                types(&v, &fr.ir.signature.results)?;
                let dest = fr.outputs;
                frames.pop();
                if let Some(parent) = frames.last_mut() {
                    parent.assign(dest, &v)?;
                    continue;
                }
                return Ok(v);
            }
        };
        fr.jump(edge)?;
    }
}
