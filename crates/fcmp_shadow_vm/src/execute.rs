use super::*;
use compile::Body;
use fcmp_ctrl_validator::Transfer;
use fcmp_fuel_model::Charge;
use fcmp_instr_scalar::{Immediate as I, Instruction};
use fcmp_interp_alu::{evaluate, AluError};

pub(crate) enum Fault {
    Invalid(CompileError),
    Trap(TrapReason),
}
pub(crate) type Run<T> = std::result::Result<T, Fault>;
impl From<CompileError> for Fault {
    fn from(e: CompileError) -> Self {
        Self::Invalid(e)
    }
}
impl From<TrapReason> for Fault {
    fn from(e: TrapReason) -> Self {
        Self::Trap(e)
    }
}
pub(crate) fn pop(stack: &mut Vec<Value>) -> Run<Value> {
    stack.pop().ok_or_else(|| bad("operand underflow").into())
}
pub(crate) fn i32val(v: Value) -> Run<u32> {
    match v {
        Value::Bits(WasmVal::I32(x)) => Ok(x),
        _ => Err(bad("expected i32").into()),
    }
}
pub(crate) fn bits(v: Value) -> Run<WasmVal> {
    match v {
        Value::Bits(b) => Ok(b),
        _ => Err(bad("expected numeric operand").into()),
    }
}
pub(crate) fn u32v(x: u32) -> Value {
    Value::Bits(WasmVal::I32(x))
}
fn debit(gas: &mut u64, cost: u64) -> Run<()> {
    if *gas < cost {
        *gas = 0;
        Err(TrapReason::FuelExhausted.into())
    } else {
        *gas -= cost;
        Ok(())
    }
}
fn address_id(a: Address) -> Run<usize> {
    if let Address::Func(i) = a {
        Ok(i)
    } else {
        Err(bad("expected function").into())
    }
}
struct Frame {
    module: usize,
    body: usize,
    pc: usize,
    base: usize,
    params: Vec<Value>,
    assigned: BTreeMap<u32, Value>,
}
struct Machine {
    stack: Vec<Value>,
    frames: Vec<Frame>,
    local_count: usize,
    gas: u64,
}
impl Machine {
    fn call(&mut self, r: &Registry, id: usize) -> Run<()> {
        let sig = r.sig(id)?;
        let base = self
            .stack
            .len()
            .checked_sub(sig.params.len())
            .ok_or_else(|| bad("missing arguments"))?;
        let args = &self.stack[base..];
        r.check_values(args, &sig.params)?;
        if self.frames.len() >= MAX_FRAMES {
            return Err(TrapReason::CallStackExhausted.into());
        }
        match &r.functions[&id] {
            Function::Host { call, cost, .. } => {
                debit(&mut self.gas, *cost)?;
                let results = call(args)?;
                r.check_values(&results, &sig.results)?;
                self.stack.truncate(base);
                self.stack.extend(results);
            }
            Function::Wasm { module, body } => {
                if self.local_count + self.stack.len() > MAX_SLOTS {
                    return Err(TrapReason::CallStackExhausted.into());
                }
                let params = self.stack.split_off(base);
                self.local_count += params.len();
                self.frames.push(Frame {
                    module: *module,
                    body: *body,
                    pc: 0,
                    base,
                    params,
                    assigned: BTreeMap::new(),
                });
            }
        }
        Ok(())
    }
}
impl Registry<'_> {
    fn check_values(&self, values: &[Value], types: &[ValType]) -> Result<()> {
        if values.len() != types.len() {
            return Err(bad("argument or result arity mismatch"));
        }
        for (&v, &t) in values.iter().zip(types) {
            if v.ty() != t {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected: t,
                    actual: Some(v.ty()),
                });
            }
            if let Value::Func(Some(i)) = v {
                if !self.functions.contains_key(&i) {
                    return Err(bad("unknown function reference"));
                }
            }
        }
        Ok(())
    }
    pub(crate) fn run(
        &mut self,
        store: &mut Store,
        a: Address,
        args: Vec<Value>,
        fuel: u64,
    ) -> Result<Outcome> {
        let mut m = Machine {
            stack: args,
            frames: vec![],
            local_count: 0,
            gas: fuel,
        };
        let work = (|| -> Run<()> {
            let id = address_id(a)?;
            if m.stack.len() != self.sig(id)?.params.len() {
                return Err(bad("argument arity mismatch").into());
            }
            m.call(self, id)?;
            while let Some(f) = m.frames.last_mut() {
                let module = f.module;
                let code = Rc::clone(&self.instances[module].code);
                let body = &code.bodies[f.body];
                if f.pc == body.ops.len() {
                    m.local_count -= f.params.len() + f.assigned.len();
                    m.frames.pop();
                    continue;
                }
                if m.local_count + m.stack.len() > MAX_SLOTS {
                    return Err(TrapReason::CallStackExhausted.into());
                }
                let pc = f.pc;
                f.pc += 1;
                let op = &body.ops[pc];
                let charge = match op {
                    Op::Scalar(Instruction {
                        opcode: 0x10 | 0x11,
                        ..
                    }) => Charge::Fixed(2),
                    Op::Scalar(Instruction {
                        opcode: 0xfc,
                        subopcode: Some(8 | 10 | 11 | 12 | 14 | 15 | 17),
                        ..
                    }) => Charge::BulkBytes,
                    _ => Charge::Fixed(1),
                };
                let cost = charge.cost(|| match m.stack.last() {
                    Some(Value::Bits(WasmVal::I32(n))) => *n,
                    _ => 0,
                });
                debit(&mut m.gas, cost)?;
                let linked = &mut self.instances[module];
                match op {
                    Op::Vector { kernel, access } => {
                        memory::vector(store, linked, &mut m.stack, kernel, access.as_ref())?
                    }
                    Op::Scalar(i) => {
                        let st = &mut m.stack;
                        match (i.opcode, &i.immediate) {
                            (0x00, _) => return Err(TrapReason::UnreachableExecuted.into()),
                            (0x01..=0x03 | 0x0b, _) => {}
                            (0x04 | 0x05 | 0x0c..=0x0f, _) => {
                                let sel = if matches!(i.opcode, 4 | 13 | 14) {
                                    i32val(pop(st)?)?
                                } else {
                                    0
                                };
                                branch(body, pc, sel, f, st)?;
                            }
                            (0x10, I::Index(n)) => {
                                let id = address_id(linked.instance.function(*n)?)?;
                                m.call(self, id)?;
                            }
                            (0x11, I::Pair(ty, tab)) => {
                                let idx = i32val(pop(st)?)?;
                                let addr = linked.instance.table(*tab)?;
                                let Value::Func(Some(id)) = store
                                    .table_value(addr, idx)
                                    .map_err(|_| TrapReason::UndefinedTableElement)?
                                else {
                                    return Err(TrapReason::UndefinedTableElement.into());
                                };
                                if self.sig(id)? != &code.types[*ty as usize] {
                                    return Err(TrapReason::IndirectCallSignatureMismatch.into());
                                }
                                m.call(self, id)?;
                            }
                            (0x1a, _) => {
                                pop(st)?;
                            }
                            (0x1b | 0x1c, _) => {
                                let cond = i32val(pop(st)?)?;
                                let b = pop(st)?;
                                let a = pop(st)?;
                                st.push(if cond == 0 { b } else { a });
                            }
                            (0x20..=0x22, I::Index(n)) => {
                                let written = if i.opcode == 0x20 {
                                    None
                                } else {
                                    Some(pop(st)?)
                                };
                                let value = if let Some(param) = f.params.get_mut(*n as usize) {
                                    if let Some(v) = written {
                                        *param = v
                                    };
                                    *param
                                } else {
                                    let index = *n - f.params.len() as u32;
                                    let zero = body
                                        .locals
                                        .get(body.locals.partition_point(|&(end, _)| end <= index))
                                        .ok_or_else(|| bad("unknown local"))?
                                        .1;
                                    if let Some(v) = written {
                                        let was = f.assigned.len();
                                        if v == zero {
                                            f.assigned.remove(&index);
                                        } else {
                                            f.assigned.insert(index, v);
                                        }
                                        m.local_count = m.local_count - was + f.assigned.len();
                                        v
                                    } else {
                                        *f.assigned.get(&index).unwrap_or(&zero)
                                    }
                                };
                                if i.opcode != 0x21 {
                                    st.push(value);
                                }
                            }
                            (0x23..=0x24, I::Index(n)) => {
                                let addr = linked.instance.global(*n)?;
                                if i.opcode == 0x23 {
                                    st.push(store.global(addr)?)
                                } else {
                                    store.set_global(addr, pop(st)?)?
                                }
                            }
                            (0x25..=0x26, I::Index(n)) => {
                                let addr = linked.instance.table(*n)?;
                                if i.opcode == 0x25 {
                                    let index = i32val(pop(st)?)?;
                                    st.push(
                                        store
                                            .table_value(addr, index)
                                            .map_err(|_| TrapReason::UndefinedTableElement)?,
                                    )
                                } else {
                                    let v = pop(st)?;
                                    let idx = i32val(pop(st)?)?;
                                    store
                                        .set_table(addr, idx, v)
                                        .map_err(|_| TrapReason::UndefinedTableElement)?
                                }
                            }
                            (0x28..=0x40, _) => memory::scalar(store, linked, self.limits, i, st)?,
                            (0x41, I::Bits32(n)) => st.push(u32v(*n)),
                            (0x42, I::Bits64(n)) => st.push(Value::Bits(WasmVal::I64(*n))),
                            (0x43, I::Bits32(n)) => st.push(Value::Bits(WasmVal::F32Bits(*n))),
                            (0x44, I::Bits64(n)) => st.push(Value::Bits(WasmVal::F64Bits(*n))),
                            (0x45..=0xc4, _) => numeric(i, st)?,
                            (0xd0, I::Type(t)) => st.push(compile::zero(*t)),
                            (0xd1, _) => {
                                let null =
                                    matches!(pop(st)?, Value::Func(None) | Value::Extern(None));
                                st.push(u32v(u32::from(null)))
                            }
                            (0xd2, I::Index(n)) => st.push(Value::Func(Some(address_id(
                                linked.instance.function(*n)?,
                            )?))),
                            (0xfc, _) if matches!(i.subopcode, Some(0..=7)) => numeric(i, st)?,
                            (0xfc, _) => memory::bulk(store, linked, self.limits, i, st)?,
                            _ => return Err(bad("unsupported validated instruction").into()),
                        }
                    }
                }
            }
            Ok(())
        })();
        match work {
            Ok(()) => Ok(Outcome::Values {
                results: m.stack,
                remaining_fuel: m.gas,
            }),
            Err(Fault::Trap(reason)) => Ok(Outcome::Trapped {
                reason,
                remaining_fuel: m.gas,
            }),
            Err(Fault::Invalid(e)) => Err(e),
        }
    }
}
fn branch(body: &Body, pc: usize, selector: u32, f: &mut Frame, st: &mut Vec<Value>) -> Run<()> {
    let d = body.control.destination(pc, selector)?;
    f.pc = d.pc;
    if matches!(d.transfer, Transfer::Exit | Transfer::LoopBack) {
        let frame = d.frame.ok_or_else(|| bad("missing branch target"))?;
        let base = f.base + body.bases[frame];
        let keep = d.carried.len();
        let start = st
            .len()
            .checked_sub(keep)
            .ok_or_else(|| bad("branch result underflow"))?;
        if base > start {
            return Err(bad("invalid branch floor").into());
        }
        st.copy_within(start.., base);
        st.truncate(base + keep);
    }
    Ok(())
}
fn numeric(i: &Instruction, st: &mut Vec<Value>) -> Run<()> {
    let n = if matches!(i.opcode,0x46..=0x4f|0x51..=0x66|0x6a..=0x78|0x7c..=0x8a|0x92..=0x98|0xa0..=0xa6)
    {
        2
    } else {
        1
    };
    let base = st
        .len()
        .checked_sub(n)
        .ok_or_else(|| bad("numeric underflow"))?;
    let mut v = st.drain(base..).map(bits).collect::<Run<Vec<_>>>()?;
    evaluate(i, &mut v).map_err(|e| match e {
        AluError::Compile(e) => Fault::Invalid(e),
        AluError::Trap(t) => Fault::Trap(t),
    })?;
    st.extend(v.into_iter().map(Value::Bits));
    Ok(())
}
