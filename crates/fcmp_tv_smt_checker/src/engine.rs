use crate::bdd::{Bdd, Bit};
use crate::word::{self as w, Word};
use crate::*;
use std::collections::BTreeMap;
fn width(types: &BTreeMap<Reg, Width>, v: Reg) -> Result<Width> {
    types
        .get(&v)
        .copied()
        .ok_or_else(|| bad("undefined symbolic register"))
}
fn signature(c: &Contract, b: &Block) -> Result<Vec<Width>> {
    let mut types: BTreeMap<_, _> = c.inputs.iter().copied().enumerate().collect();
    for i in &b.instructions {
        let output = match *i {
            Inst::Const { dst, width, .. } => Some((dst, width)),
            Inst::Binary { dst, op, a, b } => {
                let t = width(&types, a)?;
                if width(&types, b)? != t {
                    return Err(bad("binary operand types"));
                }
                Some((dst, if op.comparison() { Width::I32 } else { t }))
            }
            Inst::Unary { dst, op, a } => {
                let t = width(&types, a)?;
                let out = match op {
                    Unary::Wrap32 => {
                        if t != Width::I64 {
                            return Err(bad("wrap expects i64"));
                        }
                        Width::I32
                    }
                    Unary::ExtendU64 | Unary::ExtendS64 => {
                        if t != Width::I32 {
                            return Err(bad("extend expects i32"));
                        }
                        Width::I64
                    }
                    Unary::Eqz => Width::I32,
                    _ => t,
                };
                Some((dst, out))
            }
            Inst::Select {
                dst,
                condition,
                yes,
                no,
            } => {
                let t = width(&types, yes)?;
                if width(&types, condition)? != Width::I32 || width(&types, no)? != t {
                    return Err(bad("select types"));
                }
                Some((dst, t))
            }
            Inst::Load {
                dst,
                width: t,
                bytes,
                address,
                ..
            } => {
                memory_type(&types, address, t, bytes)?;
                Some((dst, t))
            }
            Inst::Store {
                value,
                bytes,
                address,
                ..
            } => {
                memory_type(&types, address, width(&types, value)?, bytes)?;
                None
            }
            Inst::GetGlobal { dst, index } => Some((
                dst,
                c.globals
                    .get(index)
                    .ok_or_else(|| bad("global index"))?
                    .width,
            )),
            Inst::SetGlobal { index, value } => {
                let g = c.globals.get(index).ok_or_else(|| bad("global index"))?;
                if !g.mutable || width(&types, value)? != g.width {
                    return Err(bad("global assignment type/mutability"));
                }
                None
            }
            Inst::Charge { cost } => {
                if width(&types, cost)? != Width::I64 {
                    return Err(bad("fuel cost type"));
                }
                None
            }
            Inst::Trap(_) => None,
        };
        if let Some((r, t)) = output {
            if types.insert(r, t).is_some() {
                return Err(bad("duplicate symbolic definition"));
            }
        }
    }
    b.outputs.iter().map(|&v| width(&types, v)).collect()
}
fn memory_type(types: &BTreeMap<Reg, Width>, address: Reg, t: Width, bytes: u8) -> Result<()> {
    if width(types, address)? != Width::I32
        || !matches!(bytes, 1 | 2 | 4 | 8)
        || bytes as usize * 8 > t.bits()
    {
        return Err(bad("memory address or access width"));
    }
    Ok(())
}
fn reason_code(t: TrapReason) -> u64 {
    match t {
        TrapReason::UnreachableExecuted => 1,
        TrapReason::IntegerDivideByZero => 2,
        TrapReason::IntegerConversionOverflow => 3,
        TrapReason::OutOfBoundsMemoryAccess => 4,
        TrapReason::IndirectCallSignatureMismatch => 5,
        TrapReason::UndefinedTableElement => 6,
        TrapReason::CallStackExhausted => 7,
        TrapReason::FuelExhausted => 8,
    }
}
fn reason(n: u64) -> Option<TrapReason> {
    Some(match n {
        1 => TrapReason::UnreachableExecuted,
        2 => TrapReason::IntegerDivideByZero,
        3 => TrapReason::IntegerConversionOverflow,
        4 => TrapReason::OutOfBoundsMemoryAccess,
        5 => TrapReason::IndirectCallSignatureMismatch,
        6 => TrapReason::UndefinedTableElement,
        7 => TrapReason::CallStackExhausted,
        8 => TrapReason::FuelExhausted,
        _ => return None,
    })
}
struct Memory {
    reads: Vec<(Word, Word)>,
    axioms: Bit,
    limit: usize,
}
impl Memory {
    fn initial(&mut self, m: &mut Bdd, address: &Word) -> SResult<Word> {
        if let Some((_, v)) = self.reads.iter().find(|(a, _)| a == address) {
            return Ok(v.clone());
        }
        if self.reads.len() >= self.limit {
            return Err(SolveError::Budget("symbolic memory reads"));
        }
        let mut value = vec![];
        for _ in 0..8 {
            value.push(m.variable(m.vars)?);
        }
        for (other, byte) in &self.reads {
            let same = w::eq(m, address, other)?;
            let equal = w::eq(m, &value, byte)?;
            let different = m.not(same)?;
            let axiom = m.or(different, equal)?;
            self.axioms = m.and(self.axioms, axiom)?;
        }
        self.reads.push((address.clone(), value.clone()));
        Ok(value)
    }
}
struct State {
    regs: BTreeMap<Reg, Word>,
    globals: Vec<Word>,
    fuel: Word,
    active: Bit,
    reason: Word,
    writes: Vec<(Word, Word, Bit)>,
    outputs: Vec<Word>,
}
impl State {
    fn new(inputs: &[Word], globals: &[Word], fuel: &Word) -> Self {
        Self {
            regs: inputs.iter().cloned().enumerate().collect(),
            globals: globals.to_vec(),
            fuel: fuel.clone(),
            active: 1,
            reason: w::constant(4, 0),
            writes: vec![],
            outputs: vec![],
        }
    }
    fn trap(&mut self, m: &mut Bdd, condition: Bit, kind: TrapReason) -> SResult<()> {
        let hit = m.and(self.active, condition)?;
        self.reason = w::select(m, hit, &w::constant(4, reason_code(kind)), &self.reason)?;
        let safe = m.not(condition)?;
        self.active = m.and(self.active, safe)?;
        Ok(())
    }
    fn read(&self, m: &mut Bdd, mem: &mut Memory, addr: &Word, path: Bit) -> SResult<Word> {
        if path == 0 {
            return Ok(w::constant(8, 0));
        }
        let mut pending = vec![];
        let mut base = None;
        for (a, v, guard) in self.writes.iter().rev() {
            let same = w::eq(m, addr, a)?;
            let hit = m.and(*guard, same)?;
            let miss = m.not(hit)?;
            if m.and(path, miss)? == 0 {
                base = Some(v.clone());
                break;
            }
            if hit != 0 {
                pending.push((hit, v));
            }
        }
        let mut value = match base {
            Some(v) => v,
            None => mem.initial(m, addr)?,
        };
        for (hit, v) in pending.into_iter().rev() {
            value = w::select(m, hit, v, &value)?;
        }
        Ok(value)
    }
}
fn address(m: &mut Bdd, a: &Word, offset: u32) -> SResult<Word> {
    let mut a = a.clone();
    a.resize(64, 0);
    w::add(m, &a, &w::constant(64, offset as u64), 0)
}
fn bounds(m: &mut Bdd, a: &Word, bytes: u8, size: u64) -> SResult<Bit> {
    let end = w::add(m, a, &w::constant(64, bytes as u64), 0)?;
    w::ult(m, &w::constant(64, size), &end)
}
fn execute(
    c: &Contract,
    b: &Block,
    types: &[Width],
    state: &mut State,
    m: &mut Bdd,
    mem: &mut Memory,
) -> SResult<()> {
    for i in &b.instructions {
        if state.active == 0 {
            break;
        }
        match *i {
            Inst::Const { dst, width, bits } => {
                state.regs.insert(dst, w::constant(width.bits(), bits));
            }
            Inst::Binary { dst, op, a, b } => {
                let a = state.regs[&a].clone();
                let b = state.regs[&b].clone();
                if matches!(
                    op,
                    Binary::DivU | Binary::DivS | Binary::RemU | Binary::RemS
                ) {
                    let zero = w::eq(m, &b, &w::constant(b.len(), 0))?;
                    state.trap(m, zero, TrapReason::IntegerDivideByZero)?;
                    if op == Binary::DivS {
                        let min = w::eq(m, &a, &w::constant(a.len(), 1u64 << (a.len() - 1)))?;
                        let neg = w::eq(m, &b, &w::constant(b.len(), u64::MAX))?;
                        let overflow = m.and(min, neg)?;
                        state.trap(m, overflow, TrapReason::IntegerConversionOverflow)?;
                    }
                }
                let out = if state.active == 0 {
                    w::constant(if op.comparison() { 32 } else { a.len() }, 0)
                } else {
                    w::binary(m, op, &a, &b)?
                };
                state.regs.insert(dst, out);
            }
            Inst::Unary { dst, op, a } => {
                let out = w::unary(m, op, &state.regs[&a])?;
                state.regs.insert(dst, out);
            }
            Inst::Select {
                dst,
                condition,
                yes,
                no,
            } => {
                let zero = w::eq(m, &state.regs[&condition], &w::constant(32, 0))?;
                let out = w::select(m, zero, &state.regs[&no], &state.regs[&yes])?;
                state.regs.insert(dst, out);
            }
            Inst::GetGlobal { dst, index } => {
                state.regs.insert(dst, state.globals[index].clone());
            }
            Inst::SetGlobal { index, value } => {
                state.globals[index] =
                    w::select(m, state.active, &state.regs[&value], &state.globals[index])?;
            }
            Inst::Charge { cost } => {
                let cost = &state.regs[&cost];
                let insufficient = w::ult(m, &state.fuel, cost)?;
                let sub = w::sub(m, &state.fuel, cost)?;
                let next = w::select(m, insufficient, &w::constant(64, 0), &sub)?;
                state.fuel = w::select(m, state.active, &next, &state.fuel)?;
                state.trap(m, insufficient, TrapReason::FuelExhausted)?;
            }
            Inst::Trap(kind) => state.trap(m, 1, kind)?,
            Inst::Load {
                dst,
                width,
                bytes,
                signed,
                address: a,
                offset,
                checked,
            } => {
                let a = address(m, &state.regs[&a], offset)?;
                if checked {
                    let bad = bounds(m, &a, bytes, c.memory_bytes)?;
                    state.trap(m, bad, TrapReason::OutOfBoundsMemoryAccess)?;
                }
                let mut out = vec![];
                if state.active != 0 {
                    for i in 0..bytes {
                        let at = w::add(m, &a, &w::constant(64, i as u64), 0)?;
                        out.extend(state.read(m, mem, &at, state.active)?);
                    }
                }
                let sign = if signed { *out.last().unwrap_or(&0) } else { 0 };
                out.resize(width.bits(), sign);
                state.regs.insert(dst, out);
            }
            Inst::Store {
                value,
                bytes,
                address: a,
                offset,
                checked,
            } => {
                let a = address(m, &state.regs[&a], offset)?;
                if checked {
                    let bad = bounds(m, &a, bytes, c.memory_bytes)?;
                    state.trap(m, bad, TrapReason::OutOfBoundsMemoryAccess)?;
                }
                if state.active != 0 {
                    for i in 0..bytes as usize {
                        let at = w::add(m, &a, &w::constant(64, i as u64), 0)?;
                        state.writes.push((
                            at,
                            state.regs[&value][i * 8..i * 8 + 8].to_vec(),
                            state.active,
                        ));
                    }
                }
            }
        }
    }
    state.outputs = b
        .outputs
        .iter()
        .zip(types)
        .map(|(&r, t)| {
            state
                .regs
                .get(&r)
                .cloned()
                .unwrap_or_else(|| w::constant(t.bits(), 0))
        })
        .collect();
    Ok(())
}
fn difference(m: &mut Bdd, a: &Word, b: &Word) -> SResult<Bit> {
    let same = w::eq(m, a, b)?;
    m.not(same)
}
fn stats(m: &Bdd, mem: &Memory) -> Statistics {
    Statistics {
        nodes: m.count(),
        steps: m.steps,
        variables: m.vars,
        memory_reads: mem.reads.len(),
    }
}
fn observation(m: &Bdd, s: &State, model: &[bool], byte: Option<&Word>) -> Observation {
    Observation {
        trap: reason(w::value(m, &s.reason, model)),
        outputs: if m.evaluate(s.active, model) {
            s.outputs.iter().map(|v| w::value(m, v, model)).collect()
        } else {
            vec![]
        },
        globals: s.globals.iter().map(|v| w::value(m, v, model)).collect(),
        remaining_fuel: w::value(m, &s.fuel, model),
        witness_byte: byte.map(|v| w::value(m, v, model) as u8),
    }
}
pub(crate) fn check(c: &Contract, a: &Block, b: &Block, limits: Limits) -> Result<Verdict> {
    if c.memory_bytes > 1u64 << 32 {
        return Err(bad("memory exceeds Wasm32 address space"));
    }
    let types = signature(c, a)?;
    if signature(c, b)? != types {
        return Err(bad("different output interface types"));
    }
    for assumption in &c.assumptions {
        if let Assumption::InputRange { index, low, high } = *assumption {
            let ty = c
                .inputs
                .get(index)
                .ok_or_else(|| bad("assumption input index"))?;
            if low > high || (ty == &Width::I32 && high > u32::MAX as u64) {
                return Err(bad("invalid input range assumption"));
            }
        }
    }
    let mut m = Bdd::new(limits);
    let mut mem = Memory {
        reads: vec![],
        axioms: 1,
        limit: limits.memory_reads,
    };
    let result = solve(c, a, b, &types, limits, &mut m, &mut mem);
    Ok(match result {
        Ok(v) => v,
        Err(SolveError::Budget(s)) => Verdict::Unproved {
            reason: format!("resource limit: {s}"),
            statistics: stats(&m, &mem),
        },
        Err(SolveError::Unsupported(s)) => Verdict::Unproved {
            reason: s,
            statistics: stats(&m, &mem),
        },
    })
}
fn solve(
    c: &Contract,
    a: &Block,
    b: &Block,
    types: &[Width],
    limits: Limits,
    m: &mut Bdd,
    mem: &mut Memory,
) -> SResult<Verdict> {
    let count = c.inputs.len() + c.globals.len() + 2;
    if count > limits.variables as usize / 64 {
        return Err(SolveError::Budget("input variables"));
    }
    let widths = c
        .inputs
        .iter()
        .map(|t| t.bits())
        .chain(c.globals.iter().map(|g| g.width.bits()))
        .chain([64, 32])
        .collect::<Vec<_>>();
    let mut symbols = widths
        .iter()
        .map(|&n| w::constant(n, 0))
        .collect::<Vec<_>>();
    for bit in 0..64 {
        for (i, v) in symbols.iter_mut().enumerate() {
            if bit < v.len() {
                v[bit] = m.variable((bit * count + i) as u32)?;
            }
        }
    }
    let inputs = &symbols[..c.inputs.len()];
    let globals = &symbols[c.inputs.len()..count - 2];
    let fuel = &symbols[count - 2];
    let witness = &symbols[count - 1];
    let mut left = State::new(inputs, globals, fuel);
    let mut right = State::new(inputs, globals, fuel);
    execute(c, a, types, &mut left, m, mem)?;
    execute(c, b, types, &mut right, m, mem)?;
    let mut bad = m.xor(left.active, right.active)?;
    let diff = difference(m, &left.reason, &right.reason)?;
    bad = m.or(bad, diff)?;
    let diff = difference(m, &left.fuel, &right.fuel)?;
    bad = m.or(bad, diff)?;
    for (a, b) in left.globals.iter().zip(&right.globals) {
        let diff = difference(m, a, b)?;
        bad = m.or(bad, diff)?;
    }
    let normal = m.and(left.active, right.active)?;
    for (a, b) in left.outputs.iter().zip(&right.outputs) {
        let diff = difference(m, a, b)?;
        let diff = m.and(normal, diff)?;
        bad = m.or(bad, diff)?;
    }
    let mut witness_bytes = None;
    if c.memory_bytes > 0 {
        let mut addr = witness.clone();
        addr.resize(64, 0);
        let valid = w::ult(m, &addr, &w::constant(64, c.memory_bytes))?;
        let la = left.read(m, mem, &addr, 1)?;
        let rb = right.read(m, mem, &addr, 1)?;
        let diff = difference(m, &la, &rb)?;
        let diff = m.and(valid, diff)?;
        bad = m.or(bad, diff)?;
        witness_bytes = Some((la, rb));
    }
    let mut assumptions = mem.axioms;
    for assumption in &c.assumptions {
        let allowed = match *assumption {
            Assumption::FuelAtLeast(min) => {
                let low = w::ult(m, fuel, &w::constant(64, min))?;
                m.not(low)?
            }
            Assumption::InputRange { index, low, high } => {
                let v = &inputs[index];
                let below = w::ult(m, v, &w::constant(v.len(), low))?;
                let above = w::ult(m, &w::constant(v.len(), high), v)?;
                let outside = m.or(below, above)?;
                m.not(outside)?
            }
        };
        assumptions = m.and(assumptions, allowed)?;
    }
    let query = m.and(assumptions, bad)?;
    let statistics = stats(m, mem);
    let Some(model) = m.model(query) else {
        return Ok(Verdict::Equivalent(statistics));
    };
    let initial_memory = mem
        .reads
        .iter()
        .map(|(a, v)| (w::value(m, a, &model), w::value(m, v, &model) as u8))
        .collect::<BTreeMap<_, _>>()
        .into_iter()
        .collect();
    let memory_witness = witness_bytes.as_ref().map(|_| w::value(m, witness, &model));
    let before = observation(m, &left, &model, witness_bytes.as_ref().map(|p| &p.0));
    let after = observation(m, &right, &model, witness_bytes.as_ref().map(|p| &p.1));
    Ok(Verdict::Different {
        statistics,
        counterexample: Counterexample {
            inputs: inputs.iter().map(|v| w::value(m, v, &model)).collect(),
            globals: globals.iter().map(|v| w::value(m, v, &model)).collect(),
            fuel: w::value(m, fuel, &model),
            initial_memory,
            memory_witness,
            before,
            after,
        },
    })
}
