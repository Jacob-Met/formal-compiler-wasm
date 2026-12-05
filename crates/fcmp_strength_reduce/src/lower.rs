use crate::{bad, Executable, Kind, Plan, Result, Sequence, ValType, Width};
use fcmp_cfg_lifter::{Block, Edge, FuncIr, Opcode, Operation, Scalar, Step, Terminator};
use fcmp_instr_scalar::Immediate;
use std::collections::{BTreeMap, HashMap, VecDeque};
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub divisions: usize,
    pub remainders: usize,
    pub magic_multipliers: usize,
    pub power_of_two: usize,
    pub overflow_guards: usize,
    pub zero_divisors_retained: usize,
    pub shifts_reduced: usize,
    pub added_steps: usize,
}
impl Stats {
    fn append(&mut self, b: Self) {
        self.divisions += b.divisions;
        self.remainders += b.remainders;
        self.magic_multipliers += b.magic_multipliers;
        self.power_of_two += b.power_of_two;
        self.overflow_guards += b.overflow_guards;
        self.zero_divisors_retained += b.zero_divisors_retained;
        self.shifts_reduced += b.shifts_reduced;
        self.added_steps += b.added_steps;
    }
}
fn clone_graph(f: &FuncIr) -> FuncIr {
    FuncIr {
        function_index: f.function_index,
        signature: f.signature.clone(),
        value_types: f.value_types.clone(),
        arguments: f.arguments.clone(),
        zeros: f.zeros.clone(),
        entry: f.entry,
        blocks: f
            .blocks
            .iter()
            .map(|b| Block {
                parameters: b.parameters.clone(),
                steps: b.steps.clone(),
                terminator: b.terminator.clone(),
            })
            .collect(),
    }
}
/// Transform the executable graphs consumed by fcmp_ir_interp. The caller's
/// graphs must already be valid SSA. Candidate shapes, IDs, edge types and
/// unique definitions are checked; this is not a general dominance verifier.
/// Source fuel is represented by pre-existing explicit barriers. Never apply
/// these expansions to the interpreter's unmetered, per-step-fuel graphs.
/// All functions are staged so a reported error leaves the executable unchanged.
pub fn reduce_executable(executable: &mut Executable<'_>) -> Result<Stats> {
    let functions = executable.functions_mut();
    let mut staged = functions.iter().map(clone_graph).collect::<Vec<_>>();
    let mut stats = Stats::default();
    for f in &mut staged {
        stats.append(reduce_function(f)?);
    }
    for (destination, source) in functions.iter_mut().zip(staged) {
        *destination = source;
    }
    Ok(stats)
}
fn ty(w: Width) -> ValType {
    match w {
        Width::I32 => ValType::I32,
        Width::I64 => ValType::I64,
    }
}
fn constants(f: &FuncIr) -> Result<Vec<Option<u64>>> {
    if f.value_types.len() > 4_000_000 || f.blocks.len() > 1_000_000 || f.entry >= f.blocks.len() {
        return Err(bad("SSA resource bound or missing entry"));
    }
    let mut defs = vec![false; f.value_types.len()];
    let mut known = vec![None; f.value_types.len()];
    let mut define = |id: usize| -> Result<()> {
        let used = defs
            .get_mut(id)
            .ok_or_else(|| bad("definition ID outside value table"))?;
        if *used {
            return Err(bad("multiple SSA definitions"));
        }
        *used = true;
        Ok(())
    };
    if f.arguments.len() != f.signature.params.len() {
        return Err(bad("argument arity"));
    }
    for (&id, t) in f.arguments.iter().zip(&f.signature.params) {
        define(id)?;
        if f.value_types.get(id) != Some(t) {
            return Err(bad("argument type"));
        }
    }
    for &id in &f.zeros {
        define(id)?;
        if matches!(f.value_types[id], ValType::I32 | ValType::I64) {
            known[id] = Some(0);
        }
    }
    for block in &f.blocks {
        for &id in &block.parameters {
            define(id)?;
        }
        for step in &block.steps {
            if let Some(op) = &step.op {
                for &id in &op.outputs {
                    define(id)?;
                }
                if let Opcode::Scalar(i) = &op.opcode {
                    let c = match (i.opcode, &i.immediate) {
                        (0x41, Immediate::Bits32(n)) => Some((ValType::I32, u64::from(*n))),
                        (0x42, Immediate::Bits64(n)) => Some((ValType::I64, *n)),
                        _ => None,
                    };
                    if let Some((t, n)) = c {
                        if !op.inputs.is_empty()
                            || op.outputs.len() != 1
                            || f.value_types.get(op.outputs[0]) != Some(&t)
                        {
                            return Err(bad("constant shape"));
                        }
                        known[op.outputs[0]] = Some(n);
                    }
                }
            }
        }
    }
    drop(define);
    let get = |id: usize| -> Result<ValType> {
        if !defs.get(id).copied().unwrap_or(false) {
            return Err(bad("SSA use without a definition"));
        }
        Ok(f.value_types[id])
    };
    let mut joins: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for block in &f.blocks {
        for step in &block.steps {
            if let Some(op) = &step.op {
                for &id in &op.inputs {
                    get(id)?;
                }
            }
        }
        match &block.terminator {
            Terminator::If { condition, .. }
            | Terminator::Table {
                selector: condition,
                ..
            } => {
                if get(*condition)? != ValType::I32 {
                    return Err(bad("non-i32 branch selector"));
                }
            }
            Terminator::Return(values) => {
                if values.len() != f.signature.results.len() {
                    return Err(bad("return arity"));
                }
                for (&v, t) in values.iter().zip(&f.signature.results) {
                    if get(v)? != *t {
                        return Err(bad("return type"));
                    }
                }
            }
            _ => {}
        }
        for edge in block.terminator.edges() {
            let target = f
                .blocks
                .get(edge.target)
                .ok_or_else(|| bad("missing edge target"))?;
            if edge.arguments.len() != target.parameters.len() {
                return Err(bad("edge arity"));
            }
            for (&arg, &param) in edge.arguments.iter().zip(&target.parameters) {
                if get(arg)? != get(param)? {
                    return Err(bad("edge type"));
                }
                joins.entry(param).or_default().push(arg);
            }
        }
    }
    let mut users: HashMap<usize, Vec<usize>> = HashMap::new();
    for (&param, args) in &joins {
        for &arg in args {
            users.entry(arg).or_default().push(param);
        }
    }
    let mut pending: VecDeque<_> = known
        .iter()
        .enumerate()
        .filter_map(|(i, x)| x.map(|_| i))
        .collect();
    while let Some(value) = pending.pop_front() {
        for &param in users.get(&value).map(Vec::as_slice).unwrap_or(&[]) {
            if known[param].is_some() {
                continue;
            }
            let args = &joins[&param];
            let Some(v) = known[args[0]] else { continue };
            if args.iter().all(|&id| known[id] == Some(v)) {
                known[param] = Some(v);
                pending.push_back(param);
            }
        }
    }
    Ok(known)
}

struct Emit<'a> {
    types: &'a mut Vec<ValType>,
    steps: &'a mut Vec<Step>,
    offset: usize,
}
impl Emit<'_> {
    fn fresh(&mut self, t: ValType) -> Result<usize> {
        if self.types.len() >= 4_000_000 {
            return Err(bad("strength reduction value budget"));
        }
        let id = self.types.len();
        self.types.push(t);
        Ok(id)
    }
    fn raw(&mut self, opc: u8, imm: Immediate, inputs: &[usize], out: usize) {
        self.steps.push(Step {
            offset: self.offset,
            op: Some(Operation {
                opcode: Opcode::Scalar(Scalar {
                    opcode: opc,
                    subopcode: None,
                    immediate: imm,
                }),
                inputs: inputs.to_vec(),
                outputs: vec![out],
            }),
        });
    }
    fn value(&mut self, t: ValType, opc: u8, imm: Immediate, inputs: &[usize]) -> Result<usize> {
        let id = self.fresh(t)?;
        self.raw(opc, imm, inputs, id);
        Ok(id)
    }
    fn constant(&mut self, w: Width, n: u64) -> Result<usize> {
        match w {
            Width::I32 => self.value(ValType::I32, 0x41, Immediate::Bits32(n as u32), &[]),
            Width::I64 => self.value(ValType::I64, 0x42, Immediate::Bits64(n), &[]),
        }
    }
    fn bin(&mut self, w: Width, opc32: u8, a: usize, b: usize) -> Result<usize> {
        self.value(
            ty(w),
            if w == Width::I32 { opc32 } else { opc32 + 0x12 },
            Immediate::None,
            &[a, b],
        )
    }
    fn shift(&mut self, w: Width, opc32: u8, a: usize, k: u32) -> Result<usize> {
        if k == 0 {
            return Ok(a);
        }
        let count = self.constant(w, u64::from(k))?;
        self.bin(w, opc32, a, count)
    }
    fn copy(&mut self, w: Width, source: usize, destination: usize) -> Result<()> {
        let z = self.constant(w, 0)?;
        self.raw(
            if w == Width::I32 { 0x6a } else { 0x7c },
            Immediate::None,
            &[source, z],
            destination,
        );
        Ok(())
    }
    fn negate(&mut self, w: Width, n: usize) -> Result<usize> {
        let z = self.constant(w, 0)?;
        self.bin(w, 0x6b, z, n)
    }
    fn high(&mut self, w: Width, signed: bool, n: usize, m: u64) -> Result<usize> {
        if w == Width::I32 {
            let b = self.constant(w, m)?;
            let extension = if signed { 0xac } else { 0xad };
            let a = self.value(ValType::I64, extension, Immediate::None, &[n])?;
            let b = self.value(ValType::I64, extension, Immediate::None, &[b])?;
            let product = self.bin(Width::I64, 0x6c, a, b)?;
            let high = self.shift(Width::I64, if signed { 0x75 } else { 0x76 }, product, 32)?;
            return self.value(ValType::I32, 0xa7, Immediate::None, &[high]);
        }

        // Four limb products. Propagate carries before discarding source limbs.
        let mask = self.constant(w, 0xffff_ffff)?;
        let lo = self.bin(w, 0x71, n, mask)?;
        let hi = self.shift(w, 0x76, n, 32)?;
        let ml = self.constant(w, m & 0xffff_ffff)?;
        let mh = self.constant(w, m >> 32)?;
        let ll = self.bin(w, 0x6c, lo, ml)?;
        let carry = self.shift(w, 0x76, ll, 32)?;
        let hl = self.bin(w, 0x6c, hi, ml)?;
        let t = self.bin(w, 0x6a, hl, carry)?;
        let middle = self.bin(w, 0x71, t, mask)?;
        let c2 = self.shift(w, 0x76, t, 32)?;
        let lh = self.bin(w, 0x6c, lo, mh)?;
        let t2 = self.bin(w, 0x6a, lh, middle)?;
        let c3 = self.shift(w, 0x76, t2, 32)?;
        let hh = self.bin(w, 0x6c, hi, mh)?;
        let sum = self.bin(w, 0x6a, hh, c2)?;
        let mut result = self.bin(w, 0x6a, sum, c3)?;
        if signed {
            let sign = self.shift(w, 0x75, n, 63)?;
            let multiplier = self.constant(w, m)?;
            let correction = self.bin(w, 0x71, sign, multiplier)?;
            result = self.bin(w, 0x6b, result, correction)?;
            if m >> 63 != 0 {
                result = self.bin(w, 0x6b, result, n)?;
            }
        }
        Ok(result)
    }
    fn plan(&mut self, p: Plan, n: usize) -> Result<usize> {
        let w = p.width();
        let bits = w.bits();
        let q = match p.sequence() {
            Sequence::Zero => return self.constant(w, 0),
            Sequence::CheckedNegation => self.negate(w, n)?,
            Sequence::UnsignedShift { shift } => {
                if p.kind().rem() {
                    let mask = self.constant(w, (1u64 << shift) - 1)?;
                    return self.bin(w, 0x71, n, mask);
                }
                self.shift(w, 0x76, n, shift)?
            }
            Sequence::UnsignedMagic {
                multiplier,
                shift,
                add,
            } => {
                let mut q = self.high(w, false, n, multiplier)?;
                if add {
                    let difference = self.bin(w, 0x6b, n, q)?;
                    let half = self.shift(w, 0x76, difference, 1)?;
                    q = self.bin(w, 0x6a, half, q)?;
                }
                self.shift(w, 0x76, q, shift)?
            }
            Sequence::SignedShift { shift, negative } => {
                let sign = self.shift(w, 0x75, n, bits - 1)?;
                let mask = self.constant(w, (1u64 << shift) - 1)?;
                let bias = self.bin(w, 0x71, sign, mask)?;
                let biased = self.bin(w, 0x6a, n, bias)?;
                let q = self.shift(w, 0x75, biased, shift)?;
                if negative {
                    self.negate(w, q)?
                } else {
                    q
                }
            }
            Sequence::SignedMagic {
                multiplier,
                shift,
                adjust,
            } => {
                let mut q = self.high(w, true, n, multiplier)?;
                if adjust == 1 {
                    q = self.bin(w, 0x6a, q, n)?;
                } else if adjust == -1 {
                    q = self.bin(w, 0x6b, q, n)?;
                }
                q = self.shift(w, 0x75, q, shift)?;
                let sign = self.shift(w, 0x76, q, bits - 1)?;
                self.bin(w, 0x6a, q, sign)?
            }
        };
        if p.kind().rem() {
            let d = self.constant(w, p.divisor())?;
            let product = self.bin(w, 0x6c, q, d)?;
            self.bin(w, 0x6b, n, product)
        } else {
            Ok(q)
        }
    }
}

fn div_kind(opcode: u8) -> Option<(Width, Kind)> {
    Some(match opcode {
        0x6d => (Width::I32, Kind::SignedDiv),
        0x6e => (Width::I32, Kind::UnsignedDiv),
        0x6f => (Width::I32, Kind::SignedRem),
        0x70 => (Width::I32, Kind::UnsignedRem),
        0x7f => (Width::I64, Kind::SignedDiv),
        0x80 => (Width::I64, Kind::UnsignedDiv),
        0x81 => (Width::I64, Kind::SignedRem),
        0x82 => (Width::I64, Kind::UnsignedRem),
        _ => return None,
    })
}
fn candidate_shape(f: &FuncIr, op: &Operation, w: Width) -> Result<()> {
    if op.inputs.len() != 2
        || op.outputs.len() != 1
        || op
            .inputs
            .iter()
            .chain(&op.outputs)
            .any(|&id| f.value_types.get(id) != Some(&ty(w)))
    {
        return Err(bad("integer strength-reduction operand shape"));
    }
    if let Opcode::Scalar(i) = &op.opcode {
        if i.subopcode.is_some() || i.immediate != Immediate::None {
            return Err(bad("integer arithmetic has an immediate"));
        }
    }
    Ok(())
}

fn overflow_only_blocks(f: &FuncIr, known: &[Option<u64>]) -> Vec<bool> {
    let mut comparisons = HashMap::new();
    let mut incoming = vec![Vec::new(); f.blocks.len()];
    for block in &f.blocks {
        for edge in block.terminator.edges() {
            incoming[edge.target].push(&block.terminator);
        }
        for step in &block.steps {
            if let Some(op) = &step.op {
                if let Opcode::Scalar(i) = &op.opcode {
                    if matches!(i.opcode, 0x46 | 0x51)
                        && op.inputs.len() == 2
                        && op.outputs.len() == 1
                    {
                        comparisons.insert(op.outputs[0], (i.opcode, op.inputs[0], op.inputs[1]));
                    }
                }
            }
        }
    }
    f.blocks
        .iter()
        .enumerate()
        .map(|(index, block)| {
            if index == f.entry
                || !block.parameters.is_empty()
                || block.steps.len() != 1
                || !matches!(block.terminator, Terminator::Trap)
                || incoming[index].is_empty()
            {
                return false;
            }
            let Some(op) = &block.steps[0].op else {
                return false;
            };
            let Opcode::Scalar(i) = &op.opcode else {
                return false;
            };
            let Some((width, Kind::SignedDiv)) = div_kind(i.opcode) else {
                return false;
            };
            if op.inputs.len() != 2
                || op.outputs.len() != 1
                || op
                    .inputs
                    .iter()
                    .chain(&op.outputs)
                    .any(|&v| f.value_types[v] != ty(width))
                || i.subopcode.is_some()
                || i.immediate != Immediate::None
                || known[op.inputs[1]] != Some(width.mask())
            {
                return false;
            }
            let numerator = op.inputs[0];
            let minimum = Some(1u64 << (width.bits() - 1));
            incoming[index].iter().all(|term| {
                let Terminator::If {
                    condition,
                    taken,
                    otherwise,
                } = term
                else {
                    return false;
                };
                if taken.target != index || otherwise.target == index {
                    return false;
                }
                let Some(&(opc, a, b)) = comparisons.get(condition) else {
                    return false;
                };
                opc == if width == Width::I32 { 0x46 } else { 0x51 }
                    && ((a == numerator && known[b] == minimum)
                        || (b == numerator && known[a] == minimum))
            })
        })
        .collect()
}
fn reduce_function(f: &mut FuncIr) -> Result<Stats> {
    let known = constants(f)?;
    let protected = overflow_only_blocks(f, &known);
    let before: usize = f.blocks.iter().map(|b| b.steps.len()).sum();
    let original_blocks = f.blocks.len();
    let mut stats = Stats::default();
    for index in 0..original_blocks {
        if protected[index] {
            continue;
        }
        let steps = std::mem::take(&mut f.blocks[index].steps);
        let term = std::mem::replace(&mut f.blocks[index].terminator, Terminator::Trap);
        let mut current = index;
        for step in steps {
            let Some(op) = &step.op else {
                f.blocks[current].steps.push(step);
                continue;
            };
            let Opcode::Scalar(scalar) = &op.opcode else {
                f.blocks[current].steps.push(step);
                continue;
            };
            if let Some((width, kind)) = div_kind(scalar.opcode) {
                candidate_shape(f, op, width)?;
                let Some(divisor) = known[op.inputs[1]] else {
                    f.blocks[current].steps.push(step);
                    continue;
                };
                if divisor == 0 {
                    stats.zero_divisors_retained += 1;
                    f.blocks[current].steps.push(step);
                    continue;
                }
                let plan = Plan::new(width, kind, divisor)?;
                if kind.rem() {
                    stats.remainders += 1
                } else {
                    stats.divisions += 1
                }
                match plan.sequence() {
                    Sequence::UnsignedMagic { .. } | Sequence::SignedMagic { .. } => {
                        stats.magic_multipliers += 1
                    }
                    Sequence::SignedShift { .. } | Sequence::UnsignedShift { .. } => {
                        stats.power_of_two += 1
                    }
                    _ => {}
                }
                if plan.sequence() == Sequence::CheckedNegation {
                    if f.blocks.len() > 999_998 {
                        return Err(bad("strength reduction block budget"));
                    }
                    let (condition, exception_result) = {
                        let mut e = Emit {
                            types: &mut f.value_types,
                            steps: &mut f.blocks[current].steps,
                            offset: step.offset,
                        };
                        let minimum = e.constant(width, 1u64 << (width.bits() - 1))?;
                        let equal = e.value(
                            ValType::I32,
                            if width == Width::I32 { 0x46 } else { 0x51 },
                            Immediate::None,
                            &[op.inputs[0], minimum],
                        )?;
                        (equal, e.fresh(ty(width))?)
                    };
                    let trap = f.blocks.len();
                    let continuation = trap + 1;
                    let mut exception = op.clone();
                    exception.outputs = vec![exception_result];
                    f.blocks.push(Block {
                        parameters: vec![],
                        steps: vec![Step {
                            offset: step.offset,
                            op: Some(exception),
                        }],
                        terminator: Terminator::Trap,
                    });
                    f.blocks.push(Block {
                        parameters: vec![],
                        steps: vec![],
                        terminator: Terminator::Trap,
                    });
                    f.blocks[current].terminator = Terminator::If {
                        condition,
                        taken: Edge {
                            target: trap,
                            arguments: vec![],
                        },
                        otherwise: Edge {
                            target: continuation,
                            arguments: vec![],
                        },
                    };
                    current = continuation;
                    stats.overflow_guards += 1;
                }
                let mut e = Emit {
                    types: &mut f.value_types,
                    steps: &mut f.blocks[current].steps,
                    offset: step.offset,
                };
                let result = e.plan(plan, op.inputs[0])?;
                e.copy(width, result, op.outputs[0])?;
            } else if matches!(scalar.opcode,0x74..=0x76|0x86..=0x88) {
                let width = if scalar.opcode < 0x80 {
                    Width::I32
                } else {
                    Width::I64
                };
                candidate_shape(f, op, width)?;
                let Some(count) = known[op.inputs[1]] else {
                    f.blocks[current].steps.push(step);
                    continue;
                };
                let masked = count & u64::from(width.bits() - 1);
                if count == masked && masked != 0 {
                    f.blocks[current].steps.push(step);
                    continue;
                }
                let mut e = Emit {
                    types: &mut f.value_types,
                    steps: &mut f.blocks[current].steps,
                    offset: step.offset,
                };
                if masked == 0 {
                    e.copy(width, op.inputs[0], op.outputs[0])?;
                } else {
                    let k = e.constant(width, masked)?;
                    e.raw(
                        scalar.opcode,
                        Immediate::None,
                        &[op.inputs[0], k],
                        op.outputs[0],
                    );
                }
                stats.shifts_reduced += 1;
            } else {
                f.blocks[current].steps.push(step);
            }
        }
        f.blocks[current].terminator = term;
    }
    let after: usize = f.blocks.iter().map(|b| b.steps.len()).sum();
    stats.added_steps = after.saturating_sub(before);
    constants(f)?;
    Ok(stats)
}
