use super::*;
use fcmp_tv_smt_checker::{check, Assumption, Block as TVBlock, Contract, Inst, Width};

pub(super) fn width(ty: ValType) -> Option<Width> {
    match ty {
        ValType::I32 | ValType::F32 => Some(Width::I32),
        ValType::I64 | ValType::F64 => Some(Width::I64),
        _ => None,
    }
}

// Congruence abstraction: each total expression is an unconstrained bit-vector.
// Only identical opcodes (including immediates), ordered operands and types
// share an atom. Equivalence for every assignment implies equivalence for the
// concrete deterministic Wasm operations. This avoids bit-blasting a moved mul.
#[derive(PartialEq)]
enum Term {
    Input(usize),
    Apply(Opcode, Vec<usize>),
    Select(usize, usize, usize),
}
struct Types<'a> {
    original: &'a [ValType],
    added: &'a [ValType],
}
impl Types<'_> {
    fn get(&self, i: usize) -> Option<ValType> {
        if i < self.original.len() {
            self.original.get(i).copied()
        } else {
            self.added.get(i - self.original.len()).copied()
        }
    }
}
#[derive(Default)]
struct Terms(Vec<(Term, Width)>);
impl Terms {
    fn id(&mut self, term: Term, w: Width) -> usize {
        if let Some(i) = self.0.iter().position(|x| x.0 == term && x.1 == w) {
            return i;
        }
        let i = self.0.len();
        self.0.push((term, w));
        i
    }
    fn read(
        &mut self,
        values: &mut BTreeMap<usize, usize>,
        v: usize,
        types: &Types,
    ) -> Option<usize> {
        if let Some(&id) = values.get(&v) {
            return Some(id);
        }
        let id = self.id(Term::Input(v), width(types.get(v)?)?);
        values.insert(v, id);
        Some(id)
    }
    fn trace(
        &mut self,
        types: &Types,
        entry: Option<(&Block, &Edge)>,
        steps: &[Step],
        exit: &[usize],
    ) -> Option<Vec<usize>> {
        let mut values = BTreeMap::new();
        if let Some((arm, edge)) = entry {
            // Edge transport reads all incoming values simultaneously.
            for (&parameter, &argument) in arm.parameters.iter().zip(&edge.arguments) {
                let id = self.id(Term::Input(argument), width(types.get(argument)?)?);
                values.insert(parameter, id);
            }
        }
        for op in steps.iter().filter_map(|s| s.op.as_ref()) {
            if !total(op) {
                return None;
            }
            let [dst] = *op.outputs.as_slice() else {
                return None;
            };
            let args: Vec<_> = op
                .inputs
                .iter()
                .map(|&v| self.read(&mut values, v, types))
                .collect::<Option<_>>()?;
            let term = match &op.opcode {
                Opcode::Scalar(s) if matches!(s.opcode, 0x1b | 0x1c) => {
                    let [yes, no, cond] = *args.as_slice() else {
                        return None;
                    };
                    Term::Select(cond, yes, no)
                }
                _ => Term::Apply(op.opcode.clone(), args),
            };
            let id = self.id(term, width(types.get(dst)?)?);
            values.insert(dst, id);
        }
        exit.iter()
            .map(|&v| self.read(&mut values, v, types))
            .collect()
    }
    fn lower(&self) -> (Vec<Width>, Vec<Inst>, Vec<usize>) {
        let mut inputs = Vec::new();
        let mut reg = vec![0; self.0.len()];
        for (id, (t, w)) in self.0.iter().enumerate() {
            if !matches!(t, Term::Select(..)) {
                reg[id] = inputs.len();
                inputs.push(*w);
            }
        }
        let mut inst = Vec::new();
        for (id, (t, _)) in self.0.iter().enumerate() {
            if let Term::Select(cond, yes, no) = *t {
                let dst = inputs.len() + inst.len();
                inst.push(Inst::Select {
                    dst,
                    condition: reg[cond],
                    yes: reg[yes],
                    no: reg[no],
                });
                reg[id] = dst;
            }
        }
        (inputs, inst, reg)
    }
}

pub(super) fn equivalent(
    f: &FuncIr,
    condition: usize,
    arms: [&Edge; 2],
    exits: [&Edge; 2],
    p: &Candidate,
    limits: Limits,
) -> Result<bool> {
    // Bound per-site validation work for wide loop-carried/call interfaces.
    if exits[0].arguments.len() > 32 || arms.iter().any(|e| e.arguments.len() > 32) {
        return Ok(false);
    }
    let types = Types {
        original: &f.value_types,
        added: &p.types,
    };
    for i in 0..2 {
        let mut terms = Terms::default();
        let cond = terms.id(Term::Input(condition), Width::I32);
        let b = &f.blocks[arms[i].target];
        let Some(original) = terms.trace(&types, Some((b, arms[i])), &b.steps, &exits[i].arguments)
        else {
            return Ok(false);
        };
        let Some(candidate) = terms.trace(&types, None, &p.appended, &p.edge.arguments) else {
            return Ok(false);
        };
        let (inputs, inst, reg) = terms.lower();
        let charge = inputs.len() + inst.len();
        let block = |values: Vec<usize>, n: usize| {
            // No operation here observes fuel, mutates the store or traps.
            // On exhaustion any partial pure prefix leaves zero fuel and no effects.
            let mut instructions = inst.clone();
            instructions.push(Inst::Const {
                dst: charge,
                width: Width::I64,
                bits: n as u64,
            });
            instructions.push(Inst::Charge { cost: charge });
            TVBlock {
                instructions,
                outputs: values.into_iter().map(|id| reg[id]).collect(),
            }
        };
        let (low, high) = if i == 0 { (1, u32::MAX as u64) } else { (0, 0) };
        let c = Contract {
            inputs,
            assumptions: vec![Assumption::InputRange {
                index: reg[cond],
                low,
                high,
            }],
            ..Default::default()
        };
        if !check(
            &c,
            &block(original, b.steps.len() + p.reused_header_slots),
            &block(candidate, p.appended.len()),
            limits,
        )?
        .is_proved()
        {
            return Ok(false);
        }
    }
    Ok(true)
}
