//! Bit-vector combining on typed SSA. Pure replacements retain their slots and
//! source offsets. Calls, trapping operations and store effects keep their order.
#![forbid(unsafe_code)]
mod patterns;
mod rules;
use fcmp_abi::{CompileError, ValType};
use fcmp_ir_interp::{FuncIr, Operation, Program, Step, Terminator};
use patterns::{simplify, Prior};
use rules::{constant, literal, Int};
use std::collections::{BTreeMap, HashMap, VecDeque};
#[derive(Default, Clone, Debug)]
pub struct Stats {
    pub rewrites: BTreeMap<&'static str, usize>,
    pub dead_operations: usize,
}
pub type Result<T> = std::result::Result<T, CompileError>;
/// Use the workspace's complete module validation and typed SSA lowering, then
/// publish the optimized function bodies into the production interpreter.
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Stats)> {
    let fs = fcmp_ssa_ir::from_wasm(bytes)?;
    let mut program = Program::compile(bytes)?;
    let mut stats = Stats::default();
    let mut bodies = Vec::with_capacity(fs.len());
    for f in &fs {
        bodies.push(combine(fcmp_ssa_ir::verify(f)?, &mut stats));
    }
    program.functions = bodies;
    Ok((program, stats))
}
pub fn combine(input: fcmp_ssa_ir::Verified<'_>, stats: &mut Stats) -> FuncIr {
    let mut f = input.lower();
    run(&mut f, stats);
    f
}
/// Accept the source-metered graphs produced by the compiler and other typed
/// passes. Check register bounds and uniqueness before publishing any edits.
pub fn combine_executable(exec: &mut fcmp_fuel_insert::Executable<'_>) -> Result<Stats> {
    let fs = exec.functions_mut();
    for f in fs.iter_mut() {
        let n = f.value_types.len();
        let mut defined = vec![false; n];
        let mut invalid = false;
        let mut define = |v: usize| {
            if v >= n || defined[v] {
                invalid = true;
            } else {
                defined[v] = true;
            }
        };
        for &v in f.arguments.iter().chain(&f.zeros) {
            define(v);
        }
        for b in &f.blocks {
            for &v in &b.parameters {
                define(v);
            }
            for o in b.steps.iter().filter_map(|s| s.op.as_ref()) {
                for &v in &o.outputs {
                    define(v);
                }
            }
        }
        for b in &mut f.blocks {
            for o in b.steps.iter().filter_map(|s| s.op.as_ref()) {
                invalid |= o.inputs.iter().any(|&v| v >= n || !defined[v]);
            }
            term_uses(&mut b.terminator, |v| invalid |= *v >= n || !defined[*v]);
        }
        if invalid {
            return Err(CompileError::TranslationValidationFailure(
                "inconsistent SSA register definitions".into(),
            ));
        }
    }
    let mut stats = Stats::default();
    for f in fs {
        run(f, &mut stats);
    }
    Ok(stats)
}
fn term_uses(t: &mut Terminator, mut visit: impl FnMut(&mut usize)) {
    use Terminator::*;
    match t {
        Trap => (),
        Return(v) => v.iter_mut().for_each(&mut visit),
        Jump(e) => e.arguments.iter_mut().for_each(&mut visit),
        If {
            condition,
            taken,
            otherwise,
        } => {
            visit(condition);
            taken.arguments.iter_mut().for_each(&mut visit);
            otherwise.arguments.iter_mut().for_each(&mut visit);
        }
        Table {
            selector,
            arms,
            default,
        } => {
            visit(selector);
            for e in arms.iter_mut().chain([default]) {
                e.arguments.iter_mut().for_each(&mut visit);
            }
        }
    }
}
fn count_uses(f: &mut FuncIr) -> Vec<usize> {
    let mut counts = vec![0; f.value_types.len()];
    for b in &mut f.blocks {
        for o in b.steps.iter().filter_map(|s| s.op.as_ref()) {
            for &v in &o.inputs {
                counts[v] += 1;
            }
        }
        term_uses(&mut b.terminator, |v| counts[*v] += 1);
    }
    counts
}
fn representative(aliases: &mut [usize], mut i: usize) -> usize {
    while aliases[i] != i {
        aliases[i] = aliases[aliases[i]];
        i = aliases[i];
    }
    i
}
enum Replacement {
    Alias(usize),
    Const(u32, u64),
    Op(Int, Vec<usize>),
}
use Replacement::*;
struct Rewrite {
    rule: &'static str,
    new: Replacement,
    earlier: Option<(usize, Replacement)>,
}
fn action(rule: &'static str, new: Replacement) -> Rewrite {
    Rewrite {
        rule,
        new,
        earlier: None,
    }
}
fn replace(
    step: &mut Step,
    r: Replacement,
    aliases: &mut [usize],
    uses: &mut [usize],
    expressions: &mut [Option<Operation>],
) {
    let Some(o) = step.op.as_mut() else {
        return;
    };
    let id = o.outputs[0];
    match r {
        Alias(x) => {
            aliases[id] = x;
            uses[x] = uses[x].saturating_add(uses[id]);
            step.op = None;
        }
        Const(w, n) => {
            o.opcode = constant(w, n);
            o.inputs.clear();
        }
        Op(t, args) => {
            for &v in &args {
                uses[v] = uses[v].saturating_add(1);
            }
            o.opcode = t.opcode();
            o.inputs = args;
        }
    }
    expressions[id] = step.op.clone();
}
fn run(f: &mut FuncIr, stats: &mut Stats) {
    let n = f.value_types.len();
    let mut zero = vec![false; n];
    for &v in &f.zeros {
        zero[v] = matches!(f.value_types[v], ValType::I32 | ValType::I64);
    }
    loop {
        let mut changed = false;
        let mut uses = count_uses(f);
        let mut aliases: Vec<_> = (0..n).collect();
        let mut expressions = vec![None; n];
        for b in &f.blocks {
            for o in b.steps.iter().filter_map(|s| s.op.as_ref()) {
                if let [id] = o.outputs[..] {
                    if literal(&o.opcode).is_some() || Int::decode(&o.opcode).is_some() {
                        expressions[id] = Some(o.clone());
                    }
                }
            }
        }
        for block in &mut f.blocks {
            let mut defs = HashMap::new();
            for i in 0..block.steps.len() {
                let (prev, current) = block.steps.split_at_mut(i);
                let now = &mut current[0];
                let Some(o) = &now.op else {
                    continue;
                };
                let [id] = o.outputs[..] else {
                    continue;
                };
                let p = Prior {
                    expressions: &expressions,
                    defs: &defs,
                    zero: &zero,
                };
                let rewrite =
                    Int::decode(&o.opcode).and_then(|t| simplify(t, &o.inputs, &p, &uses));
                if let Some(change) = rewrite {
                    if let Some((older, r)) = change.earlier {
                        replace(
                            &mut prev[defs[&older]],
                            r,
                            &mut aliases,
                            &mut uses,
                            &mut expressions,
                        );
                    }
                    replace(now, change.new, &mut aliases, &mut uses, &mut expressions);
                    *stats.rewrites.entry(change.rule).or_default() += 1;
                    changed = true;
                }
                defs.insert(id, i);
            }
        }
        if !changed {
            break;
        }
        for b in &mut f.blocks {
            for o in b.steps.iter_mut().filter_map(|s| s.op.as_mut()) {
                for v in &mut o.inputs {
                    *v = representative(&mut aliases, *v);
                }
            }
            term_uses(&mut b.terminator, |v| *v = representative(&mut aliases, *v));
        }
    }
    let mut uses = count_uses(f);
    let mut def = vec![None; n];
    let mut dead = VecDeque::new();
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, s) in block.steps.iter().enumerate() {
            if let Some(o) = &s.op {
                if (literal(&o.opcode).is_some() || Int::decode(&o.opcode).is_some())
                    && o.outputs.len() == 1
                {
                    let v = o.outputs[0];
                    def[v] = Some((b, i));
                    if uses[v] == 0 {
                        dead.push_back(v);
                    }
                }
            }
        }
    }
    while let Some(v) = dead.pop_front() {
        if let Some((b, i)) = def[v] {
            if let Some(o) = f.blocks[b].steps[i].op.take() {
                stats.dead_operations += 1;
                for x in o.inputs {
                    uses[x] -= 1;
                    if uses[x] == 0 && def[x].is_some() {
                        dead.push_back(x);
                    }
                }
            }
        }
    }
}
