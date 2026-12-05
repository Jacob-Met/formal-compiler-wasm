//! Forward successful Wasm memory accesses on the verified SSA control-flow graph.
//! Availability is intersected on every reachable incoming edge. A contained
//! subsequent access cannot trap on bounds after the covering access succeeds.
//! A load lacking that proof remains at its original source step.
#![forbid(unsafe_code)]
mod extract;
mod facts;
use facts::Info;
use fcmp_abi::CompileError;
use fcmp_domtree::DominatorTree;
use fcmp_ir_interp::{FuncIr, Program, Terminator};
use fcmp_ssa_ir::{from_wasm, verify, Function};
type Result<T> = std::result::Result<T, CompileError>;
#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stats {
    pub forwarded_stores: usize,
    pub redundant_loads: usize,
    pub slices: usize,
}
fn alias(table: &[usize], mut v: usize) -> usize {
    while table[v] != v {
        v = table[v]
    }
    v
}
fn rewrite(ir: &mut FuncIr, table: &[usize]) {
    let uses = |vs: &mut Vec<usize>| {
        for v in vs {
            *v = alias(table, *v)
        }
    };
    for b in &mut ir.blocks {
        for step in &mut b.steps {
            if let Some(op) = &mut step.op {
                uses(&mut op.inputs)
            }
        }
        match &mut b.terminator {
            Terminator::Jump(e) => uses(&mut e.arguments),
            Terminator::If {
                condition,
                taken,
                otherwise,
            } => {
                *condition = alias(table, *condition);
                uses(&mut taken.arguments);
                uses(&mut otherwise.arguments)
            }
            Terminator::Table {
                selector,
                arms,
                default,
            } => {
                *selector = alias(table, *selector);
                for e in arms {
                    uses(&mut e.arguments)
                }
                uses(&mut default.arguments)
            }
            Terminator::Return(values) => uses(values),
            Terminator::Trap => {}
        }
    }
}
/// Compile-time pure operators must fit existing source fuel events. Expression
/// temporaries may occupy earlier vacant steps in the same block, after their
/// inputs become available. No extra step is charged and no effect can move.
fn placement(
    ir: &FuncIr,
    info: &Info,
    b: usize,
    s: usize,
    plan: &extract::Plan,
) -> Option<Vec<usize>> {
    let mut free = (0..=s).filter(|&j| j == s || ir.blocks[b].steps[j].op.is_none());
    let mut where_at = vec![];
    for expr in &plan.exprs {
        let slot = free.find(|&slot| {
            expr.op.inputs.iter().all(|&v| {
                info.defs
                    .get(v)
                    .and_then(|p| *p)
                    .is_none_or(|(block, def)| block != b || def.is_none_or(|d| d < slot))
            })
        })?;
        where_at.push(slot)
    }
    Some(where_at)
}
pub fn optimize(function: &Function) -> Result<(FuncIr, Stats)> {
    let mut ir = verify(function)?.lower();
    let dom = DominatorTree::from_function(&ir)?;
    let info = Info::new(&ir, &dom);
    let mut states = facts::incoming(&ir, &info);
    let mut table: Vec<_> = (0..ir.value_types.len()).collect();
    let mut stats = Stats::default();
    for &b in dom.reverse_postorder() {
        let Some(mut set) = states[b].take() else {
            continue;
        };
        for s in 0..ir.blocks[b].steps.len() {
            let Some(op) = ir.blocks[b].steps[s].op.clone() else {
                continue;
            };
            if let Some(load) = info.access(&op, b, s).filter(|f| f.code < 0x36) {
                let mut choices: Vec<_> = set
                    .iter()
                    .copied()
                    .filter(|f| {
                        f.range.contains(load.range)
                            && dom.dominates(f.block, b)
                            && (f.block != b || f.step < s)
                    })
                    .collect();
                choices.sort_by_key(|f| (f.range.width, std::cmp::Reverse(f.step)));
                for f in choices {
                    let Some(plan) = extract::plan(
                        f,
                        load,
                        ir.value_types[f.value],
                        ir.value_types[load.value],
                        ir.value_types.len(),
                    ) else {
                        continue;
                    };
                    let Some(slots) = placement(&ir, &info, b, s, &plan) else {
                        continue;
                    };
                    ir.blocks[b].steps[s].op = None;
                    if !plan.exprs.is_empty() {
                        stats.slices += 1
                    }
                    for (slot, expr) in slots.into_iter().zip(plan.exprs) {
                        table.push(ir.value_types.len());
                        ir.value_types.push(expr.ty);
                        ir.blocks[b].steps[slot].op = Some(expr.op)
                    }
                    table[load.value] = plan.result;
                    if f.code < 0x36 {
                        stats.redundant_loads += 1
                    } else {
                        stats.forwarded_stores += 1
                    }
                    break;
                }
            }
            facts::transfer(&mut set, &info, &op, b, s)
        }
    }
    rewrite(&mut ir, &table);
    Ok((ir, stats))
}
/// Validate the binary and install the optimized functions in the existing
/// interpreter. Imports, initialization, memory, and dynamic fuel use its native APIs.
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Stats)> {
    let typed = from_wasm(bytes)?;
    let mut p = Program::compile(bytes)?;
    let mut stats = Stats::default();
    p.functions = typed
        .iter()
        .map(|f| {
            let (ir, s) = optimize(f)?;
            stats.forwarded_stores += s.forwarded_stores;
            stats.redundant_loads += s.redundant_loads;
            stats.slices += s.slices;
            Ok(ir)
        })
        .collect::<Result<_>>()?;
    Ok((p, stats))
}
