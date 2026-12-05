//! Dominator-scoped common subexpression elimination over validated Wasm SSA.
#![forbid(unsafe_code)]
mod globals;
mod key;

use fcmp_abi::{CompileError, ValType};
use fcmp_domtree::DominatorTree;
use fcmp_ir_interp::Program;
use fcmp_ssa_ir::{from_wasm, verify, Function, JumpTarget, Terminator, ValueId};
use key::{shape, Shape};
use std::collections::HashMap;

type Result<T> = std::result::Result<T, CompileError>;

/// Compile the original module metadata (including its start function) and
/// install the rewritten, verified CFGs before any instantiation or invocation.
pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, usize)> {
    let immutable = globals::immutable_globals(bytes)?;
    let mut functions = from_wasm(bytes)?;
    let mut program = Program::compile(bytes)?;
    if functions.len() != program.functions.len() {
        return Err(CompileError::TranslationValidationFailure(
            "SSA and interpreter function counts differ".into(),
        ));
    }
    let mut eliminated = 0;
    for (ir, f) in program.functions.iter_mut().zip(&mut functions) {
        eliminated += optimize(f, &immutable)?;
        *ir = verify(f)?.lower();
    }
    Ok((program, eliminated))
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct Expression(Shape, ValType, Vec<ValueId>);

enum Visit {
    Enter(usize),
    Leave(Vec<Expression>),
}

fn targets(term: &Terminator) -> Vec<usize> {
    match term {
        Terminator::Jump(e) => vec![e.block.0],
        Terminator::If {
            taken, otherwise, ..
        } => vec![taken.block.0, otherwise.block.0],
        Terminator::Table { arms, default, .. } => {
            arms.iter().chain([default]).map(|e| e.block.0).collect()
        }
        _ => Vec::new(),
    }
}

fn rewrite(values: &mut [ValueId], aliases: &HashMap<ValueId, ValueId>) {
    for value in values {
        if let Some(id) = aliases.get(value) {
            *value = *id;
        }
    }
}

fn rewrite_term(term: &mut Terminator, aliases: &HashMap<ValueId, ValueId>) {
    let edge = |e: &mut JumpTarget| rewrite(&mut e.args, aliases);
    match term {
        Terminator::Jump(e) => edge(e),
        Terminator::If {
            condition,
            taken,
            otherwise,
        } => {
            rewrite(std::slice::from_mut(condition), aliases);
            edge(taken);
            edge(otherwise);
        }
        Terminator::Table {
            selector,
            arms,
            default,
        } => {
            rewrite(std::slice::from_mut(selector), aliases);
            for arm in arms {
                edge(arm);
            }
            edge(default);
        }
        Terminator::Return(values) => rewrite(values, aliases),
        Terminator::Trap => {}
    }
}

fn optimize(f: &mut Function, immutable: &[bool]) -> Result<usize> {
    verify(f)?;
    let shapes: Vec<_> = (0..)
        .map_while(|i| f.operation(i))
        .map(|op| shape(op, immutable))
        .collect();
    let edges = f
        .blocks
        .iter()
        .map(|b| targets(&b.terminator))
        .collect::<Vec<_>>();
    let tree = DominatorTree::from_cfg(f.entry.0, &edges)?;
    let mut children = vec![vec![]; f.blocks.len()];
    for &b in tree.reverse_postorder() {
        if b != f.entry.0 {
            if let Some(parent) = tree.immediate_dominator(b) {
                children[parent].push(b);
            }
        }
    }
    let mut available = HashMap::new();
    let mut aliases = HashMap::new();
    let mut stack = vec![Visit::Enter(f.entry.0)];
    while let Some(visit) = stack.pop() {
        match visit {
            Visit::Leave(inserted) => {
                for key in inserted {
                    available.remove(&key);
                }
            }
            Visit::Enter(b) => {
                let mut inserted = vec![];
                for inst in &mut f.blocks[b].instructions {
                    rewrite(&mut inst.args, &aliases);
                    let Some(op) = inst.operation.and_then(|i| shapes[i]) else {
                        continue;
                    };
                    let &[(result, ty)] = inst.results.as_slice() else {
                        continue;
                    };
                    if op.commutative && inst.args.len() == 2 && inst.args[0] > inst.args[1] {
                        inst.args.swap(0, 1);
                    }
                    let expr = Expression(op, ty, inst.args.clone());
                    if let Some(&representative) = available.get(&expr) {
                        aliases.insert(result, representative);
                        // Keep the original offset and fuel charge at the old position.
                        inst.operation = None;
                        inst.args.clear();
                        inst.results.clear();
                    } else {
                        available.insert(expr.clone(), result);
                        inserted.push(expr);
                    }
                }
                stack.push(Visit::Leave(inserted));
                stack.extend(children[b].iter().rev().copied().map(Visit::Enter));
            }
        }
    }
    // A removed definition is globally unique. Rewrite every use, including
    // loop backedges and each simultaneous branch-argument vector. Only the
    // expression table needs lexical popping; its recorded substitutions are final.
    for block in &mut f.blocks {
        for inst in &mut block.instructions {
            rewrite(&mut inst.args, &aliases);
        }
        rewrite_term(&mut block.terminator, &aliases);
    }
    Ok(aliases.len())
}
