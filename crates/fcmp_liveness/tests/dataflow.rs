use fcmp_liveness::*;
use fcmp_mach_ir::*;
use std::collections::{BTreeSet, VecDeque};
use std::io::Write;
use std::process::{Command, Stdio};
fn wat(s: &str) -> Vec<u8> {
    let mut child = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(s.as_bytes()).unwrap();
    let o = child.wait_with_output().unwrap();
    assert!(o.status.success());
    o.stdout
}
fn outgoing(t: &MachTerm) -> Vec<&Edge> {
    match t {
        MachTerm::Jump(e) => vec![e],
        MachTerm::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        MachTerm::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
        _ => vec![],
    }
}
// Per-value forward reachability oracle: is there any path from this boundary
// reading this value before the next definition? No backward set iteration.
fn future(f: &MachFunc, b: usize, start: usize, v: VReg) -> bool {
    let mut todo = VecDeque::from([(b, start)]);
    let mut seen = BTreeSet::new();
    'search: while let Some((b, start)) = todo.pop_front() {
        if !seen.insert((b, start)) {
            continue;
        }
        let block = &f.blocks[b];
        for i in &block.insts[start..] {
            if i.operands
                .iter()
                .any(|o| o.role == Role::Use && o.value == v)
            {
                return true;
            }
            if i.operands
                .iter()
                .any(|o| o.role == Role::Def && o.value == v)
            {
                continue 'search;
            }
        }
        let mut read = false;
        block.term.visit_uses(|x| read |= x == v);
        if read {
            return true;
        }
        for edge in outgoing(&block.term) {
            let dest = &f.blocks[edge.target.0];
            if !dest.params.contains(&v) {
                todo.push_back((edge.target.0, 0));
            }
        }
    }
    false
}
fn independent(f: &MachFunc, a: &Analysis) {
    let mut cliques: Vec<Values> = vec![];
    for (b, block) in f.blocks.iter().enumerate() {
        let bs = &a.blocks[b];
        let incoming: Values = f
            .types
            .keys()
            .copied()
            .filter(|v| !block.params.contains(v) && future(f, b, 0, *v))
            .collect();
        assert_eq!(bs.live_in, incoming);
        let entry: Values = f
            .types
            .keys()
            .copied()
            .filter(|&v| future(f, b, 0, v))
            .collect();
        assert_eq!(a.points[bs.entry_point].occupied, entry);
        cliques.push(entry);
        let mut out = Values::new();
        for (edge, move_points) in outgoing(&block.term).into_iter().zip(&bs.edges) {
            let dest = &f.blocks[edge.target.0];
            let crossing: Values = f
                .types
                .keys()
                .copied()
                .filter(|v| !dest.params.contains(v) && future(f, edge.target.0, 0, *v))
                .collect();
            let mut lhs = crossing.clone();
            lhs.extend(&edge.args);
            let mut rhs = crossing;
            rhs.extend(&dest.params);
            assert_eq!(
                move_points.copies,
                edge.args
                    .iter()
                    .copied()
                    .zip(dest.params.iter().copied())
                    .collect::<Vec<_>>()
            );
            assert_eq!(a.points[move_points.read].occupied, lhs);
            assert_eq!(a.points[move_points.write].occupied, rhs);
            out.extend(&lhs);
            cliques.extend([lhs, rhs]);
        }
        assert_eq!(out, bs.live_out);
        let term = f
            .types
            .keys()
            .copied()
            .filter(|&v| future(f, b, block.insts.len(), v))
            .collect::<Values>();
        assert_eq!(a.points[bs.terminator_point].occupied, term);
        cliques.push(term);
        for (k, inst) in block.insts.iter().enumerate() {
            let pt = bs.steps[k];
            let mut inp = Values::new();
            let mut early = Values::new();
            let mut output = Values::new();
            for &v in f.types.keys() {
                let defs = inst
                    .operands
                    .iter()
                    .any(|o| o.value == v && o.role == Role::Def);
                let ed = inst
                    .operands
                    .iter()
                    .any(|o| o.value == v && o.pos == OperandPos::EarlyDef);
                let lu = inst
                    .operands
                    .iter()
                    .any(|o| o.value == v && o.pos == OperandPos::LateUse);
                if ed || future(f, b, k, v) {
                    inp.insert(v);
                }
                if ed || lu || (!defs && future(f, b, k + 1, v)) {
                    early.insert(v);
                }
                if defs || future(f, b, k + 1, v) {
                    output.insert(v);
                }
            }
            for (idx, vals) in [(pt.input, inp), (pt.early, early), (pt.output, output)] {
                assert_eq!(a.points[idx].occupied, vals);
                cliques.push(vals);
            }
        }
    }
    for (&x, &xt) in &f.types {
        for (&y, &yt) in &f.types {
            let expected = x != y
                && RegClass::of(xt) == RegClass::of(yt)
                && cliques.iter().any(|s| s.contains(&x) && s.contains(&y));
            assert_eq!(a.interference.interferes(x, y), expected);
            assert_eq!(a.interference.neighbors(x).unwrap().contains(&y), expected);
        }
    }
}
const SRC: &str = r#"(module
 (func $id (param i32 i32) (result i32) local.get 0 local.get 1 i32.xor)
 (func (param i32 i32 i32) (result i32)
   (local $tmp i32)
   block $done loop $l
    local.get 2 i32.eqz br_if $done
    local.get 0 local.set $tmp local.get 1 local.set 0 local.get $tmp local.set 1
    local.get 2 i32.const 1 i32.sub local.set 2 br $l
   end end
   local.get 0 local.get 1 i32.sub)
 (func (param i32 i32) (result i32)
   local.get 0 local.get 1 call $id local.get 0 i32.add)
 (func (param i64 i64) (result i64)
   local.get 0 local.get 1 i64.rem_s))"#;
const TARGETS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];
fn reg(n: u8) -> PReg {
    PReg {
        class: RegClass::Gpr,
        number: n,
    }
}
#[test]
fn path_oracle_parallel_copies_and_instruction_phases() {
    let bytes = wat(SRC);
    for target in TARGETS {
        let all = analyze_module(&bytes, target).unwrap();
        for (f, a) in &all {
            independent(f, a);
        }
        let (_, loops) = &all[1];
        assert!(loops.blocks.iter().any(|b| b.loop_depth > 0));
        assert!(loops.spill_cost.values().any(|&c| c >= 10));
        assert!(
            loops.blocks.iter().flat_map(|b| &b.edges).any(|edge| {
                edge.copies
                    .iter()
                    .any(|&(x, y)| x != y && edge.copies.contains(&(y, x)))
            }),
            "loop must contain a genuine parallel swap"
        );
        let (f, a) = &all[2];
        let live = f.arguments().next().unwrap();
        let (b,k)=f.blocks.iter().enumerate().find_map(|(b,bl)|bl.insts.iter().position(|i|matches!(i.operation.and_then(|ix|f.opcode(ix)),Some(Opcode::Scalar(op)) if op.opcode==0x10)).map(|k|(b,k))).unwrap();
        let call = a.blocks[b].steps[k];
        let volatile = reg(0);
        let saved = reg(if target == TargetIsa::X86_64Avx2 {
            12
        } else {
            19
        });
        assert!(a.intervals(live).iter().any(|r| r.contains(&call.output)));
        assert!(!a
            .register_ranges(live, volatile)
            .iter()
            .any(|r| r.contains(&call.output)));
        assert!(a
            .register_ranges(live, saved)
            .iter()
            .any(|r| r.contains(&call.output)));
        let result = f.blocks[b].insts[k]
            .operands
            .iter()
            .find(|o| o.role == Role::Def)
            .unwrap()
            .value;
        assert!(!a.points[call.output].conflicts_with_physical(result, volatile));
        assert!(a.points[call.output]
            .fixed
            .iter()
            .any(|x| x.value == result && x.location == Location::Reg(volatile)));
        let (f, a) = &all[3];
        let (b, k) = f
            .blocks
            .iter()
            .enumerate()
            .find_map(|(b, bl)| {
                bl.insts
                    .iter()
                    .position(|i| i.operands.len() == 3)
                    .map(|k| (b, k))
            })
            .unwrap();
        let inst = &f.blocks[b].insts[k];
        let p = a.blocks[b].steps[k];
        if target == TargetIsa::X86_64Avx2 {
            assert!(a.points[p.early].conflicts_with_physical(inst.operands[1].value, reg(2)));
            assert!(a.points[p.output]
                .fixed
                .iter()
                .any(|x| x.location == Location::Reg(reg(2))));
        } else {
            for op in &inst.operands[..2] {
                assert!(a.interference.interferes(op.value, inst.operands[2].value));
            }
        }
    }
}
#[test]
fn malformed_and_mutated_machine_input_fail_closed() {
    let valid = wat(SRC);
    for n in [0, 1, 7, valid.len() - 1] {
        assert!(analyze_module(&valid[..n], TARGETS[0]).is_err());
    }
    let (mut f, _) = analyze_module(&valid, TARGETS[0]).unwrap().remove(1);
    let b = f.entry.0;
    f.blocks[b].term = MachTerm::Jump(Edge {
        target: BlockId(usize::MAX),
        args: vec![],
    });
    assert!(analyze(&f).is_err());
}

#[test]
fn wide_call_crosses_matrix_words_and_records_abi_stack_arguments() {
    let types = vec!["i32"; 70].join(" ");
    let args = (0..70)
        .map(|i| format!("local.get {i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let src=format!("(module (func $many (param {types}) (result i32) local.get 69) (func (param {types}) (result i32) {args} call $many))");
    for target in TARGETS {
        let mut functions = analyze_module(&wat(&src), target).unwrap();
        let (f, a) = functions.pop().unwrap();
        let vars: Vec<_> = f.arguments().collect();
        assert_eq!(vars.len(), 70);
        let input = f
            .blocks
            .iter()
            .zip(&a.blocks)
            .find_map(|(block, live)| {
                block
                    .insts
                    .iter()
                    .zip(&live.steps)
                    .find(|(i, _)| i.operands.len() > 70)
                    .map(|(_, s)| s.input)
            })
            .unwrap();
        assert!(a.points[input]
            .fixed
            .iter()
            .any(|d| matches!(d.location, Location::Stack(_))));
        for &arg in &vars {
            for &other in &vars {
                assert_eq!(arg != other, a.interference.interferes(arg, other));
                assert_eq!(
                    arg != other,
                    a.interference.neighbors(arg).unwrap().contains(&other)
                );
            }
        }
    }
}

#[test]
fn nested_loops_charge_each_read_and_write_at_its_actual_depth() {
    let src = "(module (func (param i32 i32) (result i32)
        block $exit loop $outer local.get 0 i32.eqz br_if $exit
          block $advance loop $inner local.get 1 i32.eqz br_if $advance
            local.get 1 i32.const 1 i32.sub local.set 1 br $inner
          end end local.get 0 i32.const 1 i32.sub local.set 0 br $outer
        end end local.get 0))";
    for target in TARGETS {
        let (f, a) = analyze_module(&wat(src), target).unwrap().remove(0);
        assert_eq!(a.blocks.iter().map(|b| b.loop_depth).max(), Some(2));
        for &v in f.types.keys() {
            let mut count = 0u64;
            for (block, live) in f.blocks.iter().zip(&a.blocks) {
                let scale = match (live.reachable, live.loop_depth) {
                    (false, _) => 0,
                    (_, 0) => 1,
                    (_, 1) => 10,
                    (_, 2) => 100,
                    _ => unreachable!(),
                };
                let mut uses = 0;
                block.term.visit_uses(|arg| {
                    if arg == v {
                        uses += 1;
                    }
                });
                let inst_refs = block
                    .insts
                    .iter()
                    .flat_map(|i| &i.operands)
                    .filter(|o| o.value == v)
                    .count();
                let copy_defs = outgoing(&block.term)
                    .iter()
                    .map(|e| {
                        f.blocks[e.target.0]
                            .params
                            .iter()
                            .filter(|&&p| p == v)
                            .count()
                    })
                    .sum::<usize>();
                count += (uses + inst_refs + copy_defs) as u64 * scale;
            }
            assert_eq!(a.spill_cost[&v], count, "{target:?} {v:?}");
        }
    }
}
#[test]
fn validation_rejects_well_formed_wasm_with_wrong_operand_type() {
    // (func (result i32) i64.const 0), encoded directly to retain its type error.
    let bytes = [
        0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0, 10, 6, 1, 4, 0, 66, 0, 11,
    ];
    for target in TARGETS {
        assert!(analyze_module(&bytes, target).is_err());
    }
}
