use super::*;
use crate::ssa::Builder;
use fcmp_ctrl_validator::{ControlPlan, Destination, Edge as Flow, Kind, Transfer};
use fcmp_instr_scalar::Immediate;
use fcmp_module_sections::Module;
use fcmp_type_stack::StackPoint;
use std::collections::{BTreeMap, BTreeSet};
fn decode(bytes: &[u8]) -> Result<Opcode> {
    if bytes.first() == Some(&0xfd) {
        Ok(Opcode::Simd(fcmp_instr_simd128::decode(bytes)?.0))
    } else {
        Ok(Opcode::Scalar(fcmp_instr_scalar::decode_one(bytes)?.0))
    }
}
fn output_types(op: &Opcode, m: &Module<'_>, next: &StackPoint) -> Result<Vec<ValType>> {
    let i = match op {
        Opcode::Scalar(i) => i,
        Opcode::Simd(s) => return Ok(s.signature().1.into_iter().collect()),
    };
    if let (0x10, Immediate::Index(n)) = (i.opcode, &i.immediate) {
        let t = m
            .function_types()
            .get(*n as usize)
            .ok_or_else(|| bad("unknown callee"))?;
        return Ok(m
            .types()
            .get(*t as usize)
            .ok_or_else(|| bad("missing callee signature"))?
            .results
            .clone());
    }
    if let (0x11, Immediate::Pair(n, _)) = (i.opcode, &i.immediate) {
        return Ok(m
            .types()
            .get(*n as usize)
            .ok_or_else(|| bad("unknown call_indirect type"))?
            .results
            .clone());
    }
    if matches!(i.opcode, 0x01 | 0x1a | 0x24 | 0x26 | 0x36..=0x3e)
        || i.opcode == 0xfc && matches!(i.subopcode, Some(8..=14 | 17))
    {
        return Ok(vec![]);
    }
    Ok(vec![next
        .top
        .ok_or_else(|| bad("missing validated result type"))?])
}
struct FlowBuilder<'a, 'b> {
    s: Builder<'a>,
    blocks: BTreeMap<usize, BlockId>,
    plan: &'b ControlPlan,
    points: &'b [StackPoint],
    m: &'b Module<'b>,
}
impl FlowBuilder<'_, '_> {
    fn link(&mut self, src: BlockId, pc: usize, values: &[Value]) -> Result<Edge> {
        let dst = if let Some(&id) = self.blocks.get(&pc) {
            id
        } else {
            let id = self.s.block();
            let params = values
                .iter()
                .map(|&v| self.s.value(self.s.ir.value_types[v]))
                .collect();
            self.s.ir.blocks[id].parameters = params;
            self.blocks.insert(pc, id);
            id
        };
        self.s.record_edge(src, dst)?;
        Ok(Edge {
            target: dst,
            arguments: values.to_vec(),
        })
    }
    fn branch(&mut self, src: BlockId, pc: usize, selector: u32, stack: &[Value]) -> Result<Edge> {
        let Destination {
            pc: target,
            frame,
            transfer,
            carried,
        } = self.plan.destination(pc, selector)?;
        if transfer == Transfer::Next {
            return self.link(src, target, stack);
        }
        let frame = self
            .plan
            .frames()
            .get(frame.ok_or_else(|| bad("unknown branch frame"))?)
            .ok_or_else(|| bad("missing branch frame"))?;
        let floor = if frame.kind == Kind::Function {
            0
        } else {
            self.points
                .get(frame.body_pc)
                .ok_or_else(|| bad("missing frame floor"))?
                .frame_height
        };
        let from = stack
            .len()
            .checked_sub(carried.len())
            .ok_or_else(|| bad("missing branch operands"))?;
        if from < floor {
            return Err(bad("branch crossed its stack floor"));
        }
        let mut values = stack[..floor].to_vec();
        values.extend_from_slice(&stack[from..]);
        self.link(src, target, &values)
    }
    fn lower(&mut self, b: BlockId, pc: usize, op: Opcode, stack: &mut Vec<Value>) -> Result<bool> {
        let pop = |s: &mut Vec<Value>| s.pop().ok_or_else(|| bad("missing operand"));
        let opcode = match &op {
            Opcode::Scalar(i) => i.opcode,
            Opcode::Simd(_) => 0xfd,
        };
        let mut instr = None;
        let mut end = None;
        match &self.plan.edges()[pc] {
            Flow::Br(_) | Flow::Else(_) => {
                end = Some(Terminator::Jump(self.branch(b, pc, 0, stack)?))
            }
            Flow::BrIf(_) | Flow::If(_) => {
                let condition = pop(stack)?;
                end = Some(Terminator::If {
                    condition,
                    taken: self.branch(b, pc, 1, stack)?,
                    otherwise: self.branch(b, pc, 0, stack)?,
                })
            }
            Flow::Table { arms, .. } => {
                let selector = pop(stack)?;
                let n = arms.len();
                let edges = (0..n)
                    .map(|j| self.branch(b, pc, j as u32, stack))
                    .collect::<Result<_>>()?;
                end = Some(Terminator::Table {
                    selector,
                    arms: edges,
                    default: self.branch(b, pc, u32::MAX, stack)?,
                })
            }
            Flow::Next => match opcode {
                0x00 => end = Some(Terminator::Trap),
                0x01..=0x03 | 0x0b => {}
                0x20..=0x22 => {
                    let Opcode::Scalar(Scalar {
                        immediate: Immediate::Index(n),
                        ..
                    }) = op
                    else {
                        return Err(bad("missing local index"));
                    };
                    if opcode == 0x20 {
                        stack.push(self.s.read_variable(b, n)?)
                    } else {
                        let x = pop(stack)?;
                        self.s.write(b, n, x);
                        if opcode == 0x22 {
                            stack.push(x)
                        }
                    }
                }
                _ => {
                    let next = self
                        .points
                        .get(pc + 1)
                        .ok_or_else(|| bad("missing successor stack"))?;
                    let types = output_types(&op, self.m, next)?;
                    let retained = next
                        .operand_height
                        .checked_sub(types.len())
                        .filter(|&h| h <= stack.len())
                        .ok_or_else(|| bad("invalid instruction stack effect"))?;
                    let inputs = stack.split_off(retained);
                    let outputs: Vec<_> = types.into_iter().map(|t| self.s.value(t)).collect();
                    stack.extend_from_slice(&outputs);
                    instr = Some(Operation {
                        opcode: op,
                        inputs,
                        outputs,
                    });
                }
            },
        }
        let block = &mut self.s.ir.blocks[b];
        block.steps.push(Step {
            offset: self.points[pc].offset,
            op: instr,
        });
        if let Some(term) = end {
            block.terminator = term;
            Ok(true)
        } else {
            Ok(false)
        }
    }
}
pub(super) fn lift(
    index: u32,
    sig: &FuncSig,
    layout: &locals::Layout,
    expr: &[u8],
    m: &Module<'_>,
    plan: &ControlPlan,
    points: &[StackPoint],
) -> Result<FuncIr> {
    if plan.edges().len() != points.len() {
        return Err(bad("control and type-stack lengths differ"));
    }
    let n = points.len();
    let mut leaders = BTreeSet::from([0, n]);
    let mut loop_end = BTreeMap::new();
    let mut headers = BTreeSet::new();
    for f in plan.frames() {
        if f.kind == Kind::Loop {
            headers.insert(f.body_pc);
            leaders.insert(f.body_pc);
            loop_end.insert(f.end_pc, f.body_pc);
        }
    }
    for (pc, edge) in plan.edges().iter().enumerate() {
        match edge {
            Flow::Next => continue,
            Flow::Table { arms, .. } => {
                for i in 0..arms.len() {
                    leaders.insert(plan.destination(pc, i as u32)?.pc);
                }
                leaders.insert(plan.destination(pc, u32::MAX)?.pc);
            }
            _ => {
                leaders.insert(plan.destination(pc, 0)?.pc);
                leaders.insert(plan.destination(pc, 1)?.pc);
            }
        }
        leaders.insert(pc + 1);
    }
    let mut f = FlowBuilder {
        s: Builder::new(index, sig, layout),
        blocks: BTreeMap::new(),
        plan,
        points,
        m,
    };
    let mut active = None;
    let mut stack = vec![];
    let entry = f.link(0, 0, &[])?;
    f.s.ir.blocks[0].terminator = Terminator::Jump(entry);
    for pc in 0..=n {
        if leaders.contains(&pc) {
            if let Some(b) = active {
                let e = f.link(b, pc, &stack)?;
                f.s.ir.blocks[b].terminator = Terminator::Jump(e)
            }
            active = f.blocks.get(&pc).copied();
            if let Some(b) = active {
                if !headers.contains(&pc) {
                    f.s.seal_block(b)
                }
                stack.clone_from(&f.s.ir.blocks[b].parameters);
            }
        }
        if pc == n {
            if let Some(b) = active {
                f.s.ir.blocks[b].terminator = Terminator::Return(stack)
            }
            break;
        }
        if let Some(b) = active {
            let point = &points[pc];
            if stack.len() != point.operand_height {
                return Err(bad("reachable operand stack differs from validation"));
            }
            let bytes = expr
                .get(point.offset..)
                .ok_or_else(|| bad("invalid instruction offset"))?;
            if f.lower(b, pc, decode(bytes)?, &mut stack)? {
                active = None
            }
        }
        if let Some(header) = loop_end.get(&pc) {
            if let Some(&b) = f.blocks.get(header) {
                f.s.seal_block(b)
            }
        }
    }
    f.s.finish()
}
