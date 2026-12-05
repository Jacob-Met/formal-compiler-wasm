//! Target-specific virtual-register machine IR. Each original step, including
//! SSA aliases and control markers, retains its fuel charge. Encoding and global
//! allocation are later passes. Reverification is required after public edits.
#![forbid(unsafe_code)]
mod constraints;
pub use constraints::*;
pub use fcmp_abi::{CompileError, FuncSig, TargetIsa, ValType};
use fcmp_ssa_ir as ssa;
pub use fcmp_ssa_ir::{BlockId, InstId, Opcode};
use std::collections::BTreeMap;

pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrapSite {
    pub function: u32,
    pub block: BlockId,
    /// Scalar/SIMD operation or explicit trapping terminator.
    pub instruction: Option<InstId>,
    pub wasm_offset: Option<usize>,
}
#[derive(Clone, Debug)]
pub struct MachInst {
    pub id: InstId,
    pub wasm_offset: usize,
    /// Index into the immutable validated module operation table. None is a
    /// source fuel step with no machine operands.
    pub operation: Option<usize>,
    pub operands: Vec<Operand>,
    pub clobbers: Clobbers,
    pub trap: Option<TrapSite>,
}
#[derive(Clone, Debug)]
pub struct Edge {
    pub target: BlockId,
    pub args: Vec<VReg>,
}
#[derive(Clone, Debug)]
pub enum MachTerm {
    Trap,
    Jump(Edge),
    If {
        condition: VReg,
        taken: Edge,
        otherwise: Edge,
    },
    Table {
        selector: VReg,
        arms: Vec<Edge>,
        default: Edge,
    },
    Return(Vec<VReg>),
}
impl MachTerm {
    /// Visit control/return uses and all alternative edge arguments. A
    /// liveness analysis can inspect each edge separately through its variant.
    pub fn visit_uses(&self, mut visit: impl FnMut(VReg)) {
        match self {
            Self::Trap => {}
            Self::Return(v) => v.iter().copied().for_each(visit),
            Self::Jump(e) => e.args.iter().copied().for_each(visit),
            Self::If {
                condition,
                taken,
                otherwise,
            } => {
                visit(*condition);
                taken
                    .args
                    .iter()
                    .chain(&otherwise.args)
                    .copied()
                    .for_each(visit);
            }
            Self::Table {
                selector,
                arms,
                default,
            } => {
                visit(*selector);
                for edge in arms.iter().chain([default]) {
                    edge.args.iter().copied().for_each(&mut visit);
                }
            }
        }
    }
}
#[derive(Clone, Debug)]
pub struct MachBlock {
    pub params: Vec<VReg>,
    pub insts: Vec<MachInst>,
    pub term: MachTerm,
    pub trap: Option<TrapSite>,
}
#[derive(Clone, Debug)]
pub struct MachFunc {
    pub target: TargetIsa,
    pub entry: BlockId,
    pub blocks: Vec<MachBlock>,
    pub types: BTreeMap<VReg, ValType>,
    // Contains module-resolved signatures, operation encodings, arguments and
    // initial locals. Original executable blocks are discarded after lowering.
    template: ssa::Function,
}
fn vr(v: ssa::ValueId) -> VReg {
    VReg(v.0)
}
fn id(v: VReg) -> ssa::ValueId {
    ssa::ValueId(v.0)
}
fn edge(e: &ssa::JumpTarget) -> Edge {
    Edge {
        target: e.block,
        args: e.args.iter().copied().map(vr).collect(),
    }
}
fn term(t: &ssa::Terminator) -> MachTerm {
    match t {
        ssa::Terminator::Trap => MachTerm::Trap,
        ssa::Terminator::Jump(e) => MachTerm::Jump(edge(e)),
        ssa::Terminator::Return(v) => MachTerm::Return(v.iter().copied().map(vr).collect()),
        ssa::Terminator::If {
            condition,
            taken,
            otherwise,
        } => MachTerm::If {
            condition: vr(*condition),
            taken: edge(taken),
            otherwise: edge(otherwise),
        },
        ssa::Terminator::Table {
            selector,
            arms,
            default,
        } => MachTerm::Table {
            selector: vr(*selector),
            arms: arms.iter().map(edge).collect(),
            default: edge(default),
        },
    }
}
fn ssa_edge(e: &Edge) -> ssa::JumpTarget {
    ssa::JumpTarget {
        block: e.target,
        args: e.args.iter().copied().map(id).collect(),
    }
}
fn ssa_term(t: &MachTerm) -> ssa::Terminator {
    match t {
        MachTerm::Trap => ssa::Terminator::Trap,
        MachTerm::Jump(e) => ssa::Terminator::Jump(ssa_edge(e)),
        MachTerm::Return(v) => ssa::Terminator::Return(v.iter().copied().map(id).collect()),
        MachTerm::If {
            condition,
            taken,
            otherwise,
        } => ssa::Terminator::If {
            condition: id(*condition),
            taken: ssa_edge(taken),
            otherwise: ssa_edge(otherwise),
        },
        MachTerm::Table {
            selector,
            arms,
            default,
        } => ssa::Terminator::Table {
            selector: id(*selector),
            arms: arms.iter().map(ssa_edge).collect(),
            default: ssa_edge(default),
        },
    }
}
fn terminator_site(
    function: u32,
    block: BlockId,
    insts: &[MachInst],
    term: &MachTerm,
) -> Option<TrapSite> {
    matches!(term, MachTerm::Trap).then(|| TrapSite {
        function,
        block,
        instruction: None,
        wasm_offset: insts.last().map(|i| i.wasm_offset),
    })
}

pub fn from_wasm(bytes: &[u8], target: TargetIsa) -> Result<Vec<MachFunc>> {
    ssa::from_wasm(bytes)?
        .iter()
        .map(|f| MachFunc::lower(f, target))
        .collect()
}
impl MachFunc {
    pub fn signature(&self) -> &FuncSig {
        &self.template.signature
    }
    pub fn function_index(&self) -> u32 {
        self.template.function_index
    }
    pub fn opcode(&self, index: usize) -> Option<&Opcode> {
        self.template.operation(index).map(|o| o.opcode())
    }
    pub fn arguments(&self) -> impl Iterator<Item = VReg> + '_ {
        self.template.arguments.iter().map(|(v, _)| vr(*v))
    }
    pub fn zero_locals(&self) -> impl Iterator<Item = VReg> + '_ {
        self.template.zeros.iter().map(|(v, _)| vr(*v))
    }

    pub fn lower(f: &ssa::Function, target: TargetIsa) -> Result<Self> {
        ssa::verify(f)?;
        let types: BTreeMap<_, _> = f
            .arguments
            .iter()
            .chain(&f.zeros)
            .chain(f.blocks.iter().flat_map(|b| {
                b.params
                    .iter()
                    .chain(b.instructions.iter().flat_map(|i| &i.results))
            }))
            .map(|(v, t)| (vr(*v), *t))
            .collect();
        let mut template = f.clone();
        template.blocks.clear();
        let mut out = Self {
            target,
            entry: f.entry,
            blocks: vec![],
            types,
            template,
        };
        for (b, block) in f.blocks.iter().enumerate() {
            let mut insts = Vec::with_capacity(block.instructions.len());
            for inst in &block.instructions {
                let regs = inst
                    .args
                    .iter()
                    .copied()
                    .chain(inst.results.iter().map(|(v, _)| *v))
                    .map(vr);
                insts.push(out.instruction(
                    BlockId(b),
                    inst.id,
                    inst.offset,
                    inst.operation,
                    regs,
                )?);
            }
            let term = term(&block.terminator);
            let trap = terminator_site(f.function_index, BlockId(b), &insts, &term);
            out.blocks.push(MachBlock {
                params: block.params.iter().map(|(v, _)| vr(*v)).collect(),
                insts,
                term,
                trap,
            });
        }
        Ok(out)
    }

    fn ty(&self, v: VReg) -> Result<ValType> {
        self.types
            .get(&v)
            .copied()
            .ok_or_else(|| bad("unknown virtual register"))
    }

    fn instruction(
        &self,
        block: BlockId,
        id: InstId,
        offset: usize,
        index: Option<usize>,
        regs: impl Iterator<Item = VReg>,
    ) -> Result<MachInst> {
        let op = index
            .map(|i| {
                self.template
                    .operation(i)
                    .ok_or_else(|| bad("unknown machine operation"))
            })
            .transpose()?;
        let uses = op.map_or(0, |op| op.signature().params.len());
        let mut operands = Vec::new();
        for (i, value) in regs.enumerate() {
            let (role, pos) = if i < uses {
                (Role::Use, OperandPos::Use)
            } else {
                (Role::Def, OperandPos::Def)
            };
            operands.push(Operand {
                value,
                ty: self.ty(value)?,
                role,
                pos,
            });
        }
        let clobbers = match op {
            Some(o) => constraints::constrain(self.target, o, &mut operands, uses)?,
            None if operands.is_empty() => Clobbers::default(),
            None => return Err(bad("nonempty source marker")),
        };
        let trap = op
            .filter(|o| o.effects().contains(ssa::Effect::Trapping))
            .map(|_| TrapSite {
                function: self.function_index(),
                block,
                instruction: Some(id),
                wasm_offset: Some(offset),
            });
        Ok(MachInst {
            id,
            wasm_offset: offset,
            operation: index,
            operands,
            clobbers,
            trap,
        })
    }

    fn check_inst(&self, b: BlockId, i: &MachInst) -> Result<()> {
        let required = self.instruction(
            b,
            i.id,
            i.wasm_offset,
            i.operation,
            i.operands.iter().map(|o| o.value),
        )?;
        if required.operands != i.operands
            || required.clobbers != i.clobbers
            || required.trap != i.trap
        {
            return Err(bad(
                "operand, clobber or trap constraints differ from the target operation",
            ));
        }
        Ok(())
    }
    /// Source-to-destination copies on a taken edge. All sources are read
    /// together; a register allocator must resolve cycles before emitting moves.
    pub fn edge_copies(&self, edge: &Edge) -> Result<Vec<(VReg, VReg)>> {
        let target = self
            .blocks
            .get(edge.target.0)
            .ok_or_else(|| bad("unknown edge target"))?;
        if target.params.len() != edge.args.len() {
            return Err(bad("edge copy arity"));
        }
        edge.args
            .iter()
            .zip(&target.params)
            .map(|(&src, &dst)| {
                if self.ty(src)? != self.ty(dst)? {
                    return Err(bad("edge copy type"));
                }
                Ok((src, dst))
            })
            .collect()
    }
    pub fn check_allocation(
        &self,
        b: BlockId,
        step: usize,
        assigned: &[Location],
        live_through: &[PReg],
    ) -> Result<()> {
        let i = self
            .blocks
            .get(b.0)
            .and_then(|b| b.insts.get(step))
            .ok_or_else(|| bad("unknown machine instruction"))?;
        self.check_inst(b, i)?;
        constraints::allocation(
            self.target,
            &i.operands,
            &i.clobbers,
            assigned,
            live_through,
        )
    }

    /// Reconstruct executable SSA from the CURRENT machine operands and edges.
    /// Recheck target constraints, module signatures, dominance, edge parallel
    /// arguments and types before a downstream verifier or evaluator sees it.
    pub fn to_ssa(&self) -> Result<ssa::Function> {
        let mut f = self.template.clone();
        for &(v, t) in f.arguments.iter().chain(&f.zeros) {
            if self.ty(vr(v))? != t {
                return Err(bad("entry register type changed"));
            }
        }
        f.entry = self.entry;
        for (b, block) in self.blocks.iter().enumerate() {
            if block.trap
                != terminator_site(f.function_index, BlockId(b), &block.insts, &block.term)
            {
                return Err(bad("invalid terminator trap metadata"));
            }
            let mut instructions = Vec::with_capacity(block.insts.len());
            for i in &block.insts {
                self.check_inst(BlockId(b), i)?;
                let mut args = vec![];
                let mut results = vec![];
                for op in &i.operands {
                    match op.role {
                        Role::Use => args.push(id(op.value)),
                        Role::Def => results.push((id(op.value), op.ty)),
                    }
                }
                instructions.push(ssa::Instruction {
                    id: i.id,
                    offset: i.wasm_offset,
                    operation: i.operation,
                    args,
                    results,
                });
            }
            let params = block
                .params
                .iter()
                .map(|&v| Ok((id(v), self.ty(v)?)))
                .collect::<Result<_>>()?;
            f.blocks.push(ssa::Block {
                params,
                instructions,
                terminator: ssa_term(&block.term),
            });
        }
        ssa::verify(&f)?;
        Ok(f)
    }
    pub fn verify(&self) -> Result<()> {
        self.to_ssa().map(|_| ())
    }
}
