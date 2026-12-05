//! Certify physical allocation edits against the original, verified machine IR.
//! A move copies the bits actually present at its source. An allocator cannot
//! attach a trusted virtual value name to a spill, reload or edge copy.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, TargetIsa, ValType};
use fcmp_mach_ir::{
    BlockId, Edge, Location, MachFunc, MachInst, MachTerm, OperandPos, PReg, RegClass, Role,
    StackSlotId, VReg,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(message: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}

#[derive(Debug, Clone, Copy)]
pub struct Slot {
    pub offset: u32,
    pub size: u32,
}
#[derive(Debug, Clone, Copy)]
pub struct Copy {
    pub from: Location,
    pub to: Location,
    pub ty: ValType,
}
#[derive(Debug, Clone, Default)]
pub struct Step {
    pub before: Vec<Copy>,
    pub operands: Vec<Location>,
    pub after: Vec<Copy>,
}
#[derive(Debug, Clone, Default)]
pub struct Block {
    pub parameters: Vec<Location>,
    pub steps: Vec<Step>,
    pub exit_moves: Vec<Copy>,
    /// The register or slot tested by If or Table. Return uses the target ABI.
    pub selector: Option<Location>,
    /// Taken/fallthrough for If, arms followed by default for Table.
    pub edges: Vec<Vec<Copy>>,
}
#[derive(Debug, Clone, Default)]
pub struct Plan {
    pub slots: Vec<Slot>,
    /// Locations initialized by real zero-immediate operations in the entry
    /// prologue, in MachFunc::zero_locals order. Performed after ABI binding.
    pub zero_locals: Vec<Location>,
    pub prologue: Vec<Copy>,
    pub blocks: Vec<Block>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Certificate {
    pub reachable_blocks: usize,
    pub transfers: usize,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    Reg(PReg),
    Bytes(u32, u32),
}
impl Place {
    fn overlaps(self, b: Self) -> bool {
        match (self, b) {
            (Self::Bytes(a, z), Self::Bytes(c, d)) => a < d && c < z,
            _ => self == b,
        }
    }
}
type Names = BTreeSet<VReg>;
type State = BTreeMap<Place, Names>;
struct Checker<'a> {
    f: &'a MachFunc,
    p: &'a Plan,
}
fn put(s: &mut State, loc: Place, v: Names) {
    s.retain(|old, _| !old.overlaps(loc));
    s.insert(loc, v);
}
fn forget(s: &mut State, v: VReg) {
    s.retain(|_, set| {
        set.remove(&v);
        !set.is_empty()
    });
}
fn meet(old: &mut State, new: &State) -> bool {
    let mut changed = false;
    old.retain(|place, values| {
        let len = values.len();
        values.retain(|v| new.get(place).is_some_and(|others| others.contains(v)));
        changed |= values.len() != len;
        !values.is_empty()
    });
    changed
}
/// Canonical entry/return locations shared by both the checker and emitters.
pub fn abi_locations(
    target: TargetIsa,
    tys: impl IntoIterator<Item = ValType>,
    returns: bool,
) -> Vec<Location> {
    let gprs: &[u8] = match (target, returns) {
        (TargetIsa::X86_64Avx2, false) => &[7, 6, 2, 1, 8, 9],
        (TargetIsa::X86_64Avx2, true) => &[0, 2],
        (TargetIsa::AArch64Neon, false) => &[0, 1, 2, 3, 4, 5, 6, 7],
        (TargetIsa::AArch64Neon, true) => &[0, 1],
    };
    let (mut g, mut v, mut stack) = (0, 0, 0);
    tys.into_iter()
        .map(|ty| {
            let class = RegClass::of(ty);
            let number = match class {
                RegClass::Gpr => {
                    let r = gprs.get(g).copied();
                    g += 1;
                    r
                }
                RegClass::Simd => {
                    let r = (v < if returns { 2 } else { 8 }).then_some(v as u8);
                    v += 1;
                    r
                }
            };
            number.map_or_else(
                || {
                    let loc = Location::Stack(StackSlotId(stack));
                    stack += 1;
                    loc
                },
                |number| Location::Reg(PReg { class, number }),
            )
        })
        .collect()
}
fn edges(term: &MachTerm) -> Vec<&Edge> {
    match term {
        MachTerm::Jump(e) => vec![e],
        MachTerm::If {
            taken, otherwise, ..
        } => vec![taken, otherwise],
        MachTerm::Table { arms, default, .. } => arms.iter().chain([default]).collect(),
        _ => vec![],
    }
}
impl Checker<'_> {
    fn ty(&self, v: VReg) -> Result<ValType> {
        self.f
            .types
            .get(&v)
            .copied()
            .ok_or_else(|| bad("unknown virtual register"))
    }
    fn place(&self, loc: Location, ty: ValType) -> Result<Place> {
        match loc {
            Location::Reg(r) if r.allocatable(self.f.target) && r.class == RegClass::of(ty) => {
                Ok(Place::Reg(r))
            }
            Location::Reg(_) => Err(bad("register is unavailable or has wrong class")),
            Location::Stack(id) => {
                let slot = self
                    .p
                    .slots
                    .get(id.0)
                    .ok_or_else(|| bad("unknown stack slot"))?;
                let width = ty.byte_width() as u32;
                if slot.size < width || slot.offset % width != 0 {
                    return Err(bad("stack width/alignment"));
                }
                Ok(Place::Bytes(
                    slot.offset,
                    slot.offset
                        .checked_add(width)
                        .ok_or_else(|| bad("stack overflow"))?,
                ))
            }
        }
    }
    fn abi_slot(&self, loc: Location) -> Result<()> {
        if let Location::Stack(id) = loc {
            let slot = self
                .p
                .slots
                .get(id.0)
                .ok_or_else(|| bad("missing ABI slot"))?;
            if id.0.checked_mul(16) != Some(slot.offset as usize) || slot.size < 16 {
                return Err(bad("ABI stack offset"));
            }
        }
        Ok(())
    }
    fn require(&self, state: &State, loc: Location, v: VReg) -> Result<()> {
        let key = self.place(loc, self.ty(v)?)?;
        if state.get(&key).is_some_and(|names| names.contains(&v)) {
            Ok(())
        } else {
            Err(bad(format!("value {v:?} unavailable at {loc:?}")))
        }
    }
    fn copies(&self, s: &mut State, moves: &[Copy]) -> Result<()> {
        for m in moves {
            let src = self.place(m.from, m.ty)?;
            let dst = self.place(m.to, m.ty)?;
            if matches!((src, dst), (Place::Bytes(..), Place::Bytes(..))) {
                return Err(bad("memory-to-memory copy needs a scratch register"));
            }
            let mut names = s
                .get(&src)
                .cloned()
                .ok_or_else(|| bad("copy reads unknown or overlapping storage"))?;
            names.retain(|v| self.f.types.get(v) == Some(&m.ty));
            if names.is_empty() {
                return Err(bad("copy changes value type or width"));
            }
            put(s, dst, names);
        }
        Ok(())
    }
    fn entry(&self) -> Result<State> {
        let mut state = State::new();
        for (v, loc) in self.f.arguments().zip(abi_locations(
            self.f.target,
            self.f.signature().params.iter().copied(),
            false,
        )) {
            self.abi_slot(loc)?;
            put(&mut state, self.place(loc, self.ty(v)?)?, [v].into());
        }
        if self.p.zero_locals.len() != self.f.zero_locals().count() {
            return Err(bad("entry zero initialization arity"));
        }
        for (v, &loc) in self.f.zero_locals().zip(&self.p.zero_locals) {
            put(&mut state, self.place(loc, self.ty(v)?)?, [v].into());
        }
        self.copies(&mut state, &self.p.prologue)?;
        Ok(state)
    }
    fn step(&self, s: &mut State, block: usize, i: usize, mi: &MachInst, a: &Step) -> Result<()> {
        self.copies(s, &a.before)?;
        self.f
            .check_allocation(BlockId(block), i, &a.operands, &[])?;
        for (op, &loc) in mi.operands.iter().zip(&a.operands) {
            if matches!(op.pos, OperandPos::FixedStack(_)) {
                self.abi_slot(loc)?
            }
            if op.role == Role::Use && op.pos != OperandPos::LateUse {
                self.require(s, loc, op.value)?
            }
        }
        for r in &mi.clobbers.early {
            s.remove(&Place::Reg(*r));
        }
        for (op, &loc) in mi.operands.iter().zip(&a.operands) {
            if op.role == Role::Def && op.pos == OperandPos::EarlyDef {
                let p = self.place(loc, op.ty)?;
                s.retain(|k, _| !k.overlaps(p));
            }
        }
        for (op, &loc) in mi.operands.iter().zip(&a.operands) {
            if op.pos == OperandPos::LateUse {
                self.require(s, loc, op.value)?
            }
        }
        for r in &mi.clobbers.late {
            s.remove(&Place::Reg(*r));
        }
        // Redefinitions on loop iterations invalidate *every* old copy.
        for op in &mi.operands {
            if op.role == Role::Def {
                forget(s, op.value);
            }
        }
        let mut writes: Vec<Place> = vec![];
        for (op, &loc) in mi.operands.iter().zip(&a.operands) {
            if op.role == Role::Def {
                let cell = self.place(loc, op.ty)?;
                if writes.iter().any(|p| p.overlaps(cell)) {
                    return Err(bad("overlapping physical results"));
                }
                writes.push(cell);
                put(s, cell, [op.value].into());
            }
        }
        self.copies(s, &a.after)
    }
    fn edge(&self, mut s: State, e: &Edge, moves: &[Copy]) -> Result<State> {
        self.copies(&mut s, moves)?;
        let target = &self.f.blocks[e.target.0];
        let dest = &self.p.blocks[e.target.0].parameters;
        for (&arg, &loc) in e.args.iter().zip(dest) {
            self.require(&s, loc, arg)?
        }
        // Rename simultaneously. In particular, a backedge may exchange p and q.
        for names in s.values_mut() {
            let new: Vec<_> = e
                .args
                .iter()
                .zip(&target.params)
                .filter_map(|(a, p)| names.contains(a).then_some(*p))
                .collect();
            for p in &target.params {
                names.remove(p);
            }
            names.extend(new);
        }
        s.retain(|_, names| !names.is_empty());
        Ok(s)
    }
    fn run(&self) -> Result<Certificate> {
        self.f.verify()?;
        if self
            .p
            .slots
            .iter()
            .any(|s| s.size == 0 || s.offset.checked_add(s.size).is_none())
        {
            return Err(bad("invalid spill-frame extent"));
        }
        if self.p.blocks.len() != self.f.blocks.len() {
            return Err(bad("block count"));
        }
        for (b, a) in self.f.blocks.iter().zip(&self.p.blocks) {
            if b.insts.len() != a.steps.len()
                || b.params.len() != a.parameters.len()
                || edges(&b.term).len() != a.edges.len()
            {
                return Err(bad("allocation plan/CFG shape mismatch"));
            }
            for (&v, &loc) in b.params.iter().zip(&a.parameters) {
                self.place(loc, self.ty(v)?)?;
            }
        }
        let n = self.f.blocks.len();
        let entry = self.f.entry.0;
        let mut states: Vec<Option<State>> = vec![None; n];
        states[entry] = Some(self.entry()?);
        let mut queue = VecDeque::from([entry]);
        let mut queued = vec![false; n];
        queued[entry] = true;
        let mut transfers = 0;
        while let Some(i) = queue.pop_front() {
            queued[i] = false;
            transfers += 1;
            let mut state = states[i]
                .clone()
                .ok_or_else(|| bad("missing entry facts"))?;
            let b = &self.f.blocks[i];
            let a = &self.p.blocks[i];
            for (j, (mi, step)) in b.insts.iter().zip(&a.steps).enumerate() {
                self.step(&mut state, i, j, mi, step)
                    .map_err(|e| bad(format!("block {i}, step {j}: {e:?}")))?;
            }
            self.copies(&mut state, &a.exit_moves)?;
            let selector = match &b.term {
                MachTerm::If { condition, .. } => Some(*condition),
                MachTerm::Table { selector, .. } => Some(*selector),
                _ => None,
            };
            match (selector, a.selector) {
                (Some(v), Some(loc)) => self.require(&state, loc, v)?,
                (None, None) => {}
                _ => return Err(bad("branch selector arity")),
            }
            if let MachTerm::Return(values) = &b.term {
                for (&v, loc) in values.iter().zip(abi_locations(
                    self.f.target,
                    self.f.signature().results.iter().copied(),
                    true,
                )) {
                    self.abi_slot(loc)?;
                    self.require(&state, loc, v)?;
                }
            }
            for (e, moves) in edges(&b.term).into_iter().zip(&a.edges) {
                let next = self.edge(state.clone(), e, moves)?;
                let k = e.target.0;
                let changed = match &mut states[k] {
                    Some(old) => meet(old, &next),
                    slot @ None => {
                        *slot = Some(next);
                        true
                    }
                };
                if changed && !queued[k] {
                    queue.push_back(k);
                    queued[k] = true;
                }
            }
        }
        Ok(Certificate {
            reachable_blocks: states.iter().flatten().count(),
            transfers,
        })
    }
}
pub fn verify(f: &MachFunc, plan: &Plan) -> Result<Certificate> {
    Checker { f, p: plan }.run()
}
/// Decode and validate the original module before checking any allocation edits.
pub fn verify_module(bytes: &[u8], target: TargetIsa, plans: &[Plan]) -> Result<Vec<Certificate>> {
    let fs = fcmp_mach_ir::from_wasm(bytes, target)?;
    if fs.len() != plans.len() {
        return Err(bad("function count"));
    }
    fs.iter().zip(plans).map(|(f, p)| verify(f, p)).collect()
}
