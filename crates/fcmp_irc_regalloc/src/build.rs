use super::graph::{Graph, Id, Node};
use super::*;
use fcmp_mach_ir::{MachInst, Role};
type Set = BTreeSet<VReg>;
pub(super) struct Live {
    pub entry: Vec<Set>,
    pub exit: Vec<Set>,
}
fn backward(mi: &MachInst, live: &mut Set) {
    for o in &mi.operands {
        if o.role == Role::Def {
            live.remove(&o.value);
        }
    }
    for o in &mi.operands {
        if o.role == Role::Use {
            live.insert(o.value);
        }
    }
}
pub(super) fn liveness(f: &MachFunc) -> Live {
    let n = f.blocks.len();
    let mut l = Live {
        entry: vec![Set::new(); n],
        exit: vec![Set::new(); n],
    };
    loop {
        let mut changed = false;
        for (i, b) in f.blocks.iter().enumerate().rev() {
            let mut end = Set::new();
            b.term.visit_uses(|v| {
                end.insert(v);
            });
            for e in edges(&b.term) {
                end.extend(l.entry[e.target.0].iter().copied())
            }
            let mut start = end.clone();
            for mi in b.insts.iter().rev() {
                backward(mi, &mut start);
            }
            for p in &b.params {
                start.remove(p);
            }
            changed |= end != l.exit[i] || start != l.entry[i];
            l.exit[i] = end;
            l.entry[i] = start;
        }
        if !changed {
            return l;
        }
    }
}
#[derive(Clone, Copy)]
pub(super) enum Site {
    Node(Id),
    Stack(StackSlotId),
}
impl Site {
    pub fn location(self, colors: &[PReg]) -> Location {
        match self {
            Self::Node(i) => Location::Reg(colors[i]),
            Self::Stack(s) => Location::Stack(s),
        }
    }
}
pub(super) struct Program {
    pub graph: Graph,
    pub homes: BTreeMap<VReg, Site>,
    pub sites: Vec<Vec<Vec<Site>>>,
    phys: BTreeMap<PReg, Id>,
}
impl Program {
    fn conflict(&mut self, a: Site, b: Site) {
        if let (Site::Node(a), Site::Node(b)) = (a, b) {
            self.graph.edge(a, b)
        }
    }
    fn prefer(&mut self, a: Site, b: Site) {
        if let (Site::Node(a), Site::Node(b)) = (a, b) {
            self.graph.affinity(a, b)
        }
    }
    fn clique(&mut self, sites: &[Site]) {
        for (i, &a) in sites.iter().enumerate() {
            for &b in &sites[..i] {
                self.conflict(a, b);
            }
        }
    }
    fn instruction(&mut self, mi: &MachInst, after: &Set, weight: u64) -> Result<Vec<Site>> {
        let mut through = after.clone();
        for op in &mi.operands {
            if op.role == Role::Def {
                through.remove(&op.value);
            }
        }
        let mut sites: Vec<Site> = vec![];
        for op in &mi.operands {
            let h = self.homes[&op.value];
            if let Site::Node(i) = h {
                self.graph.nodes[i].cost = self.graph.nodes[i].cost.saturating_add(weight);
            }
            let site = match op.pos {
                OperandPos::FixedReg(r) => Site::Node(
                    *self
                        .phys
                        .get(&r)
                        .ok_or_else(|| bad("unsupported fixed register"))?,
                ),
                OperandPos::FixedStack(s) => Site::Stack(s),
                OperandPos::TiedDefUse(j) => {
                    *sites.get(j).ok_or_else(|| bad("invalid destructive tie"))?
                }
                _ => Site::Node(self.graph.node(Node {
                    class: op.class(),
                    fixed: None,
                    home: None,
                    cost: weight,
                })),
            };
            self.prefer(h, site);
            sites.push(site);
        }
        let input_homes: Vec<_> = mi
            .operands
            .iter()
            .filter(|o| o.role == Role::Use)
            .map(|o| self.homes[&o.value])
            .collect();
        let output_homes: Vec<_> = mi
            .operands
            .iter()
            .filter(|o| o.role == Role::Def)
            .map(|o| self.homes[&o.value])
            .collect();
        self.clique(&input_homes);
        self.clique(&output_homes);
        for v in through {
            let home = self.homes[&v];
            for (op, &site) in mi.operands.iter().zip(&sites) {
                if op.role == Role::Def || op.value != v {
                    self.conflict(home, site);
                    self.conflict(home, self.homes[&op.value]);
                }
            }
            for r in mi.clobbers.early.iter().chain(&mi.clobbers.late) {
                if let Some(&id) = self.phys.get(r) {
                    self.conflict(home, Site::Node(id));
                }
            }
        }
        for (i, (op, &site)) in mi.operands.iter().zip(&sites).enumerate() {
            if op.pos == OperandPos::LateUse {
                for r in &mi.clobbers.early {
                    if let Some(&id) = self.phys.get(r) {
                        self.conflict(site, Site::Node(id));
                    }
                }
            }
            for (prev, &other) in mi.operands[..i].iter().zip(&sites[..i]) {
                if (prev.role == op.role
                    || prev.pos == OperandPos::EarlyDef
                    || op.pos == OperandPos::EarlyDef)
                    && (prev.value != op.value || prev.role != op.role)
                {
                    self.conflict(site, other);
                }
            }
        }
        Ok(sites)
    }
}
pub(super) fn program(
    f: &MachFunc,
    live: &Live,
    spills: &BTreeMap<VReg, Location>,
) -> Result<Program> {
    let mut p = Program {
        graph: Graph::default(),
        homes: BTreeMap::new(),
        phys: BTreeMap::new(),
        sites: vec![],
    };
    for c in [RegClass::Gpr, RegClass::Simd] {
        for r in bank(f.target, c) {
            let id = p.graph.node(Node {
                class: c,
                fixed: Some(r),
                home: None,
                cost: 0,
            });
            p.phys.insert(r, id);
        }
    }
    for (&v, &ty) in &f.types {
        let s = if let Some(Location::Stack(id)) = spills.get(&v) {
            Site::Stack(*id)
        } else {
            Site::Node(p.graph.node(Node {
                class: RegClass::of(ty),
                fixed: None,
                home: Some(v),
                cost: 1,
            }))
        };
        p.homes.insert(v, s);
    }
    let mut weights = vec![1u64; f.blocks.len()];
    for (i, b) in f.blocks.iter().enumerate() {
        for e in edges(&b.term) {
            if e.target.0 <= i {
                for weight in &mut weights[e.target.0..=i] {
                    *weight = weight.saturating_mul(4).min(1024);
                }
            }
        }
    }
    for (idx, b) in f.blocks.iter().enumerate() {
        let mut end = live.exit[idx].clone();
        let sites: Vec<_> = end.iter().map(|v| p.homes[v]).collect();
        p.clique(&sites);
        let mut steps = Vec::with_capacity(b.insts.len());
        for mi in b.insts.iter().rev() {
            steps.push(p.instruction(mi, &end, weights[idx])?);
            backward(mi, &mut end);
        }
        steps.reverse();
        p.sites.push(steps);
        end.extend(b.params.iter().copied());
        p.clique(&end.iter().map(|v| p.homes[v]).collect::<Vec<_>>());
        for e in edges(&b.term) {
            for (&a, &param) in e.args.iter().zip(&f.blocks[e.target.0].params) {
                p.prefer(p.homes[&a], p.homes[&param]);
                if let Site::Node(i) = p.homes[&a] {
                    p.graph.nodes[i].cost = p.graph.nodes[i].cost.saturating_add(weights[idx]);
                }
            }
        }
        if let MachTerm::Return(vs) = &b.term {
            for (&v, loc) in vs
                .iter()
                .zip(abi(f.target, f.signature().results.clone(), true))
            {
                if let Location::Reg(r) = loc {
                    p.prefer(p.homes[&v], Site::Node(p.phys[&r]));
                }
            }
        }
    }
    for (v, loc) in f
        .arguments()
        .zip(abi(f.target, f.signature().params.clone(), false))
    {
        if let Location::Reg(r) = loc {
            p.prefer(p.homes[&v], Site::Node(p.phys[&r]));
        }
    }
    Ok(p)
}
