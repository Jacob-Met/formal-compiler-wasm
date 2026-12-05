use fcmp_abi::ValType;
use fcmp_domtree::DominatorTree;
use fcmp_instr_scalar::Immediate;
use fcmp_ir_interp::{FuncIr, Opcode, Operation};
use fcmp_known_bits::{Binary, Facts};

pub(super) struct Addresses {
    pub roots: Vec<usize>,
    pub upper: Vec<u32>,
    pub exact: Vec<Option<u32>>,
}
impl Addresses {
    pub fn from_ir(f: &FuncIr, tree: &DominatorTree) -> Self {
        let n = f.value_types.len();
        let mut roots: Vec<_> = (0..n).collect();
        let mut def = vec![None; n];
        let mut incoming = vec![Vec::new(); f.blocks.len()];
        for &b in tree.reverse_postorder() {
            let block = &f.blocks[b];
            for &id in block.parameters.iter().chain(
                block
                    .steps
                    .iter()
                    .filter_map(|s| s.op.as_ref())
                    .flat_map(|op| &op.outputs),
            ) {
                def[id] = Some(b)
            }
            for edge in block.terminator.edges() {
                incoming[edge.target].push(&edge.arguments)
            }
        }
        // Only merge a formal with an earlier SSA definition if all reachable
        // predecessors pass that definition (self-copies preserve it on backedges).
        loop {
            let mut changed = false;
            for &b in tree.reverse_postorder() {
                if b == f.entry {
                    continue;
                }
                for (i, &p) in f.blocks[b].parameters.iter().enumerate() {
                    if roots[p] != p {
                        continue;
                    }
                    let mut args = incoming[b]
                        .iter()
                        .map(|edge| roots[edge[i]])
                        .filter(|&v| v != p);
                    let Some(v) = args.next() else { continue };
                    if args.all(|a| a == v) && def[v].is_none_or(|d| d != b && tree.dominates(d, b))
                    {
                        roots[p] = v;
                        changed = true
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for i in 0..n {
            let mut p = roots[i];
            while p != roots[p] {
                p = roots[p]
            }
            roots[i] = p
        }
        let mut values = vec![None; n];
        for &id in &f.zeros {
            if f.value_types[id] == ValType::I32 {
                values[id] = Facts::constant(32, 0)
            }
        }
        for &b in tree.reverse_postorder() {
            for op in f.blocks[b].steps.iter().filter_map(|s| s.op.as_ref()) {
                let [out] = op.outputs.as_slice() else {
                    continue;
                };
                if f.value_types[*out] != ValType::I32 {
                    continue;
                }
                values[*out] = facts(op, |i| {
                    op.inputs
                        .get(i)
                        .and_then(|&id| values[roots[id]])
                        .or_else(|| Facts::unknown(32))
                });
            }
        }
        let exact = values
            .iter()
            .map(|f| f.and_then(Facts::singleton).map(|x| x as u32))
            .collect();
        let upper = values
            .into_iter()
            .map(|v| v.map_or(u32::MAX, |f| f.interval().1 as u32))
            .collect();
        Self {
            roots,
            upper,
            exact,
        }
    }
}
fn facts(op: &Operation, arg: impl Fn(usize) -> Option<Facts>) -> Option<Facts> {
    let Opcode::Scalar(i) = &op.opcode else {
        return None;
    };
    match (i.opcode, &i.immediate) {
        (0x41, Immediate::Bits32(v)) => Facts::constant(32, u64::from(*v)),
        (0x2d, _) => Facts::unsigned_interval(32, 0, 255),
        (0x2f, _) => Facts::unsigned_interval(32, 0, 65535),
        (c, _) => {
            let kind = match c {
                0x6a => Binary::Add,
                0x71 => Binary::And,
                0x72 => Binary::Or,
                0x73 => Binary::Xor,
                0x74 => Binary::Shl,
                0x75 => Binary::ShrS,
                0x76 => Binary::ShrU,
                _ => return None,
            };
            arg(0)?.apply(kind, arg(1)?)
        }
    }
}
/// Only fixed-width addresses receive proofs. Dynamic-length bulk operators
/// retain their complete runtime range checks. SIMD lanes use the element width.
pub(super) fn memory(op: &Operation) -> Option<(u32, u32, u8)> {
    match &op.opcode {
        Opcode::Scalar(i) => {
            let Immediate::Mem(m) = &i.immediate else {
                return None;
            };
            let width = match i.opcode {
                0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
                0x29 | 0x2b | 0x37 | 0x39 => 8,
                0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1,
                0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
                _ => return None,
            };
            Some((m.mem_idx, m.offset, width))
        }
        Opcode::Simd(i) => {
            let fcmp_instr_simd128::Immediate::Memory { offset, .. } = i.immediate() else {
                return None;
            };
            let width = match i.opcode() {
                0 | 11 => 16,
                1..=6 | 10 | 87 | 91 | 93 => 8,
                7 | 84 | 88 => 1,
                8 | 85 | 89 => 2,
                9 | 86 | 90 | 92 => 4,
                _ => return None,
            };
            Some((0, offset, width))
        }
    }
}
