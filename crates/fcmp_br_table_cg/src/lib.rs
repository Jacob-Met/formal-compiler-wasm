//! Post-layout lowering for Wasm table terminators. The surrounding allocator
//! places the selector in EDI or W0 and supplies an address for each full CFG
//! edge (including its parallel-copy stub). The text and read-only data may be
//! mapped separately. Both sections and their destinations rebase together.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, TargetIsa};
use fcmp_mach_ir::MachTerm;
pub use fcmp_mach_ir::{BlockId, Edge, MachFunc, VReg};
use std::{collections::BTreeMap, ops::Range};

pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}

#[derive(Clone, Copy, Debug)]
pub struct Placement {
    pub text: u64,
    pub rodata: u64,
}

#[derive(Clone, Debug)]
pub struct Dispatch {
    pub at: Placement,
    pub text: Vec<u8>,
    pub rodata: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct Site {
    pub function: u32,
    pub block: BlockId,
    pub selector: VReg,
    pub dispatch: Dispatch,
}

fn end(base: u64, len: usize) -> Result<u64> {
    base.checked_add(u64::try_from(len).map_err(|_| bad("section too large"))?)
        .ok_or_else(|| bad("address wraps"))
}
fn delta(from: u64, to: u64) -> Result<i32> {
    i32::try_from(i128::from(to) - i128::from(from)).map_err(|_| bad("signed delta outside i32"))
}

/// Size is known before target addresses are assigned. The last slot is always
/// present, including for a table with zero explicit arms.
pub fn sizes(isa: TargetIsa, n: usize) -> Result<(usize, usize)> {
    let count = u32::try_from(n).map_err(|_| bad("arm count exceeds u32"))?;
    let text = match isa {
        TargetIsa::X86_64Avx2 => 32,
        TargetIsa::AArch64Neon => {
            28 + 4 * fcmp_emit_arm64::mov_wide(fcmp_emit_arm64::Width::W32, 9, u64::from(count))?
                .len()
        }
    };
    let rodata = n
        .checked_add(1)
        .and_then(|x| x.checked_mul(4))
        .ok_or_else(|| bad("table size wraps"))?;
    Ok((text, rodata))
}

fn x64(at: Placement, n: u32) -> Result<Vec<u8>> {
    // RAX = zero-extended unsigned index. R10 holds the bound then signed
    // table displacement. R11 holds the base then the destination.
    let mut b = vec![0x89, 0xf8, 0x41, 0xba];
    b.extend(n.to_le_bytes());
    b.extend([0x44, 0x39, 0xd0, 0x41, 0x0f, 0x43, 0xc2, 0x4c, 0x8d, 0x1d]);
    b.extend(delta(end(at.text, b.len() + 4)?, at.rodata)?.to_le_bytes());
    b.extend([0x4d, 0x63, 0x14, 0x83]);
    use fcmp_emit_x64::{encode, Item, Reg, Selected};
    b.extend(
        encode(&[Item::Inst(Selected::Add64 {
            dst: Reg::new(11)?,
            src: Reg::new(10)?,
        })])?
        .bytes,
    );
    b.extend([0x41, 0xff, 0xe3]);
    Ok(b)
}
fn arm(at: Placement, n: u32) -> Result<Vec<u8>> {
    use fcmp_emit_arm64::{link, mov_wide, Node, Reference, Symbol, Width};
    let mut nodes: Vec<_> = mov_wide(Width::W32, 9, n.into())?
        .into_iter()
        .map(Node::Word)
        .collect();
    // CMP W0,W9; B.HS use_bound; MOV W9,W0. W9 is a zero-extended index.
    nodes.extend([0x6b09001f, 0x54000042, 0x2a0003e9].map(Node::Word));
    let adr_pc = end(at.text, nodes.len() * 4)?;
    let diff = i128::from(at.rodata) - i128::from(adr_pc);
    if !(-(1 << 20)..(1 << 20)).contains(&diff) {
        return Err(bad("table outside ADR reach"));
    }
    nodes.push(Node::Ref(Reference::Adr(10), Symbol::from("table")));
    nodes.push(Node::Word(0xb8a9594b)); // LDRSW X11,[X10,W9,UXTW #2]
    use fcmp_isel_arm64_alu::{select, Op, Width as AluWidth};
    nodes.extend(
        select(Op::Add, AluWidth::I64, 10, 10, 11, 0)?
            .into_iter()
            .map(Node::Word),
    );
    nodes.push(Node::Word(0xd61f0140)); // BR X10
    Ok(link(
        &nodes,
        at.text,
        &BTreeMap::from([("table".into(), at.rodata)]),
    )?
    .bytes)
}

pub fn encode(isa: TargetIsa, at: Placement, arms: &[u64], default: u64) -> Result<Dispatch> {
    let (code_len, data_len) = sizes(isa, arms.len())?;
    if at.rodata % 4 != 0 || isa == TargetIsa::AArch64Neon && at.text % 4 != 0 {
        return Err(bad("unaligned section"));
    }
    let text_range = at.text..end(at.text, code_len)?;
    let data_range = at.rodata..end(at.rodata, data_len)?;
    if text_range.start < data_range.end && data_range.start < text_range.end {
        return Err(bad("overlapping sections"));
    }
    let text = match isa {
        TargetIsa::X86_64Avx2 => x64(at, arms.len() as u32)?,
        TargetIsa::AArch64Neon => arm(at, arms.len() as u32)?,
    };
    if text.len() != code_len {
        return Err(bad("unstable dispatch length"));
    }
    let mut rodata = Vec::new();
    rodata
        .try_reserve_exact(data_len)
        .map_err(|_| bad("table allocation failed"))?;
    for &target in arms.iter().chain(std::iter::once(&default)) {
        if data_range.contains(&target) || text_range.contains(&target) && target != at.text {
            return Err(bad("edge points inside table or instruction sequence"));
        }
        if isa == TargetIsa::AArch64Neon && target % 4 != 0 {
            return Err(bad("unaligned branch target"));
        }
        rodata.extend(delta(at.rodata, target)?.to_le_bytes());
    }
    Ok(Dispatch { at, text, rodata })
}

/// Validate the whole module before asking the linker for any placement.
/// Edge resolution receives the original SSA arguments, including for the
/// default arm. Addresses belong to one final linked image.
pub fn compile(
    bytes: &[u8],
    isa: TargetIsa,
    mut placement: impl FnMut(&MachFunc, BlockId, VReg, usize) -> Result<Placement>,
    mut destination: impl FnMut(&MachFunc, BlockId, &Edge) -> Result<u64>,
) -> Result<Vec<Site>> {
    fcmp_global_init_valid::validate_module(bytes)?;
    fcmp_mem_table_valid::validate(bytes)?;
    let funcs = fcmp_mach_ir::from_wasm(bytes, isa)?;
    let mut sites = Vec::new();
    let mut reserved = Vec::<(Range<u64>, bool)>::new();
    let mut targets = Vec::new();
    for f in &funcs {
        for (index, b) in f.blocks.iter().enumerate() {
            if let MachTerm::Table {
                selector,
                arms,
                default,
            } = &b.term
            {
                let block = BlockId(index);
                let at = placement(f, block, *selector, arms.len())?;
                let dest = arms
                    .iter()
                    .map(|e| destination(f, block, e))
                    .collect::<Result<Vec<_>>>()?;
                let last = destination(f, block, default)?;
                let dispatch = encode(isa, at, &dest, last)?;
                reserved.push((at.text..end(at.text, dispatch.text.len())?, true));
                reserved.push((at.rodata..end(at.rodata, dispatch.rodata.len())?, false));
                targets.extend(dest);
                targets.push(last);
                sites.push(Site {
                    function: f.function_index(),
                    block,
                    selector: *selector,
                    dispatch,
                });
            }
        }
    }
    reserved.sort_unstable_by_key(|v| v.0.start);
    if reserved.windows(2).any(|p| p[0].0.end > p[1].0.start) {
        return Err(bad("dispatch sections overlap"));
    }
    for addr in targets {
        let i = reserved.partition_point(|(range, _)| range.end <= addr);
        if let Some((range, code)) = reserved.get(i) {
            if range.contains(&addr) && !(*code && addr == range.start) {
                return Err(bad("edge into another table or dispatch interior"));
            }
        }
    }
    Ok(sites)
}
