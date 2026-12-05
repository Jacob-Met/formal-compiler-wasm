//! ELF64 little-endian relocatable objects for validated compiler functions.
//! A selector provides the final instruction bytes and CFI at post-layout PCs.
//! No image mapping or execution is performed by this crate.
#![forbid(unsafe_code)]
mod frame;
pub use fcmp_abi::{CompileError, TargetIsa};
use fcmp_mach_ir::MachFunc;
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.to_string())
}
fn put16(out: &mut Vec<u8>, n: u16) {
    out.extend_from_slice(&n.to_le_bytes());
}
fn put32(out: &mut Vec<u8>, n: u32) {
    out.extend_from_slice(&n.to_le_bytes());
}
fn put64(out: &mut Vec<u8>, n: u64) {
    out.extend_from_slice(&n.to_le_bytes());
}
fn align(bytes: &mut Vec<u8>, a: usize) -> Result<()> {
    let n = bytes
        .len()
        .checked_add(a - 1)
        .ok_or_else(|| bad("alignment overflow"))?
        & !(a - 1);
    bytes.resize(n, 0);
    Ok(())
}

#[derive(Clone, Debug)]
pub enum Reference {
    Function(u32),
    Constant(u64),
    External(String),
}
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    Pc32,
    Plt32,
    Call26,
    PageHi21,
}
#[derive(Clone, Debug)]
pub struct Fixup {
    pub offset: u32,
    pub kind: Kind,
    pub target: Reference,
    pub addend: i64,
}
#[derive(Clone, Copy, Debug)]
pub enum UnwindOp {
    Cfa { reg: u8, offset: u32 },
    Saved { reg: u8, cfa_bytes: i32 },
    Restore { reg: u8 },
    SameValue { reg: u8 },
}
#[derive(Clone, Copy, Debug)]
pub struct Unwind {
    pub pc: u32,
    pub op: UnwindOp,
}
#[derive(Clone, Debug)]
pub struct Body {
    pub text: Vec<u8>,
    pub fixups: Vec<Fixup>,
    pub unwind: Vec<Unwind>,
}
struct Defined {
    index: u32,
    body: Body,
}
struct Relocation {
    offset: u64,
    symbol: u32,
    kind: u32,
    addend: i64,
}
impl Relocation {
    fn encode(&self, out: &mut Vec<u8>) {
        put64(out, self.offset);
        put64(out, (u64::from(self.symbol) << 32) | u64::from(self.kind));
        out.extend_from_slice(&self.addend.to_le_bytes());
    }
}
fn symbol(out: &mut Vec<u8>, name: u32, info: u8, section: u16, value: u64, size: u64) {
    put32(out, name);
    out.extend_from_slice(&[info, 0]);
    put16(out, section);
    put64(out, value);
    put64(out, size);
}
fn string(out: &mut Vec<u8>, value: &str) -> Result<u32> {
    if value.is_empty() || value.as_bytes().contains(&0) {
        return Err(bad("invalid symbol or section name"));
    }
    let off = u32::try_from(out.len()).map_err(|_| bad("string table overflow"))?;
    let end = out
        .len()
        .checked_add(value.len())
        .and_then(|v| v.checked_add(1))
        .ok_or_else(|| bad("string table overflow"))?;
    u32::try_from(end).map_err(|_| bad("string table overflow"))?;
    out.extend_from_slice(value.as_bytes());
    out.push(0);
    Ok(off)
}
struct Section<'a> {
    name: &'static str,
    kind: u32,
    flags: u64,
    alignment: usize,
    entsize: u64,
    link: u32,
    info: u32,
    bytes: &'a [u8],
}
fn serialize(isa: TargetIsa, sections: &[Section<'_>]) -> Result<Vec<u8>> {
    let mut out = vec![0; 64];
    let mut names = vec![0];
    let mut headers = vec![0; 64];
    let count = u16::try_from(sections.len() + 2).map_err(|_| bad("section count"))?;
    fn header(out: &mut Vec<u8>, name: u32, s: &Section<'_>, at: u64) {
        put32(out, name);
        put32(out, s.kind);
        put64(out, s.flags);
        put64(out, 0);
        put64(out, at);
        put64(out, s.bytes.len() as u64);
        put32(out, s.link);
        put32(out, s.info);
        put64(out, s.alignment as u64);
        put64(out, s.entsize);
    }
    for s in sections {
        let name = string(&mut names, s.name)?;
        align(&mut out, s.alignment)?;
        header(&mut headers, name, s, out.len() as u64);
        out.extend_from_slice(s.bytes);
    }
    let name = string(&mut names, ".shstrtab")?;
    let sh = Section {
        name: ".shstrtab",
        kind: 3,
        flags: 0,
        alignment: 1,
        entsize: 0,
        link: 0,
        info: 0,
        bytes: &names,
    };
    header(&mut headers, name, &sh, out.len() as u64);
    out.extend_from_slice(&names);
    align(&mut out, 8)?;
    let shoff = out.len() as u64;
    out.extend_from_slice(&headers);
    let mut eh = Vec::with_capacity(64);
    eh.extend_from_slice(b"\x7fELF\x02\x01\x01");
    eh.resize(16, 0);
    put16(&mut eh, 1);
    put16(
        &mut eh,
        if isa == TargetIsa::X86_64Avx2 {
            62
        } else {
            183
        },
    );
    put32(&mut eh, 1);
    put64(&mut eh, 0);
    put64(&mut eh, 0);
    put64(&mut eh, shoff);
    put32(&mut eh, 0);
    put16(&mut eh, 64);
    put16(&mut eh, 0);
    put16(&mut eh, 0);
    put16(&mut eh, 64);
    put16(&mut eh, count);
    put16(&mut eh, count - 1);
    out[..64].copy_from_slice(&eh);
    Ok(out)
}

/// Emit the real stackless AArch64 integer selector's complete module. This
/// selector emits no external fixups and keeps the CIE's entry CFA throughout.
/// Definitions are ordered by module ordinal; imported function indices may
/// precede them. Other selectors supply their layout and CFI to `emit_module`.
pub fn emit_arm64_leaves(wasm: &[u8]) -> Result<Vec<u8>> {
    let mut selected = fcmp_isel_arm64_alu::compile(wasm)?.into_iter();
    let out = emit_module(wasm, TargetIsa::AArch64Neon, &[], |_| {
        let code = selected
            .next()
            .ok_or_else(|| bad("missing selected function"))?;
        Ok(Body {
            text: code.words.into_iter().flat_map(u32::to_le_bytes).collect(),
            fixups: vec![],
            unwind: vec![],
        })
    })?;
    if selected.next().is_some() {
        return Err(bad("unexpected selected function"));
    }
    Ok(out)
}

/// Validate and lower the whole Wasm module before calling the backend. Each
/// body is named by its actual Wasm function index (including import offsets).
pub fn emit_module(
    wasm: &[u8],
    isa: TargetIsa,
    rodata: &[u8],
    mut select: impl FnMut(&MachFunc) -> Result<Body>,
) -> Result<Vec<u8>> {
    fcmp_global_init_valid::validate_module(wasm)?;
    fcmp_mem_table_valid::validate(wasm)?;
    let funcs = fcmp_mach_ir::from_wasm(wasm, isa)?;
    let mut defined = Vec::with_capacity(funcs.len());
    for f in funcs {
        f.verify()?;
        defined.push(Defined {
            index: f.function_index(),
            body: select(&f)?,
        });
    }
    object(isa, rodata, defined)
}

fn object(isa: TargetIsa, data: &[u8], funcs: Vec<Defined>) -> Result<Vec<u8>> {
    const FIRST_GLOBAL: u32 = 4;
    const SYMTAB: u32 = 6;
    let mut indices = BTreeMap::new();
    let mut externs = BTreeSet::new();
    let mut defined_names = BTreeSet::new();
    for (j, f) in funcs.iter().enumerate() {
        let j = u32::try_from(j)
            .ok()
            .and_then(|n| FIRST_GLOBAL.checked_add(n))
            .ok_or_else(|| bad("symbol count overflow"))?;
        if indices.insert(f.index, j).is_some() {
            return Err(bad("duplicate function index"));
        }
        defined_names.insert(format!("fcmp_fn_{}", f.index));
        for fix in &f.body.fixups {
            if let Reference::External(name) = &fix.target {
                externs.insert(name.clone());
            }
        }
    }
    let mut strtab = vec![0];
    let mut symbols = vec![0; 24];
    let mut text = Vec::new();
    let mut ext_indices = BTreeMap::new();
    for section in 1..=3 {
        symbol(&mut symbols, 0, 3, section, 0, 0);
    }
    let mut locations = Vec::with_capacity(funcs.len());
    for f in &funcs {
        let size = u32::try_from(f.body.text.len()).map_err(|_| bad("function too large"))?;
        if size == 0 || size > i32::MAX as u32 || (isa == TargetIsa::AArch64Neon && size % 4 != 0) {
            return Err(bad("invalid function size"));
        }
        align(&mut text, 16)?;
        let offset = text.len() as u64;
        let name = string(&mut strtab, &format!("fcmp_fn_{}", f.index))?;
        symbol(&mut symbols, name, 0x12, 1, offset, u64::from(size));
        text.extend_from_slice(&f.body.text);
        locations.push((offset, size));
    }
    for ext in externs {
        if defined_names.contains(&ext) {
            return Err(bad("external collides with defined function"));
        }
        let n = u32::try_from(symbols.len() / 24).map_err(|_| bad("symbol count overflow"))?;
        let name = string(&mut strtab, &ext)?;
        symbol(&mut symbols, name, 0x10, 0, 0, 0);
        ext_indices.insert(ext, n);
    }
    let mut reloc = Vec::new();
    let mut frames = frame::cie(isa)?;
    let mut frame_reloc = Vec::new();
    for (f, (base, size)) in funcs.iter().zip(locations) {
        let mut fixed: Vec<_> = f.body.fixups.iter().collect();
        fixed.sort_by_key(|fix| fix.offset);
        let mut previous = 0;
        for fix in fixed {
            let end = fix
                .offset
                .checked_add(4)
                .ok_or_else(|| bad("fixup offset overflow"))?;
            if end > size || fix.offset < previous {
                return Err(bad("fixup outside or overlapping function"));
            }
            previous = end;
            let kind = match (isa, fix.kind) {
                (TargetIsa::X86_64Avx2, Kind::Pc32) => 2,
                (TargetIsa::X86_64Avx2, Kind::Plt32) => 4,
                (TargetIsa::AArch64Neon, kind) if fix.offset % 4 == 0 => {
                    let p = fix.offset as usize;
                    let word = u32::from_le_bytes(
                        f.body.text[p..p + 4]
                            .try_into()
                            .map_err(|_| bad("missing instruction"))?,
                    );
                    match kind {
                        Kind::Call26 if word >> 26 == 0b100101 => 283,
                        Kind::PageHi21 if word & 0x9f000000 == 0x90000000 => 275,
                        _ => return Err(bad("AArch64 relocation does not match instruction")),
                    }
                }
                _ => return Err(bad("relocation incompatible with target")),
            };
            let (sym, delta) = match &fix.target {
                Reference::Function(id) => (
                    *indices
                        .get(id)
                        .ok_or_else(|| bad("unknown function symbol"))?,
                    0,
                ),
                Reference::External(name) => (
                    *ext_indices
                        .get(name)
                        .ok_or_else(|| bad("unknown external symbol"))?,
                    0,
                ),
                Reference::Constant(offset) => {
                    if *offset >= data.len() as u64 {
                        return Err(bad("constant outside rodata"));
                    }
                    (
                        2,
                        i64::try_from(*offset).map_err(|_| bad("constant offset overflow"))?,
                    )
                }
            };
            let addend = delta
                .checked_add(fix.addend)
                .ok_or_else(|| bad("relocation addend overflow"))?;
            Relocation {
                offset: base + u64::from(fix.offset),
                kind,
                symbol: sym,
                addend,
            }
            .encode(&mut reloc);
        }
        let own_symbol = *indices
            .get(&f.index)
            .ok_or_else(|| bad("missing defined function"))?;
        frame::fde(&mut frames, isa, size, &f.body.unwind, own_symbol)?.encode(&mut frame_reloc);
    }
    let section = |name, kind, flags, alignment, entsize, link, info, bytes| Section {
        name,
        kind,
        flags,
        alignment,
        entsize,
        link,
        info,
        bytes,
    };
    serialize(
        isa,
        &[
            section(".text", 1, 6, 16, 0, 0, 0, &text),
            section(".rodata", 1, 2, 16, 0, 0, 0, data),
            section(".eh_frame", 1, 2, 8, 0, 0, 0, &frames),
            section(".rela.text", 4, 0x40, 8, 24, SYMTAB, 1, &reloc),
            section(".rela.eh_frame", 4, 0x40, 8, 24, SYMTAB, 3, &frame_reloc),
            section(".symtab", 2, 0, 8, 24, 7, FIRST_GLOBAL, &symbols),
            section(".strtab", 3, 0, 1, 0, 0, 0, &strtab),
            section(".note.GNU-stack", 1, 0, 1, 0, 0, 0, &[]),
        ],
    )
}
