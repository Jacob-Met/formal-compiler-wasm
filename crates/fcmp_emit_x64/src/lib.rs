//! Binary emission after physical register allocation. Labels name instruction boundaries.
//! Constant data lives after the function body; control flow must return or jump before it.
#![forbid(unsafe_code)]
mod registers;
pub use registers::{Reg, Selected};

use fcmp_abi::{CompileError, TargetIsa};
use fcmp_mach_ir::MachFunc;
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, CompileError>;
fn bad(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}

#[derive(Clone, Debug)]
pub enum Item {
    Label(u32),
    Inst(Selected),
    /// x86 condition code 0..15, or None for an unconditional jump.
    Jump {
        condition: Option<u8>,
        target: u32,
    },
    /// MOVDQU xmm, [rip + disp32]. The pool is deduplicated by value.
    LoadConstant {
        dst: Reg,
        value: [u8; 16],
    },
}

#[derive(Debug)]
pub struct Image {
    pub bytes: Vec<u8>,
    pub code_len: usize,
    pub labels: BTreeMap<u32, usize>,
}

enum Fragment {
    Bytes(Vec<u8>),
    Jump {
        cc: Option<u8>,
        target: usize,
        near: bool,
    },
    Pool {
        dst: Reg,
        index: usize,
    },
}
impl Fragment {
    fn len(&self) -> usize {
        match self {
            Self::Bytes(b) => b.len(),
            Self::Jump { near: false, .. } => 2,
            Self::Jump { cc, .. } => 5 + usize::from(cc.is_some()),
            Self::Pool { dst, .. } => 8 + usize::from(dst.0 >= 8),
        }
    }
}
fn layout(fragments: &[Fragment]) -> Result<Vec<usize>> {
    let mut offsets = Vec::with_capacity(fragments.len() + 1);
    let mut pc: usize = 0;
    offsets.push(pc);
    for f in fragments {
        pc = pc
            .checked_add(f.len())
            .ok_or_else(|| bad("code size overflow"))?;
        offsets.push(pc);
    }
    Ok(offsets)
}
fn displacement(end: usize, dest: usize) -> i128 {
    dest as i128 - end as i128
}
fn rel32(end: usize, dest: usize) -> Result<[u8; 4]> {
    i32::try_from(displacement(end, dest))
        .map(i32::to_le_bytes)
        .map_err(|_| bad("rel32 target out of range"))
}

pub fn encode(items: &[Item]) -> Result<Image> {
    let mut labels = BTreeMap::new();
    let mut count = 0;
    for i in items {
        if let Item::Label(id) = i {
            if labels.insert(*id, count).is_some() {
                return Err(bad("duplicate label"));
            }
        } else {
            count += 1;
        }
    }
    let mut fragments = Vec::with_capacity(count);
    let mut constants = BTreeMap::new();
    let mut pool = Vec::new();
    for i in items {
        fragments.push(match i {
            Item::Label(_) => continue,
            Item::Inst(i) => Fragment::Bytes(i.bytes()),
            Item::Jump { condition, target } => {
                if condition.is_some_and(|cc| cc > 15) {
                    return Err(bad("invalid condition"));
                }
                Fragment::Jump {
                    cc: *condition,
                    target: *labels.get(target).ok_or_else(|| bad("undefined label"))?,
                    near: false,
                }
            }
            Item::LoadConstant { dst, value } => {
                let index = *constants.entry(*value).or_insert_with(|| {
                    let index = pool.len();
                    pool.push(*value);
                    index
                });
                Fragment::Pool { dst: *dst, index }
            }
        });
    }
    // Start at the smallest possible layout. Widening an intervening branch
    // can only increase the magnitude of another branch's displacement.
    // Recompute from a single snapshot per pass, including backward edges.
    let offsets = loop {
        let offsets = layout(&fragments)?;
        let mut widened = false;
        for (i, f) in fragments.iter_mut().enumerate() {
            if let Fragment::Jump { target, near, .. } = f {
                if !*near && i8::try_from(displacement(offsets[i + 1], offsets[*target])).is_err() {
                    *near = true;
                    widened = true;
                }
            }
        }
        if !widened {
            break offsets;
        }
    };
    let code_len = offsets[fragments.len()];
    let total = pool
        .len()
        .checked_mul(16)
        .and_then(|n| code_len.checked_add(n))
        .ok_or_else(|| bad("pool size overflow"))?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(total)
        .map_err(|_| bad("code allocation failed"))?;
    for (i, f) in fragments.into_iter().enumerate() {
        let end = offsets[i + 1];
        match f {
            Fragment::Bytes(b) => bytes.extend(b),
            Fragment::Jump {
                cc,
                target,
                near: true,
            } => {
                if let Some(c) = cc {
                    bytes.extend([0x0f, 0x80 | c]);
                } else {
                    bytes.push(0xe9);
                }
                bytes.extend(rel32(end, offsets[target])?);
            }
            Fragment::Jump {
                cc,
                target,
                near: false,
            } => {
                bytes.push(cc.map_or(0xeb, |c| 0x70 | c));
                bytes.push(
                    i8::try_from(displacement(end, offsets[target]))
                        .map_err(|_| bad("unstable layout"))? as u8,
                );
            }
            Fragment::Pool { dst, index } => {
                bytes.push(0xf3);
                if dst.0 >= 8 {
                    bytes.push(0x44);
                }
                bytes.extend([0x0f, 0x6f, ((dst.0 & 7) << 3) | 5]);
                bytes.extend(rel32(end, code_len + index * 16)?);
            }
        }
    }
    for value in pool {
        bytes.extend(value);
    }
    let labels = labels.into_iter().map(|(id, i)| (id, offsets[i])).collect();
    Ok(Image {
        bytes,
        labels,
        code_len,
    })
}

/// The allocator supplies a selected physical body for each verified Wasm function.
pub fn encode_module(
    bytes: &[u8],
    mut select: impl FnMut(&MachFunc) -> Result<Vec<Item>>,
) -> Result<Vec<Image>> {
    fcmp_mach_ir::from_wasm(bytes, TargetIsa::X86_64Avx2)?
        .iter()
        .map(|function| encode(&select(function)?))
        .collect()
}
