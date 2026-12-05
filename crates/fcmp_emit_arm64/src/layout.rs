use super::*;
use std::collections::BTreeMap;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub addend: i64,
}
impl From<&str> for Symbol {
    fn from(name: &str) -> Self {
        Self {
            name: name.to_owned(),
            addend: 0,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reference {
    Jump,
    Call,
    Condition(u8),
    CompareZero {
        width: Width,
        register: u8,
        nonzero: bool,
    },
    Adr(u8),
    Adrp(u8),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Word(u32),
    Label(String),
    Nops(u32),
    Ref(Reference, Symbol),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Image {
    pub bytes: Vec<u8>,
    pub labels: BTreeMap<String, u64>,
}
const CAP: u64 = 256 << 20;
fn field(delta: i128, bits: u32, unit: i128) -> Option<u32> {
    if delta % unit != 0 {
        return None;
    }
    let d = delta / unit;
    let limit = 1i128 << (bits - 1);
    if !(-limit..limit).contains(&d) {
        return None;
    }
    Some((d as u32) & ((1u32 << bits) - 1))
}
fn direct(r: Reference, pc: u64, target: u64) -> Result<Option<u32>> {
    let delta = i128::from(target) - i128::from(pc);
    if !matches!(r, Reference::Adr(_) | Reference::Adrp(_)) && target & 3 != 0 {
        return Err(bad("unaligned branch target"));
    }
    Ok(match r {
        Reference::Jump | Reference::Call => field(delta, 26, 4).map(|x| {
            if r == Reference::Call {
                0x94000000 | x
            } else {
                0x14000000 | x
            }
        }),
        Reference::Condition(c) => {
            if c > 15 {
                return Err(bad("invalid condition"));
            }
            field(delta, 19, 4).map(|x| 0x54000000 | (x << 5) | u32::from(c))
        }
        Reference::CompareZero {
            width,
            register: n,
            nonzero,
        } => {
            let reg = register(n)?;
            field(delta, 19, 4)
                .map(|x| width.sf() | 0x34000000 | (u32::from(nonzero) << 24) | (x << 5) | reg)
        }
        Reference::Adr(d) | Reference::Adrp(d) => {
            let d = register(d)?;
            let page = matches!(r, Reference::Adrp(_));
            let diff = if page {
                i128::from(target >> 12) - i128::from(pc >> 12)
            } else {
                delta
            };
            field(diff,21,1).map(|x|if page{0x90000000}else{0x10000000}|((x&3)<<29)|((x>>2)<<5)|d)
        }
    })
}
fn inverted(r: Reference) -> Option<Reference> {
    match r {
        Reference::Condition(c) if c < 14 => Some(Reference::Condition(c ^ 1)),
        Reference::CompareZero {
            width,
            register,
            nonzero,
        } => Some(Reference::CompareZero {
            width,
            register,
            nonzero: !nonzero,
        }),
        _ => None,
    }
}
fn address_words(d: u8, pc: u64, target: u64, force_absolute: bool) -> Result<Vec<u32>> {
    if !force_absolute {
        if let Some(hi) = direct(Reference::Adrp(d), pc, target)? {
            return Ok(vec![
                hi,
                0x91000000 | (((target & 4095) as u32) << 10) | (u32::from(d) << 5) | u32::from(d),
            ]);
        }
    }
    let d = register(d)?;
    let mut w = Vec::with_capacity(4);
    for i in 0..4 {
        w.push(
            if i == 0 { 0xd2800000 } else { 0xf2800000 }
                | (i << 21)
                | ((((target >> (16 * i)) & 65535) as u32) << 5)
                | d,
        )
    }
    Ok(w)
}
/// Monotone relaxation. Conditional branches grow an inverse guard around
/// the transfer. Only far branches use X17 (AAPCS64 IP1); X16 remains live.
fn sequence(r: Reference, pc: u64, target: u64, min: usize) -> Result<Vec<u32>> {
    let near = direct(r, pc, target)?;
    if min <= 1 {
        if let Some(word) = near {
            return Ok(vec![word]);
        }
    }
    if let Reference::Adr(d) | Reference::Adrp(d) = r {
        if d == 31 {
            return Err(bad("far address cannot use register 31 as address base"));
        }
        let dest = if matches!(r, Reference::Adrp(_)) {
            target & !4095
        } else {
            target
        };
        return address_words(d, pc, dest, min > 2);
    }
    let guard = inverted(r);
    let guard_len = usize::from(guard.is_some());
    let jump_pc = pc
        .checked_add((guard_len * 4) as u64)
        .ok_or_else(|| bad("address overflow"))?;
    let kind = if r == Reference::Call {
        Reference::Call
    } else {
        Reference::Jump
    };
    let mut transfer =
        if let Some(branch) = direct(kind, jump_pc, target)?.filter(|_| min <= guard_len + 1) {
            vec![branch]
        } else {
            let mut w = address_words(17, jump_pc, target, min > guard_len + 3)?;
            w.push(if kind == Reference::Call {
                0xd63f0220
            } else {
                0xd61f0220
            });
            w
        };
    if let Some(inverse) = guard {
        let skip = pc
            .checked_add(((1 + transfer.len()) * 4) as u64)
            .ok_or_else(|| bad("address overflow"))?;
        transfer.insert(
            0,
            direct(inverse, pc, skip)?.ok_or_else(|| bad("guard range"))?,
        );
    }
    Ok(transfer)
}
fn positions(
    nodes: &[Node],
    sizes: &[u32],
    base: u64,
) -> Result<(Vec<u64>, BTreeMap<String, u64>, u64)> {
    let mut pcs = Vec::with_capacity(nodes.len());
    let mut labels = BTreeMap::new();
    let mut pc = base;
    for (n, &size) in nodes.iter().zip(sizes) {
        pcs.push(pc);
        if let Node::Label(key) = n {
            if key.is_empty() || labels.insert(key.to_owned(), pc).is_some() {
                return Err(bad("empty or duplicate label"));
            }
        }
        pc = pc
            .checked_add(4 * u64::from(size))
            .ok_or_else(|| bad("address overflow"))?;
    }
    if pc - base > CAP {
        return Err(bad("image exceeds 256 MiB"));
    }
    Ok((pcs, labels, pc))
}
fn resolve(
    s: &Symbol,
    labels: &BTreeMap<String, u64>,
    external: &BTreeMap<String, u64>,
) -> Result<u64> {
    let v = match (labels.get(&s.name), external.get(&s.name)) {
        (Some(_), Some(_)) => return Err(bad("ambiguous symbol")),
        (Some(v), None) | (None, Some(v)) => *v,
        _ => return Err(bad("undefined symbol")),
    };
    v.checked_add_signed(s.addend)
        .ok_or_else(|| bad("symbol addend overflow"))
}
/// Re-link nodes at each new base. External symbols are absolute byte addresses.
/// Clients reserve IP1 (X17) across potentially long transfers. Calls set LR to
/// the first instruction following the entire veneer. Local labels are byte addresses.
pub fn link(nodes: &[Node], base: u64, external: &BTreeMap<String, u64>) -> Result<Image> {
    if base & 3 != 0 {
        return Err(bad("unaligned section base"));
    }
    if nodes.len() > 1_000_000 {
        return Err(bad("too many layout nodes"));
    }
    let mut sizes: Vec<u32> = nodes
        .iter()
        .map(|n| match n {
            Node::Label(_) => 0,
            Node::Nops(n) => *n,
            _ => 1,
        })
        .collect();
    loop {
        let (pcs, labels, end) = positions(nodes, &sizes, base)?;
        let mut changed = false;
        for (i, n) in nodes.iter().enumerate() {
            if let Node::Ref(kind, s) = n {
                let target = resolve(s, &labels, external)?;
                let seq = sequence(*kind, pcs[i], target, sizes[i] as usize)?;
                let size = seq.len() as u32;
                if size > sizes[i] {
                    sizes[i] = size;
                    changed = true
                }
            }
        }
        if changed {
            continue;
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact((end - base) as usize)
            .map_err(|_| bad("image allocation failed"))?;
        for (i, n) in nodes.iter().enumerate() {
            match n {
                Node::Label(_) => {}
                Node::Nops(count) => {
                    for _ in 0..*count {
                        bytes.extend(0xd503201fu32.to_le_bytes())
                    }
                }
                Node::Word(w) => bytes.extend(w.to_le_bytes()),
                Node::Ref(kind, s) => {
                    let seq = sequence(
                        *kind,
                        pcs[i],
                        resolve(s, &labels, external)?,
                        sizes[i] as usize,
                    )?;
                    if seq.len() != sizes[i] as usize {
                        return Err(bad("unstable branch relaxation"));
                    }
                    for w in seq {
                        bytes.extend(w.to_le_bytes())
                    }
                }
            }
        }
        return Ok(Image { bytes, labels });
    }
}
