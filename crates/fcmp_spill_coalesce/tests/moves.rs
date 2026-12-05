use fcmp_abi::SplitMix64;
use fcmp_spill_coalesce::*;
use std::collections::BTreeMap;
const ISAS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];
fn reg(r: u8, class: RegClass) -> Location {
    Location::Reg(PReg { number: r, class })
}
fn stack(i: usize) -> Location {
    Location::Stack(StackSlotId(i))
}
fn mv(from: Location, to: Location, ty: ValType) -> Move {
    Move { from, to, ty }
}
#[derive(Clone)]
struct Bits {
    regs: BTreeMap<PReg, [u8; 16]>,
    bytes: Vec<u8>,
}
impl Bits {
    fn seeded(n: usize) -> Self {
        let mut rng = SplitMix64::new(0xdaccc9);
        let mut regs = BTreeMap::new();
        for class in [RegClass::Gpr, RegClass::Simd] {
            for number in 0..32 {
                regs.insert(
                    PReg { class, number },
                    std::array::from_fn(|_| rng.next_u64() as u8),
                );
            }
        }
        Self {
            regs,
            bytes: (0..n).map(|_| rng.next_u64() as u8).collect(),
        }
    }
    fn read(&self, slots: &[Slot], loc: Location, ty: ValType) -> Vec<u8> {
        let n = ty.byte_width();
        match loc {
            Location::Reg(r) => self.regs[&r][..n].to_vec(),
            Location::Stack(i) => {
                let a = slots[i.0].offset as usize;
                self.bytes[a..a + n].to_vec()
            }
        }
    }
    fn put(&mut self, slots: &[Slot], loc: Location, v: &[u8]) {
        match loc {
            Location::Reg(r) => {
                let mut a = [0; 16];
                a[..v.len()].copy_from_slice(v);
                self.regs.insert(r, a);
            }
            Location::Stack(i) => {
                let a = slots[i.0].offset as usize;
                self.bytes[a..a + v.len()].copy_from_slice(v)
            }
        }
    }
}
fn compare(isa: TargetIsa, slots: &[Slot], moves: &[Move]) -> Schedule {
    let scratch = Scratch::for_target(isa);
    let out = resolve(isa, slots, moves, scratch, &[]).unwrap();
    let initial = Bits::seeded(out.frame_bytes as usize);
    let mut reference = initial.clone();
    for m in moves {
        if m.from != m.to {
            reference.put(slots, m.to, &initial.read(slots, m.from, m.ty));
        }
    }
    let mut actual = initial;
    for m in &out.copies {
        assert!(!matches!(
            (m.from, m.to),
            (Location::Stack(_), Location::Stack(_))
        ));
        let v = actual.read(&out.slots, m.from, m.ty);
        actual.put(&out.slots, m.to, &v);
    }
    let bytes = slots
        .iter()
        .map(|s| (s.offset + s.size) as usize)
        .max()
        .unwrap_or(0);
    assert_eq!(actual.bytes[..bytes], reference.bytes[..bytes]);
    for (r, v) in reference.regs {
        if r != scratch.gpr && r != scratch.simd {
            assert_eq!(actual.regs[&r], v, "{r:?}");
        }
    }
    out
}
#[test]
fn cycles_chains_and_fanout_use_snapshot_bits() {
    let mut rng = SplitMix64::new(0xabc7229);
    for isa in ISAS {
        for n in 1..=37 {
            let slots: Vec<_> = (0..n)
                .map(|i| Slot {
                    offset: 16 * i as u32,
                    size: 16,
                })
                .collect();
            let locs: Vec<_> = (0..n)
                .map(|i| {
                    if i < 3 {
                        reg(i as u8, RegClass::Gpr)
                    } else {
                        stack(i)
                    }
                })
                .collect();
            for trial in 0..27 {
                let mut order: Vec<_> = (0..n).collect();
                for j in (1..n).rev() {
                    order.swap(j, rng.next_u64() as usize % (j + 1));
                }
                let edits: Vec<_> = (0..n)
                    .map(|i| {
                        let src = if trial % 4 == 0 {
                            rng.next_u64() as usize % n
                        } else {
                            order[i]
                        };
                        mv(locs[src], locs[i], ValType::I64)
                    })
                    .collect();
                compare(isa, &slots, &edits);
            }
        }
    }
}
#[test]
fn mixed_width_overlaps_and_reusable_emergency_storage() {
    let slots = [
        Slot {
            offset: 0,
            size: 16,
        },
        Slot {
            offset: 16,
            size: 16,
        },
        Slot { offset: 0, size: 8 },
        Slot { offset: 8, size: 8 },
        Slot {
            offset: 16,
            size: 8,
        },
        Slot {
            offset: 24,
            size: 8,
        },
    ];
    let mixed = [
        mv(stack(1), stack(0), ValType::V128),
        mv(stack(2), stack(4), ValType::I64),
        mv(stack(3), stack(5), ValType::I64),
    ];
    let swap = [
        mv(stack(1), stack(0), ValType::V128),
        mv(stack(0), stack(1), ValType::V128),
    ];
    for isa in ISAS {
        let a = compare(isa, &slots, &mixed);
        let b = compare(isa, &slots, &swap);
        assert!(b.frame_bytes > 32);
        let groups: Vec<(&[Move], &[PReg])> = (0..80)
            .map(|i| (if i % 2 == 0 { &mixed[..] } else { &swap[..] }, &[][..]))
            .collect();
        let sites = resolve_sites(isa, &slots, &groups, Scratch::for_target(isa)).unwrap();
        assert_eq!(sites.frame_bytes, a.frame_bytes.max(b.frame_bytes));
        assert_eq!(sites.copies.len(), 80);
        for (i, edits) in sites.copies.iter().enumerate() {
            let mut actual = Bits::seeded(sites.frame_bytes as usize);
            let initial = actual.clone();
            for m in edits {
                let v = actual.read(&sites.slots, m.from, m.ty);
                actual.put(&sites.slots, m.to, &v);
            }
            for m in groups[i].0 {
                assert_eq!(
                    actual.read(&slots, m.to, m.ty),
                    initial.read(&slots, m.from, m.ty)
                );
            }
        }
        let a = reg(0, RegClass::Gpr);
        let b = reg(1, RegClass::Gpr);
        let c = reg(2, RegClass::Gpr);
        let s = compare(
            isa,
            &[],
            &[
                mv(a, b, ValType::I32),
                mv(b, c, ValType::I64),
                mv(c, a, ValType::I64),
            ],
        );
        assert_eq!(s.slots.len(), 0);
        assert_eq!(s.copies.len(), 4);
    }
}
#[test]
fn ambiguous_writes_and_reserved_or_clobbered_registers_fail() {
    let slots = [
        Slot {
            offset: 0,
            size: 16,
        },
        Slot { offset: 8, size: 8 },
    ];
    let isa = ISAS[0];
    let scratch = Scratch::for_target(isa);
    let v = reg(0, RegClass::Simd);
    let g = reg(0, RegClass::Gpr);
    assert!(resolve(
        isa,
        &slots,
        &[
            mv(v, stack(0), ValType::V128),
            mv(g, stack(1), ValType::I64)
        ],
        scratch,
        &[]
    )
    .is_err());
    assert!(resolve(
        isa,
        &slots,
        &[mv(Location::Reg(scratch.gpr), g, ValType::I64)],
        scratch,
        &[]
    )
    .is_err());
    let Location::Reg(p) = g else { unreachable!() };
    assert!(resolve(isa, &slots, &[mv(stack(0), g, ValType::I64)], scratch, &[p]).is_err());
    assert!(resolve(isa, &slots, &[], scratch, &[scratch.gpr]).is_err());
    assert!(resolve(isa, &slots, &[mv(stack(1), v, ValType::V128)], scratch, &[]).is_err());
    let m = mv(g, stack(0), ValType::I64);
    assert_eq!(
        resolve(isa, &slots, &[m, m], scratch, &[])
            .unwrap()
            .copies
            .len(),
        1
    );
}
#[test]
fn long_all_stack_cycle_has_linear_edit_count() {
    let n = 4096;
    let slots: Vec<_> = (0..n)
        .map(|i| Slot {
            offset: i as u32 * 8,
            size: 8,
        })
        .collect();
    let ms: Vec<_> = (0..n)
        .map(|i| mv(stack(i), stack((i + 1) % n), ValType::I64))
        .collect();
    let s = compare(ISAS[0], &slots, &ms);
    assert!(s.copies.len() <= 2 * n + 3);
    assert!(s.frame_bytes <= n as u32 * 8 + 16);
}
