#[path = "../../fcmp_disasm_verify/tests/support/mod.rs"]
mod assembler;
use fcmp_abi::TargetIsa::AArch64Neon;
use fcmp_disasm_verify::{decode, Bank, Decoded, Operand, Register};
use fcmp_emit_arm64::*;
use std::collections::BTreeMap;
fn regs() -> [u64; 32] {
    std::array::from_fn(|i| 0xabab_0012_00fe_0000 + i as u64)
}
// Execute the emitted fragment using independently decoded field meanings.
// The first PC outside the image is the target (or the fall-through marker).
fn trace(base: u64, b: &[u8], mut r: [u64; 32], eq: bool) -> (u64, [u64; 32]) {
    let ops = decode(AArch64Neon, b).unwrap();
    let mut pc = base;
    for _ in 0..10 {
        if pc < base || pc - base >= b.len() as u64 {
            return (pc, r);
        }
        assert_eq!(pc & 3, 0);
        let Decoded { instruction: i, .. } = &ops[((pc - base) / 4) as usize];
        let o = &i.operands;
        let next = pc + 4;
        let g = |o: &Operand| match o {
            Operand::Register(Register {
                bank: Bank::Gpr,
                number,
                ..
            }) => usize::from(*number),
            _ => panic!("register {o:?}"),
        };
        let disp = |o: &Operand| match o {
            Operand::Relative(d) => *d,
            _ => panic!("relative {o:?}"),
        };
        match i.opcode {
            "b" | "bl" => {
                if i.opcode == "bl" {
                    r[30] = next
                }
                pc = pc.checked_add_signed(disp(&o[0])).unwrap()
            }
            "br" | "blr" => {
                let target = r[g(&o[0])];
                if i.opcode == "blr" {
                    r[30] = next
                }
                pc = target
            }
            "b.cond" => {
                let take = match o[0] {
                    Operand::Condition(0) => eq,
                    Operand::Condition(1) => !eq,
                    Operand::Condition(14 | 15) => true,
                    _ => panic!("condition"),
                };
                pc = if take {
                    pc.checked_add_signed(disp(&o[1])).unwrap()
                } else {
                    next
                }
            }
            "cbz" | "cbnz" => {
                let n = g(&o[0]);
                let Operand::Register(a) = o[0] else { panic!() };
                let v = r[n] & (u64::MAX >> (64 - a.bits));
                pc = if (v == 0) == (i.opcode == "cbz") {
                    pc.checked_add_signed(disp(&o[1])).unwrap()
                } else {
                    next
                }
            }
            "adr" | "adrp" => {
                let start = if i.opcode == "adrp" { pc & !4095 } else { pc };
                r[g(&o[0])] = start.checked_add_signed(disp(&o[1])).unwrap();
                pc = next
            }
            "add" => {
                let Operand::Immediate(k) = o[2] else {
                    panic!()
                };
                r[g(&o[0])] = r[g(&o[1])] + k as u64;
                pc = next
            }
            "movz" | "movk" => {
                let n = g(&o[0]);
                let Operand::Immediate(k) = o[1] else {
                    panic!()
                };
                let Operand::Shift("lsl", s) = o[2] else {
                    panic!()
                };
                let old = if i.opcode == "movz" { 0 } else { r[n] };
                r[n] = (old & !(65535u64 << s)) | ((k as u64) << s);
                pc = next
            }
            _ => panic!("unexpected veneer {i:?}"),
        }
    }
    panic!("veneer did not exit")
}
fn target(r: Reference) -> Node {
    Node::Ref(r, "entry".into())
}
#[test]
fn far_transfers_preserve_context_and_link_register() {
    let base = 0x8_0000_1000;
    for delta in [
        -(1i64 << 27) - 4,
        -(1 << 27),
        -(1 << 20) - 4,
        -(1 << 20),
        (1 << 20) - 4,
        1 << 20,
        (1 << 27) - 4,
        1 << 27,
        (1 << 33) + 12,
        -(1 << 33) - 4,
    ] {
        let destination = (base as u64).checked_add_signed(delta).unwrap();
        let external = BTreeMap::from([("entry".to_string(), destination)]);
        for kind in [
            Reference::Jump,
            Reference::Call,
            Reference::Condition(0),
            Reference::Condition(14),
            Reference::Condition(15),
            Reference::CompareZero {
                width: Width::W32,
                register: 6,
                nonzero: false,
            },
        ] {
            let image = link(&[target(kind)], base, &external).unwrap();
            for eq in [true, false] {
                let mut before = regs();
                before[6] = if eq { 1 << 32 } else { 1 };
                let (pc, after) = trace(base, &image.bytes, before, eq);
                let conditional = matches!(
                    kind,
                    Reference::Condition(0) | Reference::CompareZero { .. }
                );
                assert_eq!(
                    pc,
                    if !conditional || eq {
                        destination
                    } else {
                        base + image.bytes.len() as u64
                    }
                );
                for n in 0..32 {
                    if n == 30 && kind == Reference::Call {
                        assert_eq!(after[n], base + image.bytes.len() as u64)
                    } else if n != 17 || conditional && !eq {
                        assert_eq!(after[n], before[n], "register {n}, {kind:?} delta {delta}")
                    }
                }
                if (!conditional
                    && matches!(kind, Reference::Call | Reference::Jump)
                    && (-(1 << 27)..(1 << 27)).contains(&delta))
                    || (conditional && (-(1 << 20)..(1 << 20)).contains(&delta))
                {
                    assert_eq!(image.bytes.len(), 4)
                }
            }
        }
    }
}
#[test]
fn signed_adr_limits_pages_and_rebase() {
    let nodes = [target(Reference::Adr(12)), target(Reference::Adrp(13))];
    for base in [0x8_0200_0ffc_u64, 0x8_0200_1000] {
        for delta in [
            -1048577,
            -1048576,
            -1,
            0,
            1048575,
            1048576,
            1i64 << 33,
            -(1i64 << 33),
        ] {
            let to = base.checked_add_signed(delta).unwrap();
            let image = link(&nodes, base, &BTreeMap::from([("entry".into(), to)])).unwrap();
            let (_, r) = trace(base, &image.bytes, regs(), true);
            assert_eq!(r[12], to);
            assert_eq!(r[13], to & !4095);
        }
    }
    let nodes = [
        target(Reference::Condition(0)),
        Node::Nops(262143),
        Node::Label("entry".into()),
        Node::Word(0xd503201f),
    ];
    let image = link(&nodes, 0x10000, &Default::default()).unwrap();
    let instructions = decode(AArch64Neon, &image.bytes[..8]).unwrap();
    assert_eq!(
        instructions[0].instruction.operands,
        [Operand::Condition(1), Operand::Relative(8)]
    );
    assert_eq!(
        instructions[1].instruction.operands,
        [Operand::Relative((image.labels["entry"] - 0x10004) as i64)]
    );
    let bytes = assembler::Assembly::new(
        AArch64Neon,
        "b.ne 1f\nb 2f\n1: .rept 262143\nnop\n.endr\n2: nop\n",
    )
    .object();
    assert_eq!(image.bytes, bytes);
}
#[test]
fn symbol_addend_and_alignment_errors() {
    let base = 0x1000;
    let ext = BTreeMap::from([("x".to_string(), 0x2003)]);
    let address = Symbol {
        name: "x".into(),
        addend: -3,
    };
    let good = link(
        &[
            Node::Ref(Reference::Adr(4), address.clone()),
            Node::Ref(Reference::Jump, address),
        ],
        base,
        &ext,
    )
    .unwrap();
    assert_eq!(trace(base, &good.bytes, regs(), true).0, 0x2000);
    assert!(link(&[Node::Ref(Reference::Call, "x".into())], base, &ext).is_err());
    assert!(link(&[], 1, &ext).is_err());
    assert!(link(&[Node::Ref(Reference::Adr(8), "absent".into())], base, &ext).is_err());
    assert!(link(
        &[Node::Label("d".into()), Node::Label("d".into())],
        base,
        &ext
    )
    .is_err());
    assert!(link(&[Node::Nops(u32::MAX)], base, &ext).is_err());
    assert!(link(&[Node::Word(0)], u64::MAX - 3, &ext).is_err());
}

#[test]
fn rebase_same_symbol_and_match_relocated_llvm_fields() {
    use fcmp_disasm_verify::{verify_relocation, Fixup};
    const BASE: u64 = 0x10ff8;
    let refs = [
        Reference::Call,
        Reference::Jump,
        Reference::Adrp(10),
        Reference::Adr(11),
        Reference::Condition(0),
    ];
    let kinds = [
        Some(Fixup::ArmCall26),
        Some(Fixup::ArmJump26),
        Some(Fixup::ArmPage21),
        None,
        Some(Fixup::ArmCond19),
    ];
    let nodes = refs.map(|r| {
        Node::Ref(
            r,
            Symbol {
                name: "destination".into(),
                addend: -8,
            },
        )
    });
    let a=assembler::Assembly::new(AArch64Neon,".globl entry\nentry: bl destination-8\n b destination-8\n adrp x10,destination-8\n adr x11,destination-8\n b.eq destination-8\n");
    for symbol in [0xfe88, 0x12888] {
        let ext = BTreeMap::from([("destination".to_string(), symbol)]);
        let first = link(&nodes, BASE, &ext).unwrap();
        assert_eq!(first.bytes, a.linked(symbol));
        for base in [BASE, BASE - 4096, BASE + 4096] {
            let image = link(&nodes, base, &ext).unwrap();
            let d = decode(AArch64Neon, &image.bytes).unwrap();
            for (i, kind) in kinds.iter().enumerate() {
                if let Some(k) = kind {
                    verify_relocation(&d[i], base, (i * 4) as u64, *k, symbol, -8).unwrap()
                }
            }
            if base != BASE {
                assert_ne!(image.bytes, first.bytes)
            }
        }
    }
}
#[test]
fn adrp_signed_page_endpoints_and_relaxation_cascade() {
    let base = 0x10_0000_0ffc_u64;
    for pages in [-1048577_i64, -1048576, 1048575, 1048576] {
        let dest = (base & !4095).checked_add_signed(pages * 4096).unwrap() + 7;
        let im = link(
            &[target(Reference::Adrp(9))],
            base,
            &BTreeMap::from([("entry".into(), dest)]),
        )
        .unwrap();
        assert_eq!(
            im.bytes.len(),
            if (-1048576..1048576).contains(&pages) {
                4
            } else {
                16
            }
        );
        assert_eq!(trace(base, &im.bytes, regs(), true).1[9], dest & !4095);
    }
    let external = BTreeMap::from([("outside".into(), base + (1 << 33))]);
    let nodes = [
        Node::Ref(Reference::Condition(0), "local".into()),
        Node::Ref(
            Reference::CompareZero {
                width: Width::X64,
                register: 4,
                nonzero: true,
            },
            "outside".into(),
        ),
        Node::Nops(262141),
        Node::Label("local".into()),
        Node::Word(0xd503201f),
    ];
    let im = link(&nodes, base, &external).unwrap();
    let ds = decode(AArch64Neon, &im.bytes[..32]).unwrap();
    assert_eq!(
        ds[0].instruction.operands,
        [Operand::Condition(1), Operand::Relative(8)]
    );
    assert_eq!(
        ds[1].instruction.operands,
        [Operand::Relative((im.labels["local"] - base - 4) as i64)]
    );
    assert_eq!(ds[2].instruction.opcode, "cbz");
    assert_eq!(ds[7].instruction.opcode, "br");
}
