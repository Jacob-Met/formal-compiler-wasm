use fcmp_abi::SplitMix64;
use fcmp_emit_x64::{encode, encode_module, Item, Reg, Selected};

fn nops(n: usize) -> impl Iterator<Item = Item> {
    std::iter::repeat_with(|| Item::Inst(Selected::Nop)).take(n)
}
fn jump(condition: Option<u8>, target: u32) -> Item {
    Item::Jump { condition, target }
}
// Decode the branch length and absolute destination directly from x86 opcodes.
fn decode(b: &[u8], pc: usize) -> (usize, usize) {
    let (len, disp) = match b[pc] {
        0xeb | 0x70..=0x7f => (2, i64::from(b[pc + 1] as i8)),
        0xe9 => (
            5,
            i64::from(i32::from_le_bytes(b[pc + 1..pc + 5].try_into().unwrap())),
        ),
        0x0f if b[pc + 1] & 0xf0 == 0x80 => (
            6,
            i64::from(i32::from_le_bytes(b[pc + 2..pc + 6].try_into().unwrap())),
        ),
        x => panic!("not a branch: {x:x}"),
    };
    (len, (pc as i64 + len as i64 + disp) as usize)
}
#[test]
fn backward_promotion_forces_forward_promotion() {
    for (n, short) in [(124, true), (125, false)] {
        let mut p = vec![Item::Label(0), jump(Some(5), 1)];
        p.extend(nops(n));
        p.extend([jump(None, 0), Item::Label(1), Item::Inst(Selected::Ret)]);
        let image = encode(&p).unwrap();
        let b = &image.bytes;
        let (width, target) = decode(b, 0);
        assert_eq!(target, b.len() - 1);
        assert_eq!(width, if short { 2 } else { 6 });
        assert_eq!(decode(b, width + n), (if short { 2 } else { 5 }, 0));
        let mut mutant = b.clone();
        mutant[width - 1] ^= 1;
        assert_ne!(decode(&mutant, 0).1, target);
    }
}
#[test]
fn signed_endpoints_all_conditions() {
    for cc in (0..16).map(Some).chain([None]) {
        for n in [125, 126, 127, 128] {
            let mut p = vec![jump(cc, 0)];
            p.extend(nops(n));
            p.push(Item::Label(0));
            let im = encode(&p).unwrap();
            let (len, target) = decode(&im.bytes, 0);
            assert_eq!(len == 2, n <= 127);
            assert_eq!(target, im.bytes.len());
            let mut p = vec![Item::Label(0)];
            p.extend(nops(n));
            p.push(jump(cc, 0));
            let im = encode(&p).unwrap();
            let (len, target) = decode(&im.bytes, n);
            assert_eq!(len == 2, n <= 126);
            assert_eq!(target, 0);
        }
    }
}
#[test]
fn minimum_size_matches_exhaustive_candidate_layouts() {
    let mut rng = SplitMix64::new(0x633aa123);
    for _ in 0..100 {
        let pads: Vec<_> = (0..8).map(|_| (rng.next_u64() % 48) as usize).collect();
        let targets: Vec<_> = (0..8).map(|_| (rng.next_u64() % 9) as usize).collect();
        let mut program = Vec::new();
        for i in 0..8 {
            program.push(Item::Label(i as u32));
            program.extend(nops(pads[i]));
            program.push(jump(Some(4), targets[i] as u32));
        }
        program.push(Item::Label(8));
        let image = encode(&program).unwrap();
        let mut least = usize::MAX;
        for flags in 0u16..256 {
            let mut pos = [0usize; 9];
            for i in 0..8 {
                pos[i + 1] = pos[i] + pads[i] + if flags & (1 << i) == 0 { 2 } else { 6 };
            }
            if (0..8).all(|i| {
                flags & (1 << i) != 0
                    || i8::try_from(pos[targets[i]] as i64 - pos[i + 1] as i64).is_ok()
            }) {
                least = least.min(pos[8]);
            }
        }
        assert_eq!(least, image.bytes.len());
        let mut pc = 0;
        let mut blocks = vec![0];
        let mut edges = vec![];
        for pad in pads {
            pc += pad;
            let (width, dest) = decode(&image.bytes, pc);
            edges.push(dest);
            pc += width;
            blocks.push(pc);
        }
        for (i, dest) in edges.iter().enumerate() {
            assert_eq!(*dest, blocks[targets[i]]);
        }
    }
}
#[test]
fn rejects_invalid_input_before_selecting() {
    assert!(Reg::new(16).is_err());
    assert!(encode(&[jump(None, 4)]).is_err());
    assert!(encode(&[Item::Label(3), Item::Label(3)]).is_err());
    assert!(encode(&[jump(Some(16), 3), Item::Label(3)]).is_err());
    let wasm = [
        0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0, 10, 6, 1, 4, 0, 65, 3, 11,
    ];
    for literal in [0, 3, 19, 63] {
        let mut module = wasm;
        module[25] = literal;
        let images = encode_module(&module, |f| {
            assert_eq!(f.signature().results, [fcmp_abi::ValType::I32]);
            let mut selected = Vec::new();
            for inst in f.blocks.iter().flat_map(|b| &b.insts) {
                if let Some(fcmp_mach_ir::Opcode::Scalar(op)) =
                    inst.operation.and_then(|i| f.opcode(i))
                {
                    if let (0x41, fcmp_instr_scalar::Immediate::Bits32(n)) =
                        (op.opcode, &op.immediate)
                    {
                        selected.push(Item::Inst(Selected::MovImm64(Reg::new(0)?, u64::from(*n))));
                    }
                }
            }
            selected.push(Item::Inst(Selected::Ret));
            Ok(selected)
        })
        .unwrap();
        let encoded = &images[0].bytes;
        assert_eq!(&encoded[..2], &[0x48, 0xb8]);
        assert_eq!(
            u64::from_le_bytes(encoded[2..10].try_into().unwrap()),
            u64::from(literal)
        );
        assert_eq!(&encoded[10..], &[0xc3]);
    }
    let mut wrong = wasm;
    wrong[24] = 0x42; // i64.const in an i32-returning function
    assert!(encode_module(&wrong, |_| panic!("invalid IR reached allocation")).is_err());
    for n in [0, 1, 3, 7, 10, 24] {
        assert!(encode_module(&wasm[..n], |_| panic!("truncated input accepted")).is_err());
    }
}
