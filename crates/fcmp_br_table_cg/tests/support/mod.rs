use fcmp_abi::{SplitMix64, TargetIsa};
use fcmp_br_table_cg::{compile, BlockId, Dispatch, Edge, MachFunc, Placement};

pub const COUNT: usize = 5;
pub const BASE: u64 = 0x30_0000;
pub const CODE: usize = 4096;
pub const SLOT: usize = 256;
pub const PREFIX: u64 = COUNT as u64 + 2;

pub fn leb(mut value: u32, out: &mut Vec<u8>) {
    loop {
        let b = value as u8 & 127;
        value >>= 7;
        out.push(b | if value == 0 { 0 } else { 128 });
        if value == 0 {
            break;
        }
    }
}
fn section(id: u8, body: &[u8], out: &mut Vec<u8>) {
    out.push(id);
    leb(body.len() as u32, out);
    out.extend(body);
}
pub fn wasm(arms: &[u8], default: u8) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    section(1, &[1, 0x60, 1, 0x7f, 1, 0x7f], &mut m);
    section(3, &[1, 0], &mut m);
    section(5, &[1, 0, 1], &mut m);
    section(7, &[2, 1, b'f', 0, 0, 1, b'm', 2, 0], &mut m);
    let mut body = vec![0];
    for _ in 0..COUNT {
        body.extend([2, 0x40]);
    }
    body.extend([0x20, 0, 0x0e]);
    leb(arms.len() as u32, &mut body);
    body.extend(arms);
    body.push(default);
    for j in 0..COUNT as u8 {
        // Each destination computes from the actual selector and commits its store
        // before computing the return value. All immediates are one-byte SLEBs.
        body.extend([
            0x0b,
            0x41,
            j * 4,
            0x20,
            0,
            0x41,
            11 + j,
            0x73,
            0x36,
            2,
            0,
            0x20,
            0,
            0x41,
            27 + j,
            0x6a,
            0x0f,
        ]);
    }
    body.push(0x0b);
    let mut code = vec![1];
    leb(body.len() as u32, &mut code);
    code.extend(body);
    section(10, &code, &mut m);
    m
}
pub fn case_for(f: &MachFunc, e: &Edge) -> usize {
    // Resolve labels from the actual lifted destination. The first constant
    // in each fixture block is its store offset. Forwarding blocks are legal.
    let mut block = e.target;
    for _ in 0..f.blocks.len() {
        let b = &f.blocks[block.0];
        for inst in &b.insts {
            if let Some(fcmp_mach_ir::Opcode::Scalar(s)) = inst.operation.and_then(|i| f.opcode(i))
            {
                if let fcmp_instr_scalar::Immediate::Bits32(addr) = s.immediate {
                    assert_eq!(s.opcode, 0x41);
                    assert!(addr % 4 == 0 && addr < 4 * COUNT as u32);
                    return addr as usize / 4;
                }
            }
        }
        if let fcmp_mach_ir::MachTerm::Jump(next) = &b.term {
            block = next.target;
        } else {
            break;
        }
    }
    panic!("expected fixture body at {:?}", e.target)
}
pub fn assemble(bytes: &[u8], isa: TargetIsa, at: Placement) -> Dispatch {
    let mut v = compile(
        bytes,
        isa,
        |f, _: BlockId, reg, n| {
            assert_eq!(f.types[&reg], fcmp_abi::ValType::I32);
            assert!(n <= 500);
            Ok(at)
        },
        |f, _, edge| Ok(at.text + ((1 + case_for(f, edge)) * SLOT) as u64),
    )
    .unwrap();
    assert_eq!(v.len(), 1);
    v.remove(0).dispatch
}
pub fn inputs() -> Vec<u32> {
    let mut ret = vec![
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        0x7fffffff,
        0x80000000,
        u32::MAX,
    ];
    let mut rng = SplitMix64::new(9182);
    for _ in 0..24 {
        ret.push(rng.next_u64() as u32)
    }
    ret
}
