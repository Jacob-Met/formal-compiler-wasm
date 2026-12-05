use crate::*;
use fcmp_wat_encoder::{BlockType, Numeric as N};
use Op::*;
use ValType::{I32, I64};

pub(super) fn suite(id: u16, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let salt = (rng.next_u64() % 30 + 1) as u32;
    match id {
        25..=28 => multi_if(id, salt, rng),
        29..=32 => multi_block(id, salt, rng),
        33..=36 => loop_fold(id, salt, rng),
        _ => table(id, salt, rng),
    }
}
fn small(id: u16, a: u32, b: u32) -> u32 {
    match (id - 25) % 4 {
        0 => a.wrapping_add(b),
        1 => a.wrapping_sub(b),
        2 => a ^ b,
        _ => a.wrapping_mul(b),
    }
}
fn op(id: u16) -> N {
    match (id - 25) % 4 {
        0 => N::I32Add,
        1 => N::I32Sub,
        2 => N::I32Xor,
        _ => N::I32Mul,
    }
}
fn multi_if(id: u16, salt: u32, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let mut m = WasmModuleBuilder::new();
    let label = m.intern_type(FuncSig::new(vec![], vec![I64, I32]))?;
    let ops = vec![
        LocalGet(0),
        If(BlockType::Type(label)),
        LocalGet(1),
        I64Const(salt.into()),
        Numeric(N::I64Add),
        LocalGet(2),
        I32Const(salt as i32),
        Numeric(op(id)),
        Else,
        LocalGet(1),
        I64Const(salt.into()),
        Numeric(N::I64Sub),
        LocalGet(2),
        I32Const(salt as i32),
        Numeric(N::I32And),
        End,
    ];
    let f = m.function(FuncSig::new(vec![I32, I64, I32], vec![I64, I32]), &[], ops)?;
    m.export("run", Export::Function(f));
    let mut out = vec![];
    for c in [0, 1, 0x80000000, u32::MAX] {
        for w in [0, 1 << 63, u64::MAX, rng.next_u64()] {
            let a = rng.next_u64() as u32;
            let (b, x) = if c != 0 {
                (w.wrapping_add(u64::from(salt)), small(id, a, salt))
            } else {
                (w.wrapping_sub(u64::from(salt)), a & salt)
            };
            probes(
                vec![WasmVal::I32(c), WasmVal::I64(w), WasmVal::I32(a)],
                10,
                Ok(vec![WasmVal::I64(b), WasmVal::I32(x)]),
                &mut out,
            );
        }
    }
    Ok((m.encode()?, out))
}
fn multi_block(id: u16, salt: u32, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let mut m = WasmModuleBuilder::new();
    let sig = FuncSig::new(vec![I32, I64], vec![I64, I32]);
    let label = m.intern_type(sig.clone())?;
    let ops = vec![
        LocalGet(0),
        LocalGet(1),
        Block(BlockType::Type(label)),
        LocalSet(1),
        LocalSet(0),
        LocalGet(1),
        I64Const(salt.into()),
        Numeric(N::I64Add),
        LocalGet(0),
        I32Const(salt as i32),
        Numeric(op(id)),
        End,
    ];
    let f = m.function(sig, &[], ops)?;
    m.export("run", Export::Function(f));
    let mut out = vec![];
    for a in [0, u32::MAX, 1 << 31, rng.next_u64() as u32] {
        for w in [0, u64::MAX, 1 << 63, rng.next_u64()] {
            probes(
                vec![WasmVal::I32(a), WasmVal::I64(w)],
                13,
                Ok(vec![
                    WasmVal::I64(w.wrapping_add(u64::from(salt))),
                    WasmVal::I32(small(id, a, salt)),
                ]),
                &mut out,
            );
        }
    }
    Ok((m.encode()?, out))
}
fn loop_fold(id: u16, salt: u32, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let body = vec![
        Block(BlockType::Empty),
        LocalGet(1),
        Numeric(N::I32Eqz),
        BrIf(0),
        Loop(BlockType::Empty),
        LocalGet(0),
        I32Const(salt as i32),
        Numeric(op(id)),
        LocalSet(0),
        LocalGet(1),
        I32Const(1),
        Numeric(N::I32Sub),
        LocalTee(1),
        BrIf(0),
        End,
        End,
        LocalGet(0),
    ];
    let bytes = module(FuncSig::new(vec![I32, I32], vec![I32]), body)?;
    let mut out = vec![];
    for a in [0, 1, u32::MAX, 1 << 31, rng.next_u64() as u32] {
        for n in [0, 1, 2, 7, 12] {
            let x = match id {
                33 => a.wrapping_add(salt.wrapping_mul(n)),
                34 => a.wrapping_sub(salt.wrapping_mul(n)),
                35 => {
                    if n % 2 == 0 {
                        a
                    } else {
                        a ^ salt
                    }
                }
                _ => a.wrapping_mul(salt.wrapping_pow(n)),
            };
            let cost = if n == 0 { 6 } else { 9 * u64::from(n) + 9 };
            probes(
                vec![WasmVal::I32(a), WasmVal::I32(n)],
                cost,
                Ok(vec![WasmVal::I32(x)]),
                &mut out,
            );
        }
    }
    Ok((bytes, out))
}
/// The workspace encoder has no br_table variant. These four typed
/// productions directly encode two nested (result i32) blocks. The remaining
/// instructions and sections have fixed lengths below the one-byte LEB limit.
fn table(id: u16, salt: u32, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let (arms, def) = match id {
        37 => ([0, 1, 0], 1),
        38 => ([1, 0, 1], 0),
        39 => ([0, 0, 1], 1),
        40 => ([1, 1, 0], 0),
        _ => return Err(invalid("branch table suite id")),
    };
    let mut body = vec![0, 2, 0x7f, 2, 0x7f, 0x20, 1, 0x20, 0, 0x0e, 3];
    body.extend(arms);
    body.extend([def, 0x0b, 0x41, salt as u8, 0x73, 0x0b, 0x0b]);
    let mut code = vec![1, body.len() as u8];
    code.extend(body);
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    for (kind, payload) in [
        (1, vec![1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]),
        (3, vec![1, 0]),
        (7, vec![1, 3, b'r', b'u', b'n', 0, 0]),
        (10, code),
    ] {
        bytes.extend([kind, payload.len() as u8]);
        bytes.extend(payload);
    }
    let mut out = vec![];
    for selector in [0, 1, 2, 3, 4, 0x80000000, u32::MAX] {
        for a in [0, u32::MAX, rng.next_u64() as u32] {
            let inner = match id {
                37 => selector == 0 || selector == 2,
                38 => selector == 1 || selector >= 3,
                39 => selector <= 1,
                _ => selector >= 2,
            };
            probes(
                vec![WasmVal::I32(selector), WasmVal::I32(a)],
                if inner { 9 } else { 6 },
                Ok(vec![WasmVal::I32(if inner { a ^ salt } else { a })]),
                &mut out,
            );
        }
    }
    Ok((bytes, out))
}
