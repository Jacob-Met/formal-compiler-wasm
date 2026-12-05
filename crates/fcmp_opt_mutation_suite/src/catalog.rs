use fcmp_abi::{FuncSig, ValType};
use fcmp_opt_pipeline::Context;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Binary { from: u8, to: u8 },
    SelfConstant { from: u8, bits: u64 },
    UnmaskedShift,
    PowerTwoDivisionAsShift,
    SelectSwap,
    DropDivisionTrap,
    StaleForward,
    DropFinalStore,
    WrongLoadExtension,
    WrappedBoundsClaim,
}
#[derive(Clone, Debug)]
pub struct Mutant {
    pub id: usize,
    pub name: String,
    pub ty: ValType,
    pub kind: Kind,
}
pub fn catalog() -> Vec<Mutant> {
    let pairs32 = [
        ("add_as_sub", 0x6a, 0x6b),
        ("mul_as_add", 0x6c, 0x6a),
        ("and_as_or", 0x71, 0x72),
        ("or_as_xor", 0x72, 0x73),
        ("xor_as_or", 0x73, 0x72),
        ("missing_shift_mask", 0x74, 0x76),
        ("signed_shift_as_unsigned", 0x75, 0x76),
        ("unsigned_shift_as_signed", 0x76, 0x75),
        ("rotate_left_as_shift", 0x77, 0x74),
        ("rotate_right_as_shift", 0x78, 0x76),
        ("signed_division_missing_bias", 0x6d, 0x6e),
        ("signed_rem_as_unsigned", 0x6f, 0x70),
        ("signed_lt_as_unsigned", 0x48, 0x49),
        ("signed_gt_as_unsigned", 0x4a, 0x4b),
        ("signed_le_as_unsigned", 0x4c, 0x4d),
        ("signed_ge_as_unsigned", 0x4e, 0x4f),
    ];
    let mut out = Vec::new();
    for (name, a, b) in pairs32 {
        out.push(Mutant {
            id: out.len() + 1,
            name: format!("i32_{name}"),
            ty: ValType::I32,
            kind: if name == "missing_shift_mask" {
                Kind::UnmaskedShift
            } else if name == "signed_division_missing_bias" {
                Kind::PowerTwoDivisionAsShift
            } else {
                Kind::Binary { from: a, to: b }
            },
        });
    }
    for (name, a, b) in pairs32 {
        let wide = |op: u8| if op < 0x60 { op + 0x0b } else { op + 0x12 };
        out.push(Mutant {
            id: out.len() + 1,
            name: format!("i64_{name}"),
            ty: ValType::I64,
            kind: if name == "missing_shift_mask" {
                Kind::UnmaskedShift
            } else if name == "signed_division_missing_bias" {
                Kind::PowerTwoDivisionAsShift
            } else {
                Kind::Binary {
                    from: wide(a),
                    to: wide(b),
                }
            },
        });
    }
    for (ty, prefix, delta) in [(ValType::F32, "f32", 0u8), (ValType::F64, "f64", 14u8)] {
        for (name, a, b) in [
            ("sub_as_add", 0x93, 0x92),
            ("mul_as_div", 0x94, 0x95),
            ("min_as_max", 0x96, 0x97),
            ("max_as_min", 0x97, 0x96),
        ] {
            out.push(Mutant {
                id: out.len() + 1,
                name: format!("{prefix}_{name}"),
                ty,
                kind: Kind::Binary {
                    from: a + delta,
                    to: b + delta,
                },
            });
        }
    }
    for (ty, prefix, sub, div, one) in [
        (ValType::F32, "f32", 0x93, 0x95, 0x3f800000u64),
        (ValType::F64, "f64", 0xa1, 0xa3, 0x3ff0000000000000u64),
    ] {
        for (name, from, bits) in [("self_sub_as_zero", sub, 0), ("self_div_as_one", div, one)] {
            out.push(Mutant {
                id: out.len() + 1,
                name: format!("{prefix}_{name}"),
                ty,
                kind: Kind::SelfConstant { from, bits },
            });
        }
    }
    for (name, kind) in [
        ("select_arms_swapped", Kind::SelectSwap),
        ("dead_division_loses_trap", Kind::DropDivisionTrap),
        ("forward_across_intervening_store", Kind::StaleForward),
        ("drop_observable_final_store", Kind::DropFinalStore),
        ("signed_byte_load_as_unsigned", Kind::WrongLoadExtension),
        ("wrapped_bounds_certificate", Kind::WrappedBoundsClaim),
    ] {
        out.push(Mutant {
            id: out.len() + 1,
            name: name.into(),
            ty: ValType::I32,
            kind,
        });
    }
    out
}
fn code(t: ValType) -> u8 {
    match t {
        ValType::I32 => 0x7f,
        ValType::I64 => 0x7e,
        ValType::F32 => 0x7d,
        ValType::F64 => 0x7c,
        _ => 0x7b,
    }
}
fn leb(mut n: u32, out: &mut Vec<u8>) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(b | if n != 0 { 128 } else { 0 });
        if n == 0 {
            break;
        }
    }
}
fn section(tag: u8, data: Vec<u8>, out: &mut Vec<u8>) {
    out.push(tag);
    leb(data.len() as u32, out);
    out.extend(data)
}
fn name(s: &str, out: &mut Vec<u8>) {
    leb(s.len() as u32, out);
    out.extend(s.as_bytes())
}
impl Mutant {
    pub fn memory(&self) -> bool {
        matches!(
            self.kind,
            Kind::StaleForward
                | Kind::DropFinalStore
                | Kind::WrongLoadExtension
                | Kind::WrappedBoundsClaim
        )
    }
    pub fn signature(&self) -> FuncSig {
        let count = match self.kind {
            Kind::Binary { .. } | Kind::UnmaskedShift => 2,
            Kind::SelectSwap => 3,
            _ => 1,
        };
        let result = match self.kind {
            Kind::Binary { from, .. } if from < 0x60 => ValType::I32,
            _ => self.ty,
        };
        FuncSig::new(vec![self.ty; count], vec![result])
    }
    pub fn context(&self) -> Context {
        Context {
            types: vec![self.signature()],
            functions: vec![0],
            memory_count: self.memory() as u32,
            ..Context::default()
        }
    }
    /// A complete ordinary Wasm module, subsequently validated by the actual
    /// compiler and by the independent bytecode VM. No opaque fixture blobs.
    pub fn module(&self) -> Vec<u8> {
        let sig = self.signature();
        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        let mut ty = vec![1, 0x60];
        leb(sig.params.len() as u32, &mut ty);
        ty.extend(sig.params.iter().copied().map(code));
        ty.push(1);
        ty.push(code(sig.results[0]));
        section(1, ty, &mut wasm);
        section(3, vec![1, 0], &mut wasm);
        if self.memory() {
            section(5, vec![1, 0, 1], &mut wasm)
        }
        let mut exports = vec![if self.memory() { 2 } else { 1 }];
        name("run", &mut exports);
        exports.extend([0, 0]);
        if self.memory() {
            name("memory", &mut exports);
            exports.extend([2, 0])
        }
        section(7, exports, &mut wasm);
        let body = match self.kind {
            Kind::Binary { from, .. } => vec![0x20, 0, 0x20, 1, from],
            Kind::SelfConstant { from, .. } => vec![0x20, 0, 0x20, 0, from],
            Kind::UnmaskedShift => vec![
                0x20,
                0,
                0x20,
                1,
                if self.ty == ValType::I64 { 0x86 } else { 0x74 },
            ],
            Kind::PowerTwoDivisionAsShift => vec![
                0x20,
                0,
                if self.ty == ValType::I64 { 0x42 } else { 0x41 },
                2,
                if self.ty == ValType::I64 { 0x7f } else { 0x6d },
            ],
            Kind::SelectSwap => vec![0x20, 0, 0x20, 1, 0x20, 2, 0x1b],
            Kind::DropDivisionTrap => vec![0x41, 7, 0x20, 0, 0x6d, 0x1a, 0x41, 1],
            Kind::StaleForward => vec![
                0x41, 0, 0x20, 0, 0x36, 2, 0, 0x41, 0, 0x28, 2, 0, 0x41, 0, 0x20, 0, 0x41, 1, 0x6a,
                0x36, 2, 0, 0x41, 0, 0x28, 2, 0, 0x6a,
            ],
            Kind::DropFinalStore => vec![0x41, 0, 0x20, 0, 0x36, 2, 0, 0x41, 0],
            Kind::WrongLoadExtension => vec![0x41, 0, 0x20, 0, 0x3a, 0, 0, 0x41, 0, 0x2c, 0, 0],
            Kind::WrappedBoundsClaim => vec![0x20, 0, 0x28, 2, 8],
        };
        let mut function = vec![0];
        function.extend(body);
        function.push(0x0b);
        let mut codes = vec![1];
        leb(function.len() as u32, &mut codes);
        codes.extend(function);
        section(10, codes, &mut wasm);
        wasm
    }
}
