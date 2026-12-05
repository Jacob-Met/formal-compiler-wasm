#[path = "support/roundtrip.rs"]
mod roundtrip;
mod support;
use fcmp_abi::{fnv1a64, FuncSig, SplitMix64, TargetIsa::*, ValType, WasmVal};
use fcmp_disasm_verify::*;
use fcmp_isel_arm64_alu::{select, Op, Width};
use fcmp_isel_x64_alu::{decode_outcome, select_module, Features};
use fcmp_shadow_vm::{Limits, Module, Vm};
use fcmp_strength_reduce::Context;
use support::Assembly;
fn g(n: u8, bits: u16) -> Operand {
    Operand::Register(Register {
        bank: Bank::Gpr,
        number: n,
        bits,
        element_bits: 0,
    })
}
#[test]
fn actual_arm_selection_matches_typed_intent() {
    let mut rng = SplitMix64::new(0x503ba);
    for _ in 0..512 {
        let mut r = || (rng.next_u64() % 14) as u8;
        let (d, n, m, a) = (r(), r(), r(), r());
        for width in [Width::I32, Width::I64] {
            let bits = if width == Width::I32 { 32 } else { 64 };
            let shift = (rng.next_u64() % u64::from(bits)) as u8;
            for (operation, name, extra) in [
                (
                    Op::ShiftAdd(shift),
                    "add",
                    Some(Operand::Shift("lsl", shift)),
                ),
                (Op::Msub, "msub", Some(g(a, bits))),
                (Op::ShrS, "asrv", None),
                (Op::Xor, "eor", Some(Operand::Shift("lsl", 0))),
            ] {
                let mut operands = vec![g(d, bits), g(n, bits), g(m, bits)];
                operands.extend(extra);
                let expected = [Instruction {
                    opcode: name,
                    operands,
                }];
                let words = select(operation, width, d, n, m, a).unwrap();
                assert_eq!(words.len(), 1);
                verify(AArch64Neon, &words[0].to_le_bytes(), &expected).unwrap();
                for bit in [0, 5, 16, 31] {
                    assert!(verify(
                        AArch64Neon,
                        &(words[0] ^ (1 << bit)).to_le_bytes(),
                        &expected
                    )
                    .is_err())
                }
            }
        }
    }
}
fn wasm(param: u8, expr: &[u8]) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut section = |id: u8, s: &[u8]| {
        m.extend([id, s.len() as u8]);
        m.extend(s);
    };
    section(1, &[1, 0x60, 2, param, param, 1, param]);
    section(3, &[1, 0]);
    section(5, &[1, 0, 1]);
    section(
        7,
        &[2, 3, b'r', b'u', b'n', 0, 0, 3, b'm', b'e', b'm', 2, 0],
    );
    let mut code = vec![1, (expr.len() + 2) as u8, 0];
    code.extend(expr);
    code.push(11);
    section(10, &code);
    m
}
#[test]
fn real_neon_selector_decodes_vector_shape() {
    let module = wasm(0x7b, &[0x20, 0, 0x20, 1, 0xfd, 0x51]);
    let output = fcmp_isel_arm64_neon::compile_module(&module).unwrap();
    let bytes = support::Assembly::new(AArch64Neon, &output[0].assembly).object();
    let instructions = roundtrip::check(AArch64Neon, &bytes);
    let expected = Instruction {
        opcode: "eor",
        operands: (0..3)
            .map(|number| {
                Operand::Register(Register {
                    bank: Bank::Vector,
                    number,
                    bits: 128,
                    element_bits: 8,
                })
            })
            .collect(),
    };
    let found = instructions
        .iter()
        .find(|d| d.instruction == expected)
        .unwrap();
    let mut wrong = bytes[found.offset..found.offset + 4].to_vec();
    wrong[2] ^= 1;
    assert!(verify(AArch64Neon, &wrong, &[expected]).is_err());
}
const LINEAR: usize = 8192;
struct Machine {
    r: [u64; 16],
    memory: Vec<u8>,
    less: bool,
    equal: bool,
}
impl Machine {
    fn new() -> Self {
        Self {
            r: [0; 16],
            memory: vec![0; LINEAR + 65536],
            less: false,
            equal: false,
        }
    }
    fn load(&self, addr: usize, bits: u16) -> u64 {
        self.memory[addr..addr + usize::from(bits / 8)]
            .iter()
            .enumerate()
            .fold(0, |v, (i, b)| v | (u64::from(*b) << (i * 8)))
    }
    fn store(&mut self, addr: usize, bits: u16, x: u64) {
        let n = usize::from(bits / 8);
        self.memory[addr..addr + n].copy_from_slice(&x.to_le_bytes()[..n]);
    }
    fn addr(&self, m: &Memory) -> usize {
        assert_eq!(m.mode, AddressMode::Offset);
        let reg = |r: Option<Register>| r.map_or(0, |r| self.r[r.number as usize]);
        reg(m.base)
            .wrapping_add(reg(m.index) * u64::from(m.scale))
            .wrapping_add_signed(m.displacement) as usize
    }
    fn read(&self, o: &Operand) -> u64 {
        match o {
            Operand::Register(r) => self.r[r.number as usize] & (u64::MAX >> (64 - r.bits)),
            Operand::Immediate(x) => *x as u64,
            Operand::Memory(m) => self.load(self.addr(m), m.bits),
            _ => panic!("unexpected input {o:?}"),
        }
    }
    fn write(&mut self, o: &Operand, x: u64) {
        match o {
            Operand::Register(r) => {
                assert_eq!(r.bank, Bank::Gpr);
                assert!(r.bits == 32 || r.bits == 64);
                self.r[r.number as usize] = x & (u64::MAX >> (64 - r.bits))
            }
            Operand::Memory(m) => self.store(self.addr(m), m.bits, x),
            _ => panic!("unexpected output {o:?}"),
        }
    }
    fn run(&mut self, code: &[Decoded], a: u32, b: u32, fuel: u64) -> (u32, u64, u64) {
        self.r = [0; 16];
        self.r[4] = 4096;
        for (n, address) in [(7, 128), (6, 176), (2, LINEAR as u64), (1, 65536), (8, 256)] {
            self.r[n] = address
        }
        self.store(128, 64, u64::from(a));
        self.store(136, 64, u64::from(b));
        self.store(176, 64, 0);
        self.store(256, 64, fuel);
        let mut pc = 0usize;
        for _ in 0..code.len() * 2 {
            let d = &code[pc];
            let o = &d.instruction.operands;
            let mut take = false;
            match d.instruction.opcode {
                "mov" => self.write(&o[0], self.read(&o[1])),
                "lea" => {
                    if let Operand::Memory(m) = &o[1] {
                        self.write(&o[0], self.addr(m) as u64)
                    } else {
                        panic!("LEA mode")
                    }
                }
                "cmp" => {
                    let l = self.read(&o[0]);
                    let r = self.read(&o[1]);
                    self.less = l < r;
                    self.equal = l == r;
                }
                "sub" => self.write(&o[0], self.read(&o[0]).wrapping_sub(self.read(&o[1]))),
                "add" => self.write(&o[0], self.read(&o[0]).wrapping_add(self.read(&o[1]))),
                "xor" => self.write(&o[0], self.read(&o[0]) ^ self.read(&o[1])),
                "push" => {
                    let x = self.read(&o[0]);
                    self.r[4] -= 8;
                    self.store(self.r[4] as usize, 64, x);
                }
                "jmp" => take = true,
                "jcc" => {
                    take = match o[0] {
                        Operand::Condition(2) => self.less,
                        Operand::Condition(7) => !self.less && !self.equal,
                        _ => panic!("unexpected condition {:?}", o[0]),
                    }
                }
                "leave" => {
                    self.r[4] = self.r[5];
                    self.r[5] = self.load(self.r[4] as usize, 64);
                    self.r[4] += 8;
                }
                "ret" => {
                    assert_eq!(self.r[4], 4096);
                    return (self.r[0] as u32, self.load(176, 64), self.load(256, 64));
                }
                other => panic!("unexpected selected instruction {other}"),
            }
            if take {
                let Operand::Relative(rel) = o.last().unwrap() else {
                    panic!("expected relative branch")
                };
                let next = (d.offset + usize::from(d.length))
                    .checked_add_signed(*rel as isize)
                    .unwrap();
                pc = code.binary_search_by_key(&next, |x| x.offset).unwrap()
            } else {
                pc += 1
            }
        }
        panic!("instruction limit")
    }
}
#[test]
fn checked_x64_bytes_execute_against_validated_wasm() {
    let module = wasm(0x7f, &[0x20, 0, 0x20, 1, 0x36, 2, 0, 0x20, 0, 0x28, 2, 0]);
    let sig = FuncSig::new(vec![ValType::I32; 2], vec![ValType::I32]);
    let context = Context {
        types: vec![sig],
        functions: vec![0],
        memory_count: 1,
        ..Default::default()
    };
    let asm = select_module(&module, &[context], Features::default()).unwrap();
    let bytes = support::Assembly::new(X86_64Avx2, &asm).object();
    let d = roundtrip::check(X86_64Avx2, &bytes);
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("app", Module::compile(&module).unwrap(), 100)
        .unwrap();
    let mut machine = Machine::new();
    let mut rng = SplitMix64::new(0xc0decafe);
    for i in 0..256 {
        let a = match i % 7 {
            0 => 65533,
            1 => 65532,
            2 => u32::MAX,
            _ => (rng.next_u64() % 65532) as u32,
        };
        let b = rng.next_u64() as u32;
        let fuel = if i % 3 == 0 { i % 8 } else { 90 };
        let (status, raw, left) = machine.run(&d, a, b, fuel);
        let actual = decode_outcome(status, left, &[ValType::I32], &[raw]).unwrap();
        assert_eq!(
            actual,
            vm.invoke("app", "run", &[WasmVal::I32(a), WasmVal::I32(b)], fuel)
                .unwrap()
        );
        assert_eq!(
            fnv1a64(&machine.memory[LINEAR..]),
            vm.memory_digest("app", "mem").unwrap()
        );
    }
    let mut bad = module.clone();
    let instruction = bad.len() - 4;
    bad[instruction] = 0x29;
    for t in [X86_64Avx2, AArch64Neon] {
        assert_eq!(validate_source(&module, t).unwrap(), 1);
        assert!(validate_source(&bad, t).is_err());
        assert!(validate_source(&module[..module.len() - 1], t).is_err());
    }
}

#[test]
fn selector_corpus_reassembles_from_decoded_operands() {
    let mut scalar = Vec::new();
    for width in [Width::I32, Width::I64] {
        for op in [
            Op::Add,
            Op::Sub,
            Op::Mul,
            Op::Madd,
            Op::Msub,
            Op::And,
            Op::Or,
            Op::Xor,
            Op::Shl,
            Op::ShrS,
            Op::ShrU,
            Op::DivS,
            Op::DivU,
            Op::RemS,
            Op::RemU,
            Op::Ctz,
            Op::Clz,
            Op::Popcnt,
            Op::ShiftAdd(31),
            Op::ExtendU,
            Op::Const(0xfecd012389abcdef),
        ] {
            for word in select(op, width, 7, 11, 8, 3).unwrap() {
                scalar.extend(word.to_le_bytes());
            }
        }
    }
    roundtrip::check(AArch64Neon, &scalar);
    let ops = [
        13, 14, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x82, 0xe8, 0xe9, 0xf4, 0xf5,
    ]
    .into_iter()
    .chain(0x7c..=0x7f)
    .chain(0x9c..=0x9f)
    .chain(0xbc..=0xbf)
    .chain(0xdc..=0xdf)
    .chain(0x6e..=0x73)
    .chain(0x8e..=0x93);
    for opcode in ops {
        let mut expr = vec![0x20, 0];
        if opcode != 0x4d && !(0x7c..=0x7f).contains(&opcode) {
            expr.extend([0x20, 1]);
        }
        if opcode == 0x52 {
            expr.extend([0x20, 0]);
        }
        expr.push(0xfd);
        if opcode < 128 {
            expr.push(opcode)
        } else {
            expr.extend([opcode, 1]);
        }
        if opcode == 13 {
            expr.extend([31, 2, 28, 7, 11, 17, 3, 13, 1, 4, 20, 5, 8, 14, 22, 9]);
        }
        let compiled = fcmp_isel_arm64_neon::compile_module(&wasm(0x7b, &expr))
            .unwrap()
            .pop()
            .unwrap();
        let b = Assembly::new(AArch64Neon, &compiled.assembly).object();
        roundtrip::check(AArch64Neon, &b);
    }
}

#[test]
fn complete_scalar_alu_family_roundtrips_from_compiler_bytes() {
    for (param, ty, base) in [(0x7f, ValType::I32, 0x67), (0x7e, ValType::I64, 0x79)] {
        let sig = FuncSig::new(vec![ty; 2], vec![ty]);
        let context = Context {
            types: vec![sig],
            functions: vec![0],
            memory_count: 1,
            ..Default::default()
        };
        for index in 0..18 {
            let mut expr = vec![0x20, 0];
            if index >= 3 {
                expr.extend([0x20, 1]);
            }
            expr.push(base + index);
            let module = wasm(param, &expr);
            for features in [
                Features::default(),
                Features {
                    bmi1: true,
                    lzcnt: true,
                    popcnt: true,
                },
            ] {
                let source =
                    select_module(&module, std::slice::from_ref(&context), features).unwrap();
                let bytes = Assembly::new(X86_64Avx2, &source).object();
                roundtrip::check(X86_64Avx2, &bytes);
            }
        }
    }
}
