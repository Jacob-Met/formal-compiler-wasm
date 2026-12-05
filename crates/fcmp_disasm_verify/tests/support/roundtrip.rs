use super::Assembly;
use fcmp_abi::TargetIsa::{self, *};
use fcmp_disasm_verify::*;
use std::fmt::Write;
const XCC: [&str; 16] = [
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];
const ACC: [&str; 16] = [
    "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv",
];
fn xreg(r: Register) -> String {
    let n = usize::from(r.number);
    if r.bank == Bank::HighByte {
        return ["ah", "ch", "dh", "bh"][n].into();
    }
    if r.bank == Bank::InstructionPointer {
        return "rip".into();
    }
    if r.bank == Bank::Vector {
        return format!("{}{}", if r.bits == 128 { "xmm" } else { "ymm" }, n);
    }
    assert_eq!(r.bank, Bank::Gpr);
    let names = match r.bits {
        8 => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"],
        16 => ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"],
        32 => ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"],
        64 => ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"],
        _ => panic!("invalid x86 width"),
    };
    if n < 8 {
        names[n].into()
    } else {
        format!(
            "r{n}{}",
            match r.bits {
                8 => "b",
                16 => "w",
                32 => "d",
                _ => "",
            }
        )
    }
}
fn size(n: u16) -> &'static str {
    match n {
        8 => "b",
        16 => "h",
        32 => "s",
        64 => "d",
        128 => "q",
        _ => panic!("size {n}"),
    }
}
fn areg(r: Register) -> String {
    let p = if r.bits == 64 { "x" } else { "w" };
    match r.bank {
        Bank::StackPointer => {
            if r.bits == 64 {
                "sp".into()
            } else {
                "wsp".into()
            }
        }
        Bank::Zero => format!("{p}zr"),
        Bank::Gpr => format!("{p}{}", r.number),
        Bank::Vector if r.element_bits == 0 => format!("{}{}", size(r.bits), r.number),
        Bank::Vector => format!(
            "v{}.{}{}",
            r.number,
            r.bits / r.element_bits,
            size(r.element_bits)
        ),
        _ => panic!("unexpected bank"),
    }
}
fn arm(o: &Operand) -> String {
    match o {
        Operand::Register(r) => areg(*r),
        Operand::Lane(r, l) => format!("v{}.{}[{l}]", r.number, size(r.element_bits)),
        Operand::RegisterList(r, count) => {
            let names: Vec<_> = (0..*count)
                .map(|i| {
                    areg(Register {
                        number: (r.number + i) % 32,
                        ..*r
                    })
                })
                .collect();
            format!("{{{}}}", names.join(","))
        }
        Operand::Immediate(i) => format!("#{i}"),
        Operand::Shift(s, n) => format!("{s} #{n}"),
        Operand::Condition(c) => ACC[*c as usize].into(),
        Operand::System(s) => s.to_string(),
        Operand::Memory(m) => {
            let base = areg(m.base.unwrap());
            if let Some(r) = m.index {
                return format!("[{base}, {}]", areg(r));
            }
            let d = m.displacement;
            match m.mode {
                AddressMode::PreIndex => format!("[{base}, #{d}]!"),
                AddressMode::PostIndex => format!("[{base}], #{d}"),
                AddressMode::Offset => format!("[{base}, #{d}]"),
            }
        }
        Operand::Relative(_) => unreachable!(),
    }
}
fn xoperand(o: &Operand) -> String {
    match o {
        Operand::Immediate(i) => i.to_string(),
        Operand::Register(r) => xreg(*r),
        Operand::Memory(m) => {
            let width = match m.bits {
                8 => "byte",
                16 => "word",
                32 => "dword",
                64 => "qword",
                128 => "xmmword",
                256 => "ymmword",
                _ => panic!("x86 width"),
            };
            let mut parts = vec![];
            if let Some(b) = m.base {
                parts.push(xreg(b))
            }
            if let Some(i) = m.index {
                parts.push(format!("{}*{}", xreg(i), m.scale))
            }
            format!("{width} ptr [{} {:+}]", parts.join("+"), m.displacement)
        }
        _ => panic!("x86 operand {o:?}"),
    }
}
pub fn check(target: TargetIsa, bytes: &[u8]) -> Vec<Decoded> {
    let ds = decode(target, bytes).unwrap();
    let mut asm = if target == X86_64Avx2 {
        String::from(".intel_syntax noprefix\n")
    } else {
        String::new()
    };
    for d in &ds {
        let mut mnemonic = d.instruction.opcode.to_string();
        let mut args: Vec<String> = vec![];
        for o in &d.instruction.operands {
            match o {
                Operand::Relative(rel) => {
                    let base = d.offset
                        + if target == X86_64Avx2 {
                            usize::from(d.length)
                        } else {
                            0
                        };
                    args.push(format!(
                        ".Lbyte{}",
                        base.checked_add_signed(*rel as isize).unwrap()
                    ))
                }
                Operand::Condition(c) if target == X86_64Avx2 => {
                    mnemonic = mnemonic.replace("cc", XCC[*c as usize]);
                }
                Operand::Condition(c) if mnemonic == "b.cond" => {
                    mnemonic = format!("b.{}", ACC[*c as usize])
                }
                Operand::Shift(mode, shift)
                    if args
                        .last()
                        .is_some_and(|a| a.starts_with('[') && a.ends_with(']')) =>
                {
                    let m = args.last_mut().unwrap();
                    m.pop();
                    write!(m, ", {mode} #{shift}]").unwrap()
                }
                _ => args.push(if target == X86_64Avx2 {
                    xoperand(o)
                } else {
                    arm(o)
                }),
            }
        }
        writeln!(asm, ".Lbyte{}: {} {}", d.offset, mnemonic, args.join(", ")).unwrap();
    }
    writeln!(asm, ".Lbyte{}:", bytes.len()).unwrap();
    let encoded = Assembly::new(target, &asm).object();
    assert_eq!(
        encoded, bytes,
        "independent assembly of decoded instruction stream"
    );
    ds
}
