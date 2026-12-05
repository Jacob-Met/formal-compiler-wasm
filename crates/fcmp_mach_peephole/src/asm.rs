use super::*;
use std::fmt::Write;
fn name(isa: TargetIsa, w: Width, r: Reg) -> Result<String> {
    if isa == Arm {
        if r >= 31 {
            return Err(bad("unallocated AArch64 register"));
        }
        return Ok(format!("{}{r}", if w == Width::W32 { "w" } else { "x" }));
    }
    let names = if w == Width::W32 {
        [
            "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
            "r12d", "r13d", "r14d", "r15d",
        ]
    } else {
        [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15",
        ]
    };
    names
        .get(r)
        .map(|x| x.to_string())
        .ok_or_else(|| bad("unallocated x86 register"))
}
/// Emit one allocated nontrapping register instruction in GNU unified ARM or
/// Intel x86 assembly. Scheduling, ABI saves, branches and fuel checks remain
/// with the enclosing emitter. Pair fast-path operands have their separate
/// encoding in pair_word; never emit that word without the source-order guards.
pub fn register_assembly(isa: TargetIsa, op: Op) -> Result<String> {
    let n = |w, r| name(isa, w, r);
    let arm = isa == Arm;
    Ok(match op {
        Op::Mov(w, d, s) => format!("mov {}, {}", n(w, d)?, n(w, s)?),
        Op::ZeroExtend(d, s) => format!("mov {}, {}", n(Width::W32, d)?, n(Width::W32, s)?),
        Op::Imm(w, d, v) => {
            let v = w.cut(v);
            let d = n(w, d)?;
            if arm {
                let mut text = format!("movz {d}, #{}", v & 65535);
                for shift in (16..w.bytes() * 8).step_by(16) {
                    let part = v >> shift & 65535;
                    if part > 0 {
                        let _ = write!(text, "\nmovk {d}, #{part}, lsl #{shift}");
                    }
                }
                text
            } else {
                format!("mov {d}, {v}")
            }
        }
        Op::Sub(w, d, s) | Op::SubFlags(w, d, s) => {
            let dst = n(w, d)?;
            let src = n(w, s)?;
            if arm {
                format!(
                    "{} {dst}, {dst}, {src}",
                    if matches!(op, Op::SubFlags(..)) {
                        "subs"
                    } else {
                        "sub"
                    }
                )
            } else {
                format!("sub {dst}, {src}")
            }
        }
        Op::CmpZero(w, r) => format!("cmp {}, {}0", n(w, r)?, if arm { "#" } else { "" }),
        Op::XorZero(d) if !arm => {
            let r = n(Width::W32, d)?;
            format!("xor {r}, {r}")
        }
        Op::ZeroReg(d) if arm => format!("mov {}, xzr", n(Width::W64, d)?),
        Op::Set(d, f) => {
            let cc = match (arm, f) {
                (_, Flag::Z) => "eq",
                (true, Flag::N) => "mi",
                (true, Flag::C) => "cs",
                (true, Flag::V) => "vs",
                (false, Flag::N) => "s",
                (false, Flag::C) => "c",
                (false, Flag::V) => "o",
                (false, Flag::P) => "p",
                _ => return Err(bad("flag lacks a native condition code")),
            };
            if arm {
                format!("cset {}, {cc}", n(Width::W32, d)?)
            } else {
                let r = n(Width::W32, d)?;
                let byte = [
                    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b",
                    "r11b", "r12b", "r13b", "r14b", "r15b",
                ][d];
                format!(
                    "set{} {byte}\nmovzx {r}, {byte}",
                    if cc == "eq" { "e" } else { cc }
                )
            }
        }
        _ => {
            return Err(bad(
                "operation requires target guards or is not a register instruction",
            ))
        }
    })
}
