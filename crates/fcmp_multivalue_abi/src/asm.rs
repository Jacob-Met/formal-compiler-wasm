use super::*;
use std::fmt::Write;
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Direction {
    /// Entry uses the hidden pointer and calls a legacy body with banked returns.
    Callee,
    /// Entry has the legacy ABI and invokes a pointer-ABI callee.
    Caller,
}
#[derive(Clone, Copy)]
enum Loc {
    Stack(u32),
    Area(u32),
    Register(u8),
}
fn symbol(s: &str) -> bool {
    let mut b = s.bytes();
    matches!(b.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
        && b.all(|v| v.is_ascii_alphanumeric() || v == b'_')
}
struct Writer {
    arm: bool,
    s: String,
}
impl Writer {
    fn line(&mut self, t: impl AsRef<str>) {
        writeln!(self.s, "  {}", t.as_ref()).expect("writing to String")
    }
    fn arm_const(&mut self, n: u32) {
        self.line(format!("movz x16, #{}", n & 65535));
        if n > 65535 {
            self.line(format!("movk x16, #{}, lsl #16", n >> 16))
        }
    }
    fn sp(&mut self, bytes: u32, sub: bool) {
        if self.arm {
            let op = if sub { "sub" } else { "add" };
            if bytes <= 4095 {
                self.line(format!("{op} sp, sp, #{bytes}"))
            } else {
                self.arm_const(bytes);
                self.line(format!("{op} sp, sp, x16"))
            }
        } else {
            self.line(format!(
                "{}q ${bytes}, %rsp",
                if sub { "sub" } else { "add" }
            ))
        }
    }
    fn addr(&mut self, loc: Loc) -> Result<String> {
        let (sp, n) = match loc {
            Loc::Stack(n) => (true, n),
            Loc::Area(n) => (false, n),
            _ => return Err(bad("memory operand required")),
        };
        if self.arm {
            let base = if sp { "sp" } else { "x8" };
            if n == 0 {
                return Ok(format!("[{base}]"));
            }
            if n <= 4095 {
                self.line(format!("add x16, {base}, #{n}"))
            } else {
                self.arm_const(n);
                self.line(format!("add x16, {base}, x16"))
            }
            Ok("[x16]".into())
        } else if n <= i32::MAX as u32 {
            Ok(format!("{n}({})", if sp { "%rsp" } else { "%r10" }))
        } else {
            Err(bad("x86 frame exceeds signed displacement"))
        }
    }
    fn register(&self, ty: ValType, n: u8) -> Result<String> {
        if self.arm {
            return Ok(format!(
                "{}{n}",
                match ty {
                    ValType::I32 => "w",
                    ValType::I64 | ValType::FuncRef | ValType::ExternRef => "x",
                    ValType::F32 => "s",
                    ValType::F64 => "d",
                    ValType::V128 => "q",
                }
            ));
        }
        match ty {
            ValType::I32 | ValType::I64 | ValType::FuncRef | ValType::ExternRef => {
                let pair = match n {
                    0 => ("%eax", "%rax"),
                    2 => ("%edx", "%rdx"),
                    _ => return Err(bad("unexpected integer return register")),
                };
                Ok(if ty == ValType::I32 { pair.0 } else { pair.1 }.into())
            }
            _ => Ok(format!("%xmm{n}")),
        }
    }
    fn transfer(&mut self, t: ValType, from: Loc, to: Loc) -> Result<()> {
        let temp = if self.arm {
            match t {
                ValType::I32 => "w17",
                ValType::I64 | ValType::FuncRef | ValType::ExternRef => "x17",
                ValType::F32 => "s31",
                ValType::F64 => "d31",
                ValType::V128 => "q31",
            }
        } else {
            match t {
                ValType::I32 => "%r11d",
                ValType::I64 | ValType::FuncRef | ValType::ExternRef => "%r11",
                _ => "%xmm15",
            }
        };
        let op = match t {
            ValType::I32 => "movl",
            ValType::I64 | ValType::FuncRef | ValType::ExternRef => "movq",
            ValType::F32 => "movss",
            ValType::F64 => "movsd",
            ValType::V128 => "movdqu",
        };
        let register = match (from, to) {
            (Loc::Register(n), _) | (_, Loc::Register(n)) => self.register(t, n)?,
            _ => temp.to_string(),
        };
        if !matches!(from, Loc::Register(_)) {
            let a = self.addr(from)?;
            self.line(if self.arm {
                format!("ldr {register}, {a}")
            } else {
                format!("{op} {a}, {register}")
            })
        }
        if !matches!(to, Loc::Register(_)) {
            let a = self.addr(to)?;
            self.line(if self.arm {
                format!("str {register}, {a}")
            } else {
                format!("{op} {register}, {a}")
            })
        }
        Ok(())
    }
    fn save(&mut self, reg: &str, offset: u32, load: bool) -> Result<()> {
        let a = self.addr(Loc::Stack(offset))?;
        self.line(if self.arm {
            format!("{} {reg}, {a}", if load { "ldr" } else { "str" })
        } else if load {
            format!("movq {a}, {reg}")
        } else {
            format!("movq {reg}, {a}")
        });
        Ok(())
    }
    fn pointer(&mut self, n: u32) -> Result<()> {
        if self.arm {
            self.arm_const(n);
            self.line("add x8, sp, x16")
        } else {
            let a = self.addr(Loc::Stack(n))?;
            self.line(format!("leaq {a}, %r10"))
        }
        Ok(())
    }
}
pub(super) fn render(l: &Layout, d: Direction, entry: &str, target: &str) -> Result<String> {
    if !symbol(entry) || !symbol(target) || entry == target {
        return Err(bad("invalid or recursive thunk symbol"));
    }
    let arm = l.target == TargetIsa::AArch64Neon;
    let mut w = Writer {
        arm,
        s: format!(".text\n.p2align 4\n.globl {entry}\n{entry}:\n"),
    };
    let private = l.legacy.stack_bytes;
    let extra = match d {
        Direction::Caller => l.area_size,
        Direction::Callee => 8,
    };
    let link = add(private, extra)?;
    let frame = if arm {
        align(add(link, 8)?, 16)?
    } else {
        add(align(link, 16)?, 8)?
    };
    if !arm && frame > i32::MAX as u32 {
        return Err(bad("frame exceeds native immediate"));
    }
    let incoming = add(frame, if arm { 0 } else { 8 })?;
    w.sp(frame, true);
    if arm {
        w.save("x30", link, false)?
    }
    for (p, t) in l.legacy.parameters.iter().zip(&l.signature.params) {
        if let Place::Mem(_, offset) = *p {
            w.transfer(*t, Loc::Stack(add(incoming, offset)?), Loc::Stack(offset))?
        }
    }
    let ptr = if arm { "x8" } else { "%r10" };
    if l.area_size != 0 {
        match d {
            Direction::Caller => w.pointer(private)?,
            Direction::Callee => w.save(ptr, private, false)?,
        }
    }
    w.line(format!("{} {target}", if arm { "bl" } else { "call" }));
    if l.area_size != 0 {
        match d {
            Direction::Caller => w.pointer(private)?,
            Direction::Callee => w.save(ptr, private, true)?,
        }
    }
    for ((place, exposed), ty) in l
        .legacy
        .results
        .iter()
        .zip(&l.places)
        .zip(&l.signature.results)
    {
        let ResultPlace::ReturnArea(offset) = *exposed else {
            continue;
        };
        let native = match *place {
            Place::Reg(r) => Loc::Register(r.number),
            Place::Mem(_, off) => Loc::Stack(match d {
                Direction::Caller => add(incoming, off)?,
                Direction::Callee => off,
            }),
        };
        match d {
            Direction::Callee => w.transfer(*ty, native, Loc::Area(offset))?,
            Direction::Caller => w.transfer(*ty, Loc::Area(offset), native)?,
        }
    }
    if arm {
        w.save("x30", link, true)?
    }
    w.sp(frame, false);
    w.line("ret");
    Ok(w.s)
}
