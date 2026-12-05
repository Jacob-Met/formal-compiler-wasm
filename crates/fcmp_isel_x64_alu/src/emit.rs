use super::*;
use select::{Address, Selected};
pub(crate) struct Emit {
    pub text: String,
    pub name: String,
    pub features: Features,
}
macro_rules! line {($e:expr,$($t:tt)*)=>{{ $e.text.push_str(&format!($($t)*));$e.text.push('\n'); }}}
fn slot(v: V) -> String {
    format!("QWORD PTR [rbp-{}]", (v.0 + 1) * 8)
}
fn regs(w: Width) -> (&'static str, &'static str, &'static str) {
    if w == Width::I32 {
        ("eax", "ecx", "edx")
    } else {
        ("rax", "rcx", "rdx")
    }
}
impl Emit {
    fn address(&mut self, a: Address, w: Width) {
        let mut terms = Vec::new();
        if let Some(v) = a.base {
            line!(self, "mov rax, {}", slot(v));
            terms.push("rax".to_string());
        }
        if let Some((v, k)) = a.index {
            line!(self, "mov rcx, {}", slot(v));
            terms.push(format!("rcx*{k}"));
        }
        if terms.is_empty() {
            line!(self, "mov {}, {}", regs(w).0, a.disp);
            return;
        }
        line!(
            self,
            "lea {}, [{} {:+}]",
            regs(w).0,
            terms.join(" + "),
            a.disp
        );
    }
    fn memory(&mut self, i: &Inst, s: &Scalar, a: Address) -> Result<()> {
        let Immediate::Mem(m) = s.immediate else {
            return Err(bad("missing memory immediate"));
        };
        self.address(a, Width::I32);
        // The unsigned static offset is added after memory32 arithmetic has wrapped.
        if m.offset != 0 {
            line!(self, "mov r11d, {}", m.offset);
            line!(self, "add rax, r11");
        }
        let bytes = match s.opcode {
            0x28 | 0x34 | 0x35 | 0x36 | 0x3e => 4,
            0x29 | 0x37 => 8,
            0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1,
            0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
            _ => return Err(bad("unsupported memory width")),
        };
        line!(self, "lea r11, [rax + {bytes}]");
        line!(self, "cmp r11, r10");
        line!(self, "ja .L{}_bounds", self.name);
        let addr = "[r9+rax]";
        if s.opcode >= 0x36 {
            line!(self, "mov rcx, {}", slot(i.args[1]));
            let (t, r) = match bytes {
                1 => ("BYTE", "cl"),
                2 => ("WORD", "cx"),
                4 => ("DWORD", "ecx"),
                _ => ("QWORD", "rcx"),
            };
            line!(self, "mov {t} PTR {addr}, {r}");
        } else {
            let ins = match s.opcode {
                0x28 | 0x35 => "mov eax, DWORD",
                0x29 => "mov rax, QWORD",
                0x2c => "movsx eax, BYTE",
                0x2d | 0x31 => "movzx eax, BYTE",
                0x2e => "movsx eax, WORD",
                0x2f | 0x33 => "movzx eax, WORD",
                0x30 => "movsx rax, BYTE",
                0x32 => "movsx rax, WORD",
                0x34 => "movsxd rax, DWORD",
                _ => return Err(bad("unsupported load")),
            };
            line!(self, "{ins} PTR {addr}");
        }
        Ok(())
    }
    fn divide(&mut self, w: Width, op: u8, id: usize) {
        let (a, c, d) = regs(w);
        let signed = op == 0 || op == 2;
        let rem = op >= 2;
        let n = format!(".L{}_div{id}", self.name);
        line!(self, "test {c}, {c}");
        line!(self, "jz .L{}_zero", self.name);
        if signed {
            line!(self, "cmp {c}, -1");
            line!(self, "jne {n}_normal");
            if w == Width::I32 {
                line!(self, "cmp eax, 0x80000000");
            } else {
                line!(self, "mov r11, 0x8000000000000000");
                line!(self, "cmp rax, r11");
            }
            if rem {
                line!(self, "jne {n}_normal");
                line!(self, "xor eax, eax");
                line!(self, "jmp {n}_done");
            } else {
                line!(self, "je .L{}_overflow", self.name);
            }
            line!(self, "{n}_normal:");
            line!(self, "{}", if w == Width::I32 { "cdq" } else { "cqo" });
            line!(self, "idiv {c}");
        } else {
            line!(self, "xor edx, edx");
            line!(self, "div {c}");
        }
        if rem {
            line!(self, "mov {a}, {d}");
        }
        line!(self, "{n}_done:");
    }
    fn count(&mut self, w: Width, op: u8, id: usize) {
        let (a, c, _) = regs(w);
        let k = w.bits();
        let label = format!(".L{}_bits{id}", self.name);
        match op {
            0 if self.features.lzcnt => line!(self, "lzcnt {a}, {a}"),
            1 if self.features.bmi1 => line!(self, "tzcnt {a}, {a}"),
            2 if self.features.popcnt => line!(self, "popcnt {a}, {a}"),
            0 | 1 => {
                line!(self, "test {a}, {a}");
                line!(self, "jz {label}_zero");
                line!(self, "{} {a}, {a}", if op == 0 { "bsr" } else { "bsf" });
                if op == 0 {
                    line!(self, "xor {a}, {}", k - 1);
                }
                line!(self, "jmp {label}_done");
                line!(self, "{label}_zero:");
                line!(self, "mov eax, {k}");
                line!(self, "{label}_done:");
            }
            _ => {
                line!(self, "xor ecx, ecx");
                line!(self, "{label}_loop:");
                line!(self, "test {a}, {a}");
                line!(self, "jz {label}_done");
                line!(self, "lea r11, [rax-1]");
                line!(
                    self,
                    "and {a}, {}",
                    if w == Width::I32 { "r11d" } else { "r11" }
                );
                line!(self, "inc {c}");
                line!(self, "jmp {label}_loop");
                line!(self, "{label}_done:");
                line!(self, "mov {a}, {c}");
            }
        }
    }
    pub fn operation(&mut self, i: &Inst, s: &Scalar, sel: &Selected) -> Result<()> {
        match sel {
            Selected::Lea(a) => self.address(*a, width(i.results[0].1)?),
            Selected::Memory(a) => self.memory(i, s, *a)?,
            _ => {
                if let Some(&a) = i.args.first() {
                    line!(self, "mov rax, {}", slot(a));
                }
                if let Some(&b) = i.args.get(1) {
                    let v = if let Selected::Shift(n) = sel { *n } else { b };
                    line!(self, "mov rcx, {}", slot(v));
                }
                match s.opcode {
                    0x41 | 0x42 => match s.immediate {
                        Immediate::Bits32(x) => line!(self, "mov eax, {x}"),
                        Immediate::Bits64(x) => line!(self, "mov rax, {x}"),
                        _ => return Err(bad("invalid literal")),
                    },
                    0x1b | 0x1c => {
                        line!(self, "cmp DWORD PTR [rbp-{}], 0", (i.args[2].0 + 1) * 8);
                        line!(self, "cmovz rax, rcx");
                    }
                    0x45..=0x5a => {
                        let wide = s.opcode >= 0x50;
                        let (a, c, _) = regs(if wide { Width::I64 } else { Width::I32 });
                        let k = s.opcode - if wide { 0x50 } else { 0x45 };
                        if k == 0 {
                            line!(self, "test {a}, {a}");
                        } else {
                            line!(self, "cmp {a}, {c}");
                        }
                        let cc = ["e", "e", "ne", "l", "b", "g", "a", "le", "be", "ge", "ae"]
                            [k as usize];
                        line!(self, "set{cc} al");
                        line!(self, "movzx eax, al");
                    }
                    0x67..=0x8a => {
                        let w = if s.opcode >= 0x79 {
                            Width::I64
                        } else {
                            Width::I32
                        };
                        let k = s.opcode - if w == Width::I32 { 0x67 } else { 0x79 };
                        let (a, c, _) = regs(w);
                        match k {
                            0..=2 => self.count(w, k, i.id.0),
                            6..=9 => self.divide(w, k - 6, i.id.0),
                            3..=5 | 10..=12 => {
                                let op = match k {
                                    3 => "add",
                                    4 => "sub",
                                    5 => "imul",
                                    10 => "and",
                                    11 => "or",
                                    _ => "xor",
                                };
                                line!(self, "{op} {a}, {c}");
                            }
                            13..=17 => {
                                line!(
                                    self,
                                    "{} {a}, cl",
                                    ["shl", "sar", "shr", "rol", "ror"][(k - 13) as usize]
                                );
                            }
                            _ => return Err(bad("unsupported integer opcode")),
                        }
                    }
                    0xa7 | 0xad => line!(self, "mov eax, eax"),
                    0xac => line!(self, "movsxd rax, eax"),
                    0xc0 => line!(self, "movsx eax, al"),
                    0xc1 => line!(self, "movsx eax, ax"),
                    0xc2 => line!(self, "movsx rax, al"),
                    0xc3 => line!(self, "movsx rax, ax"),
                    0xc4 => line!(self, "movsxd rax, eax"),
                    0x01 | 0x1a => {}
                    _ => return Err(bad("unsupported scalar instruction")),
                }
            }
        }
        if let [(v, _)] = i.results[..] {
            line!(self, "mov {}, rax", slot(v));
        }
        Ok(())
    }
    fn edge(&mut self, f: &Function, target: &JumpTarget) {
        // All sources are read before any destination is assigned.
        for &v in &target.args {
            line!(self, "push {}", slot(v));
        }
        for &(v, _) in f.blocks[target.block.0].params.iter().rev() {
            line!(self, "pop {}", slot(v));
        }
        line!(self, "jmp .L{}_b{}", self.name, target.block.0);
    }
    pub fn function(&mut self, f: &Function, m: &fcmp_fuel_insert::MeteredFunction) -> Result<()> {
        let cover = select::cover(f)?;
        let count = m.value_types().len();
        if count > 8192 {
            return Err(bad("native frame exceeds 8192 slots"));
        }
        if m.value_types()
            .iter()
            .any(|t| !matches!(t, ValType::I32 | ValType::I64))
        {
            return Err(bad("integer selector requires integer values"));
        }
        line!(self, ".globl {}", self.name);
        line!(self, ".type {}, @function", self.name);
        line!(self, "{}:", self.name);
        line!(self, "push rbp");
        line!(self, "mov rbp, rsp");
        line!(self, "sub rsp, {}", count * 8);
        line!(self, "mov r9, rdx");
        line!(self, "mov r10, rcx");
        for (i, &(v, ty)) in f.arguments.iter().enumerate() {
            line!(
                self,
                "mov {}, {} PTR [rdi+{}]",
                if ty == ValType::I32 { "eax" } else { "rax" },
                if ty == ValType::I32 { "DWORD" } else { "QWORD" },
                i * 8
            );
            line!(self, "mov {}, rax", slot(v));
        }
        for &(v, _) in &f.zeros {
            line!(self, "mov {}, 0", slot(v));
        }
        line!(self, "jmp .L{}_b{}", self.name, f.entry.0);
        if m.blocks().len() != f.blocks.len() {
            return Err(bad("metered block mismatch"));
        }
        for (b, (block, metered)) in f.blocks.iter().zip(m.blocks()).enumerate() {
            line!(self, ".L{}_b{b}:", self.name);
            if metered.steps().len() != block.instructions.len() {
                return Err(bad("metered step mismatch"));
            }
            for (i, step) in block.instructions.iter().zip(metered.steps()) {
                if i.offset != step.source_offset {
                    return Err(bad("metered offset mismatch"));
                }
                if let Some(charge) = step.charge() {
                    let fcmp_fuel_insert::Charge::Fixed(cost) = charge else {
                        return Err(bad("unsupported bulk fuel"));
                    };
                    line!(self, "mov r11, {cost}");
                    line!(self, "cmp QWORD PTR [r8], r11");
                    line!(self, "jb .L{}_fuel", self.name);
                    line!(self, "sub QWORD PTR [r8], r11");
                }
                let Some(s) = scalar(f, i)? else { continue };
                if matches!(s.opcode,0x28..=0x3e|0x6d..=0x70|0x7f..=0x82)
                    || i.results.iter().any(|(v, _)| cover.live.contains(v))
                {
                    self.operation(i, s, &cover.ins[&i.id.0])?;
                }
            }
            match &block.terminator {
                Term::Trap => line!(self, "jmp .L{}_unreachable", self.name),
                Term::Jump(e) => self.edge(f, e),
                Term::If {
                    condition,
                    taken,
                    otherwise,
                } => {
                    line!(self, "cmp DWORD PTR [rbp-{}], 0", (condition.0 + 1) * 8);
                    line!(self, "je .L{}_else{b}", self.name);
                    self.edge(f, taken);
                    line!(self, ".L{}_else{b}:", self.name);
                    self.edge(f, otherwise);
                }
                Term::Table {
                    selector,
                    arms,
                    default,
                } => {
                    line!(self, "mov rax, {}", slot(*selector));
                    for (j, _) in arms.iter().enumerate() {
                        line!(self, "cmp eax, {j}");
                        line!(self, "je .L{}_table{b}_{j}", self.name);
                    }
                    self.edge(f, default);
                    for (j, e) in arms.iter().enumerate() {
                        line!(self, ".L{}_table{b}_{j}:", self.name);
                        self.edge(f, e);
                    }
                }
                Term::Return(vs) => {
                    for (j, &v) in vs.iter().enumerate() {
                        line!(self, "mov rax, {}", slot(v));
                        line!(self, "mov QWORD PTR [rsi+{}], rax", j * 8);
                    }
                    line!(self, "xor eax, eax");
                    line!(self, "jmp .L{}_end", self.name);
                }
            }
        }
        for (n, status) in [
            ("zero", 1),
            ("overflow", 2),
            ("bounds", 3),
            ("unreachable", 4),
            ("fuel", 5),
        ] {
            line!(self, ".L{}_{n}:", self.name);
            if status == 5 {
                line!(self, "mov QWORD PTR [r8], 0");
            }
            line!(self, "mov eax, {status}");
            line!(self, "jmp .L{}_end", self.name);
        }
        line!(self, ".L{}_end:", self.name);
        line!(self, "leave");
        line!(self, "ret");
        line!(self, ".size {}, .-{}", self.name, self.name);
        Ok(())
    }
}
