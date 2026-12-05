//! Test bridge, limited to this fixture's verified instruction subset. The
//! production allocators supply every physical location, spill and edge move.
//! The production x64 emitter encodes VPADDD. GNU as assembles the remaining
//! fixture operations, frame, control transfers and checked memory accesses.
use fcmp_abi::ValType;
use fcmp_emit_x64::{encode, Item, Reg, Selected};
use fcmp_instr_scalar::Immediate as Scalar;
use fcmp_instr_simd128::Immediate as Simd;
use fcmp_mach_ir::{Location, MachFunc, MachTerm, Opcode, PReg, RegClass, Role};
use fcmp_regalloc_checker::{Copy, Plan};
use std::fmt::Write;

const R32: [&str; 16] = [
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d",
    "r13d", "r14d", "r15d",
];
const R64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];
fn register(l: Location) -> PReg {
    match l {
        Location::Reg(r) => r,
        _ => panic!("expected register operand {l:?}"),
    }
}
struct Function<'a> {
    id: usize,
    plan: &'a Plan,
    base: u32,
    abi_slots: usize,
    code: String,
    constants: Vec<[u8; 16]>,
}
impl Function<'_> {
    fn line(&mut self, s: impl AsRef<str>) {
        self.code.push_str(s.as_ref());
        self.code.push('\n');
    }
    fn loc(&self, l: Location) -> String {
        match l {
            Location::Reg(r) => match r.class {
                RegClass::Gpr => format!("%{}", R32[r.number as usize]),
                RegClass::Simd => format!("%xmm{}", r.number),
            },
            Location::Stack(i) => format!("-{}(%rbp)", self.base - self.plan.slots[i.0].offset),
        }
    }
    fn moves(&mut self, moves: &[Copy]) {
        for m in moves {
            if m.from == m.to {
                continue;
            }
            let (a, b) = (self.loc(m.from), self.loc(m.to));
            let vector = m.ty == ValType::V128;
            for (side, loc) in [(0, m.to), (1, m.from)] {
                if matches!(loc,Location::Stack(s) if s.0>=self.abi_slots) {
                    let index = 2 * usize::from(vector) + side;
                    self.line(format!("incq transfers+{}(%rip)", 8 * index));
                }
            }
            assert!(vector || m.ty == ValType::I32);
            if matches!((m.from, m.to), (Location::Stack(_), Location::Stack(_))) {
                if vector {
                    self.line("subq $16,%rsp\nmovdqu %xmm0,(%rsp)");
                    self.line(format!("movdqu {a},%xmm0\nmovdqu %xmm0,{b}"));
                    self.line("movdqu (%rsp),%xmm0\naddq $16,%rsp");
                } else {
                    self.line(format!(
                        "pushq %rax\nmovl {a},%eax\nmovl %eax,{b}\npopq %rax"
                    ));
                }
            } else {
                self.line(format!(
                    "{} {a},{b}",
                    if vector { "movdqu" } else { "movl" }
                ));
            }
        }
    }
    fn inst(&mut self, op: Option<&Opcode>, us: &[Location], ds: &[Location]) {
        let input = |i: usize| self.loc(us[i]);
        let dst = |i: usize| self.loc(ds[i]);
        match op {
            None => {}
            Some(Opcode::Scalar(s)) => match (s.opcode, &s.immediate) {
                (0x41, Scalar::Bits32(n)) => self.line(format!("movl ${n},{}", dst(0))),
                (0x6a | 0x6b | 0x6c | 0x73, _) => {
                    let (a, b, d) = (input(0), input(1), dst(0));
                    // Destructive x86 forms can alias either input. Preserve the
                    // right operand before writing the destination, including SUB.
                    self.line(format!("subq $8,%rsp\nmovl {b},(%rsp)\nmovl {a},{d}"));
                    let op = match s.opcode {
                        0x6a => "addl",
                        0x6b => "subl",
                        0x6c => "imull",
                        _ => "xorl",
                    };
                    self.line(format!("{op} (%rsp),{d}\naddq $8,%rsp"));
                }
                (0x10, Scalar::Index(n)) => self.line(format!("call stub_{n}")),
                (0x28, Scalar::Mem(m)) => {
                    let a = register(us[0]);
                    let out = register(ds[0]);
                    let b = R32[a.number as usize];
                    let mut candidates = [0usize, 1, 2, 6, 7]
                        .into_iter()
                        .filter(|&n| n != a.number as usize && n != out.number as usize);
                    let idx = candidates.next().unwrap();
                    let base = candidates.next().unwrap();
                    self.line(format!("cmpl ${},%{b}\nja .Loob{}\npushq %{}\npushq %{}\nmovl %{b},%{}\nleaq linear_memory(%rip),%{}\nmovl {}(%{},%{}),%{}\npopq %{}\npopq %{}",65532-m.offset,self.id,R64[idx],R64[base],R32[idx],R64[base],m.offset,R64[base],R64[idx],R32[out.number as usize],R64[base],R64[idx]));
                }
                (0x36, Scalar::Mem(m)) => self.store(us, m.offset, false),
                x => panic!("unexpected verified scalar {x:?}"),
            },
            Some(Opcode::Simd(s)) => match (s.mnemonic(), s.immediate()) {
                ("v128.store", Simd::Memory { offset, .. }) => self.store(us, offset, true),
                ("v128.const", Simd::Constant(c)) => {
                    let n = self.constants.len();
                    self.constants.push(c);
                    self.line(format!(
                        "movdqu .LC{}_{n}(%rip),{}",
                        self.id,
                        self.loc(ds[0])
                    ));
                }
                ("i32x4.add", _) => {
                    let r = |l| Reg::new(register(l).number).unwrap();
                    let image = encode(&[Item::Inst(Selected::Vpaddd {
                        dst: r(ds[0]),
                        left: r(us[0]),
                        right: r(us[1]),
                    })])
                    .unwrap();
                    self.line(format!(
                        ".byte {}",
                        image.bytes[..image.code_len]
                            .iter()
                            .map(u8::to_string)
                            .collect::<Vec<_>>()
                            .join(",")
                    ));
                }
                ("i32x4.extract_lane", Simd::Lane(n)) => {
                    self.line(format!("pextrd ${n},{},{}", input(0), dst(0)))
                }
                o => panic!("unexpected verified SIMD {o:?}"),
            },
        }
    }
    fn store(&mut self, us: &[Location], off: u32, vector: bool) {
        let addr = register(us[0]);
        let data = register(us[1]);
        let cap = 65536u32
            .checked_sub(if vector { 16 } else { 4 })
            .and_then(|n| n.checked_sub(off))
            .unwrap();
        let scratch: Vec<_> = [0usize, 1, 2, 6, 7]
            .into_iter()
            .filter(|&x| x != addr.number as usize && (vector || x != data.number as usize))
            .take(2)
            .collect();
        let (index, base) = (scratch[0], scratch[1]);
        let (a, b) = (self.loc(us[0]), self.loc(us[1]));
        let ins = if vector { "movdqu" } else { "movl" };
        self.line(format!("cmpl ${cap},{a}\nja .Loob{}\npushq %{}\npushq %{}\nmovl {a},%{}\nleaq linear_memory(%rip),%{}\n{ins} {b},{off}(%{},%{})\npopq %{}\npopq %{}",self.id,R64[index],R64[base],R32[index],R64[base],R64[base],R64[index],R64[base],R64[index]));
    }
    fn bind_fixture_arguments(&mut self, f: &MachFunc) {
        // The large Wasm signature uses the compiler's documented 16-byte
        // overflow slots. The C harness supplies bit patterns, not virtual homes.
        let params = &f.signature().params;
        let locs = fcmp_regalloc_checker::abi_locations(f.target, params.iter().copied(), false);
        for stack_first in [true, false] {
            for (i, (&loc, &ty)) in locs.iter().zip(params).enumerate() {
                if matches!(loc, Location::Stack(_)) != stack_first {
                    continue;
                }
                let src = format!("arguments+{}(%rip)", i * 16);
                let dst = self.loc(loc);
                let (mov, tmp) = if ty == ValType::V128 {
                    ("movdqu", "%xmm15")
                } else {
                    ("movl", "%r15d")
                };
                if stack_first {
                    self.line(format!("{mov} {src},{tmp}\n{mov} {tmp},{dst}"));
                } else {
                    self.line(format!("{mov} {src},{dst}"));
                }
            }
        }
    }
    fn assemble(mut self, f: &MachFunc) -> String {
        let id = self.id;
        self.line(format!(
            ".text\n.globl stub_{id}\nstub_{id}:\npushq %rbp\nmovq %rsp,%rbp"
        ));
        for r in ["rbx", "r12", "r13", "r14", "r15"] {
            self.line(format!("pushq %{r}"));
        }
        self.line(format!("subq ${},%rsp", self.base - 40));
        if id == 1 {
            self.bind_fixture_arguments(f);
        }
        for (v, &loc) in f.zero_locals().zip(&self.plan.zero_locals) {
            if f.types[&v] == ValType::I32 {
                self.line(format!("movl $0,{}", self.loc(loc)));
            } else {
                match loc {
                    Location::Reg(_) => {
                        let a = self.loc(loc);
                        self.line(format!("pxor {a},{a}"));
                    }
                    Location::Stack(n) => {
                        let off = self.base - self.plan.slots[n.0].offset;
                        self.line(format!("movq $0,-{off}(%rbp)\nmovq $0,-{}(%rbp)", off - 8));
                    }
                }
            }
        }
        self.moves(&self.plan.prologue);
        self.line(format!("jmp .LB{id}_{}", f.entry.0));
        for (b, (block, plan)) in f.blocks.iter().zip(&self.plan.blocks).enumerate() {
            self.line(format!(".LB{id}_{b}:"));
            for (mi, step) in block.insts.iter().zip(&plan.steps) {
                self.moves(&step.before);
                let op = mi.operation.and_then(|i| f.opcode(i));
                let cost = if matches!(op,Some(Opcode::Scalar(s)) if s.opcode==0x10) {
                    2
                } else {
                    1
                };
                self.line(format!(
                    "cmpq ${cost},fuel(%rip)\njb .Lempty{id}\nsubq ${cost},fuel(%rip)"
                ));
                let operands = |role| {
                    mi.operands
                        .iter()
                        .zip(&step.operands)
                        .filter_map(|(o, &l)| (o.role == role).then_some(l))
                        .collect::<Vec<_>>()
                };
                self.inst(op, &operands(Role::Use), &operands(Role::Def));
                self.moves(&step.after);
            }
            self.moves(&plan.exit_moves);
            match &block.term {
                MachTerm::Jump(e) => {
                    self.moves(&plan.edges[0]);
                    self.line(format!("jmp .LB{id}_{}", e.target.0));
                }
                MachTerm::If {
                    taken, otherwise, ..
                } => {
                    self.line(format!(
                        "cmpl $0,{}\nje .LE{id}_{b}",
                        self.loc(plan.selector.unwrap())
                    ));
                    self.moves(&plan.edges[0]);
                    self.line(format!("jmp .LB{id}_{}\n.LE{id}_{b}:", taken.target.0));
                    self.moves(&plan.edges[1]);
                    self.line(format!("jmp .LB{id}_{}", otherwise.target.0));
                }
                MachTerm::Return(_) => self.line(format!("jmp .Lreturn{id}")),
                _ => panic!("unexpected fixture terminator"),
            }
        }
        self.line(format!(".Lempty{id}:\nmovq $0,fuel(%rip)\nmovl $1,%edi\ncall fixture_trap\nud2\n.Loob{id}:\nmovl $2,%edi\ncall fixture_trap\nud2"));
        self.line(format!(".Lreturn{id}:\nleaq -40(%rbp),%rsp\npopq %r15\npopq %r14\npopq %r13\npopq %r12\npopq %rbx\npopq %rbp\nret\n.section .rodata"));
        for (n, c) in self.constants.iter().enumerate() {
            writeln!(
                self.code,
                ".LC{id}_{n}:\n.byte {}",
                c.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
            )
            .unwrap();
        }
        self.code
    }
}
pub fn assembly(fs: &[MachFunc], plans: &[Plan]) -> String {
    let mut asm = String::new();
    for (id, (f, p)) in fs.iter().zip(plans).enumerate() {
        let frame = p
            .slots
            .iter()
            .map(|s| s.offset + s.size)
            .max()
            .unwrap_or(0)
            .div_ceil(16)
            * 16;
        let abi_slots = fcmp_regalloc_checker::abi_locations(
            f.target,
            f.signature().params.iter().copied(),
            false,
        )
        .iter()
        .filter(|l| matches!(l, Location::Stack(_)))
        .count();
        asm.push_str(
            &Function {
                id,
                plan: p,
                base: frame + 48,
                abi_slots,
                code: String::new(),
                constants: vec![],
            }
            .assemble(f),
        );
    }
    asm.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    asm
}
