use super::{Conversion, Leaf};

fn charge(s: &mut String, ticks: u64) {
    if ticks != 0 {
        s.push_str(&format!("  mov r11, {ticks}\n  cmp qword ptr [r8], r11\n  jb @fuel\n  sub qword ptr [r8], r11\n"));
    }
}
fn cmp_magnitude(s: &mut String, bound: u64) {
    s.push_str(&format!("  movabs r10, {bound:#x}\n  cmp r9,r10\n"));
}
fn signed(s: &mut String, c: Conversion, kind: &str, raw: &str) {
    let dst = if c.wide { "rax" } else { "eax" };
    let sentinel = 1u64 << (c.width() - 1);
    s.push_str(&format!("  cvtt{kind}2si {dst},xmm0\n"));
    if c.wide {
        s.push_str(&format!("  movabs r10,{sentinel:#x}\n  cmp rax,r10\n"));
    } else {
        s.push_str("  cmp eax,0x80000000\n");
    }
    // CVTT returns MIN both on invalid input and on legitimate negative
    // values that truncate to MIN. Distinguish them using exact IEEE bits.
    s.push_str(&format!(
        "  jne @result\n  test {raw},{raw}\n  jns @high\n  btr r9,{}\n",
        c.sign()
    ));
    cmp_magnitude(s, c.negative_limit());
    s.push_str("  jb @result\n");
    if c.saturate {
        cmp_magnitude(s, c.infinity());
        s.push_str("  ja @zero\n  jmp @result\n");
    } else {
        s.push_str("  jmp @trap\n");
    }
}
fn unsigned(s: &mut String, c: Conversion, kind: &str, raw: &str) {
    s.push_str(&format!("  test {raw},{raw}\n  jns @positive\n"));
    if c.saturate {
        s.push_str("  jmp @zero\n");
    } else {
        s.push_str(&format!("  btr r9,{}\n", c.sign()));
        cmp_magnitude(s, c.negative_limit());
        s.push_str("  jb @zero\n  jmp @trap\n");
    }
    s.push_str("@positive:\n");
    cmp_magnitude(s, c.positive_limit());
    s.push_str("  jae @high\n");
    if c.wide {
        // SSE2 has no unsigned CVTT to 64 bits. Subtraction is exact for
        // 2^63 <= x < 2^64, then restore the high integer bit.
        cmp_magnitude(s, c.power(63));
        s.push_str("  jb @ordinary\n");
        s.push_str(if c.f64_input {
            "  movq xmm1,r10\n"
        } else {
            "  movd xmm1,r10d\n"
        });
        s.push_str(&format!("  sub{kind} xmm0,xmm1\n  cvtt{kind}2si rax,xmm0\n  bts rax,63\n  jmp @result\n@ordinary:\n"));
    }
    s.push_str(&format!("  cvtt{kind}2si rax,xmm0\n  jmp @result\n"));
}
impl Leaf {
    /// GNU assembler, System V AMD64 argument slots and masked SSE exceptions.
    pub fn emit_x64(&self) -> String {
        let c = self.conversion;
        let name = format!("fcmp_fn_{}", self.function_index);
        let mut s = format!(
            ".intel_syntax noprefix\n.text\n.globl {name}\n.type {name},@function\n{name}:\n"
        );
        // Replace only local-label marker tokens, leaving GAS's type directives intact.
        let first = s.len();
        charge(&mut s, self.through_conversion);
        let (kind, raw) = if c.f64_input {
            s.push_str("  mov r9,qword ptr [rdi]\n  movq xmm0,r9\n");
            ("sd", "r9")
        } else {
            s.push_str("  mov r9d,dword ptr [rdi]\n  movd xmm0,r9d\n");
            ("ss", "r9d")
        };
        if c.signed {
            signed(&mut s, c, kind, raw);
        } else {
            unsigned(&mut s, c, kind, raw);
        }
        s.push_str("@high:\n");
        if c.saturate {
            cmp_magnitude(&mut s, c.infinity());
            s.push_str(&format!(
                "  ja @zero\n  movabs rax,{:#x}\n  jmp @result\n",
                c.maximum()
            ));
        } else {
            s.push_str("  jmp @trap\n");
        }
        s.push_str("@zero:\n  xor eax,eax\n@result:\n");
        charge(&mut s, self.after_conversion);
        s.push_str("  mov qword ptr [rsi],rax\n  xor eax,eax\n  ret\n@trap:\n  mov eax,2\n  ret\n@fuel:\n  mov qword ptr [r8],0\n  mov eax,5\n  ret\n");
        let local = s[first..].replace('@', &format!(".L{name}_"));
        s.truncate(first);
        s.push_str(&local);
        s.push_str(&format!(
            ".size {name},.-{name}\n.section .note.GNU-stack,\"\",@progbits\n"
        ));
        s
    }
}
