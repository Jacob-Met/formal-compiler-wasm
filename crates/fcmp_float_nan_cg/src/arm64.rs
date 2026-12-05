use super::{Leaf, Result};
use fcmp_isel_arm64_alu::{select, Code, Op, Width};

#[derive(Clone, Copy)]
enum Label {
    Negative,
    Convert,
    Trap,
    Fuel,
}
#[derive(Default)]
struct Emitter {
    words: Vec<u32>,
    targets: [usize; 4],
    jumps: Vec<(usize, Label)>,
}
impl Emitter {
    fn mark(&mut self, l: Label) {
        self.targets[l as usize] = self.words.len();
    }
    fn branch(&mut self, cond: u32, l: Label) {
        self.jumps.push((self.words.len(), l));
        self.words.push(0x54000000 | cond);
    }
    fn constant9(&mut self, v: u64) -> Result<()> {
        self.words
            .extend(select(Op::Const(v), Width::I64, 9, 0, 0, 0)?);
        Ok(())
    }
    fn charge(&mut self, v: u64) -> Result<()> {
        if v != 0 {
            self.constant9(v)?;
            self.words.push(0xeb090210); // subs x16,x16,x9
            self.branch(3, Label::Fuel); // lo
        }
        Ok(())
    }
    fn compare(&mut self, v: u64) -> Result<()> {
        self.constant9(v)?;
        self.words.push(0xeb09001f); // cmp x0,x9
        Ok(())
    }
    fn finish(mut self) -> Vec<u32> {
        for (at, l) in self.jumps {
            let offset = self.targets[l as usize] as i32 - at as i32;
            self.words[at] |= ((offset as u32) & 0x7ffff) << 5;
        }
        self.words
    }
}
impl Leaf {
    /// Native A64 words. X0 contains the argument's IEEE bits; S0/D0 and X9
    /// are caller-saved scratch. FCVTZ[S/U] supplies saturating conversion,
    /// including signed and unsigned NaN-to-zero under masked FP exceptions.
    pub fn emit_arm64(&self) -> Result<Code> {
        let c = self.conversion;
        let mut e = Emitter::default();
        e.charge(self.through_conversion)?;
        if c.f64_input {
            e.words.push(0x9e670000);
        }
        // fmov d0,x0
        else {
            e.words.push(0x2a0003e0); // mov w0,w0: discard unused upper bits
            e.words.push(0x1e270000); // fmov s0,w0
        }
        if !c.saturate {
            e.words
                .push(if c.f64_input { 0xf100001f } else { 0x7100001f }); // cmp x0/w0,#0
            e.branch(4, Label::Negative); // mi
            e.compare(c.positive_limit())?;
            e.branch(2, Label::Trap); // hs
            e.branch(14, Label::Convert); // al
            e.mark(Label::Negative);
            e.words.push(0xd3400000 | ((c.sign() - 1) << 10)); // ubfx x0,x0,#0,#sign
            e.compare(c.negative_limit())?;
            e.branch(2, Label::Trap);
        }
        e.mark(Label::Convert);
        e.words.push(
            0x1e380000
                | ((c.wide as u32) << 31)
                | ((c.f64_input as u32) << 22)
                | ((!c.signed as u32) << 16),
        );
        e.charge(self.after_conversion)?;
        e.words.extend([0x52800001, 0xd65f03c0]); // mov w1,#0; ret
        e.mark(Label::Trap);
        e.words.extend([0x52800041, 0xd65f03c0]);
        e.mark(Label::Fuel);
        e.words.extend([0xaa1f03f0, 0x52800061, 0xd65f03c0]);
        Ok(Code {
            words: e.finish(),
            inputs: 1,
            result_type: c.output(),
        })
    }
}
