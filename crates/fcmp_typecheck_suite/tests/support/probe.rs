use crate::binary::{sint, uint};
use crate::{bad, Family, Result};

pub(crate) struct Probe {
    pub bytes: Vec<u8>,
    pub mark: usize,
    pub invalid: u8,
}
struct Code {
    bytes: Vec<u8>,
    edit: Option<(usize, u8)>,
}
impl Code {
    fn ops(&mut self, data: &[u8]) {
        self.bytes.extend_from_slice(data);
    }
    fn i32(&mut self, n: i32) {
        self.bytes.push(0x41);
        sint(&mut self.bytes, n as i64);
    }
    fn i64(&mut self, n: i64) {
        self.bytes.push(0x42);
        sint(&mut self.bytes, n);
    }
    fn mark(&mut self, valid: u8, invalid: u8) {
        self.edit = Some((self.bytes.len(), invalid));
        self.bytes.push(valid);
    }
    fn finish(self) -> Result<Probe> {
        let (mark, invalid) = self.edit.ok_or_else(|| bad("missing type mutation"))?;
        Ok(Probe {
            bytes: self.bytes,
            mark,
            invalid,
        })
    }
}
pub(crate) struct Inputs {
    pub x: i32,
    pub y: i32,
    pub wide: i64,
    pub condition: i32,
    pub iterations: i32,
    pub bytes: [u8; 32],
    pub lane: usize,
    pub alignment: u8,
    pub start: usize,
    pub offset: u32,
}
pub(crate) fn build(family: Family, a: &Inputs, swap: u32, identity: u32) -> Result<Probe> {
    let mut c = Code {
        bytes: vec![],
        edit: None,
    };
    let swap = u8::try_from(swap).map_err(|_| bad("type index exceeds compact blocktype"))?;
    let ident = u8::try_from(identity).map_err(|_| bad("type index exceeds compact blocktype"))?;
    match family {
        Family::Unreachable => {
            // At dead height, one bottom operand is allowed; a concrete operand above
            // that height must still be i32. i64.const has identical immediate width.
            c.ops(&[0x00]);
            c.mark(0x41, 0x42);
            sint(&mut c.bytes, a.x as i64);
            c.ops(&[0x6a, 0x1a]);
            c.i32(a.y);
            c.finish()
        }
        Family::MultiIf => {
            c.i32(a.x);
            c.i64(a.wide);
            c.i32(a.condition);
            c.ops(&[0x04, swap, 0x1a, 0x1a, 0x10, 0]);
            c.i64(a.wide);
            c.i32(a.x);
            c.ops(&[0x05, 0x1a, 0x1a]);
            c.mark(0x42, 0x41);
            sint(&mut c.bytes, a.y as i64);
            c.i32(a.y);
            c.ops(&[0x0b, 0x21, 0, 0x1a, 0x20, 0]);
            c.finish()
        }
        Family::MultiLoop => {
            c.i32(a.iterations);
            c.ops(&[0x21, 0]);
            c.i32(a.x);
            c.i64(a.wide);
            c.ops(&[0x03, swap, 0x1a, 0x1a, 0x10, 0, 0x20, 0]);
            c.i32(1);
            c.ops(&[0x6b, 0x21, 0]);
            c.i32(a.x);
            c.mark(0x42, 0x41);
            sint(&mut c.bytes, a.y as i64);
            // Loop target labels take INPUTS. A false br_if restores those operands.
            c.ops(&[0x20, 0, 0x0d, 0, 0x1a, 0x1a]);
            c.i64(a.wide);
            c.i32(a.y);
            c.ops(&[0x0b, 0x21, 0, 0x1a, 0x20, 0]);
            c.finish()
        }
        Family::ReferenceSelect => {
            // The funcref local defaults to null. Untyped select disallows reference
            // operands; typed select requires both operands to match its annotation.
            c.ops(&[0x20, 1, 0x20, 1]);
            c.i32(a.condition);
            c.ops(&[0x1c, 1]);
            c.mark(0x70, 0x6f);
            c.ops(&[0xd1]);
            c.i32(a.x);
            c.ops(&[0x6a]);
            c.finish()
        }
        Family::NumericSelect => {
            // 0x70 encodes both signed -16 and funcref, so one opcode change turns
            // a valid numeric operand into an invalid reference on untyped select.
            c.mark(0x41, 0xd0);
            c.ops(&[0x70]);
            c.i32(a.y);
            c.i32(a.condition);
            c.ops(&[0x1b]);
            c.finish()
        }
        Family::Memory | Family::BoundsTrap => {
            let address = if family == Family::BoundsTrap {
                65535
            } else {
                16 + a.start as i32
            };
            c.i32(address);
            c.ops(&[0x28]);
            c.mark(a.alignment, 3);
            uint(&mut c.bytes, a.offset);
            c.finish()
        }
        Family::VectorLane => {
            c.ops(&[0xfd, 12]);
            c.ops(&a.bytes[..16]);
            c.ops(&[0xfd, 27]);
            c.mark(a.lane as u8, 4 + a.lane as u8);
            c.finish()
        }
        Family::BranchTable => {
            c.ops(&[0x02, 0x40, 0x02, 0x7f, 0x02, 0x7f]);
            c.i32(a.x);
            c.i32(a.condition);
            c.ops(&[0x0e, 1, 0]);
            c.mark(1, 2);
            c.ops(&[0x0b]);
            c.i32(a.y);
            c.ops(&[0x6a, 0x0b, 0x21, 0, 0x0b, 0x20, 0]);
            c.finish()
        }
        Family::ImplicitElse => {
            c.i32(a.x);
            c.i32(a.condition);
            c.ops(&[0x04]);
            c.mark(ident, 0x7e);
            c.i32(a.y);
            c.ops(&[0x6a, 0x0b]);
            c.finish()
        }
        Family::BranchFloor => {
            c.ops(&[0x02, 0x7f]);
            c.i32(a.x);
            c.ops(&[0x0c, 0]);
            c.i64(a.wide);
            c.mark(0x1a, 0x01);
            c.ops(&[0x0b]);
            c.finish()
        }
    }
}
