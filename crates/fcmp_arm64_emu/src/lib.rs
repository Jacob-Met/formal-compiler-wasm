//! Bounded user-mode execution of little-endian A64 compiler output.
#![forbid(unsafe_code)]
mod allocated;
mod ls;
mod memory;
mod scalar;
pub use allocated::transfer_words;
mod bridge;
mod vector;
pub use bridge::*;
use fcmp_abi::CompileError;
use fcmp_interp_mem::LinearMemory;
use memory::Memory;
pub use memory::{Image, RETURN, STACK, TEXT, VM};

pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn sx(value: u64, bits: u32) -> i64 {
    ((value << (64 - bits)) as i64) >> (64 - bits)
}
fn mask(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}
pub struct Machine<'a> {
    pub x: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub nzcv: u8,
    pub v: [u128; 32],
    pub fpcr: u64,
    pub fpsr: u64,
    mem: Memory<'a>,
}
impl<'a> Machine<'a> {
    pub fn new(image: Image, linear: &'a mut LinearMemory, stack: usize) -> Result<Self> {
        let pc = image.entry;
        let mem = Memory::new(image, linear, stack)?;
        let mut x = [0; 31];
        x[30] = RETURN;
        Ok(Self {
            x,
            sp: STACK + stack as u64,
            pc,
            nzcv: 0,
            v: [0; 32],
            fpcr: 0,
            fpsr: 0,
            mem,
        })
    }
    pub fn read(&self, address: u64, out: &mut [u8]) -> Result<()> {
        self.mem.read(address, out)
    }
    pub fn write(&mut self, address: u64, data: &[u8]) -> Result<()> {
        self.mem.write(address, data)
    }
    pub fn linear_hash(&self) -> u64 {
        self.mem.linear.fnv1a64()
    }
    fn reg(&self, i: usize, sp: bool) -> u64 {
        if i < 31 {
            self.x[i]
        } else if sp {
            self.sp
        } else {
            0
        }
    }
    fn put(&mut self, i: usize, v: u64, bits: u32, sp: bool) {
        let v = v & mask(bits);
        if i < 31 {
            self.x[i] = v
        } else if sp {
            self.sp = v
        }
    }
    fn flags(&mut self, a: u64, b: u64, r: u64, w: u32, sub: bool) {
        let sign = 1u64 << (w - 1);
        let c = if sub {
            a >= b
        } else {
            (a as u128 + b as u128) > mask(w) as u128
        };
        let over = (if sub { a ^ b } else { !(a ^ b) }) & (a ^ r) & sign != 0;
        self.nzcv =
            ((r & sign != 0) as u8) << 3 | ((r == 0) as u8) << 2 | (c as u8) << 1 | over as u8;
    }
    fn cond(&self, c: u32) -> bool {
        let (n, z, carry, v) = (
            self.nzcv & 8 != 0,
            self.nzcv & 4 != 0,
            self.nzcv & 2 != 0,
            self.nzcv & 1 != 0,
        );
        let val = match c >> 1 {
            0 => z,
            1 => carry,
            2 => n,
            3 => v,
            4 => carry && !z,
            5 => n == v,
            6 => !z && n == v,
            _ => return true,
        };
        val ^ (c & 1 != 0)
    }
    /// A machine-step limit is independent of the Wasm fuel counter encoded by the guest.
    pub fn run(&mut self, limit: u64) -> Result<u64> {
        for n in 0..limit {
            if self.step()? {
                return Ok(n + 1);
            }
        }
        Err(bad("machine step budget exhausted"))
    }
    pub fn step(&mut self) -> Result<bool> {
        let ins = self.mem.fetch(self.pc)?;
        let old = self.pc;
        let next = old.wrapping_add(4);
        let d = (ins & 31) as usize;
        let n = ((ins >> 5) & 31) as usize;
        let mut target = next;
        match ins {
            _ if ins & 0xfffffc1f == 0xd65f0000
                || ins & 0xfffffc1f == 0xd61f0000
                || ins & 0xfffffc1f == 0xd63f0000 =>
            {
                let to = self.reg(n, false);
                if to == RETURN && ins & 0xfffffc1f == 0xd65f0000 {
                    self.pc = to;
                    return Ok(true);
                }
                self.mem.fetch(to)?;
                target = to;
                if ins & 0xfffffc1f == 0xd63f0000 {
                    self.x[30] = next;
                }
            }
            _ if ins & 0x7c000000 == 0x14000000 => {
                target = old.wrapping_add_signed(sx(u64::from(ins & 0x3ffffff) << 2, 28));
                self.mem.fetch(target)?;
                if ins >> 31 != 0 {
                    self.x[30] = next;
                }
            }
            _ if ins & 0xff000010 == 0x54000000 => {
                if self.cond(ins & 15) {
                    target = old.wrapping_add_signed(sx(u64::from((ins >> 5) & 0x7ffff) << 2, 21));
                }
            }
            _ if ins & 0x7e000000 == 0x34000000 => {
                let v = self.reg(d, false) & mask(if ins >> 31 != 0 { 64 } else { 32 });
                if (v != 0) == (ins & (1 << 24) != 0) {
                    target = old.wrapping_add_signed(sx(u64::from((ins >> 5) & 0x7ffff) << 2, 21));
                }
            }
            _ if ins & 0x7e000000 == 0x36000000 => {
                let bit = ((ins >> 26) & 32) | ((ins >> 19) & 31);
                if ((self.reg(d, false) >> bit) & 1 != 0) == (ins & (1 << 24) != 0) {
                    target = old.wrapping_add_signed(sx(u64::from((ins >> 5) & 0x3fff) << 2, 16));
                }
            }
            0xd503201f | 0xd5033fdf => {}
            _ if ins & 0xffffffe0 == 0xd53b4400 || ins & 0xffffffe0 == 0xd53b4420 => {
                self.put(
                    d,
                    if ins & 32 == 0 { self.fpcr } else { self.fpsr },
                    64,
                    false,
                );
            }
            _ if ins & 0xffffffe0 == 0xd51b4400 || ins & 0xffffffe0 == 0xd51b4420 => {
                if ins & 32 == 0 {
                    self.fpcr = self.reg(d, false)
                } else {
                    self.fpsr = self.reg(d, false);
                }
            }
            _ => {
                if !self.scalar(ins)? && !self.vector(ins)? {
                    return Err(bad(&format!("unsupported A64 word {ins:08x} at {old:x}")));
                }
            }
        }
        self.pc = target;
        Ok(false)
    }
}
