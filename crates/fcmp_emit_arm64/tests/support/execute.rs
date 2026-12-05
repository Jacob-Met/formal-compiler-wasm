use fcmp_disasm_verify::{Bank, Decoded, Operand, Register};
struct State {
    g: [u64; 32],
    v: [u128; 32],
    mem: [Vec<u8>; 4],
    fpcr: u64,
    fpsr: u64,
    cmp: std::cmp::Ordering,
}
impl State {
    fn reg(&self, r: Register) -> u128 {
        match r.bank {
            Bank::Gpr => u128::from(self.g[r.number as usize] & (u64::MAX >> (64 - r.bits))),
            Bank::Vector => self.v[r.number as usize] & (u128::MAX >> (128 - r.bits)),
            Bank::Zero => 0,
            _ => panic!("register {r:?}"),
        }
    }
    fn read(&self, o: &Operand) -> u128 {
        match o {
            Operand::Register(r) => self.reg(*r),
            Operand::Immediate(n) => *n as u128,
            Operand::System("fpcr") => self.fpcr.into(),
            Operand::System("fpsr") => self.fpsr.into(),
            Operand::Lane(r, n) => {
                (self.reg(*r) >> (u16::from(*n) * r.element_bits))
                    & (u128::MAX >> (128 - r.element_bits))
            }
            Operand::Memory(m) => {
                let (b, offset, count) = self.loc(m);
                let mut raw = [0; 16];
                raw[..count].copy_from_slice(&self.mem[b][offset..offset + count]);
                u128::from_le_bytes(raw)
            }
            _ => panic!("read {o:?}"),
        }
    }
    fn loc(&self, m: &fcmp_disasm_verify::Memory) -> (usize, usize, usize) {
        let a = (self.reg(m.base.unwrap()) as u64)
            .checked_add_signed(m.displacement)
            .unwrap()
            + m.index.map_or(0, |i| self.reg(i) as u64) * u64::from(m.scale);
        let section = (a >> 32) as usize;
        let p = (a as u32) as usize;
        let n = usize::from(m.bits / 8);
        assert!((1..=4).contains(&section));
        assert!(
            p + n <= self.mem[section - 1].len(),
            "memory access beyond ABI buffer"
        );
        (section - 1, p, n)
    }
    fn write(&mut self, o: &Operand, val: u128) {
        match o {
            Operand::Register(r) => match r.bank {
                Bank::Gpr => self.g[r.number as usize] = val as u64 & (u64::MAX >> (64 - r.bits)),
                Bank::Vector => self.v[r.number as usize] = val & (u128::MAX >> (128 - r.bits)),
                Bank::Zero => (),
                _ => panic!("invalid write register"),
            },
            Operand::Memory(m) => {
                let (b, p, n) = self.loc(m);
                self.mem[b][p..p + n].copy_from_slice(&val.to_le_bytes()[..n])
            }
            Operand::System("fpcr") => self.fpcr = val as u64,
            Operand::System("fpsr") => self.fpsr = val as u64,
            _ => panic!("write {o:?}"),
        }
    }
}
pub fn run(ds: &[Decoded], frame: &[[u8; 16]], fuel: u64) -> (u32, u64, [u8; 16], Vec<u8>) {
    let baseline = std::array::from_fn(|i| 0xfabc_0000_1230_0010 + i as u64);
    let mut m = State {
        g: baseline,
        v: [0; 32],
        mem: [
            frame.iter().flatten().copied().collect(),
            vec![0; 65536],
            fuel.to_le_bytes().to_vec(),
            vec![0; 16],
        ],
        fpcr: 0x400000,
        fpsr: 0x8000000,
        cmp: std::cmp::Ordering::Equal,
    };
    m.g[..5].copy_from_slice(&[1 << 32, 2 << 32, 65536, 3 << 32, 4 << 32]);
    let mut pc = 0;
    for _ in 0..ds.len() * 2 {
        let i = &ds[pc].instruction;
        let o = &i.operands;
        let mut branch = None;
        match i.opcode {
            "mrs" | "msr" | "ldr" | "umov" => m.write(&o[0], m.read(&o[1])),
            "str" => m.write(&o[1], m.read(&o[0])),
            "movz" | "movk" => {
                let Operand::Shift("lsl", n) = o[2] else {
                    panic!()
                };
                let old = if i.opcode == "movk" { m.read(&o[0]) } else { 0 };
                m.write(&o[0], (old & !(0xffff << n)) | (m.read(&o[1]) << n))
            }
            "eor" => m.write(&o[0], m.read(&o[1]) ^ m.read(&o[2])),
            "add" | "sub" | "subs" => {
                let a = m.read(&o[1]) as u64;
                let b = m.read(&o[2]) as u64;
                if i.opcode == "subs" {
                    m.cmp = a.cmp(&b)
                }
                m.write(
                    &o[0],
                    u128::from(if i.opcode == "add" {
                        a.wrapping_add(b)
                    } else {
                        a.wrapping_sub(b)
                    }),
                )
            }
            "cbz" | "cbnz" => {
                if (m.read(&o[0]) == 0) == (i.opcode == "cbz") {
                    branch = Some(&o[1])
                }
            }
            "b.cond" => {
                let yes = match o[0] {
                    Operand::Condition(3) => m.cmp.is_lt(),
                    Operand::Condition(8) => m.cmp.is_gt(),
                    _ => panic!("condition"),
                };
                if yes {
                    branch = Some(&o[1])
                }
            }
            "b" => branch = Some(&o[0]),
            "isb" => {}
            "ret" => {
                assert_eq!(m.g[1..5], [2 << 32, 65536, 3 << 32, 4 << 32]);
                assert_eq!(m.g[16..], baseline[16..]);
                assert_eq!((m.fpcr, m.fpsr), (0x400000, 0x8000000));
                let [_, linear, left, result] = m.mem;
                return (
                    m.g[0] as u32,
                    u64::from_le_bytes(left.try_into().unwrap()),
                    result.try_into().unwrap(),
                    linear,
                );
            }
            _ => panic!("unexpected instruction {i:?}"),
        }
        pc = if let Some(Operand::Relative(delta)) = branch {
            assert_eq!(delta % 4, 0);
            pc.checked_add_signed((delta / 4) as isize).unwrap()
        } else {
            pc + 1
        };
    }
    panic!("instruction limit")
}
