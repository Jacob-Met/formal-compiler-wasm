//! Mixed integer/vector local pressure suites for validated Wasm modules.
#![forbid(unsafe_code)]
use fcmp_abi::{
    CompileError, FuncSig, SplitMix64,
    ValType::{I32, V128},
};
use fcmp_wat_encoder::{BlockType, Export, Numeric, Op, WasmModuleBuilder};
pub mod allocation;

#[derive(Clone, Copy, Debug)]
pub struct Suite {
    pub id: u8,
    pub scalars: usize,
    pub vectors: usize,
}
pub const SUITES: [Suite; 10] = [
    Suite {
        id: 41,
        scalars: 64,
        vectors: 24,
    },
    Suite {
        id: 42,
        scalars: 71,
        vectors: 27,
    },
    Suite {
        id: 43,
        scalars: 80,
        vectors: 25,
    },
    Suite {
        id: 44,
        scalars: 87,
        vectors: 32,
    },
    Suite {
        id: 45,
        scalars: 96,
        vectors: 29,
    },
    Suite {
        id: 46,
        scalars: 103,
        vectors: 35,
    },
    Suite {
        id: 47,
        scalars: 112,
        vectors: 31,
    },
    Suite {
        id: 48,
        scalars: 119,
        vectors: 38,
    },
    Suite {
        id: 49,
        scalars: 127,
        vectors: 33,
    },
    Suite {
        id: 50,
        scalars: 128,
        vectors: 40,
    },
];
fn integer_mix(id: u8, index: usize) -> Numeric {
    [
        Numeric::I32Add,
        Numeric::I32Xor,
        Numeric::I32Sub,
        Numeric::I32Mul,
    ][(id as usize + index) % 4]
}
impl Suite {
    pub fn encode(self, seed: u64) -> Result<Vec<u8>, CompileError> {
        if !SUITES
            .iter()
            .any(|s| (s.id, s.scalars, s.vectors) == (self.id, self.scalars, self.vectors))
        {
            return Err(CompileError::TranslationValidationFailure(
                "unknown pressure suite".into(),
            ));
        }
        let mut rng = SplitMix64::new(seed ^ u64::from(self.id));
        let mut builder = WasmModuleBuilder::new();
        builder.memory(1, Some(1))?;
        builder.export("memory", Export::Memory(0));
        let helper = builder.function(
            FuncSig::new(vec![I32], vec![I32]),
            &[],
            vec![
                Op::LocalGet(0),
                Op::I32Const(rng.next_u64() as i32 | 1),
                Op::Numeric(integer_mix(self.id, 1)),
            ],
        )?;
        // Incoming Wasm parameters are locals. Redefine a mixed subset before
        // the branch so the call-live set includes computed values as well.
        let first = 2u32;
        let vec_base = first + self.scalars as u32;
        let control = vec_base + self.vectors as u32;
        let mut params = vec![I32; self.scalars + 2];
        params.extend(vec![V128; self.vectors]);
        let mut body = Vec::new();
        for i in 0..4 {
            let a = first + i;
            body.extend([
                Op::LocalGet(a),
                Op::LocalGet(first + 4 + i),
                Op::Numeric(integer_mix(self.id, i as usize)),
                Op::LocalSet(a),
            ]);
        }
        for i in 0..4 {
            let a = vec_base + i;
            body.extend([
                Op::LocalGet(a),
                Op::LocalGet(vec_base + 4 + i),
                Op::I32x4Add,
                Op::LocalSet(a),
            ]);
        }
        body.push(Op::LocalGet(0));
        if self.id == 43 {
            body.extend([Op::I32Const(1), Op::Numeric(Numeric::I32Xor)]);
        }
        body.extend([
            Op::If(BlockType::Value(I32)),
            Op::LocalGet(first),
            Op::Call(helper),
        ]);
        if self.id == 42 {
            body.push(Op::Call(helper));
        }
        body.extend([
            Op::Else,
            Op::LocalGet(first),
            Op::I32Const(self.id as i32),
            Op::Numeric(Numeric::I32Xor),
        ]);
        if self.id == 44 {
            body.extend([
                Op::LocalGet(vec_base),
                Op::I32x4Extract(3),
                Op::Numeric(Numeric::I32Add),
            ]);
        }
        body.extend([Op::Call(helper), Op::End, Op::LocalSet(control)]);
        if self.id == 45 {
            body.extend([
                Op::LocalGet(1),
                Op::LocalGet(control),
                Op::I32Store {
                    align: 2,
                    offset: 2048,
                },
            ]);
        }
        if self.id == 46 {
            body.extend([
                Op::LocalGet(vec_base),
                Op::LocalGet(vec_base + 1),
                Op::I32x4Add,
                Op::LocalSet(vec_base),
            ]);
        }
        let mut order: Vec<_> = (0..self.scalars + self.vectors).collect();
        for n in (1..order.len()).rev() {
            order.swap(n, (rng.next_u64() % (n + 1) as u64) as usize);
        }
        for i in order {
            body.extend([Op::LocalGet(1), Op::LocalGet(first + i as u32)]);
            if i >= self.scalars {
                body.push(Op::I32x4Extract((i % 4) as u8));
            }
            let offset = if i < self.scalars {
                4 * i
            } else {
                4 * self.scalars + 16 * (i - self.scalars)
            };
            let offset = match self.id {
                48 => 2 * offset,                      // sparse writes preserve untouched gaps
                49 => 3 + offset,                      // byte-aligned scalars and vectors
                50 if i == self.scalars => offset - 4, // one observable scalar/vector overlap
                _ => offset,
            };
            body.push(Op::I32Store {
                align: if self.id == 49 { 0 } else { 2 },
                offset: offset as u32,
            });
        }
        body.push(Op::LocalGet(control));
        if self.id == 47 {
            body.extend([
                Op::LocalGet(1),
                Op::I32Load {
                    align: 2,
                    offset: 0,
                },
                Op::Numeric(Numeric::I32Sub),
            ]);
        }
        let f = builder.function(FuncSig::new(params, vec![I32]), &[I32], body)?;
        builder.export("run", Export::Function(f));
        let mut bytes = builder.encode()?;
        widen_stores(&mut bytes, self.vectors)?;
        Ok(bytes)
    }
}

// The workspace WAT encoder exposes extract_lane and i32.store, but not
// v128.store. Rewrite those generated pairs on decoded instruction boundaries.
// Two NOPs preserve section/body sizes, and are charged normally by both VMs.
fn widen_stores(bytes: &mut [u8], expected: usize) -> Result<(), CompileError> {
    let fail = || {
        CompileError::TranslationValidationFailure("invalid generated vector-store marker".into())
    };
    let module = fcmp_module_sections::parse_module(bytes)?;
    let body = module.bodies().get(1).ok_or_else(fail)?;
    // One group of one i32 local; the ABI arguments reside in the signature.
    if !body.starts_with(&[1, 1, 0x7f]) {
        return Err(fail());
    }
    let mut at = body.as_ptr() as usize - bytes.as_ptr() as usize + 3;
    let end = at + body.len() - 3;
    let mut seen = 0;
    while at < end {
        if bytes[at] != 0xfd {
            at += fcmp_instr_scalar::decode_one(&bytes[at..end])?.1;
            continue;
        }
        let (op, n) = fcmp_instr_simd128::decode(&bytes[at..end])?;
        if op.mnemonic() == "i32x4.extract_lane" && bytes.get(at + n) == Some(&0x36) {
            if n != 3 || bytes.get(at + 3) != Some(&0x36) {
                return Err(fail());
            }
            bytes[at..at + 4].copy_from_slice(&[0x01, 0x01, 0xfd, 0x0b]);
            at += 2 + fcmp_instr_simd128::decode(&bytes[at + 2..end])?.1;
            seen += 1;
        } else {
            at += n;
        }
    }
    if seen != expected {
        return Err(fail());
    }
    Ok(())
}
