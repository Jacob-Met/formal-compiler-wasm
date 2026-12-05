use crate::*;
use fcmp_abi::fnv1a64;
use ValType::I32;
const PAGE: usize = 65536;
pub(super) fn suite(id: u16, rng: &mut SplitMix64) -> Result<SpecSuite> {
    let which = usize::from((id - 41) % 4);
    let offset = [0u32, 1, 3, 7][which];
    let align = [2, 0, 1, 2][which];
    let store = id >= 45;
    let mut b = WasmModuleBuilder::new();
    b.memory(1, Some(1))?;
    let mut original = vec![0u8; PAGE];
    for word in original[17..49].chunks_exact_mut(8) {
        word.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    b.data(17, original[17..49].to_vec());
    b.export("memory", Export::Memory(0));
    let mut body = vec![];
    if store {
        body.extend([
            Op::LocalGet(0),
            Op::LocalGet(1),
            Op::I32Store { align, offset },
            Op::LocalGet(2),
        ]);
    } else {
        body.push(Op::LocalGet(0));
    }
    body.push(Op::I32Load { align, offset });
    let f = b.function(
        FuncSig::new(vec![I32; if store { 3 } else { 1 }], vec![I32]),
        &[],
        body,
    )?;
    b.export("run", Export::Function(f));
    let range = |a: u32| {
        let p = u64::from(a) + u64::from(offset);
        if p + 4 <= PAGE as u64 {
            Some(p as usize..p as usize + 4)
        } else {
            None
        }
    };
    let mut out = vec![];
    let last = (PAGE as u32) - 4 - offset;
    for addr in [0, 17, 18, 27, last, last + 1, u32::MAX] {
        let value = rng.next_u64() as u32;
        let reads = [addr, 17, last + 1];
        for &read in if store {
            &reads[..]
        } else {
            std::slice::from_ref(&addr)
        } {
            for fuel in 0..=if store { 7 } else { 4 } {
                let mut mem = original.clone();
                let args = if store {
                    vec![WasmVal::I32(addr), WasmVal::I32(value), WasmVal::I32(read)]
                } else {
                    vec![WasmVal::I32(addr)]
                };
                let (cost, answer) = if store && fuel >= 3 && range(addr).is_none() {
                    (3, Err(TrapReason::OutOfBoundsMemoryAccess))
                } else {
                    if store && fuel >= 3 {
                        if let Some(dest) = range(addr) {
                            mem[dest].copy_from_slice(&value.to_le_bytes());
                        }
                    }
                    match range(read) {
                        Some(src) => {
                            let word = u32::from_le_bytes(
                                mem[src].try_into().map_err(|_| invalid("i32 load width"))?,
                            );
                            (if store { 6 } else { 3 }, Ok(vec![WasmVal::I32(word)]))
                        }
                        None => (
                            if store { 5 } else { 2 },
                            Err(TrapReason::OutOfBoundsMemoryAccess),
                        ),
                    }
                };
                out.push(assertion(
                    args,
                    fuel,
                    result(fuel, cost, answer),
                    fnv1a64(&mem),
                ));
            }
        }
    }
    Ok((b.encode()?, out))
}
