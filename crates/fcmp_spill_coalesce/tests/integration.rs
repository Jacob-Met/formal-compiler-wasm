mod common;
use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_mach_ir::{from_wasm, MachTerm, Opcode, Role};
use fcmp_regalloc_checker as check;
use fcmp_shadow_vm::{Limits, Module, Vm};
use fcmp_spill_coalesce::*;
use std::collections::BTreeMap;
const ISAS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];

#[test]
fn composed_physical_checker_covers_calls_phi_and_mixed_widths() {
    let bytes = common::wasm();
    for target in ISAS {
        let fs = from_wasm(&bytes, target).unwrap();
        let ids: Vec<Vec<_>> = fs
            .iter()
            .map(|f| f.types.keys().copied().collect())
            .collect();
        let frames = pack_module(&bytes, target, &ids).unwrap();
        let mut plans = vec![];
        for (i, (f, frame)) in fs.iter().zip(&frames).enumerate() {
            let naive = f
                .types
                .values()
                .map(|&t| if t == ValType::V128 { 16 } else { 8 })
                .sum::<u32>()
                + frame.abi_bytes;
            for (v, id) in &frame.homes {
                let s = frame.slots[id.0];
                assert_eq!(s.offset % s.size, 0);
                assert!(s.offset >= frame.abi_bytes);
                assert_eq!(s.size, if f.types[v] == ValType::V128 { 16 } else { 8 });
            }
            assert!(frame.frame_bytes % 16 == 0);
            if i == 1 || i == 3 {
                assert!(frame.used_bytes < naive);
            }
            println!(
                "{target:?} f{i} unique {naive} packed {} aligned {} optimal {}",
                frame.used_bytes, frame.frame_bytes, frame.optimal
            );
            plans.push(common::plan(f, frame));
        }
        let cert = check::verify_module(&bytes, target, &plans).unwrap();
        assert!(cert[3].reachable_blocks >= 4);
        let prefix = if target == ISAS[0] { 48 } else { 16 };
        assert_eq!(frames[0].abi_bytes, prefix);
        assert_eq!(frames[2].abi_bytes, prefix);
        let args: Vec<_> = fs[1].arguments().collect();
        let a = frames[1].homes[&args[0]].0;
        let b = frames[1].homes[&args[1]].0;
        let mut mutant = plans[1].clone();
        mutant.slots[b].offset = mutant.slots[a].offset;
        assert!(
            check::verify(&fs[1], &mutant).is_err(),
            "live spill collision"
        );
        let mut bad = ids.clone();
        let duplicate = bad[0][0];
        bad[0].push(duplicate);
        assert!(pack_module(&bytes, target, &bad).is_err());
        assert!(pack_module(&bytes[..7], target, &ids).is_err());
        let invalid = [
            0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0, 10, 6, 1, 4, 0, 66, 1,
            11,
        ];
        assert!(pack_module(&invalid, target, &[vec![]]).is_err());
    }
}
struct Physical {
    reg: BTreeMap<PReg, u32>,
    stack: Vec<u8>,
}
impl Physical {
    fn get(&self, p: &check::Plan, l: Location) -> u32 {
        match l {
            Location::Reg(r) => self.reg[&r],
            Location::Stack(s) => {
                let off = p.slots[s.0].offset as usize;
                u32::from_le_bytes(self.stack[off..off + 4].try_into().unwrap())
            }
        }
    }
    fn set(&mut self, p: &check::Plan, l: Location, x: u32) {
        match l {
            Location::Reg(r) => {
                self.reg.insert(r, x);
            }
            Location::Stack(s) => {
                let off = p.slots[s.0].offset as usize;
                self.stack[off..off + 4].copy_from_slice(&x.to_le_bytes());
            }
        }
    }
    fn edits(&mut self, p: &check::Plan, ms: &[check::Copy]) {
        for m in ms {
            assert_eq!(m.ty, ValType::I32);
            let x = self.get(p, m.from);
            self.set(p, m.to, x);
        }
    }
}
// Execute the actual physical instruction sequence and memory byte effects for
// the exported arithmetic fixture. SSA names occur only in the prior checker.
fn calc(
    f: &MachFunc,
    p: &check::Plan,
    args: [u32; 3],
    mem: &mut [u8],
    mut fuel: u64,
) -> ExecutionOutcome {
    let mut s = Physical {
        reg: BTreeMap::new(),
        stack: vec![
            0xab;
            p.slots
                .iter()
                .map(|x| (x.offset + x.size) as usize)
                .max()
                .unwrap_or(0)
        ],
    };
    for (x, l) in args
        .into_iter()
        .zip(check::abi_locations(f.target, [ValType::I32; 3], false))
    {
        s.set(p, l, x);
    }
    for &l in &p.zero_locals {
        s.set(p, l, 0);
    }
    s.edits(p, &p.prologue);
    let mut b = f.entry.0;
    loop {
        let block = &f.blocks[b];
        let allocated = &p.blocks[b];
        for (mi, step) in block.insts.iter().zip(&allocated.steps) {
            s.edits(p, &step.before);
            if fuel == 0 {
                return ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel: 0,
                };
            }
            fuel -= 1;
            let input: Vec<_> = mi
                .operands
                .iter()
                .zip(&step.operands)
                .filter(|(o, _)| o.role == Role::Use)
                .map(|(_, &l)| s.get(p, l))
                .collect();
            let value = match mi.operation.and_then(|i| f.opcode(i)) {
                None => None,
                Some(Opcode::Scalar(ins)) => match ins.opcode {
                    0x6a => Some(input[0].wrapping_add(input[1])),
                    0x6c => Some(input[0].wrapping_mul(input[1])),
                    op @ (0x36 | 0x28) => {
                        let off = input[0] as usize;
                        let Some(word) = mem.get_mut(off..off + 4) else {
                            return ExecutionOutcome::Trapped {
                                reason: TrapReason::OutOfBoundsMemoryAccess,
                                remaining_fuel: fuel,
                            };
                        };
                        if op == 0x36 {
                            word.copy_from_slice(&input[1].to_le_bytes());
                            None
                        } else {
                            Some(u32::from_le_bytes(word.try_into().unwrap()))
                        }
                    }
                    _ => panic!("unexpected fixture opcode {ins:?}"),
                },
                _ => panic!("unexpected SIMD"),
            };
            for (o, &l) in mi.operands.iter().zip(&step.operands) {
                if o.role == Role::Def {
                    s.set(p, l, value.unwrap());
                }
            }
            s.edits(p, &step.after);
        }
        s.edits(p, &allocated.exit_moves);
        match &block.term {
            MachTerm::Jump(e) => {
                s.edits(p, &allocated.edges[0]);
                b = e.target.0;
            }
            MachTerm::Return(_) => {
                let l = check::abi_locations(f.target, [ValType::I32], true)[0];
                return ExecutionOutcome::Values {
                    results: vec![WasmVal::I32(s.get(p, l))],
                    remaining_fuel: fuel,
                };
            }
            _ => panic!("unexpected calc branch"),
        }
    }
}
#[test]
fn packed_machine_execution_matches_independent_wasm_and_memory() {
    let wasm = common::wasm();
    for target in ISAS {
        let fs = from_wasm(&wasm, target).unwrap();
        let f = &fs[1];
        let frame = pack(f, &f.types.keys().copied().collect::<Vec<_>>()).unwrap();
        let plan = common::plan(f, &frame);
        check::verify(f, &plan).unwrap();
        let mut mem = vec![0; 65536];
        let mut vm = Vm::new(Limits::default());
        vm.instantiate("m", Module::compile(&wasm).unwrap(), 100)
            .unwrap();
        let mut rng = SplitMix64::new(0x845723);
        for i in 0..64 {
            let args = [
                rng.next_u64() as u32,
                rng.next_u64() as u32,
                if i % 5 == 0 {
                    65534
                } else {
                    rng.next_u64() as u32 % 65533
                },
            ];
            for fuel in [i % 14, 100] {
                let got = calc(f, &plan, args, &mut mem, fuel);
                let expected = vm
                    .invoke("m", "calc", &args.map(WasmVal::I32), fuel)
                    .unwrap();
                assert_eq!(got, expected);
                assert_eq!(fnv1a64(&mem), vm.memory_digest("m", "mem").unwrap());
            }
        }
    }
}
