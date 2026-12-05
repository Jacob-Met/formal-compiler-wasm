// Run the independent physical frame oracle from W9F on actual allocator output.
mod common;
#[allow(dead_code)]
#[path = "../../fcmp_regalloc_checker/tests/support/mod.rs"]
mod support;
use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TargetIsa, TrapReason, ValType, WasmVal};
use fcmp_instr_scalar::Immediate;
use fcmp_mach_ir::{from_wasm, Location, MachFunc, MachTerm, Opcode, PReg, Role};
use fcmp_regalloc_checker::{abi_locations, verify_module, Copy, Plan};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::collections::BTreeMap;

// The concrete frame stores raw register bits and byte-addressed native spills.
// It never looks up a source operand by virtual register or consults checker facts.
struct Frame {
    registers: BTreeMap<PReg, u32>,
    stack: Vec<u8>,
}
impl Frame {
    fn get(&self, p: &Plan, loc: Location) -> u32 {
        match loc {
            Location::Reg(r) => self.registers[&r],
            Location::Stack(i) => {
                let start = p.slots[i.0].offset as usize;
                u32::from_le_bytes(self.stack[start..start + 4].try_into().unwrap())
            }
        }
    }
    fn set(&mut self, p: &Plan, loc: Location, x: u32) {
        match loc {
            Location::Reg(r) => {
                self.registers.insert(r, x);
            }
            Location::Stack(i) => {
                let start = p.slots[i.0].offset as usize;
                self.stack[start..start + 4].copy_from_slice(&x.to_le_bytes());
            }
        }
    }
    fn copies(&mut self, p: &Plan, edits: &[Copy]) {
        for m in edits {
            assert_eq!(m.ty, ValType::I32);
            let x = self.get(p, m.from);
            self.set(p, m.to, x)
        }
    }
}
fn execute(
    fs: &[MachFunc],
    plans: &[Plan],
    which: usize,
    args: &[u32],
    mem: &mut [u8],
    fuel: &mut u64,
) -> Result<Vec<u32>, TrapReason> {
    let f = &fs[which];
    let p = &plans[which];
    let mut frame = Frame {
        registers: BTreeMap::new(),
        stack: vec![
            0xcd;
            p.slots
                .iter()
                .map(|s| (s.offset + s.size) as usize)
                .max()
                .unwrap_or(0)
        ],
    };
    for (&x, l) in args
        .iter()
        .zip(abi_locations(f.target, f.signature().params.clone(), false))
    {
        frame.set(p, l, x);
    }
    for &l in &p.zero_locals {
        frame.set(p, l, 0);
    }
    frame.copies(p, &p.prologue);
    let mut b = f.entry.0;
    loop {
        let block = &f.blocks[b];
        let plan = &p.blocks[b];
        for (i, step) in block.insts.iter().zip(&plan.steps) {
            frame.copies(p, &step.before);
            let op = i.operation.and_then(|ix| f.opcode(ix));
            let cost = if matches!(op,Some(Opcode::Scalar(s)) if s.opcode==0x10) {
                2
            } else {
                1
            };
            if *fuel < cost {
                *fuel = 0;
                return Err(TrapReason::FuelExhausted);
            }
            *fuel -= cost;
            let uses: Vec<_> = i
                .operands
                .iter()
                .zip(&step.operands)
                .filter(|(o, _)| o.role == Role::Use)
                .map(|(_, &l)| frame.get(p, l))
                .collect();
            let vals = match op {
                None => vec![],
                Some(Opcode::Scalar(s)) => match (&s.immediate, s.opcode) {
                    (Immediate::Bits32(x), 0x41) => vec![*x],
                    (_, 0x45) => vec![u32::from(uses[0] == 0)],
                    (_, 0x6a) => vec![uses[0].wrapping_add(uses[1])],
                    (_, 0x6b) => vec![uses[0].wrapping_sub(uses[1])],
                    (_, 0x6c) => vec![uses[0].wrapping_mul(uses[1])],
                    (Immediate::Index(index), 0x10) => {
                        execute(fs, plans, *index as usize, &uses, mem, fuel)?
                    }
                    (Immediate::Mem(m), code @ (0x28 | 0x36)) => {
                        let addr = uses[0] as u64 + m.offset as u64;
                        let bytes = mem
                            .get_mut(addr as usize..addr as usize + 4)
                            .ok_or(TrapReason::OutOfBoundsMemoryAccess)?;
                        if code == 0x28 {
                            vec![u32::from_le_bytes(bytes.try_into().unwrap())]
                        } else {
                            bytes.copy_from_slice(&uses[1].to_le_bytes());
                            vec![]
                        }
                    }
                    _ => panic!("unsupported fixture opcode {s:?}"),
                },
                _ => panic!("unexpected SIMD fixture"),
            };
            for r in i.clobbers.early.iter().chain(&i.clobbers.late) {
                frame.registers.remove(r);
            }
            let defs: Vec<_> = i
                .operands
                .iter()
                .zip(&step.operands)
                .filter(|(o, _)| o.role == Role::Def)
                .collect();
            assert_eq!(defs.len(), vals.len());
            for ((_, &loc), v) in defs.into_iter().zip(vals) {
                frame.set(p, loc, v);
            }
            frame.copies(p, &step.after);
        }
        frame.copies(p, &plan.exit_moves);
        let (edge, index) = match &block.term {
            MachTerm::Jump(e) => (e, 0),
            MachTerm::If {
                taken, otherwise, ..
            } => {
                if frame.get(p, plan.selector.unwrap()) != 0 {
                    (taken, 0)
                } else {
                    (otherwise, 1)
                }
            }
            MachTerm::Table { arms, default, .. } => {
                let n = frame.get(p, plan.selector.unwrap()) as usize;
                (arms.get(n).unwrap_or(default), n.min(arms.len()))
            }
            MachTerm::Return(_) => {
                return Ok(abi_locations(f.target, f.signature().results.clone(), true)
                    .into_iter()
                    .map(|l| frame.get(p, l))
                    .collect())
            }
            MachTerm::Trap => return Err(TrapReason::UnreachableExecuted),
        };
        frame.copies(p, &plan.edges[index]);
        b = edge.target.0;
    }
}
#[test]
fn reversing_one_physical_subtraction_changes_execution() {
    let bytes = support::module();
    for isa in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = from_wasm(&bytes, isa).unwrap();
        let valid: Vec<_> = fcmp_linear_scan::allocate_module(&bytes, isa)
            .unwrap()
            .into_iter()
            .map(common::certified_view)
            .collect();
        let mut broken = valid.clone();
        let (bi,j)=fs[1].blocks.iter().enumerate().find_map(|(bi,b)|b.insts.iter().position(|i|
            matches!(i.operation.and_then(|ix|fs[1].opcode(ix)),Some(Opcode::Scalar(s)) if s.opcode==0x6b)).map(|j|(bi,j))).unwrap();
        broken[1].blocks[bi].steps[j].operands.swap(0, 1);
        assert!(verify_module(&bytes, isa, &broken).is_err());
        let run = |p: &[Plan]| {
            let mut mem = vec![0; 65536];
            let mut fuel = 350;
            let value = execute(&fs, p, 1, &[17, 9, 3, 128], &mut mem, &mut fuel);
            (value, fuel, fnv1a64(&mem))
        };
        assert_ne!(run(&valid), run(&broken));
    }
}
#[test]
fn physical_execution_matches_stack_vm_and_memory() {
    let bytes = support::module();
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = from_wasm(&bytes, target).unwrap();
        {
            let plans: Vec<_> = fcmp_linear_scan::allocate_module(&bytes, target)
                .unwrap()
                .into_iter()
                .map(common::certified_view)
                .collect();
            let certs = verify_module(&bytes, target, &plans).unwrap();
            assert!(certs[1].reachable_blocks >= 4);
            let mut vm = Vm::new(Limits::default());
            vm.instantiate("m", Module::compile(&bytes).unwrap(), 150)
                .unwrap();
            let mut mem = vec![0; 65536];
            let mut rng = SplitMix64::new(527794627);
            for trial in 0..128 {
                let a = rng.next_u64() as u32;
                let b = rng.next_u64() as u32;
                let addr = if trial % 7 == 0 {
                    65534
                } else {
                    rng.next_u64() as u32 % 65000
                };
                let (name, idx, args) = match trial % 4 {
                    0 => ("call", 2, vec![a, b]),
                    1 => ("inside", 3, vec![trial % 3]),
                    _ => ("run", 1, vec![a, b, trial % 6, addr]),
                };
                for initial in [trial as u64 % 11, 400] {
                    let mut fuel = initial;
                    let actual = match execute(&fs, &plans, idx, &args, &mut mem, &mut fuel) {
                        Ok(vals) => ExecutionOutcome::Values {
                            results: vals.into_iter().map(WasmVal::I32).collect(),
                            remaining_fuel: fuel,
                        },
                        Err(reason) => ExecutionOutcome::Trapped {
                            reason,
                            remaining_fuel: fuel,
                        },
                    };
                    let input: Vec<_> = args.iter().copied().map(WasmVal::I32).collect();
                    assert_eq!(
                        actual,
                        vm.invoke("m", name, &input, initial).unwrap(),
                        "{target:?} {name} {initial}"
                    );
                    assert_eq!(fnv1a64(&mem), vm.memory_digest("m", "mem").unwrap());
                }
            }
        }
    }
}
