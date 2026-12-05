mod common;
use fcmp_abi::{ExecutionOutcome, SplitMix64, TargetIsa, TrapReason, ValType, WasmVal};
use fcmp_abi_calling_conv::{self as abi, Allocator, Function};
use fcmp_arm64_emu::*;
use fcmp_instr_scalar::Immediate;
use fcmp_interp_mem::LinearMemory;
use fcmp_mach_ir::{from_wasm, MachFunc, MachTerm, Opcode};
use std::fmt::Write;

fn edits(out: &mut String, p: &Function, m: &[abi::Transfer]) {
    for word in transfer_words(&p.frame, m).unwrap() {
        writeln!(out, ".inst {word}").unwrap();
    }
}
// Fixture-only selection for aliases and direct calls. All movement comes from the
// production allocator. X18 is reserved by both plans and records test VM fuel.
fn lower(fs: &[MachFunc], plans: &[Function]) -> String {
    let mut out = String::from(".text\n.globl function1\n");
    for (f, p) in fs.iter().zip(plans) {
        let id = f.function_index();
        let frame = p.frame.subtract;
        writeln!(out, "function{id}:\nsub sp,sp,#{frame}").unwrap();
        edits(&mut out, p, &p.entry);
        assert!(p.zero_locals.is_empty());
        edits(&mut out, p, &p.prologue);
        writeln!(out, "b block{id}_{}", f.entry.0).unwrap();
        for (k, (b, pb)) in f.blocks.iter().zip(&p.blocks).enumerate() {
            writeln!(out, "block{id}_{k}:").unwrap();
            for (mi, step) in b.insts.iter().zip(&pb.steps) {
                edits(&mut out, p, &step.before);
                let cost = if step.call.is_some() { 2 } else { 1 };
                writeln!(out, "subs x18,x18,#{cost}\nb.lo trap{id}").unwrap();
                match (mi.operation.and_then(|i| f.opcode(i)), &step.call) {
                    (None, None) => {}
                    (Some(Opcode::Scalar(op)), Some(call)) if op.opcode == 0x10 => {
                        let Immediate::Index(target) = op.immediate else {
                            panic!("invalid direct target")
                        };
                        edits(&mut out, p, &call.prepare);
                        writeln!(out, "bl function{target}\nb.lo trap{id}").unwrap();
                        edits(&mut out, p, &call.receive);
                    }
                    _ => panic!("fixture requires alias or direct call"),
                }
                edits(&mut out, p, &step.after);
            }
            edits(&mut out, p, &pb.exit_moves);
            match &b.term {
                MachTerm::Jump(e) => {
                    edits(&mut out, p, &pb.edges[0]);
                    writeln!(out, "b block{id}_{}", e.target.0).unwrap();
                }
                MachTerm::Return(_) => {
                    edits(&mut out, p, &p.leave);
                    writeln!(out, "add sp,sp,#{frame}\ncmp xzr,xzr\nret").unwrap();
                }
                _ => panic!("unexpected fixture terminator"),
            }
        }
        writeln!(out, "trap{id}:\nmov x18,xzr").unwrap();
        edits(&mut out, p, &p.unwind);
        writeln!(out, "add sp,sp,#{frame}\ncmn xzr,xzr\nret").unwrap();
    }
    out
}
#[derive(Clone, Copy)]
enum External {
    X(usize),
    V(usize),
    Stack(u64),
}
// Independent caller for the documented hidden-context ABI.
fn locations(types: &[ValType], results: bool) -> (Vec<External>, u64) {
    let (mut x, mut v, mut stack) = (if results { 0 } else { 1 }, 0, 0);
    let places = types
        .iter()
        .map(|&t| {
            let fp = matches!(t, ValType::F32 | ValType::F64 | ValType::V128);
            let r = if fp { &mut v } else { &mut x };
            let limit = if results { 2 } else { 8 };
            if *r < limit {
                let n = *r;
                *r += 1;
                if fp {
                    External::V(n)
                } else {
                    External::X(n)
                }
            } else {
                let width = (t.byte_width() as u64).max(8);
                stack = (stack + width - 1) & !(width - 1);
                let offset = stack;
                stack += width;
                External::Stack(offset)
            }
        })
        .collect();
    (places, stack)
}
fn bits(v: WasmVal) -> u128 {
    match v {
        WasmVal::I32(x) | WasmVal::F32Bits(x) => x.into(),
        WasmVal::I64(x) | WasmVal::F64Bits(x) => x.into(),
        WasmVal::V128(b) => u128::from_le_bytes(b),
    }
}
fn value(ty: ValType, x: u128) -> WasmVal {
    match ty {
        ValType::I32 => WasmVal::I32(x as _),
        ValType::I64 => WasmVal::I64(x as _),
        ValType::F32 => WasmVal::F32Bits(x as _),
        ValType::F64 => WasmVal::F64Bits(x as _),
        ValType::V128 => WasmVal::V128(x.to_le_bytes()),
        _ => panic!(),
    }
}
#[test]
fn irc_and_linear_scan_native_calls_preserve_stack_reordered_mixed_results_and_fuel() {
    let types = [
        "i64", "i32", "i64", "i32", "i64", "i32", "i64", "i32", "i64", "v128", "f64", "f32",
        "v128", "v128", "f64", "v128", "f32", "v128", "v128",
    ];
    let params = types.join(" ");
    let n = types.len();
    let gets = (0..n)
        .map(|i| format!("local.get {i}"))
        .collect::<Vec<_>>()
        .join(" ");
    // Parent keeps one input live across a real nested BL. The callee returns
    // >2 values per register bank, including two 128-bit stack results.
    let wasm=common::wat(&format!("(module (memory (export \"mem\") 1) (func (param {params}) (result i32 v128 v128 i64 v128 f32) local.get 7 local.get 18 local.get 13 local.get 8 local.get 9 local.get 11) (func (export \"f\") (param {params}) (result i64 i32 v128 v128 i64 v128 f32) local.get 0 {gets} call 0))"));
    let fs = from_wasm(&wasm, TargetIsa::AArch64Neon).unwrap();
    let sig = fs[1].signature();
    let (args_layout, in_size) = locations(&sig.params, false);
    let (result_layout, out_size) = locations(&sig.results, true);
    assert!(in_size >= 32 && out_size >= 32);
    let mut rng = SplitMix64::new(123472);
    let args = sig
        .params
        .iter()
        .map(|&ty| {
            value(
                ty,
                (u128::from(rng.next_u64()) << 64) | u128::from(rng.next_u64()),
            )
        })
        .collect::<Vec<_>>();
    let mut vm = common::original(&wasm);
    for allocator in [Allocator::Irc, Allocator::LinearScan] {
        let plans = abi::compile(&wasm, TargetIsa::AArch64Neon, allocator).unwrap();
        for (f, p) in fs.iter().zip(&plans) {
            p.verify(f, allocator).unwrap();
        }
        let image = Image::elf(&common::link(&lower(&fs, &plans), "function1")).unwrap();
        for fuel in 0..44 {
            let expected = vm.invoke("m", "f", &args, fuel).unwrap();
            let mut mem = LinearMemory::new(1, Some(1)).unwrap();
            let mut cpu = Machine::new(image.clone(), &mut mem, 16384).unwrap();
            cpu.sp -= (in_size.max(out_size) + 15) & !15;
            let sp = cpu.sp;
            cpu.x[0] = VM;
            cpu.x[18] = fuel;
            let saved = (19..30)
                .map(|r| {
                    cpu.x[r] = rng.next_u64();
                    cpu.x[r]
                })
                .collect::<Vec<_>>();
            let saved_v = (8..16)
                .map(|r| {
                    let x = rng.next_u64();
                    cpu.v[r] = u128::from(x);
                    x
                })
                .collect::<Vec<_>>();
            for ((loc, &arg), &ty) in args_layout.iter().zip(&args).zip(&sig.params) {
                let v = bits(arg);
                match *loc {
                    External::X(r) => cpu.x[r] = v as u64,
                    External::V(r) => cpu.v[r] = v,
                    External::Stack(off) => cpu
                        .write(sp + off, &v.to_le_bytes()[..ty.byte_width() as usize])
                        .unwrap(),
                }
            }
            cpu.run(5000).unwrap();
            assert_eq!(cpu.sp, sp);
            assert_eq!(cpu.x[19..30], saved);
            for (r, &low) in (8..16).zip(&saved_v) {
                assert_eq!(cpu.v[r] as u64, low);
            }
            let remaining_fuel = cpu.x[18];
            let actual = if cpu.nzcv & 2 == 0 {
                assert_eq!(cpu.x[0], VM);
                ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel,
                }
            } else {
                let results = result_layout
                    .iter()
                    .zip(&sig.results)
                    .map(|(p, &ty)| {
                        value(
                            ty,
                            match *p {
                                External::X(r) => cpu.x[r].into(),
                                External::V(r) => cpu.v[r],
                                External::Stack(o) => {
                                    let mut b = [0; 16];
                                    cpu.read(sp + o, &mut b[..ty.byte_width() as usize])
                                        .unwrap();
                                    u128::from_le_bytes(b)
                                }
                            },
                        )
                    })
                    .collect();
                ExecutionOutcome::Values {
                    results,
                    remaining_fuel,
                }
            };
            assert_eq!(actual, expected, "{allocator:?} fuel={fuel}");
            assert_eq!(cpu.linear_hash(), vm.memory_digest("m", "mem").unwrap());
        }
    }
}
