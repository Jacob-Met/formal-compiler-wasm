use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, TargetIsa, TrapReason, ValType, WasmVal};
use fcmp_abi_calling_conv::*;
use fcmp_instr_scalar::Immediate;
use fcmp_mach_ir::{from_wasm, MachFunc, MachTerm, Opcode, PReg, RegClass, Role};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};
const CTX: u128 = 0xadc0_0d00_badc_0fee;
fn wat(text: &str) -> Vec<u8> {
    let mut p = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    let o = p.wait_with_output().unwrap();
    assert!(o.status.success());
    o.stdout
}
fn reg(c: RegClass, n: u8) -> PReg {
    PReg {
        class: c,
        number: n,
    }
}
fn gp(n: u8) -> PReg {
    reg(RegClass::Gpr, n)
}
fn vector(n: u8) -> PReg {
    reg(RegClass::Simd, n)
}
// Independent host ABI. Stack locations here are absolute to the physical caller SP.
fn host(t: TargetIsa, tys: &[ValType], results: bool) -> Vec<Place> {
    let ints: &[u8] = match (t, results) {
        (TargetIsa::X86_64Avx2, false) => &[6, 2, 1, 8, 9],
        (TargetIsa::X86_64Avx2, true) => &[0, 2],
        (TargetIsa::AArch64Neon, false) => &[1, 2, 3, 4, 5, 6, 7],
        (TargetIsa::AArch64Neon, true) => &[0, 1],
    };
    let mut ints = ints.iter();
    let mut floats = 0..if results { 2 } else { 8 };
    let mut offset = 0;
    tys.iter()
        .map(|ty| {
            let r = match ty {
                ValType::F32 | ValType::F64 | ValType::V128 => floats.next().map(vector),
                _ => ints.next().copied().map(gp),
            };
            if let Some(r) = r {
                return Reg(r);
            }
            let size = if *ty == ValType::V128 { 16 } else { 8 };
            offset = (offset + size - 1) & !(size - 1);
            let slot = Mem(Area::Outgoing, offset);
            offset += size;
            slot
        })
        .collect()
}
fn mask(w: usize) -> u128 {
    u128::MAX >> (128 - w * 8)
}
struct Cpu {
    regs: BTreeMap<PReg, u128>,
    stack: Vec<u8>,
    sp: usize,
    mem: Vec<u8>,
    fuel: u64,
}
impl Cpu {
    fn new() -> Self {
        let mut rng = SplitMix64::new(194);
        let mut regs = BTreeMap::new();
        for r in (0..32).map(gp).chain((0..32).map(vector)) {
            regs.insert(r, ((rng.next_u64() as u128) << 64) | rng.next_u64() as u128);
        }
        Self {
            regs,
            stack: vec![0xe9; 1 << 17],
            sp: 1 << 16,
            mem: vec![0; 65536],
            fuel: 10000,
        }
    }
    fn get(&self, p: Place, ty: ValType, f: Option<&Frame>) -> u128 {
        let w = ty.byte_width();
        match p {
            Reg(r) => self.regs[&r] & mask(w),
            Mem(_, offset) => {
                let addr = self.sp + f.map_or(offset, |f| f.displacement(p, ty).unwrap()) as usize;
                let mut bytes = [0; 16];
                bytes[..w].copy_from_slice(&self.stack[addr..addr + w]);
                u128::from_le_bytes(bytes)
            }
        }
    }
    fn set(&mut self, p: Place, ty: ValType, x: u128, f: Option<&Frame>) {
        let w = ty.byte_width();
        match p {
            Reg(r) => {
                self.regs.insert(r, x & mask(w));
            }
            Mem(_, offset) => {
                let addr = self.sp + f.map_or(offset, |f| f.displacement(p, ty).unwrap()) as usize;
                self.stack[addr..addr + w].copy_from_slice(&x.to_le_bytes()[..w]);
            }
        }
    }
    fn edits(&mut self, edits: &[Transfer], f: &Frame) {
        for m in edits {
            assert!(!matches!((m.from, m.to), (Mem(..), Mem(..))));
            let x = self.get(m.from, m.ty, Some(f));
            self.set(m.to, m.ty, x, Some(f));
        }
    }
    fn body(
        &mut self,
        fs: &[MachFunc],
        plans: &[Function],
        idx: usize,
    ) -> std::result::Result<(), TrapReason> {
        let fun = &fs[idx];
        let t = fun.target;
        let plan = &plans[idx];
        let frame = &plan.frame;
        assert_eq!(self.sp % 16, 0);
        assert_eq!(self.regs[&context(t)], CTX);
        let registers = self.regs.clone();
        let base = self.sp;
        let pc = (base as u64) ^ 0xaa55;
        if t == TargetIsa::X86_64Avx2 {
            self.sp -= 8;
            let at = self.sp;
            self.stack[at..at + 8].copy_from_slice(&pc.to_le_bytes());
        } else {
            self.regs.insert(gp(30), pc as u128);
        }
        self.sp -= frame.subtract as usize;
        assert_eq!(self.sp % 16, 0);
        self.edits(&plan.entry, frame);
        for &(p, ty) in &plan.zero_locals {
            self.set(p, ty, 0, Some(frame));
        }
        self.edits(&plan.prologue, frame);
        let action = (|| {
            let mut block = fun.entry.0;
            loop {
                let b = &plan.blocks[block];
                let src = &fun.blocks[block];
                for (mi, s) in src.insts.iter().zip(&b.steps) {
                    assert_eq!(self.regs[&context(t)], CTX, "lost context inside body");
                    self.edits(&s.before, frame);
                    let op = mi.operation.and_then(|n| fun.opcode(n));
                    let cost = if s.call.is_some() { 2 } else { 1 };
                    if self.fuel < cost {
                        self.fuel = 0;
                        return Err(TrapReason::FuelExhausted);
                    }
                    self.fuel -= cost;
                    let uses: Vec<_> = mi
                        .operands
                        .iter()
                        .zip(&s.operands)
                        .filter(|(o, _)| o.role == Role::Use)
                        .map(|(o, &p)| self.get(p, o.ty, Some(frame)))
                        .collect();
                    if let Some(call) = &s.call {
                        self.edits(&call.prepare, frame);
                        let id = if let Some(index) = call.table_index {
                            if self.get(index, ValType::I32, Some(frame)) != 0 {
                                return Err(TrapReason::UndefinedTableElement);
                            }
                            0
                        } else {
                            match op.unwrap() {
                                Opcode::Scalar(op) => match op.immediate {
                                    Immediate::Index(k) => k as usize,
                                    _ => unreachable!(),
                                },
                                _ => unreachable!(),
                            }
                        };
                        self.body(fs, plans, id)?;
                        self.edits(&call.receive, frame);
                    } else {
                        let value = match op {
                            None => None,
                            Some(Opcode::Scalar(o)) => match (&o.immediate, o.opcode) {
                                (_, 0x6a) => {
                                    Some((uses[0] as u32).wrapping_add(uses[1] as u32) as u128)
                                }
                                (Immediate::Mem(m), code @ (0x28 | 0x36)) => {
                                    assert_eq!(self.regs[&context(t)], CTX);
                                    let addr = uses[0] as usize + m.offset as usize;
                                    let slice = self
                                        .mem
                                        .get_mut(addr..addr + 4)
                                        .ok_or(TrapReason::OutOfBoundsMemoryAccess)?;
                                    if code == 0x28 {
                                        Some(u32::from_le_bytes(slice.try_into().unwrap()) as u128)
                                    } else {
                                        slice.copy_from_slice(&(uses[1] as u32).to_le_bytes());
                                        None
                                    }
                                }
                                _ => panic!("fixture opcode {o:?}"),
                            },
                            _ => unreachable!(),
                        };
                        if let Some(x) = value {
                            let (o, &p) = mi
                                .operands
                                .iter()
                                .zip(&s.operands)
                                .find(|(o, _)| o.role == Role::Def)
                                .unwrap();
                            self.set(p, o.ty, x, Some(frame));
                        }
                    }
                    self.edits(&s.after, frame);
                }
                self.edits(&b.exit_moves, frame);
                match &src.term {
                    MachTerm::Jump(e) => {
                        self.edits(&b.edges[0], frame);
                        block = e.target.0;
                    }
                    MachTerm::Return(_) => break,
                    _ => panic!("unexpected fixture control flow"),
                }
            }
            Ok(())
        })();
        self.edits(
            if action.is_ok() {
                &plan.leave
            } else {
                &plan.unwind
            },
            frame,
        );
        self.sp += frame.subtract as usize;
        if t == TargetIsa::X86_64Avx2 {
            assert_eq!(
                u64::from_le_bytes(self.stack[self.sp..self.sp + 8].try_into().unwrap()),
                pc
            );
            self.sp += 8;
        } else {
            assert_eq!(self.regs[&gp(30)], pc as u128);
        }
        let keep: Vec<_> = if t == TargetIsa::X86_64Avx2 {
            [3, 5, 12, 13, 14, 15].into_iter().map(gp).collect()
        } else {
            (19..=29).map(gp).chain((8..=15).map(vector)).collect()
        };
        for r in keep {
            assert_eq!(
                self.regs[&r] as u64, registers[&r] as u64,
                "callee save {r:?}"
            );
        }
        assert_eq!(self.sp, base);
        action
    }
}
const PROGRAM: &str = r#"(module (memory (export "mem") 1)
 (func $sum (param i32 i32) (result i32) local.get 0 local.get 1 i32.add)
 (func (export "run") (param i32 i32 i32) (result i32)
 local.get 2 local.get 0 local.get 1 call $sum local.get 0 call $sum i32.store local.get 2 i32.load))"#;
#[test]
fn nested_calls_fuel_and_memory() {
    let bytes = wat(PROGRAM);
    for t in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = from_wasm(&bytes, t).unwrap();
        for a in [Allocator::Irc, Allocator::LinearScan] {
            let plan = compile(&bytes, t, a).unwrap();
            let mut vm = Vm::new(Limits::default());
            vm.instantiate("m", Module::compile(&bytes).unwrap(), 100)
                .unwrap();
            let mut cpu = Cpu::new();
            let mut rng = SplitMix64::new(12345);
            for i in 0..128 {
                cpu.sp = 1 << 16;
                cpu.fuel = if i % 4 == 0 { i % 13 } else { 250 };
                let fuel = cpu.fuel;
                let values = [
                    rng.next_u64() as u32,
                    rng.next_u64() as u32,
                    if i % 7 == 0 {
                        65534
                    } else {
                        rng.next_u64() as u32 % 65530
                    },
                ];
                cpu.regs.insert(context(t), CTX);
                for (p, v) in host(t, &[ValType::I32; 3], false).into_iter().zip(values) {
                    cpu.set(p, ValType::I32, v as u128, None);
                }
                let got = match cpu.body(&fs, &plan, 1) {
                    Ok(()) => ExecutionOutcome::Values {
                        results: vec![WasmVal::I32(cpu.regs[&gp(0)] as u32)],
                        remaining_fuel: cpu.fuel,
                    },
                    Err(reason) => ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel: cpu.fuel,
                    },
                };
                assert_eq!(
                    got,
                    vm.invoke("m", "run", &values.map(WasmVal::I32), fuel)
                        .unwrap()
                );
                assert_eq!(fnv1a64(&cpu.mem), vm.memory_digest("m", "mem").unwrap());
            }
        }
    }
}

fn wide() -> (Vec<u8>, Vec<ValType>, Vec<usize>) {
    use ValType::*;
    let types = vec![
        I32, I64, F32, V128, F64, I32, I64, F32, F64, I64, F32, F64, I32, I64, F32, F64, V128, I32,
        I64, V128, I64, F32,
    ];
    let selected = vec![18, 21, 19, 8, 17, 1, 16, 0, 11, 20];
    let name = |t| match t {
        I32 => "i32",
        I64 => "i64",
        F32 => "f32",
        F64 => "f64",
        V128 => "v128",
        _ => unreachable!(),
    };
    let params = types.iter().map(|&t| name(t)).collect::<Vec<_>>().join(" ");
    let results = selected
        .iter()
        .map(|&i| name(types[i]))
        .collect::<Vec<_>>()
        .join(" ");
    let sig = format!("(param {params}) (result {results})");
    let reads = |v: &[usize]| {
        v.iter()
            .map(|i| format!("local.get {i}"))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let export = reads(&(0..types.len()).collect::<Vec<_>>());
    (
        wat(&format!(
            "(module (func $g {sig} {}) (func (export \"f\") {sig} {export} call $g))",
            reads(&selected)
        )),
        types,
        selected,
    )
}
#[test]
fn wide_stack_and_multivalue() {
    let (bytes, tys, order) = wide();
    let results = order.iter().map(|&i| tys[i]).collect::<Vec<_>>();
    for t in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = from_wasm(&bytes, t).unwrap();
        let incoming = host(t, &tys, false);
        let outgoing = host(t, &results, true);
        let abi = Convention::outgoing(t, fs[1].signature()).unwrap();
        assert_eq!(abi.parameters, incoming);
        assert_eq!(abi.results, outgoing);
        assert_eq!(abi.stack_bytes % 16, 0);
        assert!(incoming.contains(&Mem(Area::Outgoing, 0)));
        assert!(outgoing.contains(&Mem(Area::Outgoing, 0)));
        for a in [Allocator::Irc, Allocator::LinearScan] {
            let plans = compile(&bytes, t, a).unwrap();
            let mut cpu = Cpu::new();
            let mut rng = SplitMix64::new(120);
            for _ in 0..24 {
                let vals: Vec<_> = tys
                    .iter()
                    .map(|ty| {
                        (((rng.next_u64() as u128) << 64) | rng.next_u64() as u128)
                            & mask(ty.byte_width())
                    })
                    .collect();
                cpu.regs.insert(context(t), CTX);
                cpu.fuel = 10000;
                for ((&p, &ty), &x) in incoming.iter().zip(&tys).zip(&vals) {
                    cpu.set(p, ty, x, None);
                }
                cpu.body(&fs, &plans, 1).unwrap();
                for ((&p, &ty), &i) in outgoing.iter().zip(&results).zip(&order) {
                    assert_eq!(cpu.get(p, ty, None), vals[i]);
                }
            }
        }
    }
}
#[test]
fn cyclic_parallel_shuffle_and_mutations() {
    use ValType::*;
    let t = TargetIsa::AArch64Neon;
    let moves = [
        (Reg(gp(1)), Reg(gp(2)), I64),
        (Reg(gp(2)), Reg(gp(3)), I32),
        (Reg(gp(3)), Reg(gp(1)), I64),
        (Mem(Area::Local, 0), Mem(Area::Local, 16), V128),
        (Mem(Area::Local, 16), Mem(Area::Local, 0), V128),
    ];
    let moves = moves.map(|(from, to, ty)| Transfer { from, to, ty });
    let (ops, n) = parallel(t, &moves).unwrap();
    assert!(n >= 16);
    let frame = Frame {
        target: t,
        subtract: 128,
        outgoing_bytes: 0,
        spill_bytes: 32,
        incoming_bytes: 0,
        temporary_bytes: n,
        private_bytes: 16,
    };
    let mut cpu = Cpu::new();
    let mut rng = SplitMix64::new(9288);
    for _ in 0..64 {
        for m in &moves {
            let x = ((rng.next_u64() as u128) << 64) | rng.next_u64() as u128;
            cpu.set(m.from, m.ty, x, Some(&frame));
        }
        let expect: Vec<_> = moves
            .iter()
            .map(|m| cpu.get(m.from, m.ty, Some(&frame)))
            .collect();
        cpu.edits(&ops, &frame);
        for (m, x) in moves.iter().zip(expect) {
            assert_eq!(cpu.get(m.to, m.ty, Some(&frame)), x);
        }
    }
    assert!(parallel(
        t,
        &[
            moves[0],
            Transfer {
                from: Reg(gp(3)),
                ..moves[0]
            }
        ]
    )
    .is_err());
    assert!(frame.displacement(Mem(Area::Local, 32), V128).is_err());
    let bytes = wat(PROGRAM);
    let fs = from_wasm(&bytes, t).unwrap();
    let mut plans = compile(&bytes, t, Allocator::Irc).unwrap();
    plans[1].verify(&fs[1], Allocator::Irc).unwrap();
    let site = plans[1]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.steps)
        .find_map(|s| s.call.as_mut())
        .unwrap();
    let n = site.receive.len();
    site.receive.retain(|m| m.from != CONTEXT_HOME);
    assert_eq!(site.receive.len() + 1, n);
    assert!(plans[1].verify(&fs[1], Allocator::Irc).is_err());
    let mut cpu = Cpu::new();
    cpu.regs.insert(context(t), CTX);
    for p in host(t, &[I32; 3], false) {
        cpu.set(p, I32, 1, None);
    }
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cpu.body(&fs, &plans, 1)))
            .is_err()
    );
    for input in [&bytes[..5], &bytes[..bytes.len() - 1], b"bad".as_slice()] {
        assert!(compile(input, t, Allocator::LinearScan).is_err());
    }
    let mut mismatch = wat("(module (func (result i32) i32.const 1))");
    let constant = mismatch
        .windows(3)
        .position(|s| s == [0x41, 1, 0x0b])
        .unwrap();
    mismatch[constant] = 0x42;
    for a in [Allocator::Irc, Allocator::LinearScan] {
        assert!(compile(&mismatch, t, a).is_err());
    }
}
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn actual_system_v_nested_calls() {
    use std::fmt::Write as _;
    use std::fs;
    fn operand(p: Place, ty: ValType, f: &Frame) -> String {
        let w = ty.byte_width();
        match p {
            Mem(..) => format!(
                "{} PTR [rsp+{}]",
                match w {
                    4 => "DWORD",
                    8 => "QWORD",
                    _ => "XMMWORD",
                },
                f.displacement(p, ty).unwrap()
            ),
            Reg(r) if r.class == RegClass::Simd => format!("xmm{}", r.number),
            Reg(r) => {
                let names = if w == 4 {
                    [
                        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d",
                        "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
                    ]
                } else {
                    [
                        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10",
                        "r11", "r12", "r13", "r14", "r15",
                    ]
                };
                names[r.number as usize].into()
            }
        }
    }
    fn edits(code: &mut String, ops: &[Transfer], f: &Frame) {
        for m in ops {
            let op = match m.ty {
                ValType::V128 => "movdqu",
                ValType::F32 => "movss",
                ValType::F64 => "movsd",
                _ => "mov",
            };
            writeln!(
                code,
                " {op} {}, {}",
                operand(m.to, m.ty, f),
                operand(m.from, m.ty, f)
            )
            .unwrap();
        }
    }
    let mut asm = String::from(".text\n");
    let params = "i64 f64 ".repeat(10);
    let forward = (0..20)
        .map(|i| format!("local.get {i}"))
        .collect::<Vec<_>>()
        .join(" ");
    for (which, a) in [Allocator::Irc, Allocator::LinearScan]
        .into_iter()
        .enumerate()
    {
        for (ret, id) in [("i64", 18), ("f64", 19)] {
            let bytes=wat(&format!("(module (func $leaf (param {params}) (result {ret}) local.get {id}) (func (param {params}) (result {ret}) {forward} call $leaf))"));
            let plans = compile(&bytes, TargetIsa::X86_64Avx2, a).unwrap();
            let fs = from_wasm(&bytes, TargetIsa::X86_64Avx2).unwrap();
            let stem = format!("abi{which}_{ret}");
            for (i, p) in plans.iter().enumerate() {
                let f = &p.frame;
                writeln!(asm,".globl {stem}_{i}\n{stem}_{i}:\n cmp rdi,74565\n jne fail\n sub rsp,{}\n test rsp,15\n jne fail",f.subtract).unwrap();
                edits(&mut asm, &p.entry, f);
                assert!(p.zero_locals.is_empty());
                edits(&mut asm, &p.prologue, f);
                for (b, mb) in p.blocks.iter().zip(&fs[i].blocks) {
                    for (s, mi) in b.steps.iter().zip(&mb.insts) {
                        edits(&mut asm, &s.before, f);
                        if let Some(site) = &s.call {
                            edits(&mut asm, &site.prepare, f);
                            writeln!(asm, " call {stem}_0").unwrap();
                            edits(&mut asm, &site.receive, f);
                        } else {
                            assert!(mi.operation.is_none());
                        }
                        edits(&mut asm, &s.after, f);
                    }
                    edits(&mut asm, &b.exit_moves, f);
                    match &mb.term {
                        MachTerm::Jump(_) => edits(&mut asm, &b.edges[0], f),
                        MachTerm::Return(_) => {}
                        _ => unreachable!(),
                    }
                }
                edits(&mut asm, &p.leave, f);
                writeln!(asm, " add rsp,{}\n ret", f.subtract).unwrap();
            }
        }
    }
    asm.push_str("fail:\n ud2\n.section .note.GNU-stack,\"\",@progbits\n");
    let dir = std::env::temp_dir().join(format!("fcmp-w9e-native-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("calls.S"), asm).unwrap();
    let host =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/native_host.rs");
    let built = Command::new("rustc")
        .current_dir(&dir)
        .env("FCMP_TEST_CALLS_ASM", dir.join("calls.S"))
        .args([
            "--edition=2021",
            "-C",
            "opt-level=2",
            "-C",
            "force-frame-pointers=yes",
        ])
        .arg(host)
        .args(["-o", "native"])
        .status()
        .unwrap();
    assert!(built.success());
    let result = Command::new(dir.join("native")).status().unwrap();
    assert!(result.success());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn indirect_index_is_saved_before_argument_moves() {
    let bytes = wat(r#"(module (type $sig (func (param i32 i32) (result i32)))
      (table 1 funcref) (elem (i32.const 0) $add)
      (func $add (type $sig) local.get 0 local.get 1 i32.add)
      (func (export "run") (param i32 i32 i32) (result i32)
          local.get 0 local.get 1 local.get 2 call_indirect (type $sig)))"#);
    for t in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = from_wasm(&bytes, t).unwrap();
        for a in [Allocator::Irc, Allocator::LinearScan] {
            let plans = compile(&bytes, t, a).unwrap();
            let mut vm = Vm::new(Limits::default());
            vm.instantiate("m", Module::compile(&bytes).unwrap(), 100)
                .unwrap();
            for idx in [0, 1, u32::MAX] {
                let args = [91, 32, idx];
                let mut cpu = Cpu::new();
                cpu.regs.insert(context(t), CTX);
                cpu.fuel = 100;
                for (p, n) in host(t, &[ValType::I32; 3], false).into_iter().zip(args) {
                    cpu.set(p, ValType::I32, n as u128, None);
                }
                let out = match cpu.body(&fs, &plans, 1) {
                    Ok(()) => ExecutionOutcome::Values {
                        results: vec![WasmVal::I32(cpu.regs[&gp(0)] as u32)],
                        remaining_fuel: cpu.fuel,
                    },
                    Err(reason) => ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel: cpu.fuel,
                    },
                };
                assert_eq!(
                    out,
                    vm.invoke("m", "run", &args.map(WasmVal::I32), 100).unwrap()
                );
                assert_eq!(cpu.sp, 1 << 16);
            }
        }
    }
}
