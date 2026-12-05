mod support;
use fcmp_abi::{
    SplitMix64,
    TargetIsa::{self, *},
};
use fcmp_disasm_verify::*;
use Operand::{Condition as C, Immediate as I, Register as R, Relative as D, Shift as S};
fn reg(bank: Bank, n: u8, bits: u16) -> Register {
    Register {
        bank,
        number: n,
        bits,
        element_bits: 0,
    }
}
fn g(n: u8, bits: u16) -> Operand {
    R(reg(Bank::Gpr, n, bits))
}
fn v(n: u8, bits: u16) -> Operand {
    R(reg(Bank::Vector, n, bits))
}
fn mem(
    bits: u16,
    base: Register,
    index: Option<Register>,
    scale: u8,
    displacement: i64,
    mode: AddressMode,
) -> Operand {
    Operand::Memory(Memory {
        bits,
        base: Some(base),
        index,
        scale,
        displacement,
        mode,
    })
}
fn ins(opcode: &'static str, operands: Vec<Operand>) -> Instruction {
    Instruction { opcode, operands }
}
fn check(t: TargetIsa, asm: &str, expected: &[Instruction]) {
    let b = support::Assembly::new(t, asm).object();
    let d = decode(t, &b).unwrap();
    let got: Vec<_> = d.iter().map(|i| i.instruction.clone()).collect();
    assert_eq!(&got, expected);
    verify(t, &b, expected).unwrap();
    for (i, item) in d.iter().enumerate() {
        for k in 1..usize::from(item.length) {
            assert!(
                decode(t, &b[item.offset..item.offset + k]).is_err(),
                "truncation {i}/{k}"
            );
        }
    }
    let mut extra = b;
    extra.extend(if t == X86_64Avx2 {
        vec![0x90]
    } else {
        0xd503201fu32.to_le_bytes().to_vec()
    });
    assert!(verify(t, &extra, expected).is_err());
}
#[test]
fn x64_address_prefix_and_lane_controls() {
    let offset = AddressMode::Offset;
    check(X86_64Avx2,".intel_syntax noprefix\n mov ah,cl\n mov spl,r9b\n mov r10w, [r13+r12*8-129]\n sub rax,-128\n movsd xmm11,[r12+8]\n setbe r15b\n vpxor ymm9,ymm10,ymm13\n pause\n", &[
  ins("mov",vec![R(reg(Bank::HighByte,0,8)),g(1,8)]),ins("mov",vec![g(4,8),g(9,8)]),
  ins("mov",vec![g(10,16),mem(16,reg(Bank::Gpr,13,64),Some(reg(Bank::Gpr,12,64)),8,-129,offset)]),
  ins("sub",vec![g(0,64),I(-128)]),ins("movsd",vec![v(11,128),mem(64,reg(Bank::Gpr,12,64),None,1,8,offset)]),
  ins("setcc",vec![C(6),g(15,8)]),ins("vpxor",vec![v(9,256),v(10,256),v(13,256)]),ins("pause",vec![])]);
}
#[test]
fn arm_width_extension_address_and_condition_controls() {
    let sp = reg(Bank::StackPointer, 31, 64);
    let idx = reg(Bank::Gpr, 8, 32);
    check(AArch64Neon,"add x7,sp,w9,sxtw #4\n stp x29,x30,[sp,#-48]!\n ldrsh x3,[x6,w8,sxtw #1]\n ldur w5,[x16,#-255]\n csneg w21,w1,w3,ge\n movk x20,#0xfedc,lsl #48\n1: b.ne 1b\n",&[
  ins("add",vec![g(7,64),R(sp),g(9,32),S("sxtw",4)]),ins("stp",vec![g(29,64),g(30,64),mem(64,sp,None,1,-48,AddressMode::PreIndex)]),
  ins("ldrsh",vec![g(3,64),mem(16,reg(Bank::Gpr,6,64),Some(idx),2,0,AddressMode::Offset),S("sxtw",1)]),
  ins("ldur",vec![g(5,32),mem(32,reg(Bank::Gpr,16,64),None,1,-255,AddressMode::Offset)]),ins("csneg",vec![g(21,32),g(1,32),g(3,32),C(10)]),
  ins("movk",vec![g(20,64),I(0xfedc),S("lsl",48)]),ins("b.cond",vec![C(1),D(0)])]);
}
#[test]
fn linked_fields_are_validated_after_real_relocation() {
    const TEXT: u64 = 0x10ff8;
    for symbol in [0xfe88, 0x12888] {
        for (target,src,fields) in [
   (X86_64Avx2,".intel_syntax noprefix\n.globl entry\nentry: call destination\n lea r9,[rip+destination+8]\n".to_string(),vec![(1,Fixup::X86Pc32,-4),(8,Fixup::X86Pc32,4)]),
   (AArch64Neon,".globl entry\nentry: bl destination\n b destination\n adrp x10,destination\n add x10,x10,:lo12:destination\n ldr x8,[x10,:lo12:destination]\n b.eq destination\n".to_string(),vec![(0,Fixup::ArmCall26,0),(4,Fixup::ArmJump26,0),(8,Fixup::ArmPage21,0),(12,Fixup::ArmAddLo12,0),(16,Fixup::ArmLoadStoreLo12(8),0),(20,Fixup::ArmCond19,0)])]{
   let b=support::Assembly::new(target,&src).linked(symbol);let got=decode(target,&b).unwrap();assert_eq!(got.len(),fields.len());
   for (i,(offset,kind,addend)) in fields.into_iter().enumerate(){
    verify_relocation(&got[i],TEXT,offset,kind,symbol,addend).unwrap();
    assert!(verify_relocation(&got[i],TEXT,offset+1,kind,symbol,addend).is_err());
    let wrong=if kind==Fixup::ArmPage21{symbol+4096}else{symbol+1};
    assert!(verify_relocation(&got[i],TEXT,offset,kind,wrong,addend).is_err());
   }
  }
    }
}
#[test]
fn seeded_unknown_input_always_has_bounded_progress() {
    let mut rng = SplitMix64::new(0xdec0_de12);
    for i in 0..12000 {
        let length = i % 24;
        let bytes: Vec<_> = (0..length).map(|_| rng.next_u64() as u8).collect();
        for isa in [X86_64Avx2, AArch64Neon] {
            if let Ok(decoded) = decode(isa, &bytes) {
                let mut at = 0;
                for d in decoded {
                    assert_eq!(d.offset, at);
                    assert!((1..=15).contains(&d.length));
                    at += usize::from(d.length);
                }
                assert_eq!(at, length)
            }
        }
    }
}

#[test]
fn every_condition_code_and_bmi_operand_order() {
    let names = [
        "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
    ];
    let mut x = String::from(".intel_syntax noprefix\n");
    let mut ops = vec![];
    for (index, name) in names.iter().enumerate() {
        x.push_str(&format!("set{name} r11b\n"));
        ops.push(ins("setcc", vec![C(index as u8), g(11, 8)]));
    }
    for (name, args) in [
        ("pext", [15, 10, 8]),
        ("pdep", [15, 10, 8]),
        ("shrx", [15, 8, 10]),
        ("shlx", [15, 8, 10]),
        ("sarx", [15, 8, 10]),
        ("andn", [15, 10, 8]),
        ("bextr", [15, 8, 10]),
    ] {
        x.push_str(&format!("{name} r{},r{},r{}\n", args[0], args[1], args[2]));
        ops.push(ins(name, args.map(|a| g(a, 64)).to_vec()));
    }
    check(X86_64Avx2, &x, &ops);
    let names = [
        "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al",
        "nv",
    ];
    let mut a = String::from("back:\n");
    let mut ops = vec![];
    for (index, name) in names.iter().enumerate() {
        a.push_str(&format!("b.{name} back\n"));
        ops.push(ins("b.cond", vec![C(index as u8), D(-4 * (index as i64))]));
    }
    check(AArch64Neon, &a, &ops);
}
