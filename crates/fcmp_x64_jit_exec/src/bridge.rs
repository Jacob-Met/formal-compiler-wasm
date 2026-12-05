use super::{error, Result, VMContext};
use fcmp_abi::{FuncSig, TargetIsa};
use fcmp_abi_calling_conv::{context, Area, Convention, Place};
use std::{fmt::Write, mem::offset_of};

fn register(n: u8) -> Result<&'static str> {
    match n {
        0 => Ok("rax"),
        1 => Ok("rcx"),
        2 => Ok("rdx"),
        6 => Ok("rsi"),
        7 => Ok("rdi"),
        8 => Ok("r8"),
        9 => Ok("r9"),
        _ => Err(error("unsupported physical integer register")),
    }
}
fn address(place: Place, bias: usize) -> Result<String> {
    match place {
        Place::Reg(r) => Ok(register(r.number)?.to_owned()),
        Place::Mem(Area::Outgoing, off) => Ok(format!("[rsp+{}]", bias + off as usize)),
        _ => Err(error("unexpected ABI stack area")),
    }
}
fn copy(text: &mut String, src: &str, dst: &str) {
    if src.starts_with('[') && dst.starts_with('[') {
        writeln!(text, " mov r11,{src}\n mov {dst},r11").unwrap();
    } else {
        writeln!(text, " mov {dst},{src}").unwrap();
    }
}

/// Enter the W9E physical ABI, adapt it to the native selector's array ABI,
/// then return through both real frames. Overflow results reuse outgoing space.
pub(super) fn append(text: &mut String, index: usize, sig: &FuncSig) -> Result<()> {
    let target = TargetIsa::X86_64Avx2;
    let abi = Convention::outgoing(target, sig)?;
    let ctx = register(context(target).number)?;
    let args = offset_of!(VMContext, arguments);
    let results = offset_of!(VMContext, results);
    let status = offset_of!(VMContext, status);
    let area = abi.stack_bytes;
    writeln!(text,".globl entry_{index}\nentry_{index}:\n push rbx\n mov rbx,{ctx}\n sub rsp,{area}\n mov r10,[rbx+{args}]").unwrap();
    for (i, p) in abi.parameters.iter().enumerate() {
        copy(text, &format!("[r10+{}]", 8 * i), &address(*p, 0)?);
    }
    writeln!(text," call .Lbody_{index}\n cmp DWORD PTR [rbx+{status}],0\n jne .Lexit_{index}\n mov r10,[rbx+{results}]").unwrap();
    for (i, p) in abi.results.iter().enumerate() {
        copy(text, &address(*p, 0)?, &format!("[r10+{}]", 8 * i));
    }
    writeln!(text, ".Lexit_{index}:\n add rsp,{area}\n pop rbx\n ret").unwrap();
    let result_base = 8 * sig.params.len();
    let frame = (result_base + 8 * sig.results.len()).next_multiple_of(16);
    let incoming = frame + 16; // saved RBX and return PC
    writeln!(
        text,
        ".Lbody_{index}:\n push rbx\n mov rbx,{ctx}\n sub rsp,{frame}"
    )
    .unwrap();
    for (i, p) in abi.parameters.iter().enumerate() {
        copy(text, &address(*p, incoming)?, &format!("[rsp+{}]", 8 * i));
    }
    writeln!(text," mov rdi,rsp\n lea rsi,[rsp+{result_base}]\n mov rdx,[rbx+{}]\n mov rcx,[rbx+{}]\n lea r8,[rbx+{}]\n call fcmp_fn_{index}\n mov [rbx+{status}],eax\n test eax,eax\n jnz .Lleave_{index}",
        offset_of!(VMContext,memory),offset_of!(VMContext,length),offset_of!(VMContext,fuel)).unwrap();
    for (i, p) in abi.results.iter().enumerate() {
        copy(
            text,
            &format!("[rsp+{}]", result_base + 8 * i),
            &address(*p, incoming)?,
        );
    }
    writeln!(text, ".Lleave_{index}:\n add rsp,{frame}\n pop rbx\n ret").unwrap();
    Ok(())
}
