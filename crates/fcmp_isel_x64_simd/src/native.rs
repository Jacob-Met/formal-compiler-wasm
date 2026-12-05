use super::Kernel;
use std::arch::{asm, x86_64::__m128i};
pub(crate) fn standard_fp() -> bool {
    let mut csr = 0u32;
    unsafe { asm!("stmxcsr [{ptr}]",ptr=in(reg)&mut csr,options(nostack,preserves_flags)) };
    csr & 0x9fc0 == 0x1f80
}
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn execute(op: Kernel, a: [u8; 16], b: [u8; 16], c: [u8; 16]) -> [u8; 16] {
    let a: __m128i = std::mem::transmute(a);
    let b: __m128i = std::mem::transmute(b);
    let c: __m128i = std::mem::transmute(c);
    let out: __m128i;
    match op {
        Kernel::Swizzle => {
            let threshold: __m128i = std::mem::transmute([15u8; 16]);
            // Signed 16..127 becomes 0xff; 128..255 already has bit 7 set.
            asm!("vpcmpgtb {t}, {b}, {bound}","vpor {t}, {t}, {b}","vpshufb {t}, {a}, {t}",
                t=out(xmm_reg)out,b=in(xmm_reg)b,a=in(xmm_reg)a,bound=in(xmm_reg)threshold,
                options(nomem,nostack,preserves_flags));
        }
        Kernel::Bitselect => {
            asm!("vpxor {t}, {a}, {b}","vpand {t}, {t}, {c}","vpxor {t}, {t}, {b}",
            t=out(xmm_reg)out,a=in(xmm_reg)a,b=in(xmm_reg)b,c=in(xmm_reg)c,options(nomem,nostack,preserves_flags))
        }
        Kernel::DotI16 => {
            asm!("vpmaddwd {t}, {a}, {b}",t=lateout(xmm_reg)out,a=in(xmm_reg)a,b=in(xmm_reg)b,options(nomem,nostack,preserves_flags))
        }
        Kernel::MinF32 | Kernel::MaxF32 => {
            let nan: __m128i = std::mem::transmute([0x7fc0_0000u32; 4]);
            macro_rules! extrema{($op:literal,$tie:literal)=>{asm!(
                concat!($op," {t}, {a}, {b}"),concat!($op," {s}, {b}, {a}"),concat!($tie," {t}, {t}, {s}"),
                "vcmpunordps {s}, {a}, {b}","vandnps {t}, {s}, {t}","vandps {s}, {s}, {nan}","vorps {t}, {t}, {s}",
                t=out(xmm_reg)out,s=out(xmm_reg)_,a=in(xmm_reg)a,b=in(xmm_reg)b,nan=in(xmm_reg)nan,options(nomem,nostack,preserves_flags))}}
            if op == Kernel::MinF32 {
                extrema!("vminps", "vorps");
            } else {
                extrema!("vmaxps", "vandps");
            }
        }
    }
    std::mem::transmute(out)
}
