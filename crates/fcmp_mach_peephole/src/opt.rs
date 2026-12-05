use super::*;
use std::collections::BTreeSet;
fn writes_flags(isa: TargetIsa, op: Op) -> bool {
    matches!(op, Op::SubFlags(..) | Op::CmpZero(..) | Op::XorZero(_))
        || isa == X86 && matches!(op, Op::Sub(..))
}
/// Local rewrites, parameterized by all condition flags live on any outgoing
/// edge. Upper-half knowledge starts empty at every block, including entries
/// reached from several predecessors.
pub fn optimize(isa: TargetIsa, ops: &[Op], live_out: u8) -> Result<Vec<Op>> {
    if live_out & !(if isa == Arm { 15 } else { 63 }) != 0 {
        return Err(bad("invalid flag liveness mask"));
    }
    let mut live = live_out;
    let mut after = vec![0; ops.len()];
    for (i, &op) in ops.iter().enumerate().rev() {
        // A trapping access or fuel debit is also an exit. A later flag write
        // cannot kill a value observed by the caller on that earlier exit.
        if matches!(op, Op::Fuel(_) | Op::Mem(_) | Op::GuardedPair(..)) {
            live |= live_out;
        }
        after[i] = live;
        if writes_flags(isa, op) {
            live = 0;
        }
        if let Op::Set(_, f) = op {
            live |= f.bit();
        }
    }
    let mut zero = BTreeSet::new();
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        let op = ops[i];
        if let (Op::Sub(w, d, r) | Op::SubFlags(w, d, r), Some(Op::CmpZero(cw, cr))) =
            (op, ops.get(i + 1))
        {
            let same = Flag::Z.bit() | Flag::N.bit() | if isa == X86 { Flag::P.bit() } else { 0 };
            if w == *cw && d == *cr && after[i + 1] & !same == 0 {
                out.push(Op::SubFlags(w, d, r));
                if w == Width::W32 {
                    zero.insert(d);
                } else {
                    zero.remove(&d);
                }
                i += 2;
                continue;
            }
        }
        if let (Arm, Op::Mem(a), Some(Op::Mem(b))) = (isa, op, ops.get(i + 1)) {
            if can_pair(a, *b) {
                out.push(Op::GuardedPair(a, *b));
                if a.kind == Transfer::Load {
                    for d in [a.reg, b.reg] {
                        if a.width == Width::W32 {
                            zero.insert(d);
                        } else {
                            zero.remove(&d);
                        }
                    }
                }
                i += 2;
                continue;
            }
        }
        let next = match op {
            Op::Mov(w, d, s) if d == s && (w == Width::W64 || zero.contains(&d)) => None,
            Op::ZeroExtend(d, s) if d == s && zero.contains(&d) => None,
            Op::ZeroExtend(d, s) => Some(Op::Mov(Width::W32, d, s)),
            Op::Imm(w, d, v) if w.cut(v) == 0 && isa == Arm => Some(Op::ZeroReg(d)),
            Op::Imm(w, d, v) if w.cut(v) == 0 && isa == X86 && after[i] == 0 => {
                Some(Op::XorZero(d))
            }
            _ => Some(op),
        };
        if let Some(insn) = next {
            let fact = match insn {
                Op::Mov(w, d, s) => Some((d, w == Width::W32 || zero.contains(&s))),
                Op::Imm(w, d, v) => Some((d, w.cut(v) <= u64::from(u32::MAX))),
                Op::Sub(w, d, _) | Op::SubFlags(w, d, _) => Some((d, w == Width::W32)),
                Op::Set(d, _) | Op::XorZero(d) | Op::ZeroReg(d) => Some((d, true)),
                Op::Mem(a) if a.kind == Transfer::Load => Some((a.reg, a.width == Width::W32)),
                Op::GuardedPair(a, b) if a.kind == Transfer::Load => {
                    if a.width == Width::W32 {
                        zero.insert(a.reg);
                    } else {
                        zero.remove(&a.reg);
                    }
                    Some((b.reg, b.width == Width::W32))
                }
                _ => None,
            };
            if let Some((d, clear)) = fact {
                if clear {
                    zero.insert(d);
                } else {
                    zero.remove(&d);
                }
            }
            out.push(insn);
        }
        i += 1;
    }
    Ok(out)
}
