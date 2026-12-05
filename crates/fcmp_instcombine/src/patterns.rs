use crate::{action, rules::*, Replacement, Rewrite};
use fcmp_ir_interp::Operation;
use std::collections::HashMap;
use Kind::*;
use Replacement::*;
pub(crate) struct Prior<'a> {
    pub expressions: &'a [Option<Operation>],
    pub defs: &'a HashMap<usize, usize>,
    pub zero: &'a [bool],
}
impl Prior<'_> {
    fn op(&self, id: usize) -> Option<&Operation> {
        self.expressions.get(id)?.as_ref()
    }
    fn number(&self, id: usize) -> Option<u64> {
        if self.zero[id] {
            Some(0)
        } else {
            literal(&self.op(id)?.opcode).map(|v| v.1)
        }
    }
    fn expr(&self, id: usize) -> Option<(Int, &[usize])> {
        let o = self.op(id)?;
        Some((Int::decode(&o.opcode)?, &o.inputs))
    }
    fn split_const(&self, k: Kind, id: usize) -> Option<(usize, u64, usize)> {
        let (sub, args) = self.expr(id)?;
        if sub.kind != k {
            return None;
        }
        let [a, b] = *args else {
            return None;
        };
        if let Some(n) = self.number(b) {
            Some((a, n, b))
        } else if k.commutes() {
            Some((b, self.number(a)?, a))
        } else {
            None
        }
    }
    fn complementary(&self, a: usize, b: usize, w: u32) -> bool {
        if let (Some(x), Some(y)) = (self.number(a), self.number(b)) {
            return x.wrapping_add(y) & u64::from(w - 1) == 0;
        }
        [(a,b),(b,a)].into_iter().any(|(x,k)|matches!(self.expr(x),Some((Int{kind:Sub,..},[n,z])) if *z==k && self.number(*n).is_some_and(|v|v&u64::from(w-1)==0)))
    }
}
pub(crate) fn simplify(t: Int, args: &[usize], p: &Prior, uses: &[usize]) -> Option<Rewrite> {
    let (&a, rest) = args.split_first()?;
    let ca = p.number(a);
    if rest.is_empty() {
        if let Some(c) = ca {
            return Some(action(
                "constant unary",
                Const(t.result_width(), t.evaluate(c, 0)),
            ));
        }
        if t.kind == Eqz && t.width == 32 {
            if let Some((cmp, x)) = p.expr(a) {
                if let Some(k) = cmp.kind.inverse_cmp() {
                    return Some(action(
                        "negate comparison",
                        Op(Int { kind: k, ..cmp }, x.to_vec()),
                    ));
                }
            }
        }
        return None;
    }
    let b = rest[0];
    let cb = p.number(b);
    if let (Some(x), Some(y)) = (ca, cb) {
        return Some(action(
            "constant binary",
            Const(t.result_width(), t.evaluate(x, y)),
        ));
    }
    let mask = t.mask();
    let k = t.kind;
    if a == b {
        let new = match k {
            And | Or => Some(Alias(a)),
            Sub | Xor | Ne | LtS | LtU | GtS | GtU => Some(Const(t.result_width(), 0)),
            Eq | LeS | LeU | GeS | GeU => Some(Const(32, 1)),
            _ => None,
        };
        if let Some(new) = new {
            return Some(action("identical operands", new));
        }
    }
    if let Some(n) = cb {
        let result = match k {
            Sub if n == 0 => Some(Alias(a)),
            Shl | ShrU | ShrS | RotL | RotR if n & u64::from(t.width - 1) == 0 => Some(Alias(a)),
            LtU if n == 0 => Some(Const(32, 0)),
            GtU if n == mask => Some(Const(32, 0)),
            LeU if n == mask => Some(Const(32, 1)),
            GeU if n == 0 => Some(Const(32, 1)),
            _ => None,
        };
        if let Some(r) = result {
            return Some(action("right identity or bound", r));
        }
    }
    if let Some(n) = ca {
        let r = match k {
            Shl | ShrU | ShrS | RotL | RotR if n == 0 => Some(Const(t.width, 0)),
            ShrS | RotL | RotR if n == mask => Some(Const(t.width, mask)),
            GtU if n == 0 => Some(Const(32, 0)),
            LtU if n == mask => Some(Const(32, 0)),
            GeU if n == mask => Some(Const(32, 1)),
            LeU if n == 0 => Some(Const(32, 1)),
            _ => None,
        };
        if let Some(r) = r {
            return Some(action("left identity or bound", r));
        }
    }
    if k.commutes() {
        if let Some((x, c)) = cb.map(|c| (a, c)).or_else(|| ca.map(|c| (b, c))) {
            let r = match (k, c) {
                (Add | Or | Xor, 0) | (Mul, 1) => Some(Alias(x)),
                (And, n) if n == mask => Some(Alias(x)),
                (Mul | And, 0) => Some(Const(t.width, 0)),
                (Or, n) if n == mask => Some(Const(t.width, mask)),
                (Eq, 0) => Some(Op(Int { kind: Eqz, ..t }, vec![x])),
                _ => None,
            };
            if let Some(r) = r {
                return Some(action("commutative identity", r));
            }
        }
    }
    if k == Or {
        for (left, right) in [(a, b), (b, a)] {
            if let (Some((Int { kind: Shl, .. }, [x, n])), Some((Int { kind: ShrU, .. }, [y, m]))) =
                (p.expr(left), p.expr(right))
            {
                if x == y && p.complementary(*n, *m, t.width) {
                    return Some(action(
                        "rotate from complementary shifts",
                        Op(Int { kind: RotL, ..t }, vec![*x, *n]),
                    ));
                }
            }
        }
    }
    if matches!(k, And | Or) {
        if let (Some((x, kx, c)), Some((y, ky, _))) = (p.split_const(Xor, a), p.split_const(Xor, b))
        {
            if kx == t.mask() && ky == kx {
                let later = if p.defs.get(&a)? > p.defs.get(&b)? {
                    a
                } else {
                    b
                };
                if uses[later] == 1 {
                    return Some(Rewrite {
                        rule: "De Morgan",
                        earlier: Some((
                            later,
                            Op(
                                Int {
                                    kind: if k == And { Or } else { And },
                                    ..t
                                },
                                vec![x, y],
                            ),
                        )),
                        new: Op(Int { kind: Xor, ..t }, vec![later, c]),
                    });
                }
            }
        }
    }
    if k.associative() {
        for (inner, last) in [(a, b), (b, a)] {
            if let (Some((x, c, _)), Some(d)) = (p.split_const(k, inner), p.number(last)) {
                if uses[inner] == 1 && p.defs.contains_key(&inner) {
                    return Some(Rewrite {
                        rule: "reassociate constants",
                        earlier: Some((inner, Const(t.width, t.evaluate(c, d)))),
                        new: Op(t, vec![x, inner]),
                    });
                }
            }
        }
    }
    for (x, y) in [(a, b), (b, a)] {
        if let Some((inner, args)) = p.expr(y) {
            if ((k == And && inner.kind == Or) || (k == Or && inner.kind == And))
                && args.contains(&x)
            {
                return Some(action("absorption", Alias(x)));
            }
            if k == Xor && inner.kind == Xor {
                if let [u, v] = *args {
                    if u == x || v == x {
                        return Some(action(
                            "cancel nested xor",
                            Alias(if u == x { v } else { u }),
                        ));
                    }
                }
            }
        }
    }
    None
}
