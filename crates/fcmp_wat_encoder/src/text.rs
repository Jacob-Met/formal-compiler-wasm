use super::*;
use crate::syntax::{float, integer, Node};
use std::collections::HashMap;
type Names = HashMap<String, u32>;
fn at(xs: &[Node], i: usize) -> Result<&Node> {
    xs.get(i).ok_or_else(|| err("missing immediate or field"))
}
fn atom(xs: &[Node], i: usize) -> Result<&str> {
    at(xs, i)?.atom()
}
fn id(xs: &[Node]) -> (Option<&str>, &[Node]) {
    if let Some(Node::Atom(s)) = xs.first() {
        if s.starts_with('$') {
            return (Some(s), &xs[1..]);
        }
    }
    (None, xs)
}
fn bind(map: &mut Names, name: Option<&str>, i: u32) -> Result<()> {
    if let Some(n) = name {
        if n.len() == 1 || map.insert(n.into(), i).is_some() {
            return Err(err("duplicate or empty identifier"));
        }
    }
    Ok(())
}
fn resolve(s: &str, names: &Names, kind: &'static str) -> Result<u32> {
    if s.starts_with('$') {
        names
            .get(s)
            .copied()
            .ok_or_else(|| err(format!("unknown {kind} {s}")))
    } else {
        Ok(integer(s, 32, false)? as u32)
    }
}
fn name(n: &Node) -> Result<String> {
    String::from_utf8(n.bytes()?.to_vec()).map_err(|_| err("invalid UTF-8 in name"))
}
fn val(s: &str) -> Result<ValType> {
    match s {
        "i32" => Ok(I32),
        "i64" => Ok(I64),
        "f32" => Ok(F32),
        "f64" => Ok(F64),
        "v128" => Ok(V128),
        "funcref" => Ok(FuncRef),
        "externref" => Ok(ExternRef),
        _ => Err(err("unknown value type")),
    }
}
fn signature(xs: &[Node]) -> Result<FuncSig> {
    let mut params = Vec::new();
    let mut results = Vec::new();
    for x in xs {
        let (k, values) = x.list()?;
        let (n, values) = id(values);
        if n.is_some() && (k != "param" || values.len() != 1) {
            return Err(err("invalid named parameter"));
        }
        let list = match k {
            "param" if results.is_empty() => &mut params,
            "result" => &mut results,
            _ => return Err(err("invalid function signature")),
        };
        for a in values {
            list.push(val(a.atom()?)?);
        }
    }
    Ok(FuncSig::new(params, results))
}
struct Env<'a> {
    funcs: &'a Names,
    types: &'a Names,
    locals: Names,
    labels: Vec<Option<String>>,
}

impl Env<'_> {
    fn label(&self, s: &str) -> Result<u32> {
        if s.starts_with('$') {
            let d = self
                .labels
                .iter()
                .rev()
                .position(|v| v.as_deref() == Some(s))
                .ok_or_else(|| err("unknown label"))?;
            count(d)
        } else {
            Ok(integer(s, 32, false)? as u32)
        }
    }

    fn control(&mut self, k: &str, args: &[Node], out: &mut Vec<Op>) -> Result<usize> {
        let (label, rest) = id(args);
        let mut used = args.len() - rest.len();
        let mut bt = BlockType::Empty;
        if let Some((kind, v)) = rest.first().and_then(|x| x.list().ok()) {
            if kind == "result" || kind == "type" {
                if v.len() != 1 {
                    return Err(err("use a type index for multi-value blocks"));
                }
                bt = if kind == "result" {
                    BlockType::Value(val(atom(v, 0)?)?)
                } else {
                    BlockType::Type(resolve(atom(v, 0)?, self.types, "type")?)
                };
                used += 1;
            }
        }
        self.labels.push(label.map(str::to_owned));
        out.push(match k {
            "block" => Op::Block(bt),
            "loop" => Op::Loop(bt),
            _ => Op::If(bt),
        });
        Ok(used)
    }

    fn leaf(&self, k: &str, args: &[Node]) -> Result<(Op, usize)> {
        let immediate = || atom(args, 0);
        let pair = match k {
            "unreachable" => (Op::Unreachable, 0),
            "nop" => (Op::Nop, 0),
            "return" => (Op::Return, 0),
            "drop" => (Op::Drop, 0),
            "br" => (Op::Br(self.label(immediate()?)?), 1),
            "br_if" => (Op::BrIf(self.label(immediate()?)?), 1),
            "call" => (Op::Call(resolve(immediate()?, self.funcs, "function")?), 1),
            "local.get" | "local.set" | "local.tee" => {
                let n = resolve(immediate()?, &self.locals, "local")?;
                (
                    match k {
                        "local.get" => Op::LocalGet(n),
                        "local.set" => Op::LocalSet(n),
                        _ => Op::LocalTee(n),
                    },
                    1,
                )
            }
            "i32.const" => (Op::I32Const(integer(immediate()?, 32, true)? as i32), 1),
            "i64.const" => (Op::I64Const(integer(immediate()?, 64, true)? as i64), 1),
            "f32.const" => (Op::F32Const(float(immediate()?, 32)? as u32), 1),
            "f64.const" => (Op::F64Const(float(immediate()?, 64)?), 1),
            "i32x4.add" => (Op::I32x4Add, 0),
            "i32x4.extract_lane" => (Op::I32x4Extract(integer(immediate()?, 8, false)? as u8), 1),
            "v128.const" => {
                let shape = immediate()?;
                let width = match shape {
                    "i8x16" => 1,
                    "i16x8" => 2,
                    "i32x4" | "f32x4" => 4,
                    "i64x2" | "f64x2" => 8,
                    _ => return Err(err("unsupported vector shape")),
                };
                let lanes = 16 / width;
                let mut bytes = [0u8; 16];
                for i in 0..lanes {
                    let a = atom(args, 1 + i)?;
                    let v = if shape.starts_with('f') {
                        float(a, (8 * width) as u32)?
                    } else {
                        integer(a, (8 * width) as u32, true)?
                    };
                    bytes[i * width..(i + 1) * width].copy_from_slice(&v.to_le_bytes()[..width]);
                }
                (Op::V128Const(bytes), 1 + lanes)
            }
            "i32.load" | "i32.store" => {
                let (mut align, mut offset) = (None, None);
                let mut n = 0;
                while let Some(Node::Atom(a)) = args.get(n) {
                    if let Some(v) = a.strip_prefix("offset=") {
                        if offset.is_some() {
                            return Err(err("duplicate offset"));
                        }
                        offset = Some(integer(v, 32, false)? as u32);
                    } else if let Some(v) = a.strip_prefix("align=") {
                        let a = integer(v, 32, false)? as u32;
                        if !a.is_power_of_two() || align.is_some() {
                            return Err(err("invalid alignment"));
                        }
                        align = Some(a.trailing_zeros());
                    } else {
                        break;
                    }
                    n += 1;
                }
                let align = align.unwrap_or(2);
                let offset = offset.unwrap_or(0);
                (
                    if k == "i32.load" {
                        Op::I32Load { align, offset }
                    } else {
                        Op::I32Store { align, offset }
                    },
                    n,
                )
            }
            _ => (
                Op::Numeric(
                    Numeric::parse_text(k)
                        .ok_or_else(|| err(format!("unknown instruction {k}")))?,
                ),
                0,
            ),
        };
        Ok(pair)
    }

    fn folded(&mut self, n: &Node, out: &mut Vec<Op>) -> Result<()> {
        let (k, args) = n.list()?;
        if ["block", "loop", "if"].contains(&k) {
            let old = self.labels.len();
            let used = self.control(k, args, out)?;
            let body = &args[used..];
            if k == "if" {
                let split = body
                    .iter()
                    .position(|x| matches!(x.list(), Ok(("then", _))))
                    .ok_or_else(|| err("folded if lacks then"))?;
                // Condition expressions precede the if instruction and use outer labels.
                let entry = out.pop().ok_or_else(|| err("missing if"))?;
                let label = self.labels.pop().ok_or_else(|| err("missing if label"))?;
                for e in &body[..split] {
                    self.folded(e, out)?;
                }
                self.labels.push(label);
                out.push(entry);
                self.sequence(body[split].list()?.1, out)?;
                match &body[split + 1..] {
                    [] => {}
                    [other] => {
                        let (tag, arm) = other.list()?;
                        if tag != "else" {
                            return Err(err("expected else arm"));
                        }
                        out.push(Op::Else);
                        self.sequence(arm, out)?;
                    }
                    _ => return Err(err("extra if arms")),
                }
            } else {
                self.sequence(body, out)?;
            }
            if self.labels.len() != old + 1 {
                return Err(err("unbalanced nested labels"));
            }
            self.labels.pop();
            out.push(Op::End);
            return Ok(());
        }
        let (op, n) = self.leaf(k, args)?;
        for e in &args[n..] {
            self.folded(e, out)?;
        }
        out.push(op);
        Ok(())
    }

    fn sequence(&mut self, nodes: &[Node], out: &mut Vec<Op>) -> Result<()> {
        let initial = self.labels.len();
        let mut i = 0;
        while i < nodes.len() {
            match &nodes[i] {
                Node::List(_) => {
                    self.folded(&nodes[i], out)?;
                    i += 1;
                }
                Node::Atom(s) => {
                    i += 1;
                    let args = &nodes[i..];
                    match s.as_str() {
                        "block" | "loop" | "if" => i += self.control(s, args, out)?,
                        "end" | "else" => {
                            if self.labels.len() <= initial {
                                return Err(err("unexpected flat control delimiter"));
                            }
                            let (label, rest) = id(args);
                            i += args.len() - rest.len();
                            if label.is_some()
                                && self.labels.last().and_then(Option::as_deref) != label
                            {
                                return Err(err("wrong closing label"));
                            }
                            if s == "end" {
                                self.labels.pop();
                                out.push(Op::End);
                            } else {
                                out.push(Op::Else);
                            }
                        }
                        _ => {
                            let (op, n) = self.leaf(s, args)?;
                            out.push(op);
                            i += n;
                        }
                    }
                }
                _ => return Err(err("string outside data or name")),
            }
        }
        if self.labels.len() != initial {
            return Err(err("unterminated flat control"));
        }
        Ok(())
    }
}

/// Assemble fields and both folded and flat instructions without temporary files.
pub fn assemble(source: &str) -> Result<Vec<u8>> {
    let tree = crate::syntax::parse(source)?;
    let (k, nodes) = tree.list()?;
    if k != "module" {
        return Err(err("expected module"));
    }
    let (_, fields) = id(nodes);
    let (mut types, mut funcs, mut memories) = (Names::new(), Names::new(), Names::new());
    let mut m = WasmModuleBuilder::new();
    let (mut nfunc, mut nmem) = (0u32, 0u32);
    for f in fields {
        let (k, body) = f.list()?;
        let (n, rest) = id(body);
        match k {
            "type" => {
                bind(&mut types, n, count(m.types.len())?)?;
                if rest.len() != 1 {
                    return Err(err("invalid type definition"));
                }
                let (tag, t) = rest[0].list()?;
                if tag != "func" {
                    return Err(err("only function types supported"));
                }
                m.types.push(signature(t)?);
            }
            "func" => {
                bind(&mut funcs, n, nfunc)?;
                nfunc = nfunc
                    .checked_add(1)
                    .ok_or_else(|| err("function count overflow"))?;
            }
            "memory" => {
                bind(&mut memories, n, nmem)?;
                nmem += 1;
            }
            "data" | "export" => {}
            _ => return Err(err(format!("unsupported fixture field {k}"))),
        }
    }
    for field in fields {
        let (k, args) = field.list()?;
        match k {
            "type" => {}
            "export" => {
                if args.len() != 2 {
                    return Err(err("invalid export"));
                }
                let (k, refargs) = args[1].list()?;
                if refargs.len() != 1 {
                    return Err(err("invalid export reference"));
                }
                let target = match k {
                    "func" => Export::Function(resolve(atom(refargs, 0)?, &funcs, "function")?),
                    "memory" => Export::Memory(resolve(atom(refargs, 0)?, &memories, "memory")?),
                    _ => return Err(err("invalid export kind")),
                };
                m.export(name(&args[0])?, target);
            }
            "memory" => {
                let (_, mut xs) = id(args);
                while let Some(("export", v)) = xs.first().and_then(|x| x.list().ok()) {
                    if v.len() != 1 {
                        return Err(err("invalid inline export"));
                    }
                    m.export(name(&v[0])?, Export::Memory(0));
                    xs = &xs[1..];
                }
                if xs.is_empty() || xs.len() > 2 {
                    return Err(err("invalid memory declaration"));
                }
                let min = integer(atom(xs, 0)?, 32, false)? as u32;
                let max = xs
                    .get(1)
                    .map(|v| integer(v.atom()?, 32, false).map(|n| n as u32))
                    .transpose()?;
                m.memory(min, max)?;
            }
            "data" => {
                let (o, off) = at(args, 0)?.list()?;
                if o != "i32.const" || off.len() != 1 {
                    return Err(err("invalid active data offset"));
                }
                let mut bytes = Vec::new();
                for v in &args[1..] {
                    bytes.extend_from_slice(v.bytes()?);
                }
                m.data(integer(atom(off, 0)?, 32, true)? as i32, bytes);
            }
            "func" => {
                let (_, xs) = id(args);
                let mut i = 0;
                let mut locals = Names::new();
                let mut params = Vec::new();
                let mut results = Vec::new();
                let mut local_types = Vec::new();
                let mut explicit = None;
                let mut phase = 0;
                let number = count(m.funcs.len())?;
                while let Some((tag, v)) = xs.get(i).and_then(|x| x.list().ok()) {
                    match tag {
                        "export" if phase == 0 => {
                            if v.len() != 1 {
                                return Err(err("invalid inline export"));
                            }
                            m.export(name(&v[0])?, Export::Function(number));
                        }
                        "type" if phase == 0 && explicit.is_none() => {
                            if v.len() != 1 {
                                return Err(err("invalid type use"));
                            }
                            explicit = Some(resolve(atom(v, 0)?, &types, "type")?);
                        }
                        "param" | "result" | "local" => {
                            let order = match tag {
                                "param" => 1,
                                "result" => 2,
                                _ => 3,
                            };
                            if order < phase {
                                return Err(err("misordered function declarations"));
                            }
                            phase = order;
                            let (n, vs) = id(v);
                            if n.is_some() && (vs.len() != 1 || tag == "result") {
                                return Err(err("invalid named declaration"));
                            }
                            // A type-use-only function inherits unnamed parameters before its declared locals.
                            let inherited = if params.is_empty() && tag == "local" {
                                explicit
                                    .and_then(|j| m.types.get(j as usize))
                                    .map_or(0, |s| s.params.len())
                            } else {
                                0
                            };
                            bind(
                                &mut locals,
                                n,
                                count(params.len() + inherited + local_types.len())?,
                            )?;
                            for v in vs {
                                let t = val(v.atom()?)?;
                                match tag {
                                    "param" => params.push(t),
                                    "result" => results.push(t),
                                    _ => local_types.push(t),
                                }
                            }
                        }
                        _ => break,
                    }
                    i += 1;
                }
                let type_index = if let Some(j) = explicit {
                    let sig = m.types.get(j as usize).ok_or(index_error("type", j))?;
                    if (!params.is_empty() || !results.is_empty())
                        && (sig.params != params || sig.results != results)
                    {
                        return Err(err("inline type-use mismatch"));
                    }
                    j
                } else {
                    m.intern_type(FuncSig::new(params, results))?
                };
                let mut env = Env {
                    funcs: &funcs,
                    types: &types,
                    locals,
                    labels: vec![None],
                };
                let mut body = Vec::new();
                env.sequence(&xs[i..], &mut body)?;
                let mut groups: Vec<(u32, ValType)> = Vec::new();
                for t in local_types {
                    if let Some((n, prev)) = groups.last_mut() {
                        if *prev == t {
                            *n = n.checked_add(1).ok_or_else(|| err("too many locals"))?;
                            continue;
                        }
                    }
                    groups.push((1, t));
                }
                m.funcs.push(Function {
                    type_index,
                    locals: groups,
                    body,
                });
            }
            _ => return Err(err("unsupported field")),
        }
    }
    m.encode()
}
