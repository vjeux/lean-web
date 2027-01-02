//! The expressions: what a value is, where a place is, and what is done for its effect.

use anyhow::{Context, Result, bail};

use super::body::{Body, Spot, paren};
use super::json::Id;
use super::lean::Step;
use super::program::{Ty, is_reference_text, pointee_text};

/// What is known of a variable before the program runs.
#[derive(Clone, Debug)]
pub enum Data {
    Bits(usize, u64),
    Pointer(String),
    /// Its parts, each with its place. What is not there is zero.
    Parts(Vec<(usize, Data)>),
}

/// The form of an array of structures that have nothing but numbers: how far one is from the next, the places and sizes in each, and the numbers.
type Form = (usize, Vec<(usize, usize)>, Vec<u64>);

/// A number with its size, or a pointer.
#[derive(Clone, Debug, PartialEq)]
enum Atom {
    Number(usize, u64),
    Pointer(String),
}

impl Data {
    fn atoms(&self, at: usize, out: &mut Vec<(usize, Atom)>) {
        match self {
            Data::Bits(n, v) => out.push((at, Atom::Number(*n, *v))),
            Data::Pointer(p) => out.push((at, Atom::Pointer(p.clone()))),
            Data::Parts(all) => all.iter().for_each(|(k, d)| d.atoms(at + k, out)),
        }
    }

    /// Its form, when it is such an array.
    fn form(&self) -> Option<Form> {
        let Data::Parts(all) = self else { return None };
        let stride = all.get(1)?.0 - all[0].0;
        let each: Vec<Vec<(usize, Atom)>> = all
            .iter()
            .map(|(_, d)| {
                let mut out = vec![];
                d.atoms(0, &mut out);
                out
            })
            .collect();
        let form: Vec<(usize, usize)> = each
            .iter()
            .find(|e| !e.is_empty())?
            .iter()
            .map(|(k, a)| match a {
                Atom::Number(n, _) => Some((*k, *n)),
                Atom::Pointer(_) => None,
            })
            .collect::<Option<_>>()?;
        if form.len() < 2 || all.iter().enumerate().any(|(i, (k, _))| *k != i * stride) {
            return None;
        }
        let mut out = Vec::new();
        for e in each {
            if e.is_empty() {
                out.extend(form.iter().map(|_| 0));
                continue;
            }
            if e.len() != form.len() {
                return None;
            }
            for ((k, a), (j, n)) in e.iter().zip(&form) {
                match a {
                    Atom::Number(m, v) if m == n && k == j => out.push(*v),
                    _ => return None,
                }
            }
        }
        Some((stride, form, out))
    }

    /// The Lean of it, beside definitions for long lists, whose names begin with `name`.
    pub fn text(&self, size: &str, name: &str, before: &mut String) -> String {
        let mut long = |ty: &str, all: Vec<String>| -> String {
            if all.len() <= 40 {
                return format!("[{}]", all.join(", "));
            }
            let parts: Vec<String> = all
                .chunks(400)
                .enumerate()
                .map(|(i, some)| {
                    before.push_str(&format!("def {name}_{i} : List {ty} := [{}]\n\n", some.join(", ")));
                    format!("{name}_{i}")
                })
                .collect();
            format!("({})", parts.join(" ++ "))
        };
        let mut all = Vec::new();
        self.atoms(0, &mut all);
        if all
            .iter()
            .all(|(_, a)| matches!(a, Atom::Number(_, 0)) || *a == Atom::Pointer("Ptr.null".to_string()))
        {
            return format!("Node.Cpp.zeros {size}");
        }
        if let Some((0, Atom::Number(n, _))) = all.first().cloned()
            && all
                .iter()
                .enumerate()
                .all(|(i, (k, a))| *k == i * n && matches!(a, Atom::Number(m, _) if *m == n))
        {
            let last = all.iter().rposition(|(_, a)| !matches!(a, Atom::Number(_, 0))).unwrap_or(0);
            let list = all[..=last]
                .iter()
                .map(|(_, a)| match a {
                    Atom::Number(_, v) => v.to_string(),
                    Atom::Pointer(p) => p.clone(),
                })
                .collect();
            return format!("Node.Cpp.numbers {size} {n} {}", long("Nat", list));
        }
        if let Some((stride, form, list)) = self.form() {
            let form: Vec<String> = form.iter().map(|(k, n)| format!("({k}, {n})")).collect();
            return format!(
                "Node.Cpp.table {size} {stride} [{}] {}",
                form.join(", "),
                long("Nat", list.iter().map(u64::to_string).collect())
            );
        }
        let list = all
            .iter()
            .filter_map(|(k, a)| match a {
                Atom::Number(_, 0) => None,
                Atom::Pointer(p) if p == "Ptr.null" => None,
                Atom::Number(n, v) => Some(format!("({k}, digits {v} {n})")),
                Atom::Pointer(p) => Some(format!("({k}, Node.Cpp.bytesOf {p})")),
            })
            .collect();
        format!("Node.Cpp.made {size} {}", long("(Nat × List Byte)", list))
    }
}

/// The first number behind a decimal point or in an exponent, as a fraction: `1.5e3`.
fn fraction(text: &str) -> Result<(String, String)> {
    let text = text.trim_end_matches(['f', 'F', 'l', 'L']);
    let (digits, power) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let power: i32 = power.parse()?;
    let (whole, rest) = digits.split_once('.').unwrap_or((digits, ""));
    let power = power - rest.len() as i32;
    let digits = format!("{whole}{rest}");
    let digits = digits.trim_start_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    Ok(if power >= 0 {
        (format!("({digits} * 10 ^ {power})"), "1".to_string())
    } else {
        (digits.to_string(), format!("(10 ^ {})", -power))
    })
}

/// The bytes of a text as it is written.
pub fn units(written: &str) -> Result<(Vec<u8>, usize)> {
    let (size, rest) = match written {
        w if w.starts_with("u8\"") => (1, &w[2..]),
        w if w.starts_with("u\"") => (2, &w[1..]),
        w if w.starts_with("U\"") || w.starts_with("L\"") => (4, &w[1..]),
        w => (1, w),
    };
    let inner = rest.strip_prefix('"').and_then(|r| r.strip_suffix('"')).context("a text")?;
    let mut out = Vec::new();
    let mut put = |n: u32| match size {
        1 => out.push(n as u8),
        2 => out.extend((n as u16).to_le_bytes()),
        _ => out.extend(n.to_le_bytes()),
    };
    let mut it = inner.chars().peekable();
    while let Some(c) = it.next() {
        if c != '\\' {
            if size == 1 {
                c.to_string().bytes().for_each(|b| put(b.into()))
            } else {
                in_units(c as u32, size).into_iter().for_each(&mut put)
            }
            continue;
        }
        let c = it.next().context("an escape")?;
        match c {
            'n' => put(10),
            't' => put(9),
            'r' => put(13),
            'a' => put(7),
            'b' => put(8),
            'v' => put(11),
            'f' => put(12),
            '0'..='7' => {
                let mut n = c.to_digit(8).unwrap();
                for _ in 0..2 {
                    if let Some(d) = it.peek().and_then(|c| c.to_digit(8)) {
                        n = n * 8 + d;
                        it.next();
                    }
                }
                put(n)
            }
            'x' => {
                let mut n = 0;
                while let Some(d) = it.peek().and_then(|c| c.to_digit(16)) {
                    n = n * 16 + d;
                    it.next();
                }
                put(n)
            }
            'u' | 'U' => {
                let mut n = 0;
                for _ in 0..if c == 'u' { 4 } else { 8 } {
                    n = n * 16 + it.next().and_then(|c| c.to_digit(16)).context("an escape")?;
                }
                if size == 1 {
                    char::from_u32(n).context("an escape")?.to_string().bytes().for_each(|b| put(b.into()))
                } else {
                    in_units(n, size).into_iter().for_each(&mut put)
                }
            }
            c => put(c as u32),
        }
    }
    put(0);
    Ok((out, size))
}

/// A character in units of two or four bytes: one that has no room in two is two of them.
fn in_units(c: u32, size: usize) -> Vec<u32> {
    if size == 2 && c > 0xffff {
        vec![0xd800 + ((c - 0x10000) >> 10), 0xdc00 + (c - 0x10000) % 0x400]
    } else {
        vec![c]
    }
}

pub fn literal(n: &str, ty: &Ty) -> Result<String> {
    Ok(match ty {
        Ty::Whole("Bool") => if n == "0" || n == "false" { "false" } else { "true" }.to_string(),
        Ty::Whole(t) => format!("({n} : {t})"),
        Ty::Double => format!("(Double.ofFraction ({n}) 1)"),
        Ty::Single => format!("(Single.ofFraction ({n}) 1)"),
        Ty::Pointer if n == "0" => "Ptr.null".to_string(),
        _ => bail!("the number {n} as {ty:?}"),
    })
}

/// `a op b` of two values of one type.
fn compared(op: &str, a: &str, b: &str, ty: &Ty) -> Result<String> {
    let (a, b) = (paren(a), paren(b));
    Ok(match ty {
        Ty::Whole("Bool") if !matches!(op, "==" | "!=") => {
            return compared(
                op,
                &format!("(cast UInt8 {a})"),
                &format!("(cast UInt8 {b})"),
                &Ty::Whole("UInt8"),
            );
        }
        Ty::Whole(_) => match op {
            "==" => format!("({a} == {b})"),
            "!=" => format!("({a} != {b})"),
            _ => format!(
                "(decide ({a} {} {b}))",
                match op {
                    "<=" => "≤",
                    ">=" => "≥",
                    o => o,
                }
            ),
        },
        Ty::Double | Ty::Single => {
            let t = ty.lean();
            match op {
                "==" => format!("({t}.eq {a} {b})"),
                "!=" => format!("(!{t}.eq {a} {b})"),
                "<" => format!("({t}.lt {a} {b})"),
                ">" => format!("({t}.lt {b} {a})"),
                "<=" => format!("({t}.le {a} {b})"),
                _ => format!("({t}.le {b} {a})"),
            }
        }
        Ty::Pointer => match op {
            "==" => format!("({a} == {b})"),
            "!=" => format!("({a} != {b})"),
            "<" => format!("(before {a} {b})"),
            ">" => format!("(before {b} {a})"),
            "<=" => format!("(!before {b} {a})"),
            _ => format!("(!before {a} {b})"),
        },
        _ => bail!("`{op}` of {ty:?}"),
    })
}

impl Body<'_, '_> {
    /// Whether an expression is a place, and no value.
    pub fn is_place(&self, id: Id) -> bool {
        matches!(self.node(id).say("valueCategory"), Some("lvalue" | "xvalue"))
    }

    fn pointee(&self, id: Id) -> Result<Ty> {
        let n = self.node(id);
        let t = n.whole_type();
        let of = pointee_text(t).with_context(|| format!("the pointer `{t}`"))?;
        self.l.p.ty_from(&of, id).or_else(|why| {
            // `value_type *`, of a class that the text doesn't say: what the pointer is made of knows it.
            let first = n.inner.first().copied();
            match (n.kind.as_str(), n.say("opcode"), n.say("castKind")) {
                ("UnaryOperator", Some("&"), _) => self.ty(first.context("the place of nothing")?),
                ("BinaryOperator", Some("+" | "-"), _) => {
                    let is_first = self.ty(n.inner[0])? == Ty::Pointer;
                    self.pointee(n.inner[usize::from(!is_first)])
                }
                ("ParenExpr", ..) | ("ImplicitCastExpr", _, Some("NoOp" | "LValueToRValue")) => {
                    self.pointee(first.context("nothing")?)
                }
                ("DeclRefExpr", ..) => {
                    let d = self.l.p.referred(n, "referencedDecl").context("a name")?;
                    let init = self
                        .node(d)
                        .inner
                        .iter()
                        .copied()
                        .find(|c| self.node(*c).say("valueCategory").is_some());
                    self.pointee(init.ok_or(why)?)
                }
                _ if self.callee_of(id).is_some() => {
                    let f = self.callee_of(id).unwrap();
                    let text = super::lower::returned_text(self.node(f).whole_type())?;
                    let of = pointee_text(text).with_context(|| format!("the pointer `{text}`"))?;
                    self.l.p.ty(&of, f)
                }
                _ => Err(why),
            }
        })
    }

    /// How many bytes `p + 1` goes on.
    fn stride(&mut self, id: Id) -> Result<usize> {
        let of = self.pointee(id)?;
        Ok(self.l.layout(&of)?.0)
    }

    /// What is done, without what it gives.
    pub fn effect(&mut self, id: Id) -> Result<()> {
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr" | "ExprWithCleanups" | "ConstantExpr" => return self.effect(n.inner[0]),
            "BinaryOperator" if n.say("opcode") == Some(",") => {
                self.effect(n.inner[0])?;
                return self.effect(n.inner[1]);
            }
            "ImplicitCastExpr" | "CStyleCastExpr" | "CXXStaticCastExpr" | "CXXFunctionalCastExpr"
                if matches!(n.say("castKind"), Some("ToVoid" | "NoOp" | "LValueToRValue")) =>
            {
                return self.effect(n.inner[0]);
            }
            "ConditionalOperator" => {
                let c = self.truth(n.inner[0])?;
                let yes = self.sometimes(|b| b.effect(n.inner[1]))?;
                let no = self.sometimes(|b| b.effect(n.inner[2]))?;
                self.emit(Step::If(c, yes, no));
                return Ok(());
            }
            "BinaryOperator" if matches!(n.say("opcode"), Some("&&" | "||")) => {
                self.value(id)?;
                return Ok(());
            }
            _ => {}
        }
        let ty = self.ty(id)?;
        if matches!(ty, Ty::Class(_)) && n.kind == "BinaryOperator" && n.say("opcode") == Some("=") {
            self.assigned_whole(id)?;
            return Ok(());
        }
        if self.is_place(id) {
            // Nobody asks where it is, so a variable of Lean has no address here.
            match n.kind.as_str() {
                "DeclRefExpr" => {}
                "BinaryOperator" | "CompoundAssignOperator" | "UnaryOperator" if ty.is_scalar() => {
                    self.value_of_place(id)?;
                }
                _ => {
                    self.address(id)?;
                }
            }
            return Ok(());
        }
        if ty.is_object() {
            let at = self.temporary(&ty)?;
            self.build(id, &at)?;
            if self.has_end(&ty)? {
                self.ends_later(ty, at, false)?;
            }
            return Ok(());
        }
        self.value(id)?;
        Ok(())
    }

    /// The place of a variable that a lambda has kept, by its name: where a template has filled the lambda in, the tree names the variable of the pattern.
    fn kept_place(&self, id: Id) -> Option<String> {
        let n = self.node(id);
        let is_own = |d: Id| {
            let of = self.node(d);
            of.kind == "ParmVarDecl"
                || of.kind == "VarDecl"
                    && self.l.p.around(self.l.p.parent[d as usize], super::program::is_function).is_some()
        };
        if self.l.p.referred(n, "referencedDecl").is_some_and(|d| !is_own(d)) {
            return None;
        }
        match self.kept_names.get(n.say("referencedDecl")?) {
            Some(Spot::Place(at)) => Some(at.clone()),
            _ => None,
        }
    }

    pub fn temporary(&mut self, ty: &Ty) -> Result<String> {
        let cell = self.l.blank(ty)?;
        Ok(self.bind("Ptr", format!("alloc {cell}")))
    }

    /// The value of a place that holds a number or a pointer.
    pub fn value_of_place(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        if let Some(at) = self.replaced.get(&id).cloned() {
            let ty = self.ty(id)?;
            return self.load(&ty, &at, id);
        }
        match n.kind.as_str() {
            "ParenExpr" | "ExprWithCleanups" | "ConstantExpr" => return self.value_of_place(n.inner[0]),
            "ImplicitCastExpr" | "CXXStaticCastExpr" | "CStyleCastExpr"
                if n.say("castKind") == Some("NoOp") =>
            {
                return self.value_of_place(n.inner[0]);
            }
            "DeclRefExpr" => {
                if let Some(Spot::Name(x)) = n.refer("referencedDecl").and_then(|at| self.variables.get(&at))
                {
                    return Ok(x.clone());
                }
                if let Some(v) = self.constant(id)? {
                    return Ok(v);
                }
            }
            "BinaryOperator" if n.say("opcode") == Some("=") => return self.assigned(id, true),
            "BinaryOperator" if n.say("opcode") == Some(",") => {
                self.effect(n.inner[0])?;
                return self.value_of_place(n.inner[1]);
            }
            "CompoundAssignOperator" => return self.assigned(id, true),
            "UnaryOperator" if matches!(n.say("opcode"), Some("++" | "--")) => return self.stepped(id, true),
            _ => {}
        }
        let ty = self.ty(id)?;
        let at = self.address(id)?;
        self.load(&ty, &at, id)
    }

    pub fn load(&mut self, ty: &Ty, at: &str, id: Id) -> Result<String> {
        if !ty.is_scalar() {
            bail!("a number from {ty:?}");
        }
        if let Some((first, width)) = self.bit_place(id)? {
            return Ok(self.bind(ty.lean(), format!("loadBits {} {first} {width} {}", ty.lean(), paren(at))));
        }
        let root = self.node(self.root).name.clone();
        let is_kept = |place: &str| at.trim_end_matches(')').ends_with(place);
        let is_put_back =
            |f: &crate::config::PutBack| f.name == &*root && is_kept(f.place) || f.kept.is_some_and(is_kept);
        if ty.lean() == "Ptr" && crate::config::PUT_BACK.iter().any(is_put_back) {
            return Ok(self.bind("Ptr", format!("loadKept {}", paren(at))));
        }
        Ok(self.bind(ty.lean(), format!("load {} {}", ty.lean(), paren(at))))
    }

    /// A `const` of the file or of a class with a value that is known.
    fn constant(&mut self, id: Id) -> Result<Option<String>> {
        let n = self.node(id);
        let Some(d) = self.l.p.referred(n, "referencedDecl") else { return Ok(None) };
        let v = self.node(d);
        if !matches!(v.kind.as_str(), "VarDecl" | "VarTemplateSpecializationDecl")
            || self.variables.contains_key(&v.at)
            || !(v.is("constexpr") || super::json::is_constant(v.whole_type()))
        {
            return Ok(None);
        }
        let ty = self.ty(id)?;
        let init = v.inner.iter().copied().find(|c| self.node(*c).say("valueCategory").is_some());
        if !ty.is_scalar() || init.is_none() || self.opaque.len() > 20 {
            return Ok(None);
        }
        let is_inside = self.l.p.around(self.l.p.parent[d as usize], super::program::is_function).is_some();
        // One whose value is worked out before `main` is a variable that nobody changes: `const int64_t start = uv_hrtime();`.
        if !v.is("constexpr") && !self.is_constant(init.unwrap(), 0) {
            return Ok(None);
        }
        if !is_inside {
            let name = self.l.constant(d, init.unwrap(), &ty)?;
            return Ok(Some(self.bind(ty.lean(), name)));
        }
        self.opaque.push(Spot::Name(String::new()));
        let value = self.value(init.unwrap());
        self.opaque.pop();
        value.map(Some)
    }

    /// Whether the compiler knows the value of an expression: it is made of numbers, and of constants that are.
    pub fn is_constant(&mut self, id: Id, depth: usize) -> bool {
        let n = self.node(id);
        if depth > 200 {
            return false;
        }
        match n.kind.as_str() {
            "CXXThisExpr" | "CXXNewExpr" | "CompoundAssignOperator" | "LambdaExpr" => return false,
            "UnaryOperator" if matches!(n.say("opcode"), Some("++" | "--" | "*")) => return false,
            "BinaryOperator" if n.say("opcode") == Some("=") => return false,
            "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" | "CXXConstructExpr" => {
                let is_known = match n.kind.as_str() {
                    "CXXConstructExpr" => false,
                    _ => self.callee_of(id).is_some_and(|f| {
                        let f = self.node(f);
                        f.is("constexpr") || f.say("constexpr").is_some() || f.name.starts_with("__builtin_")
                    }),
                };
                if !is_known {
                    return false;
                }
            }
            "DeclRefExpr" => {
                let Some(d) = self.l.p.referred(n, "referencedDecl") else { return true };
                let v = self.node(d);
                if v.kind != "VarDecl" && v.kind != "VarTemplateSpecializationDecl" {
                    return v.kind != "ParmVarDecl";
                }
                // Where something is doesn't change, and what is in it is known of a constant.
                let is_read = self.l.p.around(self.l.p.parent[id as usize], |n| !n.kind.contains("Paren"));
                let is_read =
                    is_read.is_some_and(|up| self.node(up).say("castKind") == Some("LValueToRValue"));
                if !is_read || v.is("constexpr") {
                    return true;
                }
                let d = self.l.p.definition(d);
                let init =
                    self.node(d).inner.iter().copied().find(|c| self.node(*c).say("valueCategory").is_some());
                return super::json::is_constant(v.whole_type())
                    && self.ty(d).is_ok_and(|t| matches!(t, Ty::Whole(_)))
                    && init.is_some_and(|e| self.is_constant(e, depth + 1));
            }
            _ => {}
        }
        n.inner.iter().all(|c| self.is_constant(*c, depth + 1))
    }

    /// What stands on the left of `=`: the variable, or the place.
    fn target(&mut self, id: Id) -> Result<Spot> {
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr" => return self.target(n.inner[0]),
            "ImplicitCastExpr" if n.say("castKind") == Some("NoOp") => return self.target(n.inner[0]),
            "DeclRefExpr" => {
                if let Some(s) = n.refer("referencedDecl").and_then(|at| self.variables.get(&at)) {
                    return Ok(s.clone());
                }
            }
            "BinaryOperator" | "CompoundAssignOperator" | "UnaryOperator" => {
                let first = n.inner[0];
                if matches!(n.say("opcode"), Some("++" | "--")) && !n.is("isPostfix")
                    || n.kind == "CompoundAssignOperator"
                    || n.say("opcode") == Some("=")
                {
                    let spot = self.target(first)?;
                    if let Spot::Name(_) = spot {
                        self.value_of_place(id)?;
                        return Ok(spot);
                    }
                }
            }
            _ => {}
        }
        Ok(Spot::Place(self.address(id)?))
    }

    fn put(&mut self, spot: &Spot, value: String, id: Id) -> Result<()> {
        match spot {
            Spot::Name(x) => self.emit(Step::Set(x.clone(), value)),
            Spot::Place(at) => match self.bit_place(id)? {
                Some((first, width)) => {
                    self.act(format!("storeBits {first} {width} {} {}", paren(at), paren(&value)))
                }
                None => self.act(format!("store {} {}", paren(at), paren(&value))),
            },
        }
        Ok(())
    }

    /// For a place that is a bit field: its first bit in the byte where it is, and how many bits it has.
    fn bit_place(&mut self, id: Id) -> Result<Option<(usize, usize)>> {
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr" | "CompoundAssignOperator" => self.bit_place(n.inner[0]),
            "ImplicitCastExpr" if n.say("castKind") == Some("NoOp") => self.bit_place(n.inner[0]),
            "BinaryOperator" if n.say("opcode") == Some("=") => self.bit_place(n.inner[0]),
            "UnaryOperator" if matches!(n.say("opcode"), Some("++" | "--")) => self.bit_place(n.inner[0]),
            "MemberExpr" => match self.l.p.referred(n, "referencedMemberDecl") {
                Some(f) => self.field_bits(f),
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    pub fn field_bits(&mut self, f: Id) -> Result<Option<(usize, usize)>> {
        if !self.node(f).is("isBitfield") {
            return Ok(None);
        }
        let class = self.l.p.parent_class(f)?;
        let i = self.l.p.index_of(class, f)?;
        self.l.bits_at(class, i).map(Some)
    }

    /// `x = y` and `x += y`: the right side first, as C++17 says.
    pub fn assigned(&mut self, id: Id, is_asked: bool) -> Result<String> {
        let n = self.node(id);
        let (left, right) = (n.inner[0], n.inner[1]);
        let ty = self.ty(left)?;
        let op = n.say("opcode").unwrap_or("=").trim_end_matches('=').to_string();
        let given = self.value(right)?;
        let right_ty = self.ty(right)?;
        let given = self.kept(given, right_ty.lean(), &[left]);
        let spot = self.target(left)?;
        let mut value = given;
        if !op.is_empty() {
            let old = match &spot {
                Spot::Name(x) => x.clone(),
                Spot::Place(at) => self.load(&ty, &at.clone(), id)?,
            };
            if ty == Ty::Pointer {
                let step = if op == "-" {
                    format!("(-toInt {})", paren(&value))
                } else {
                    format!("(toInt {})", paren(&value))
                };
                let size = self.stride(left)?;
                value = self.bind("Ptr", format!("forward {} {step} {size}", paren(&old)));
            } else {
                let work = self.l.p.ty(n.other_type("computeLHSType").context("the type of `+=`")?, id)?;
                let result =
                    self.l.p.ty(n.other_type("computeResultType").context("the type of `+=`")?, id)?;
                let old = self.converted(&old, &ty, &work)?;
                let new = self.arithmetic(&op, &old, &value, &work, &right_ty)?;
                value = self.converted(&new, &result, &ty)?;
            }
        }
        if is_asked && let Some(bits) = self.bits_of(left)? {
            value = format!("(inBits {bits} {})", paren(&value));
        }
        if !is_asked {
            self.put(&spot, value, left)?;
            return Ok(String::new());
        }
        let t = self.fresh();
        self.emit(Step::Let(t.clone(), ty.lean().to_string(), value));
        self.put(&spot, t.clone(), left)?;
        Ok(t)
    }

    fn bits_of(&mut self, id: Id) -> Result<Option<usize>> {
        let n = self.node(id);
        if n.kind == "ParenExpr" {
            return self.bits_of(n.inner[0]);
        }
        let Some(f) = self.l.p.referred(n, "referencedMemberDecl") else { return Ok(None) };
        if !self.node(f).is("isBitfield") {
            return Ok(None);
        }
        let of = self
            .node(f)
            .inner
            .iter()
            .find_map(|c| self.node(*c).say("value"))
            .context("the width of a field")?;
        Ok(Some(of.parse()?))
    }

    /// `x++` and `++x`
    pub fn stepped(&mut self, id: Id, is_asked: bool) -> Result<String> {
        let n = self.node(id);
        let e = n.inner[0];
        let ty = self.ty(e)?;
        let is_more = n.say("opcode") == Some("++");
        let spot = self.target(e)?;
        let old = match &spot {
            Spot::Name(x) => {
                let t = self.fresh();
                self.emit(Step::Let(t.clone(), ty.lean().to_string(), x.clone()));
                t
            }
            Spot::Place(at) => self.load(&ty, &at.clone(), id)?,
        };
        let new = match &ty {
            Ty::Pointer => {
                let size = self.stride(e)?;
                self.bind("Ptr", format!("forward {old} {} {size}", if is_more { "1" } else { "(-1)" }))
            }
            Ty::Whole(t) => {
                let int = Ty::Whole("Int32");
                let small = matches!(*t, "Int8" | "UInt8" | "Int16" | "UInt16");
                let work = if small { int } else { ty.clone() };
                let a = self.converted(&old, &ty, &work)?;
                let one = literal("1", &work)?;
                let new = self.arithmetic(if is_more { "+" } else { "-" }, &a, &one, &work, &work)?;
                self.converted(&new, &work, &ty)?
            }
            Ty::Double | Ty::Single => {
                let one = literal("1", &ty)?;
                self.arithmetic(if is_more { "+" } else { "-" }, &old, &one, &ty, &ty)?
            }
            _ => bail!("`++` of {ty:?}"),
        };
        // What a bit field gives is what it keeps.
        let new = match self.bits_of(e)? {
            Some(bits) if is_asked => format!("(inBits {bits} {})", paren(&new)),
            _ => new,
        };
        let t = self.fresh();
        self.emit(Step::Let(t.clone(), ty.lean().to_string(), new));
        self.put(&spot, t.clone(), e)?;
        Ok(if n.is("isPostfix") { old } else { t })
    }

    /// `a op b`, where C++ has made both one type.
    pub fn arithmetic(&mut self, op: &str, a: &str, b: &str, ty: &Ty, right: &Ty) -> Result<String> {
        let (x, y) = (paren(a), paren(b));
        let t = ty.lean();
        Ok(match ty {
            Ty::Double | Ty::Single => {
                let f = match op {
                    "+" => "add",
                    "-" => "sub",
                    "*" => "mul",
                    "/" => "div",
                    _ => bail!("`{op}` of {t}"),
                };
                format!("({t}.{f} {x} {y})")
            }
            Ty::Whole(_) => match op {
                "&" => format!("({x} &&& {y})"),
                "|" => format!("({x} ||| {y})"),
                "^" => format!("({x} ^^^ {y})"),
                "/" => self.bind(t, format!("quotient {x} {y}")),
                "%" => self.bind(t, format!("remainder {x} {y}")),
                "<<" | ">>" => {
                    let f = if op == "<<" { "shiftLeft" } else { "shiftRight" };
                    let _ = right;
                    self.bind(t, format!("{f} {x} {y}"))
                }
                "+" | "-" | "*" if ty.is_signed() => {
                    let f = match op {
                        "+" => "add",
                        "-" => "sub",
                        _ => "mul",
                    };
                    self.bind(t, format!("{f} {x} {y}"))
                }
                "+" | "-" | "*" => format!("({x} {op} {y})"),
                _ => bail!("`{op}`"),
            },
            _ => bail!("`{op}` of {ty:?}"),
        })
    }

    /// A number of one type as one of another.
    pub fn converted(&mut self, v: &str, from: &Ty, to: &Ty) -> Result<String> {
        if from == to {
            return Ok(v.to_string());
        }
        let x = paren(v);
        Ok(match (from, to) {
            (Ty::Whole(_), Ty::Whole("Bool")) => format!("(isTrue {x})"),
            (Ty::Whole(_), Ty::Whole(t)) => format!("(cast {t} {x})"),
            (Ty::Whole(_), Ty::Double) => format!("(Double.ofWhole {x})"),
            (Ty::Whole(_), Ty::Single) => format!("(Single.ofWhole {x})"),
            (Ty::Double | Ty::Single, Ty::Whole("Bool")) => format!("({}.isTrue {x})", from.lean()),
            (Ty::Double | Ty::Single, Ty::Whole(t)) => {
                let f = format!("({}.toWhole {x} : M {t})", from.lean());
                self.bind(t, f)
            }
            (Ty::Double, Ty::Single) => format!("(Double.toSingle {x})"),
            (Ty::Single, Ty::Double) => format!("(Single.double {x})"),
            (Ty::Pointer, Ty::Whole("Bool")) => format!("({x} != Ptr.null)"),
            (Ty::Whole(_), Ty::Pointer) => bail!("a pointer from a number"),
            (Ty::Pointer, Ty::Whole(_)) => bail!("a number from a pointer"),
            _ => bail!("{from:?} as {to:?}"),
        })
    }

    /// The number that an expression is, when nothing in it has to be worked out while the program runs.
    pub fn number(&mut self, id: Id) -> Option<i128> {
        let n = self.node(id);
        let ty = self.ty(id).ok()?;
        let v = match n.kind.as_str() {
            "ParenExpr" | "SubstNonTypeTemplateParmExpr" => self.number(n.inner[0])?,
            "ConstantExpr" => match n.say("value").and_then(|v| v.parse::<i128>().ok()) {
                Some(v) => v,
                None => self.number(n.inner[0])?,
            },
            "IntegerLiteral" | "CharacterLiteral" => n.say("value")?.parse::<i128>().ok()?,
            "CXXBoolLiteralExpr" => i128::from(n.say("value") == Some("true")),
            "ImplicitValueInitExpr" => 0,
            "ImplicitCastExpr" | "CStyleCastExpr" | "CXXStaticCastExpr" => match n.say("castKind") {
                Some("IntegralCast" | "NoOp" | "IntegralToBoolean") => self.number(n.inner[0])?,
                _ => return None,
            },
            "UnaryOperator" => {
                let v = self.number(n.inner[0])?;
                match n.say("opcode")? {
                    "-" => -v,
                    "~" => !v,
                    "+" => v,
                    _ => return None,
                }
            }
            "BinaryOperator" => {
                let (a, b) = (self.number(n.inner[0])?, self.number(n.inner[1])?);
                match n.say("opcode")? {
                    "+" => a + b,
                    "-" => a - b,
                    "*" => a * b,
                    "/" if b != 0 => a / b,
                    "%" if b != 0 => a % b,
                    "|" => a | b,
                    "&" => a & b,
                    "^" => a ^ b,
                    "<<" if (0..64).contains(&b) => a << b,
                    ">>" if (0..64).contains(&b) => a >> b,
                    _ => return None,
                }
            }
            "DeclRefExpr" => {
                let d = self.l.p.referred(n, "referencedDecl")?;
                if self.node(d).kind != "EnumConstantDecl" {
                    return None;
                }
                self.l.p.enumerated(d).ok()?
            }
            "UnaryExprOrTypeTraitExpr" => {
                let v = self.value(id).ok()?;
                v.trim_start_matches('(').split(' ').next()?.parse().ok()?
            }
            _ => return None,
        };
        let Ty::Whole(t) = ty else { return None };
        let bits = match t {
            "Bool" => return Some(i128::from(v != 0)),
            "Int8" | "UInt8" => 8,
            "Int16" | "UInt16" => 16,
            "Int32" | "UInt32" => 32,
            _ => 64,
        };
        let v = v.rem_euclid(1 << bits);
        Some(if t.starts_with("Int") && v >= 1 << (bits - 1) { v - (1 << bits) } else { v })
    }

    /// The cell that an initializer gives, when all in it is known: a table of a library is data, and no steps.
    pub fn cell(&mut self, ty: &Ty, id: Id) -> Option<Data> {
        let n = self.node(id);
        if matches!(n.kind.as_str(), "ExprWithCleanups" | "ConstantExpr" | "ParenExpr") && !ty.is_scalar() {
            return self.cell(ty, n.inner[0]);
        }
        let bytes = self.l.layout(ty).ok()?.0;
        let is_zero = |s: &Self, e: Id| s.node(e).kind == "ImplicitValueInitExpr";
        match ty {
            Ty::Whole(_) => Some(Data::Bits(bytes, self.number(id)?.rem_euclid(1 << (8 * bytes)) as u64)),
            Ty::Pointer => Some(Data::Pointer(self.pointer(id)?)),
            Ty::Array(of, size) => {
                if n.kind == "StringLiteral" {
                    let (all, unit) = units(n.say("value")?).ok()?;
                    let at = |i: usize| {
                        all.get(i * unit..(i + 1) * unit)
                            .map_or(0, |c| c.iter().rev().fold(0u64, |n, b| n * 256 + u64::from(*b)))
                    };
                    return Some(Data::Parts(
                        (0..*size).map(|i| (i * unit, Data::Bits(unit, at(i)))).collect(),
                    ));
                }
                if n.kind != "InitListExpr" {
                    return None;
                }
                let mut items = n.inner.clone();
                let filler = n.is("array_filler").then(|| items.remove(0));
                if items.len() == 1 && self.node(items[0]).kind == "StringLiteral" {
                    return self.cell(ty, items[0]);
                }
                let each = self.l.layout(of).ok()?.0;
                let mut parts = Vec::new();
                for i in 0..*size {
                    match items.get(i).copied().or(filler) {
                        Some(e) => parts.push((i * each, self.cell(of, e)?)),
                        None => break,
                    }
                    if i >= items.len() && filler.is_some_and(|f| is_zero(self, f)) {
                        parts.pop();
                        break;
                    }
                }
                Some(Data::Parts(parts))
            }
            Ty::Class(c) => {
                if is_zero(self, id) {
                    return Some(Data::Parts(vec![]));
                }
                let class = self.l.p.class(*c).ok()?;
                if n.kind != "InitListExpr"
                    || class.is_union
                    || !class.bits.is_empty()
                    || class.is_polymorphic
                    || n.inner.len() > class.parts.len()
                {
                    return None;
                }
                let starts = self.l.offsets(*c).ok()?;
                let mut parts = Vec::new();
                for (i, part) in class.parts.iter().enumerate() {
                    let super::program::Part::Field(f, t) = part else { return None };
                    if is_reference_text(self.node(*f).whole_type()) {
                        return None;
                    }
                    match n.inner.get(i) {
                        Some(e) if !is_zero(self, *e) || t.is_scalar() => {
                            parts.push((starts[i]?, self.cell(t, *e)?))
                        }
                        _ => {}
                    }
                }
                Some(Data::Parts(parts))
            }
            _ => None,
        }
    }

    /// A pointer that is known before the program runs: to a text, to a variable, to a function, or null.
    fn pointer(&mut self, id: Id) -> Option<String> {
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr" | "ConstantExpr" => self.pointer(n.inner[0]),
            "ImplicitValueInitExpr" | "CXXNullPtrLiteralExpr" | "GNUNullExpr" => Some("Ptr.null".to_string()),
            "ImplicitCastExpr" | "CStyleCastExpr" => match n.say("castKind")? {
                "NullToPointer" => Some("Ptr.null".to_string()),
                "NoOp" => self.pointer(n.inner[0]),
                "BitCast" if !self.node(n.inner[0]).whole_type().contains("(*") => self.pointer(n.inner[0]),
                "FunctionToPointerDecay" => self.function_pointer(n.inner[0]).ok(),
                "ArrayToPointerDecay" => self.known_place(n.inner[0]),
                _ => None,
            },
            "UnaryOperator" if n.say("opcode") == Some("&") => {
                let to = self.node(n.inner[0]);
                if self
                    .l
                    .p
                    .referred(to, "referencedDecl")
                    .is_some_and(|d| super::program::is_function(self.node(d)))
                {
                    return self.function_pointer(n.inner[0]).ok();
                }
                self.known_place(n.inner[0])
            }
            _ => None,
        }
    }

    fn known_place(&mut self, id: Id) -> Option<String> {
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr" => self.known_place(n.inner[0]),
            "StringLiteral" => self.address(id).ok(),
            "DeclRefExpr" => {
                let d = self.l.p.referred(n, "referencedDecl")?;
                if self.node(d).kind != "VarDecl" {
                    return None;
                }
                self.address(id).ok()
            }
            _ => None,
        }
    }

    /// The value of an expression that is a number or a pointer.
    pub fn value(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        let ty = self.ty(id).with_context(|| format!("the value of a {}", n.kind))?;
        match n.kind.as_str() {
            "CXXDefaultInitExpr" => return self.by_default(id, |b, e| b.value(e)),
            "ParenExpr"
            | "ExprWithCleanups"
            | "SubstNonTypeTemplateParmExpr"
            | "CXXDefaultArgExpr"
            | "MaterializeTemporaryExpr"
            | "CXXBindTemporaryExpr"
            | "CXXRewrittenBinaryOperator" => {
                return self
                    .value(*n.inner.last().with_context(|| format!("a {} without its value", n.kind))?);
            }
            "ConstantExpr" => {
                if let (Some(v), Ty::Whole(_)) = (n.say("value"), &ty)
                    && v.trim_start_matches('-').bytes().all(|b| b.is_ascii_digit())
                {
                    return literal(v, &ty);
                }
                return self.value(n.inner[0]);
            }
            "OpaqueValueExpr" => match self.opaque.last() {
                Some(Spot::Name(v)) if !v.is_empty() => return Ok(v.clone()),
                _ => return self.value(*n.inner.first().context("a value that is known elsewhere")?),
            },
            "IntegerLiteral" | "CharacterLiteral" | "CXXBoolLiteralExpr" => {
                return literal(n.say("value").context("a number")?, &ty);
            }
            "FloatingLiteral" => {
                let (a, b) = fraction(n.say("value").context("a number")?)?;
                return Ok(format!("({}.ofFraction {a} {b})", ty.lean()));
            }
            "CXXNullPtrLiteralExpr" | "GNUNullExpr" => return Ok("Ptr.null".to_string()),
            "ImplicitValueInitExpr" | "CXXScalarValueInitExpr" if ty == Ty::Void => {
                return Ok("()".to_string());
            }
            "ImplicitValueInitExpr" | "CXXScalarValueInitExpr" => return literal("0", &ty),
            "StmtExpr" => return self.block_value(id),
            // Where the call stands that asks for it. Only cppgc's debug build reads it.
            "SourceLocExpr" => {
                let at = self.bind("Ptr", "alloc 24".to_string());
                let place = self.l.p.place(n);
                let (file, line) = place.rsplit_once(':').context("a place")?;
                let name = self.l.p.qualified.get(&self.root).cloned().unwrap_or_default();
                for (i, text) in [file, &name].into_iter().enumerate() {
                    let i_ = self.l.text(text.bytes().chain([0]).collect(), 1);
                    self.act(format!("store {} (Ptr.to {i_} 0)", super::object::further(&at, 8 * i)));
                }
                self.act(format!("store {} ({line} : UInt32)", super::object::further(&at, 16)));
                self.act(format!("store {} (0 : UInt32)", super::object::further(&at, 20)));
                return Ok(at);
            }
            "InitListExpr" if ty.is_scalar() => {
                return match n.inner[..] {
                    [] => literal("0", &ty),
                    [one] => self.value(one),
                    _ => bail!("a number from a list"),
                };
            }
            "CXXThisExpr" => return Ok(self.this.clone()),
            "ArrayInitIndexExpr" => {
                return Ok(format!("(UInt64.ofNat {})", self.index.last().context("an index")?));
            }
            "DeclRefExpr" => {
                if let Some(d) = self.l.p.referred(n, "referencedDecl")
                    && self.node(d).kind == "EnumConstantDecl"
                {
                    return self.l.enumerator(d, &ty);
                }
                if n.say("valueCategory") == Some("prvalue") {
                    bail!("the value of `{}`", n.say("referencedDecl").unwrap_or(""))
                }
                return self.value_of_place(id);
            }
            "TypeTraitExpr" | "RequiresExpr" | "ConceptSpecializationExpr" | "CXXNoexceptExpr" => {
                return match n.say("value") {
                    Some(v) => literal(if v == "true" || v == "1" { "1" } else { "0" }, &ty),
                    None => self.trait_(id),
                };
            }
            // The next word behind the parameters.
            "VAArgExpr" => {
                let list = self.value(*n.inner.first().context("a list of arguments")?)?;
                if !ty.is_scalar() {
                    bail!("an object behind `...`")
                }
                return Ok(self.bind(ty.lean(), format!("Library.vaArg {} {}", ty.lean(), paren(&list))));
            }
            "UnaryExprOrTypeTraitExpr" => {
                // The size of a reference is that of what it is one to.
                let of = match n.other_type("argType") {
                    Some(t) => self.l.p.ty(t.trim_end_matches('&').trim_end(), id)?,
                    None => self.ty(n.inner[0])?,
                };
                let (size, align) = self.l.layout(&of)?;
                let mut inner = &of;
                while let Ty::Array(x, _) = inner {
                    inner = x;
                }
                if let Ty::Class(c) = inner
                    && let Some(why) = self.l.unsure.get(c)
                {
                    bail!("the size of `{}`: {why}", self.node(*c).name)
                }
                return literal(&if n.name.contains("align") { align } else { size }.to_string(), &ty);
            }
            "SizeOfPackExpr" => return self.size_of_pack(id),
            "ConditionalOperator" => return self.chosen(id, &ty, false),
            "UnaryOperator" => return self.unary(id, &ty),
            "BinaryOperator" | "CompoundAssignOperator" => return self.binary(id, &ty),
            "ImplicitCastExpr"
            | "CStyleCastExpr"
            | "CXXStaticCastExpr"
            | "CXXFunctionalCastExpr"
            | "CXXReinterpretCastExpr"
            | "CXXConstCastExpr"
            | "BuiltinBitCastExpr"
            | "CXXDynamicCastExpr" => return self.cast(id, &ty),
            "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" | "UserDefinedLiteral" => {
                return match self.call(id, None)? {
                    Some(v) => Ok(v),
                    None if ty == Ty::Void => Ok("()".to_string()),
                    None => bail!("a value from a function that gives none"),
                };
            }
            "CXXNewExpr" => return self.new_(id),
            "CXXDeleteExpr" => {
                self.delete(id)?;
                return Ok("()".to_string());
            }
            "CXXPseudoDestructorExpr" => return Ok("()".to_string()),
            "OffsetOfExpr" => return self.offset_of(id),
            "AtomicExpr" => return self.atomic(id, &ty),
            _ => {}
        }
        if self.is_place(id) && ty.is_scalar() {
            return self.value_of_place(id);
        }
        // `out.cur`: a name of an enumeration that is in the class of an object.
        if n.kind == "MemberExpr"
            && let Some(d) = self.l.p.referred(n, "referencedMemberDecl")
            && self.node(d).kind == "EnumConstantDecl"
        {
            return self.l.enumerator(d, &ty);
        }
        // `f(x).y`: a part of an object that a function gives.
        if n.kind == "MemberExpr" && ty.is_scalar() {
            let at = self.address(id)?;
            return self.load(&ty, &at, id);
        }
        bail!("{}", n.kind)
    }

    /// What the compiler does with a number that several threads know, in one step. Only one function runs at a time here, so it's a read and a write.
    /// The tree doesn't say which of them it is; the text does.
    fn atomic(&mut self, id: Id, ty: &Ty) -> Result<String> {
        let n = self.node(id);
        let name = self.l.p.word_at(n);
        let name = name.trim_start_matches("__atomic_").trim_start_matches("__c11_atomic_").to_string();
        let args = n.inner.clone();
        // What it gives is what is there; a store says it with its value.
        let word = self.l.p.word_at(n);
        // `__atomic_store(&p, &q, …)` has the places of its values, `__atomic_store_n(&p, q, …)` and clang's own have the values.
        let by_place = word.starts_with("__atomic_")
            && matches!(name.as_str(), "load" | "store" | "exchange" | "compare_exchange");
        let of = match name.as_str() {
            "init" => self.ty(args[1])?,
            "store" | "store_n" => self.pointee(args[0])?,
            "load" | "exchange" if by_place => self.pointee(args[0])?,
            n if n.starts_with("compare_exchange") => self.pointee(args[0])?,
            _ => ty.clone(),
        };
        let at = self.value(args[0])?;
        let at = self.kept(at, "Ptr", &args[1..]);
        let lean = of.lean();
        if name == "init" {
            let v = self.value(args[1])?;
            self.act(format!("store {} {}", paren(&at), paren(&v)));
            return Ok("()".to_string());
        }
        if by_place && name != "compare_exchange" {
            // The order of clang's tree: the place, the order, and then the places of the values.
            let value = args.get(2).copied().context("an atomic without a value")?;
            let v = self.value(value)?;
            let v = self.kept(v, "Ptr", &args[3..]);
            match name.as_str() {
                "load" => {
                    let old = self.load(&of, &at, id)?;
                    self.act(format!("store {} {old}", paren(&v)));
                }
                "store" => {
                    let new = self.load(&of, &v, id)?;
                    self.act(format!("store {} {new}", paren(&at)));
                }
                _ => {
                    let to = self.value(args.get(3).copied().context("an atomic without a result")?)?;
                    let old = self.load(&of, &at, id)?;
                    let new = self.load(&of, &v, id)?;
                    self.act(format!("store {} {new}", paren(&at)));
                    self.act(format!("store {} {old}", paren(&to)));
                }
            }
            return Ok("()".to_string());
        }
        if name == "load" || name == "load_n" {
            return self.load(&of, &at, id);
        }
        let v = self.value(*args.get(2).context("an atomic without a value")?)?;
        if name == "store" || name == "store_n" {
            self.act(format!("store {} {}", paren(&at), paren(&v)));
            return Ok("()".to_string());
        }
        if name.starts_with("compare_exchange") {
            // `v` is the place of what is expected; the number itself comes there when it's another one.
            let new = self.value(*args.get(4).context("an atomic without a value")?)?;
            let new = if by_place { self.load(&of, &new, id)? } else { new };
            let old = self.load(&of, &at, id)?;
            let want = self.load(&of, &v, id)?;
            let t = self.fresh();
            self.emit(Step::Let(t.clone(), "Bool".to_string(), format!("({old} == {want})")));
            self.emit(Step::If(
                t.clone(),
                vec![Step::Do(format!("store {} {}", paren(&at), paren(&new)))],
                vec![Step::Do(format!("store {} {old}", paren(&v)))],
            ));
            return Ok(t);
        }
        let old = self.load(&of, &at, id)?;
        let op = if name.contains("add") {
            "+"
        } else if name.contains("sub") {
            "-"
        } else if name == "exchange" || name == "exchange_n" {
            ""
        } else {
            bail!("the atomic `{name}`")
        };
        if of == Ty::Pointer && !op.is_empty() {
            bail!("an atomic step of a pointer")
        }
        let new = if op.is_empty() {
            v
        } else {
            format!("(ofInt (toInt {old} {op} toInt {}) : {lean})", paren(&v))
        };
        let t = self.fresh();
        self.emit(Step::Let(t.clone(), lean.to_string(), new));
        self.act(format!("store {} {t}", paren(&at)));
        let _ = ty;
        Ok(if name.ends_with("_fetch") { t } else { old })
    }

    /// What the compiler says of types, `__is_same(T, U)`: the text has the names of the parameters, and the template around it what they are.
    fn trait_(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        let text = self.l.p.text_of(n);
        let why = || format!("{} without its answer: `{text}`", n.kind);
        let (name, args) = text.split_once('(').with_context(why)?;
        let args = args.trim_end().trim_end_matches(')');
        let mut given: Vec<String> = Vec::new();
        for a in super::program::split_args(&format!("f<{args}>")).1 {
            let (mut out, mut up) = (a.trim().to_string(), id);
            while up != super::program::NONE {
                if let Some(of) = self.l.p.argument_named(up, &out) {
                    out = of;
                }
                up = self.l.p.parent[up as usize];
            }
            given.push(out);
        }
        let is = match (name.trim(), &given[..]) {
            ("__is_same", [a, b]) => a == b,
            ("__is_pointer", [a]) => {
                a.trim_end_matches("const").trim_end().ends_with('*') && !a.contains("::*")
            }
            ("__is_integral", [a]) => matches!(self.l.p.ty(a, id)?, Ty::Whole(_)),
            ("__is_unsigned", [a]) => match self.l.p.ty(a, id)? {
                Ty::Whole(n) => !n.starts_with("Int"),
                _ => false,
            },
            ("__is_signed", [a]) => match self.l.p.ty(a, id)? {
                Ty::Whole(n) => n.starts_with("Int"),
                Ty::Single | Ty::Double | Ty::Wide => true,
                _ => false,
            },
            _ => bail!("{}", why()),
        };
        Ok(is.to_string())
    }

    /// `&T::f`: how far a field is behind the beginning of its class.
    fn member_offset(&mut self, f: Id) -> Result<String> {
        let class = self.l.p.parent_class(f)?;
        let way = if self.node(f).kind == "IndirectFieldDecl" {
            self.l.p.way_to_name(class, &self.node(f).name.clone())?.0
        } else {
            self.l.p.way_to(class, f)?
        };
        let n = self.l.distance_of(class, &way)?;
        literal(&n.to_string(), &Ty::Whole("Int64"))
    }

    /// How far a base begins behind the class of a pointer to a member that a cast gives: `int Derived::*` from `int Base::*`.
    pub fn base_of_member(&mut self, id: Id) -> Result<usize> {
        let n = self.node(id);
        let t = n.whole_type();
        let before = &t[..t.find("::*").context("a pointer to a member")?];
        let mut depth = 0;
        let start = before.char_indices().rev().find(|(_, c)| {
            match c {
                '>' => depth += 1,
                '<' => depth -= 1,
                _ => {}
            }
            depth == 0 && matches!(c, ' ' | '(')
        });
        let class = &before[start.map_or(0, |(i, _)| i + 1)..];
        let names: Vec<String> =
            n.types.iter().filter(|(k, _)| *k == "path").map(|(_, n)| n.to_string()).collect();
        let (class, steps) = self.l.p.steps_of_cast(class, &names, None, id)?;
        self.l.distance_of(class, &steps)
    }

    /// `offsetof(T, f)`. The tree doesn't say the field; the text does.
    fn offset_of(&mut self, id: Id) -> Result<String> {
        let Some(holder) = self.l.p.around(id, |n| n.name == "__datasizeof_v") else {
            let text = self.l.p.text_of(self.node(id));
            let inner = text
                .trim_start_matches("__builtin_offsetof")
                .trim_start_matches("offsetof")
                .trim()
                .strip_prefix('(')
                .with_context(|| format!("offsetof `{text}`"))?;
            let inner = inner.trim_end().trim_end_matches(')');
            let (of, field) = inner.rsplit_once(',').with_context(|| format!("offsetof `{text}`"))?;
            let mut ty = self.l.p.ty(of.trim(), id)?;
            let mut at = 0;
            for name in field.trim().split('.') {
                let Ty::Class(c) = ty else { bail!("offsetof `{text}`") };
                let (way, f) = self.l.p.way_to_name(c, name.trim())?;
                let mut c = c;
                for (k, i) in way.iter().enumerate() {
                    at += self.l.offsets(c)?.get(*i).copied().flatten().context("where a part begins")?;
                    if k + 1 < way.len() {
                        c = match &self.l.p.class(c)?.parts[*i] {
                            super::program::Part::Base(b) | super::program::Part::Field(_, Ty::Class(b)) => {
                                *b
                            }
                            p => bail!("a part of {p:?}"),
                        };
                    }
                }
                ty = self.ty(f)?;
            }
            return literal(&at.to_string(), &Ty::Whole("UInt64"));
        };
        let arg = self
            .node(holder)
            .inner
            .iter()
            .copied()
            .find(|c| self.node(*c).kind == "TemplateArgument")
            .context("the size of a type")?;
        let ty = self.ty(arg)?;
        let whole = self.l.layout(&ty)?.0;
        let size = match ty {
            Ty::Class(c) if self.l.p.class(c)?.parts.is_empty() => 0,
            Ty::Class(c) if !self.node(c).is("isPOD") => self.l.data[&c],
            _ => whole,
        };
        literal(&size.to_string(), &Ty::Whole("UInt64"))
    }

    /// `sizeof...(T)`: how many types a pack has, of the function around or of its class.
    fn size_of_pack(&mut self, id: Id) -> Result<String> {
        let name = &self.node(id).name;
        let mut of = self.root;
        while of != super::program::NONE {
            if let Some(n) = self.l.p.pack_named(of, name) {
                return literal(&n.to_string(), &Ty::Whole("UInt64"));
            }
            of = self.l.p.holder_of(of);
        }
        bail!("the pack `{name}`")
    }

    /// Whether an expression is true, as a `Bool` of Lean. In C a comparison is an `int`.
    pub fn truth(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr" => return self.truth(n.inner[0]),
            "ImplicitCastExpr" | "CStyleCastExpr"
                if matches!(
                    n.say("castKind"),
                    Some("IntegralToBoolean" | "PointerToBoolean" | "FloatingToBoolean")
                ) =>
            {
                return self.truth(n.inner[0]);
            }
            "ImplicitCastExpr" | "CStyleCastExpr" if n.say("castKind") == Some("MemberPointerToBoolean") => {
                let e = n.inner[0];
                if self.ty(e)? == Ty::Member {
                    let at = self.address(e)?;
                    let to = self.bind("Ptr", format!("load Ptr {}", paren(&at)));
                    return Ok(format!("({to} != Ptr.null)"));
                }
                let v = self.value(e)?;
                return Ok(format!("({v} != (-1 : Int64))"));
            }
            "UnaryOperator" if n.say("opcode") == Some("!") => {
                let x = self.truth(n.inner[0])?;
                return Ok(format!("(!{})", paren(&x)));
            }
            "BinaryOperator" => {
                let op = n.say("opcode").unwrap_or("").to_string();
                let (a, b) = (n.inner[0], n.inner[1]);
                match op.as_str() {
                    "&&" | "||" => {
                        let x = self.truth(a)?;
                        let mut y = String::new();
                        let steps = self.sometimes(|s| {
                            y = s.truth(b)?;
                            Ok(())
                        })?;
                        if steps.is_empty() {
                            return Ok(format!("({x} {op} {y})"));
                        }
                        let t = self.fresh();
                        self.emit(Step::Mut(t.clone(), "Bool".to_string(), x));
                        let mut steps = steps;
                        steps.push(Step::Set(t.clone(), y));
                        self.emit(Step::If(
                            if op == "&&" { t.clone() } else { format!("!{t}") },
                            steps,
                            vec![],
                        ));
                        let kept = self.fresh();
                        self.emit(Step::Let(kept.clone(), "Bool".to_string(), t));
                        return Ok(kept);
                    }
                    "==" | "!=" if self.ty(a)? == Ty::Member => {
                        // Two that lead to no function are the same, whatever stands behind them.
                        let words = |s: &mut Self, e: Id| -> Result<(String, String)> {
                            let at = s.address(e)?;
                            let to = s.bind("Ptr", format!("load Ptr {}", paren(&at)));
                            let by =
                                s.bind("Int64", format!("load Int64 {}", super::object::further(&at, 8)));
                            Ok((to, by))
                        };
                        let ((p, x), (q, y)) = (words(self, a)?, words(self, b)?);
                        let same = format!("({p} == {q} && ({p} == Ptr.null || {x} == {y}))");
                        return Ok(if op == "==" { same } else { format!("(!{same})") });
                    }
                    "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                        let of = self.ty(a)?;
                        let x = self.value(a)?;
                        let x = self.kept(x, of.lean(), &[b]);
                        let y = self.value(b)?;
                        return compared(&op, &x, &y, &of);
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        let ty = self.ty(id)?;
        let v = self.value(id)?;
        self.converted(&v, &ty, &Ty::Whole("Bool"))
    }

    /// `c ? a : b`, for a value or for a place.
    pub fn chosen(&mut self, id: Id, ty: &Ty, is_place: bool) -> Result<String> {
        let n = self.node(id);
        let c = self.truth(n.inner[0])?;
        let t = self.fresh();
        let lean = if is_place { "Ptr" } else { ty.lean() };
        if *ty == Ty::Void {
            self.effect(id)?;
            return Ok("()".to_string());
        }
        let arm = |b: &mut Self, e: Id| {
            b.sometimes(|b| {
                let v = if is_place { b.address(e)? } else { b.value(e)? };
                b.emit(Step::Set(t.clone(), v));
                Ok(())
            })
        };
        let (yes, no) = (arm(self, n.inner[1])?, arm(self, n.inner[2])?);
        if let ([Step::Set(_, a)], [Step::Set(_, b)]) = (&yes[..], &no[..]) {
            return Ok(format!("(if {c} then {a} else {b})"));
        }
        self.emit(Step::Mut(t.clone(), lean.to_string(), format!("(default : {lean})")));
        self.emit(Step::If(c, yes, no));
        let kept = self.fresh();
        self.emit(Step::Let(kept.clone(), lean.to_string(), t));
        Ok(kept)
    }

    fn unary(&mut self, id: Id, ty: &Ty) -> Result<String> {
        let n = self.node(id);
        let op = n.say("opcode").unwrap_or("");
        let e = n.inner[0];
        match op {
            "&" => {
                let d = self.l.p.referred(self.node(e), "referencedDecl");
                if let Some(d) =
                    d.filter(|d| matches!(self.node(*d).kind.as_str(), "FieldDecl" | "IndirectFieldDecl"))
                {
                    return self.member_offset(d);
                }
                return self.address(e);
            }
            "*" => return self.value_of_place(id),
            "++" | "--" => return self.stepped(id, true),
            _ => {}
        }
        if op == "!" {
            let v = self.truth(id)?;
            return self.converted(&v, &Ty::Whole("Bool"), ty);
        }
        let v = self.value(e)?;
        let x = paren(&v);
        Ok(match (op, ty) {
            ("+" | "__extension__" | "__real", _) => v,
            ("~", Ty::Whole(_)) => format!("(~~~{x})"),
            ("-", Ty::Whole(t)) if ty.is_signed() => self.bind(t, format!("negate {x}")),
            ("-", Ty::Whole(_)) => format!("(-{x})"),
            ("-", Ty::Double | Ty::Single) => format!("({}.neg {x})", ty.lean()),
            _ => bail!("`{op}` of {ty:?}"),
        })
    }

    fn binary(&mut self, id: Id, ty: &Ty) -> Result<String> {
        let n = self.node(id);
        let op = n.say("opcode").unwrap_or("").to_string();
        let (a, b) = (n.inner[0], n.inner[1]);
        match op.as_str() {
            "," => {
                self.effect(a)?;
                return self.value(b);
            }
            "&&" | "||" | "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                let v = self.truth(id)?;
                return self.converted(&v, &Ty::Whole("Bool"), ty);
            }
            "=" => return self.assigned(id, true),
            ".*" | "->*" => return self.value_of_place(id),
            _ if n.kind == "CompoundAssignOperator" => return self.assigned(id, true),
            _ => {}
        }
        let (of, right) = (self.ty(a)?, self.ty(b)?);
        let x = self.value(a)?;
        let x = self.kept(x, of.lean(), &[b]);
        let y = self.value(b)?;
        match (&of, &right) {
            (Ty::Pointer, Ty::Pointer) if op == "-" => {
                let size = self.stride(a)?;
                let d = self.bind("Int", format!("Node.Cpp.distance {} {} {size}", paren(&x), paren(&y)));
                Ok(format!("(ofInt {d} : {})", ty.lean()))
            }
            (Ty::Pointer, Ty::Whole(_)) => {
                let k = if op == "-" {
                    format!("(-toInt {})", paren(&y))
                } else {
                    format!("(toInt {})", paren(&y))
                };
                let size = self.stride(a)?;
                Ok(self.bind("Ptr", format!("forward {} {k} {size}", paren(&x))))
            }
            (Ty::Whole(_), Ty::Pointer) => {
                let size = self.stride(b)?;
                Ok(self.bind("Ptr", format!("forward {} (toInt {}) {size}", paren(&y), paren(&x))))
            }
            _ => self.arithmetic(&op, &x, &y, &of, &right),
        }
    }

    fn cast(&mut self, id: Id, ty: &Ty) -> Result<String> {
        let n = self.node(id);
        let e = *n.inner.last().context("a cast of nothing")?;
        let kind = n.say("castKind").unwrap_or("NoOp");
        match kind {
            "LValueToRValue" => self.value_of_place(e),
            "NoOp" => {
                if self.is_place(e) && ty.is_scalar() {
                    self.value_of_place(e)
                } else {
                    self.value(e)
                }
            }
            "ToVoid" => {
                self.effect(e)?;
                Ok("()".to_string())
            }
            "NonAtomicToAtomic" | "AtomicToNonAtomic" => {
                if self.is_place(e) {
                    self.value_of_place(e)
                } else {
                    self.value(e)
                }
            }
            "NullToPointer" => Ok("Ptr.null".to_string()),
            // The Itanium C++ ABI, 2.3: a pointer to a field that is null is -1.
            "NullToMemberPointer" => literal("-1", ty),
            "MemberPointerToBoolean" => {
                let v = self.truth(id)?;
                self.converted(&v, &Ty::Whole("Bool"), ty)
            }
            "BaseToDerivedMemberPointer" => {
                let v = self.value(e)?;
                let n = self.base_of_member(id)?;
                let t = self.fresh();
                self.emit(Step::Let(t.clone(), "Int64".to_string(), v));
                Ok(if n == 0 { t } else { format!("(if {t} == -1 then -1 else {t} + {n})") })
            }
            "ArrayToPointerDecay" => self.address(e),
            "PointerToIntegral" => {
                let v = self.value(e)?;
                let t = self.bind("UInt64", format!("numberOf {}", paren(&v)));
                self.converted(&t, &Ty::Whole("UInt64"), ty)
            }
            "IntegralToPointer" => {
                let from = self.ty(e)?;
                let v = self.value(e)?;
                let v = self.converted(&v, &from, &Ty::Whole("UInt64"))?;
                Ok(format!("(pointerOf {})", paren(&v)))
            }
            // `(*f)(x)` is `f(x)`.
            "FunctionToPointerDecay" | "BuiltinFnToFnPtr" => {
                let mut at = e;
                while self.node(at).kind == "ParenExpr" {
                    at = self.node(at).inner[0];
                }
                let to = self.node(at);
                if to.kind == "UnaryOperator" && to.say("opcode") == Some("*") {
                    return self.value(to.inner[0]);
                }
                // `(a ? f : g)(x)`, and a reference to a function that an object keeps.
                if !self.names_function(e) {
                    return self.address(e);
                }
                self.function_pointer(e)
            }
            "IntegralCast"
            | "IntegralToBoolean"
            | "BooleanToSignedIntegral"
            | "IntegralToFloating"
            | "FloatingToIntegral"
            | "FloatingCast"
            | "FloatingToBoolean"
            | "PointerToBoolean" => {
                let from = self.ty(e)?;
                let v = self.value(e)?;
                self.converted(&v, &from, ty)
            }
            "DerivedToBase" | "UncheckedDerivedToBase" => {
                let (class, steps) = self.steps_of(id, e, true)?;
                let v = self.value(e)?;
                let to = self.l.part_of(class, &steps, &v)?;
                Ok(self.unless_null(e, v, to))
            }
            "BaseToDerived" => {
                let (class, steps) = self.steps_of(id, id, true)?;
                let v = self.value(e)?;
                let to = self.l.whole_of(class, &steps, &v)?;
                Ok(self.unless_null(e, v, to))
            }
            "BitCast" => {
                let v = self.value(e)?;
                // An object is its bytes, whatever a pointer to it is called.
                if *ty != Ty::Pointer {
                    return self.converted(&v, &self.ty(e)?, ty);
                }
                Ok(v)
            }
            "Dynamic" => bail!("dynamic_cast"),
            "ConstructorConversion" | "UserDefinedConversion" => self.value(e),
            _ => bail!("the cast {kind}"),
        }
    }

    /// A pointer to another part of an object: null stays null, wherever that part begins.
    fn unless_null(&mut self, e: Id, from: String, to: String) -> String {
        let mut at = e;
        while matches!(self.node(at).kind.as_str(), "ParenExpr" | "ImplicitCastExpr") {
            at = self.node(at).inner[0];
        }
        let is_there = matches!(self.node(at).kind.as_str(), "CXXThisExpr" | "CXXNewExpr")
            || self.node(at).kind == "UnaryOperator" && self.node(at).say("opcode") == Some("&");
        if from == to || is_there {
            return to;
        }
        format!("(if {from} == Ptr.null then Ptr.null else {to})")
    }

    /// The steps of a cast at `id`, whose class with the bases is that of `derived`, or of what it points to.
    fn steps_of(&mut self, id: Id, derived: Id, is_pointer: bool) -> Result<(Id, Vec<usize>)> {
        let names: Vec<String> =
            self.node(id).types.iter().filter(|(k, _)| *k == "path").map(|(_, n)| n.to_string()).collect();
        let text = self.node(derived).whole_type().trim();
        let text = if is_pointer {
            text.trim_end_matches("const").trim_end().strip_suffix('*').context("a pointer to a class")?
        } else {
            text
        };
        let text = text.trim().to_string();
        // The base is what the cast gives, or takes when it goes the other way.
        let other =
            if derived == id { *self.node(id).inner.last().context("a cast of nothing")? } else { id };
        let base = if is_pointer { self.pointee(other) } else { self.ty(other) }.ok();
        let own = if is_pointer { self.pointee(derived) } else { self.ty(derived) };
        // `value_type *` that a function of a container gives: the name means something where that is declared, and something else in this class.
        let is_named = text.chars().all(|c| c.is_alphanumeric() || c == '_');
        let given = if is_named && is_pointer { self.given_by_call(derived) } else { None };
        let own = given.map_or(own, Ok);
        let text = match own {
            Ok(Ty::Class(c)) => format!("#{c}"),
            _ => text,
        };
        self.l.p.steps_of_cast(&text, &names, base.as_ref(), derived)
    }

    /// What a pointer that a function gives leads to, by the names of the class that has the function.
    fn given_by_call(&self, id: Id) -> Option<Ty> {
        let f = self.callee_of(id)?;
        let text = super::lower::returned_text(self.node(f).whole_type()).ok()?;
        let of = pointee_text(text)?;
        self.l.p.ty(&of, f).ok()
    }

    /// The pointer to what an expression names.
    pub fn address(&mut self, id: Id) -> Result<String> {
        if let Some(at) = self.replaced.get(&id) {
            return Ok(at.clone());
        }
        let n = self.node(id);
        match n.kind.as_str() {
            "ParenExpr"
            | "ExprWithCleanups"
            | "ConstantExpr"
            | "CXXDefaultArgExpr"
            | "SubstNonTypeTemplateParmExpr"
            | "CXXRewrittenBinaryOperator" => self.address(*n.inner.last().context("a place")?),
            "CXXDefaultInitExpr" => self.by_default(id, |b, e| b.address(e)),
            "DeclRefExpr" => self.address_of_name(id),
            "MemberExpr" => self.address_of_member(id),
            "ArraySubscriptExpr" => {
                let of = self.ty(n.inner[0])?;
                let is_array = matches!(of, Ty::Pointer | Ty::Array(..));
                let (p, i) = if is_array { (n.inner[0], n.inner[1]) } else { (n.inner[1], n.inner[0]) };
                let at = self.value(p)?;
                let at = self.kept(at, "Ptr", &[i]);
                let i = self.value(i)?;
                let of = self.ty(id)?;
                let size = self.l.layout(&of)?.0;
                Ok(self.bind("Ptr", format!("forward {} (toInt {}) {size}", paren(&at), paren(&i))))
            }
            "UnaryOperator" if n.say("opcode") == Some("*") => self.value(n.inner[0]),
            "UnaryOperator" if matches!(n.say("opcode"), Some("++" | "--")) => {
                self.stepped(id, false)?;
                self.address(n.inner[0])
            }
            "BinaryOperator" if n.say("opcode") == Some(",") => {
                self.effect(n.inner[0])?;
                self.address(n.inner[1])
            }
            "BinaryOperator" if n.say("opcode") == Some("=") => {
                if !self.ty(id)?.is_scalar() {
                    return self.assigned_whole(id);
                }
                let (left, right) = (n.inner[0], n.inner[1]);
                let _ = right;
                self.assigned(id, false)?;
                self.address(left)
            }
            "BinaryOperator" if matches!(n.say("opcode"), Some(".*" | "->*")) => {
                let (o, f) = (n.inner[0], n.inner[1]);
                let at = if n.say("opcode") == Some("->*") { self.value(o)? } else { self.address(o)? };
                let at = self.kept(at, "Ptr", &[f]);
                let by = self.value(f)?;
                Ok(self.bind("Ptr", format!("forward {} (toInt {}) 1", paren(&at), paren(&by))))
            }
            "CompoundAssignOperator" => {
                self.assigned(id, false)?;
                self.address(n.inner[0])
            }
            "ConditionalOperator" => {
                let ty = self.ty(id)?;
                self.chosen(id, &ty, true)
            }
            "StringLiteral" | "PredefinedExpr" => {
                if n.kind == "PredefinedExpr" {
                    return self.address(n.inner[0]);
                }
                let (units, size) = units(n.say("value").context("a text")?)?;
                let i = self.l.text(units, size);
                Ok(format!("(Ptr.to {i} 0)"))
            }
            "MaterializeTemporaryExpr" => {
                let ty = self.ty(id)?;
                let at = self.temporary(&ty)?;
                let e = *n.inner.last().context("a temporary")?;
                self.begin(&ty, &at, e)?;
                let is_kept = n.say("storageDuration") == Some("automatic");
                if self.has_end(&ty)? {
                    self.ends_later(ty, at.clone(), is_kept)?;
                }
                Ok(at)
            }
            "OpaqueValueExpr" => match self.opaque.last() {
                Some(Spot::Place(at)) => Ok(at.clone()),
                _ => self.address(*n.inner.first().context("a place that is known elsewhere")?),
            },
            "ImplicitCastExpr"
            | "CStyleCastExpr"
            | "CXXStaticCastExpr"
            | "CXXFunctionalCastExpr"
            | "CXXConstCastExpr"
            | "CXXReinterpretCastExpr" => {
                let e = *n.inner.last().context("a cast of nothing")?;
                match n.say("castKind") {
                    Some("NoOp" | "LValueBitCast") => self.address(e),
                    Some("DerivedToBase" | "UncheckedDerivedToBase") => {
                        let (class, steps) = self.steps_of(id, e, false)?;
                        let at = self.address(e)?;
                        self.l.part_of(class, &steps, &at)
                    }
                    Some("BaseToDerived") => {
                        let (class, steps) = self.steps_of(id, id, false)?;
                        let at = self.address(e)?;
                        self.l.whole_of(class, &steps, &at)
                    }
                    Some("ConstructorConversion" | "UserDefinedConversion") => self.address(e),
                    k if self.is_place(id) => bail!("the cast {} of a place", k.unwrap_or("")),
                    _ => self.new_place(id),
                }
            }
            "CompoundLiteralExpr" => {
                let ty = self.ty(id)?;
                let at = self.temporary(&ty)?;
                self.begin(&ty, &at, n.inner[0])?;
                Ok(at)
            }
            "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" if self.is_place(id) => {
                self.call(id, None)?.context("a place from a function that gives none")
            }
            "ArrayInitIndexExpr" => bail!("an index as a place"),
            _ => {
                if self.is_place(id) {
                    bail!("the place of a {}", n.kind)
                }
                self.new_place(id)
            }
        }
    }

    /// A place for a value that nobody has kept yet.
    fn new_place(&mut self, id: Id) -> Result<String> {
        let ty = self.ty(id)?;
        let at = self.temporary(&ty)?;
        self.begin(&ty, &at, id)?;
        Ok(at)
    }

    fn address_of_name(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        let at = n.refer("referencedDecl").context("a name")?;
        match self.variables.get(&at) {
            Some(Spot::Place(p)) => return Ok(p.clone()),
            Some(Spot::Name(x)) => bail!("the address of `{x}`"),
            None => {}
        }
        if let Some(at) = self.kept_place(id) {
            return Ok(at);
        }
        let d = self
            .l
            .p
            .referred(n, "referencedDecl")
            .with_context(|| format!("`{}`", n.say("referencedDecl").unwrap_or("")))?;
        let v = self.node(d);
        if super::program::is_function(v) {
            return self.function_pointer(id);
        }
        if !matches!(v.kind.as_str(), "VarDecl" | "VarTemplateSpecializationDecl") {
            bail!("the place of `{}`, a {}", v.name, v.kind)
        }
        // The definition may stand elsewhere, for a static of a class.
        let d = self.l.p.definition(d);
        let v = self.node(d);
        if is_reference_text(v.whole_type()) {
            bail!("a reference of the program")
        }
        if let Some(place) = self.l.variable_of_others(d) {
            return Ok(self.bind("Ptr", place));
        }
        let ty = self.ty(d)?;
        let i = self.l.global(d, ty);
        Ok(format!("(Ptr.to {i} 0)"))
    }

    fn address_of_member(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        let f = self
            .l
            .p
            .referred(n, "referencedMemberDecl")
            .with_context(|| format!("the member `{}`", n.name))?;
        let field = self.node(f);
        if field.kind == "VarDecl" {
            if !n.is("isArrow") {
                self.effect(n.inner[0]).ok();
            }
            let d = self.l.p.definition(f);
            let ty = self.ty(d)?;
            let i = self.l.global(d, ty);
            return Ok(format!("(Ptr.to {i} 0)"));
        }
        let of = if n.is("isArrow") { self.value(n.inner[0])? } else { self.address(n.inner[0])? };
        let class = self.l.p.parent_class(f)?;
        self.field_at(&of, class, f)
    }

    /// The place of a field of an object, or what a reference in it leads to.
    pub fn field_at(&mut self, of: &str, class: Id, f: Id) -> Result<String> {
        let i = self.l.p.index_of(class, f)?;
        let at = self.l.part(class, i, of)?;
        if is_reference_text(self.node(f).whole_type()) {
            return Ok(self.bind("Ptr", format!("load Ptr {at}")));
        }
        Ok(at)
    }
}
