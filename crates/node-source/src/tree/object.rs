//! Calls, and how objects begin and end.

use anyhow::{Context, Result, bail};

use super::body::{Body, Spot, paren};
use super::json::Id;
use super::lean::Step;
use super::lower::{has_this, returned};
use super::program::{Part, Ty, is_reference_text, pointee_text};

/// Functions of C and of the compiler that `lean/Node/Cpp/Library.lean` has, by their name there.
pub const LIBRARY: &[(&str, &str)] = &[
    ("htonl", "swapped32"),
    ("ntohl", "swapped32"),
    ("htons", "swapped16"),
    ("ntohs", "swapped16"),
    ("__builtin_bswap32", "swapped32"),
    ("__builtin_bswap16", "swapped16"),
    ("__builtin_bswap64", "swapped64"),
    ("strlen", "strlen"),
    ("__builtin_strlen", "strlen"),
    ("strcmp", "strcmp"),
    ("strncmp", "strncmp"),
    ("memcmp", "memcmp"),
    ("__builtin_memcmp", "memcmp"),
    ("memcpy", "memcpy"),
    ("__builtin_memcpy", "memcpy"),
    ("memmove", "memcpy"),
    ("__builtin_memmove", "memcpy"),
    ("memset", "memset"),
    ("__builtin_memset", "memset"),
    ("memchr", "memchr"),
    ("__builtin_memchr", "memchr"),
    ("__builtin_char_memchr", "memchr"),
    ("strchr", "strchr"),
    ("strrchr", "strrchr"),
    ("strcpy", "strcpy"),
    ("malloc", "malloc"),
    ("calloc", "calloc"),
    ("realloc", "realloc"),
    ("free", "free"),
    ("atoi", "atoi"),
    ("strtol", "strtol"),
    ("strtoll", "strtol"),
    ("vsnprintf", "vsnprintf"),
    ("snprintf", "snprintf"),
    ("abs", "absolute"),
    ("floor", "floor"),
    ("ceil", "ceil"),
    ("round", "round"),
    ("lround", "lround"),
    ("fabs", "fabs"),
    ("sqrt", "sqrt"),
    ("__builtin_ceilf", "ceilf"),
    ("__builtin_floor", "floor"),
    ("__builtin_ceil", "ceil"),
    ("__builtin_round", "round"),
    ("__builtin_lround", "lround"),
    ("__builtin_fabs", "fabs"),
    ("__builtin_clz", "clz32"),
    ("__builtin_clzl", "clz64"),
    ("__builtin_clzll", "clz64"),
    ("__builtin_ctz", "ctz32"),
    ("__builtin_ctzl", "ctz64"),
    ("__builtin_ctzll", "ctz64"),
];

/// Whether a function has `...` behind its parameters.
pub fn is_variadic(decl: &super::json::Node) -> bool {
    decl.is("variadic") || decl.ty.contains("...)")
}

/// A place so many bytes behind another one.
pub fn further(at: &str, n: usize) -> String {
    if n == 0 { paren(at) } else { format!("({} +ₚ {n})", paren(at)) }
}

impl Body<'_, '_> {
    pub fn has_end(&mut self, ty: &Ty) -> Result<bool> {
        Ok(match ty {
            Ty::Array(of, _) => self.has_end(of)?,
            Ty::Class(c) => self.l.p.class(*c)?.has_end,
            _ => false,
        })
    }

    pub fn end_of(&mut self, ty: &Ty, at: &str) {
        if let Err(why) = self.ended(ty, at) {
            self.not_known(&why);
            self.act(format!("missing \"{}\"", super::lower::ascii(&format!("{why:#}"))));
        }
    }

    pub fn ended(&mut self, ty: &Ty, at: &str) -> Result<()> {
        match ty {
            Ty::Array(of, n) if self.has_end(of)? => {
                let size = self.l.layout(of)?.0;
                for i in (0..*n).rev() {
                    self.ended(of, &further(at, i * size))?;
                }
            }
            Ty::Class(c) if self.l.p.class(*c)?.has_end => {
                let d = self.destructor(*c)?;
                if self.l.by_hand(d).is_none() && self.is_made_by_compiler(d) {
                    return self.end_parts_of(*c, at);
                }
                let name = self
                    .l
                    .outside(d)
                    .or_else(|| self.l.function(d).map(|f| f.0))
                    .with_context(|| format!("the end of `{}`", self.node(*c).name))?;
                self.act(format!("{name} {}", paren(at)));
            }
            _ => {}
        }
        Ok(())
    }

    fn destructor(&self, class: Id) -> Result<Id> {
        self.node(class)
            .inner
            .iter()
            .copied()
            .find(|c| self.node(*c).kind == "CXXDestructorDecl")
            .with_context(|| format!("the end of `{}`", self.node(class).name))
    }

    /// The function that a call names, when it names one.
    fn callee(&self, mut id: Id) -> Option<Id> {
        loop {
            let n = self.node(id);
            if let Some(d) = self
                .l
                .p
                .referred(n, "referencedDecl")
                .or_else(|| self.l.p.referred(n, "referencedMemberDecl"))
            {
                return super::program::is_function(self.node(d)).then_some(d);
            }
            match n.kind.as_str() {
                "ImplicitCastExpr" | "ParenExpr" => id = n.inner[0],
                "UnaryOperator" if n.say("opcode") == Some("&") => id = n.inner[0],
                // `(g(), f)(x)`
                "BinaryOperator" if n.say("opcode") == Some(",") => id = n.inner[1],
                _ => return None,
            }
        }
    }

    /// What is done before the function of a call is known: `(g(), f)(x)`.
    pub fn before_callee(&mut self, mut id: Id) -> Result<()> {
        loop {
            let n = self.node(id);
            match n.kind.as_str() {
                "ImplicitCastExpr" | "ParenExpr" => id = n.inner[0],
                "BinaryOperator" if n.say("opcode") == Some(",") => {
                    self.effect(n.inner[0])?;
                    id = n.inner[1];
                }
                _ => return Ok(()),
            }
        }
    }

    /// Whether an expression names a function, and not a place with a pointer to one.
    pub fn names_function(&self, id: Id) -> bool {
        self.callee(id).is_some()
    }

    /// The function that a call at `id` names.
    pub fn callee_of(&self, id: Id) -> Option<Id> {
        self.callee(*self.node(id).inner.first()?)
    }

    pub fn function_pointer(&mut self, id: Id) -> Result<String> {
        self.before_callee(id)?;
        let d = self.callee(id).context("the address of a function")?;
        self.pointer_to(d)
    }

    fn pointer_to(&mut self, d: Id) -> Result<String> {
        let of = self.node(d).mangled.to_string();
        let i = match self.l.pointed.iter().position(|p| p.id.is_some() && p.of == of) {
            Some(i) => i,
            None => {
                self.l.pointed.push(super::lower::Pointed { of, id: Some(d), types: vec![], ret: "Unit" });
                self.l.pointed.len() - 1
            }
        };
        self.l.named(d).with_context(|| format!("the address of `{}`", self.node(d).name))?;
        Ok(format!("(Ptr.code {i})"))
    }

    /// A pointer to a virtual function leads to one that asks the object which it is. It is the same one for all files.
    fn pointer_to_virtual(&mut self, d: Id) -> Result<String> {
        let class = self.l.p.parent_class(d)?;
        let of = format!("asks for {}", self.node(d).mangled);
        let (params, ret) = super::lower::signature(self.l, d);
        let types = params.iter().map(|p| p.1).collect();
        let name = match self.l.names.get(&of) {
            Some(name) => name.clone(),
            None => {
                let args: String = params.iter().map(|(x, _)| format!(" {x}")).collect();
                let call = format!("{}{args}", self.l.virtual_call(d, class)?);
                let name = self.l.free_name(&format!("asks_for_{}", super::lower::word(&self.node(d).name)));
                self.l.names.insert(of.clone(), name.clone());
                let steps = match ret {
                    "Unit" => vec![Step::Do(call)],
                    _ => vec![Step::Return(format!("(← {call})"))],
                };
                self.l.add(name.clone(), &of, params, ret, steps);
                name
            }
        };
        Ok(self.l.code_of(&name, types, ret))
    }

    /// The function that a pointer to a function of a class is, when the program says it there.
    fn method_named(&self, mut id: Id) -> Option<Id> {
        loop {
            let n = self.node(id);
            match n.kind.as_str() {
                "SubstNonTypeTemplateParmExpr" | "ParenExpr" | "ConstantExpr" => id = *n.inner.last()?,
                "ImplicitCastExpr" if n.say("castKind") == Some("NoOp") => id = *n.inner.last()?,
                "UnaryOperator" if n.say("opcode") == Some("&") => {
                    let d = self.l.p.referred(self.node(n.inner[0]), "referencedDecl")?;
                    return super::program::is_function(self.node(d)).then_some(d);
                }
                _ => return None,
            }
        }
    }

    /// A pointer to a function of a class, at a place.
    fn build_member(&mut self, id: Id, at: &str) -> Result<()> {
        if let Some(d) = self.method_named(id) {
            let to = if self.l.p.is_virtual(d) { self.pointer_to_virtual(d)? } else { self.pointer_to(d)? };
            self.act(format!("store {} {to}", paren(at)));
            self.act(format!("store {} (0 : Int64)", further(at, 8)));
            return Ok(());
        }
        let n = self.node(id);
        match (n.kind.as_str(), n.say("castKind")) {
            (_, Some("NullToMemberPointer")) | ("ImplicitValueInitExpr" | "CXXScalarValueInitExpr", _) => {
                self.act(format!("zero 16 {}", paren(at)));
                Ok(())
            }
            (_, Some("LValueToRValue")) => {
                let from = self.address(n.inner[0])?;
                self.act(format!("copy 16 {} {}", paren(at), paren(&from)));
                Ok(())
            }
            (_, Some("NoOp"))
            | (
                "ExprWithCleanups"
                | "MaterializeTemporaryExpr"
                | "ParenExpr"
                | "SubstNonTypeTemplateParmExpr"
                | "CXXDefaultArgExpr",
                _,
            ) if !self.is_place(*n.inner.last().context("a pointer to a member")?) => {
                self.build_member(*n.inner.last().unwrap(), at)
            }
            (_, Some("BaseToDerivedMemberPointer")) => {
                self.build_member(*n.inner.last().context("a pointer to a member")?, at)?;
                let more = self.base_of_member(id)?;
                if more > 0 {
                    let place = further(at, 8);
                    let by = self.bind("Int64", format!("load Int64 {place}"));
                    self.act(format!("store {place} ({by} + {more})"));
                }
                Ok(())
            }
            ("InitListExpr", _) if n.inner.len() == 1 => self.build_member(n.inner[0], at),
            _ if self.is_place(id) => {
                let from = self.address(id)?;
                self.act(format!("copy 16 {} {}", paren(at), paren(&from)));
                Ok(())
            }
            ("CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr", _) => {
                self.call(id, Some(at)).map(drop)
            }
            _ => bail!("a pointer to a member from a {}", n.kind),
        }
    }

    /// `(o.*f)(x)` and `(p->*f)(x)`
    fn call_member(&mut self, id: Id, into: Option<&str>) -> Result<Option<String>> {
        let n = self.node(id);
        let mut at = *n.inner.first().context("a call of nothing")?;
        while self.node(at).kind == "ParenExpr" {
            at = self.node(at).inner[0];
        }
        let b = self.node(at);
        if !matches!(b.say("opcode"), Some(".*" | "->*")) {
            bail!("a call of a {}", b.kind)
        }
        let (o, f) = (b.inner[0], b.inner[1]);
        let args = n.inner[1..].to_vec();
        let object = if b.say("opcode") == Some("->*") { self.value(o)? } else { self.address(o)? };
        let mut later = args.clone();
        later.push(f);
        let object = self.kept(object, "Ptr", &later);
        let gives = self.ty(id)?;
        let is_place = self.is_place(id);
        if let Some(d) = self.method_named(f) {
            let params = self.params(d);
            let given = self.given(&args, &params)?;
            let through = self.l.p.is_virtual(d).then_some((o, true));
            return self.finish(id, d, Some(paren(&object)), given, &gives, is_place, into, through);
        }
        let from = if self.is_place(f) {
            self.address(f)?
        } else {
            let at = self.temporary(&Ty::Member)?;
            self.build_member(f, &at)?;
            at
        };
        let to = self.bind("Ptr", format!("load Ptr {}", paren(&from)));
        let by = self.bind("Int64", format!("load Int64 {}", further(&from, 8)));
        let this = self.bind("Ptr", format!("forward {} (toInt {by}) 1", paren(&object)));
        self.call_through(id, into, &to, Some(this), &args)
    }

    /// The arguments of a call, in their order. A class is given as the place of the parameter, which ends with the call.
    fn given(&mut self, args: &[Id], params: &[Id]) -> Result<Vec<String>> {
        let mut out = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let is_reference = match params.get(i) {
                Some(p) => is_reference_text(self.node(*p).whole_type()),
                None => false,
            };
            let is_address = is_reference || self.is_place(*a);
            // Of a class that is only named here nobody has to know the parts.
            let ty = if is_address { Ty::Pointer } else { self.ty(*a)? };
            let lean = ty.lean();
            let text = if is_address {
                self.address(*a)?
            } else if ty.is_object() {
                let at = self.temporary(&ty)?;
                self.build(*a, &at)?;
                if self.has_end(&ty)? {
                    self.ends_later(ty, at.clone(), false)?;
                }
                at
            } else {
                self.value(*a)?
            };
            let text = self.kept(text, lean, &args[i + 1..]);
            out.push(paren(&text));
        }
        Ok(out)
    }

    fn params(&self, f: Id) -> Vec<Id> {
        self.node(f).inner.iter().copied().filter(|c| self.node(*c).kind == "ParmVarDecl").collect()
    }

    /// A call. A class that it gives is made at `into`, or at a new place.
    pub fn call(&mut self, id: Id, into: Option<&str>) -> Result<Option<String>> {
        let n = self.node(id);
        let first = *n.inner.first().context("a call of nothing")?;
        let mut args: Vec<Id> = n.inner[1..].to_vec();
        let Some(f) = self.callee(first) else { return self.call_pointer(id, into) };
        self.before_callee(first)?;
        let decl = self.node(f);
        let name = decl.name.to_string();
        let mut on = None;
        let mut on_value = false;
        if n.kind == "CXXMemberCallExpr" {
            let m = self.member(first);
            let mn = self.node(m);
            on = Some((mn.inner.first().copied().context("the object of a call")?, mn.is("isArrow")));
        } else if has_this(&self.l.p, decl) && n.kind == "CXXOperatorCallExpr" {
            on = Some((args.remove(0), false));
            on_value = true;
        }
        // `std::move`, and not a function of somebody else that is called so.
        let whole = self.l.p.qualified.get(&f).cloned().unwrap_or_default();
        let is_of_library = !whole.contains("::") || whole.starts_with("std::") || name.starts_with("__");
        if n.kind == "CallExpr"
            && is_of_library
            && let Some(v) = self.built_in(id, &name, &args)?
        {
            return Ok(Some(v));
        }
        let params = self.params(f);
        let is_reference = self.is_place(id);
        // The type of the call says it with all names, where the function says `borrowed_iterator_t<…>`.
        let gives = if is_reference {
            Ty::Pointer
        } else {
            self.ty(id).or_else(|_| returned(&self.l.p, decl, f).map(|r| r.0))?
        };
        let object = match on {
            None => None,
            // `a = b`: the right side comes first.
            Some((o, _))
                if on_value
                    && name.ends_with('=')
                    && !["operator==", "operator!=", "operator<=", "operator>="].contains(&name.as_str()) =>
            {
                let mut given = self.given(&args, &params)?;
                for (g, a) in given.iter_mut().zip(&args) {
                    let lean = if self.is_place(*a) { "Ptr" } else { self.ty(*a)?.lean() };
                    *g = paren(&self.kept(g.clone(), lean, &[o]));
                }
                let at = self.address(o)?;
                return self.finish(id, f, Some(paren(&at)), given, &gives, is_reference, into, None);
            }
            Some((o, true)) => {
                let v = self.value(o)?;
                Some(self.kept(v, "Ptr", &args))
            }
            Some((o, false)) => {
                let at = self.address(o)?;
                Some(self.kept(at, "Ptr", &args))
            }
        };
        let object = if on.is_some() && !has_this(&self.l.p, decl) { None } else { object };
        let is_assignment = n.kind == "CXXOperatorCallExpr"
            && name.ends_with('=')
            && !["operator==", "operator!=", "operator<=", "operator>="].contains(&name.as_str());
        let mut given = if object.is_none() && is_assignment && args.len() == 2 {
            // `a |= b` by a function that is no member: the right side comes first all the same.
            let right = self.given(&args[1..], &params[1..])?.remove(0);
            let lean = if self.is_place(args[1]) { "Ptr" } else { self.ty(args[1])?.lean() };
            let right = paren(&self.kept(right, lean, &args[..1]));
            let left = self.given(&args[..1], &params[..1])?.remove(0);
            vec![left, right]
        } else {
            self.given(&args, &params)?
        };
        // What stands for `...` is an object with a word for each.
        if is_variadic(decl) {
            let words = given.split_off(params.len());
            let rest = self.bind("Ptr", format!("alloc {}", 8 * words.len()));
            for (i, word) in words.iter().enumerate() {
                let a = args[params.len() + i];
                if !self.is_place(a) && !self.ty(a)?.is_scalar() {
                    bail!("an object behind `...`")
                }
                self.act(format!("store {} {word}", further(&rest, 8 * i)));
            }
            given.push(rest);
        }
        if decl.kind == "CXXDestructorDecl"
            && let Some(at) = &object
        {
            let class = self.l.p.parent_class(f)?;
            if !self.l.p.class(class)?.has_end {
                return Ok(None);
            }
            if self.l.by_hand(f).is_none() && self.is_made_by_compiler(f) {
                self.end_parts_of(class, at)?;
                return Ok(None);
            }
        }
        let is_virtual = self.l.p.is_virtual(f);
        if is_virtual && n.kind == "CXXOperatorCallExpr" && object.is_some() {
            return self.finish(id, f, object.map(|o| paren(&o)), given, &gives, is_reference, into, on);
        }
        let through = if is_virtual && n.kind == "CXXMemberCallExpr" {
            let m = self.member(first);
            (!self.l.p.is_qualified(self.node(m))).then_some(on.unwrap())
        } else {
            None
        };
        self.finish(id, f, object.map(|o| paren(&o)), given, &gives, is_reference, into, through)
    }

    fn member(&self, mut id: Id) -> Id {
        while self.node(id).kind != "MemberExpr" && !self.node(id).inner.is_empty() {
            id = self.node(id).inner[0];
        }
        id
    }

    #[expect(clippy::too_many_arguments, reason = "a call has that many parts")]
    fn finish(
        &mut self,
        id: Id,
        f: Id,
        object: Option<String>,
        given: Vec<String>,
        gives: &Ty,
        is_place: bool,
        into: Option<&str>,
        through: Option<(Id, bool)>,
    ) -> Result<Option<String>> {
        let decl = self.node(f);
        // Where the files are joined behind this, a function that the object decides is found by its class, wherever its steps stand.
        let is_decided = self.l.is_part && object.is_some() && through.is_some();
        let outside = if is_decided { None } else { self.l.outside(f) };
        let (name, given) = match outside.clone().map(|n| (n, f)).or_else(|| self.l.function(f)) {
            Some((name, _)) => (name, given),
            None if through.is_some() => (String::new(), given),
            None => {
                let whole = self.l.p.qualified.get(&f).cloned().unwrap_or_else(|| decl.name.to_string());
                let is_of_library = !whole.contains("::") || whole.starts_with("std::");
                let found = LIBRARY.iter().find(|(n, _)| is_of_library && *n == &*decl.name);
                let Some((_, lib)) = found else { bail!("`{whole}`") };
                (format!("Library.{lib}"), given)
            }
        };
        let name = match (&object, through) {
            (Some(_), Some(on)) if outside.is_none() => {
                // The object's own class says which function it is.
                let class = self.l.p.parent[f as usize];
                let _ = on;
                self.l.virtual_call(f, class)?
            }
            _ => name,
        };
        let mut all = Vec::new();
        let is_class = gives.is_object() && !is_place;
        let result = if is_class {
            let at = match into {
                Some(at) => at.to_string(),
                None => self.temporary(gives)?,
            };
            all.push(paren(&at));
            Some(at)
        } else {
            None
        };
        all.extend(object);
        all.extend(given);
        let text = format!("{name} {}", all.join(" "));
        let text = text.trim_end().to_string();
        if is_class {
            self.act(text);
            return Ok(result);
        }
        if *gives == Ty::Void {
            self.act(text);
            return Ok(None);
        }
        let ty = if is_place { "Ptr" } else { gives.lean() };
        let _ = id;
        Ok(Some(self.bind(ty, text)))
    }

    fn call_pointer(&mut self, id: Id, into: Option<&str>) -> Result<Option<String>> {
        let n = self.node(id);
        let first = n.inner[0];
        if self.node(first).kind == "CXXPseudoDestructorExpr" {
            return Ok(None);
        }
        if n.kind != "CallExpr" {
            return self.call_member(id, into);
        }
        let of = self.value(first)?;
        let args = n.inner[1..].to_vec();
        let of = self.kept(of, "Ptr", &args);
        self.call_through(id, into, &of, None, &args)
    }

    /// A call of the function that a pointer leads to, of an object when it is one of a class.
    fn call_through(
        &mut self,
        id: Id,
        into: Option<&str>,
        of: &str,
        this: Option<String>,
        args: &[Id],
    ) -> Result<Option<String>> {
        let given = self.given(args, &[])?;
        let gives = self.ty(id)?;
        let is_place = self.is_place(id);
        let mut all = vec![paren(of)];
        let mut types = Vec::new();
        let is_class = gives.is_object() && !is_place;
        let at = match into {
            Some(at) => at.to_string(),
            None if is_class => self.temporary(&gives)?,
            None => String::new(),
        };
        if is_class {
            all.push(paren(&at));
            types.push("Ptr");
        }
        if let Some(this) = this {
            all.push(paren(&this));
            types.push("Ptr");
        }
        for a in args {
            types.push(if self.is_place(*a) { "Ptr" } else { self.ty(*a)?.lean() });
        }
        all.extend(given);
        let ret = if is_class || gives == Ty::Void {
            "Unit"
        } else if is_place {
            "Ptr"
        } else {
            gives.lean()
        };
        let name = self.l.through(types, ret);
        let text = format!("{name} {}", all.join(" "));
        if ret == "Unit" {
            self.act(text);
            return Ok(is_class.then_some(at));
        }
        Ok(Some(self.bind(ret, text)))
    }

    /// The functions that the compiler does itself.
    fn built_in(&mut self, id: Id, name: &str, args: &[Id]) -> Result<Option<String>> {
        let ty = self.ty(id)?;
        Ok(Some(match name {
            "move" | "forward" | "move_if_noexcept" | "as_const" | "forward_like" if args.len() == 1 => {
                self.address(args[0])?
            }
            "addressof" | "__addressof" | "__builtin_addressof" => self.address(args[0])?,
            "__builtin_launder" | "__builtin_expect" | "__builtin_assume_aligned" | "launder" => {
                self.value(args[0])?
            }
            "__builtin_constant_p"
            | "__builtin_is_constant_evaluated"
            | "__libcpp_is_constant_evaluated"
            | "is_constant_evaluated" => super::expr::literal("0", &ty)?,
            // Only for the speed: whether its address is good is nothing that it asks.
            "__builtin_prefetch" => {
                self.value(args[0])?;
                "()".to_string()
            }
            "__builtin_isfinite" => {
                let value = self.value(args[0])?;
                format!("(if ({} : Double).isFinite then 1 else 0 : Int32)", paren(&value))
            }
            "__builtin_unreachable" => {
                self.act("undefined \"a place that nothing reaches\"".to_string());
                return Ok(Some("()".to_string()));
            }
            "__builtin_va_start" => {
                let list = self.value(args[0])?;
                let rest = self.rest.clone().context("`...` of another function")?;
                self.act(format!("Library.vaStart {} {rest}", paren(&list)));
                "()".to_string()
            }
            "__builtin_va_end" => {
                self.effect(args[0])?;
                "()".to_string()
            }
            "__builtin_va_copy" => {
                let (to, from) = (self.value(args[0])?, self.value(args[1])?);
                self.act(format!("copy 24 {} {}", paren(&to), paren(&from)));
                "()".to_string()
            }
            "__builtin_trap" | "abort" => {
                let line = self.node(id).line;
                self.act(format!("stop (.check \"line {line}\")"));
                return Ok(Some("()".to_string()));
            }
            "__libcpp_verbose_abort" => {
                self.act("undefined \"what the library checks\"".to_string());
                return Ok(Some("()".to_string()));
            }
            // `qsort(3)` with the function that says which of two comes first.
            "qsort" if args.len() == 4 => {
                let mut all = Vec::new();
                for (i, a) in args.iter().enumerate() {
                    let v = self.value(*a)?;
                    let lean = self.ty(*a)?.lean();
                    all.push(paren(&self.kept(v, lean, &args[i + 1..])));
                }
                let call = self.l.through(vec!["Ptr", "Ptr"], "Int32");
                self.act(format!(
                    "Library.qsort {} {} {} fun a b => {call} {} a b",
                    all[0], all[1], all[2], all[3]
                ));
                "()".to_string()
            }
            "__builtin_operator_new" | "operator new" | "operator new[]" => {
                let n = self.value(args[0])?;
                self.bind("Ptr", format!("alloc (toInt {}).toNat", paren(&n)))
            }
            "__builtin_operator_delete" | "operator delete" | "operator delete[]" => {
                let p = self.value(args[0])?;
                for a in &args[1..] {
                    self.effect(*a)?;
                }
                self.act(format!("free {}", paren(&p)));
                "()".to_string()
            }
            _ => return Ok(None),
        }))
    }

    /// The value that a field has where it's declared: `this` in it is the object that begins.
    pub fn by_default<T>(&mut self, id: Id, make: impl FnOnce(&mut Self, Id) -> Result<T>) -> Result<T> {
        let e = *self.node(id).inner.last().context("the value of a field")?;
        let Some(of) = self.beginning.take() else { return make(self, e) };
        let this = std::mem::replace(&mut self.this, of.clone());
        let done = make(self, e);
        self.this = this;
        self.beginning = Some(of);
        done
    }

    /// Makes the object that an expression gives at a place.
    pub fn build(&mut self, id: Id, at: &str) -> Result<()> {
        let n = self.node(id);
        let ty = self.ty(id)?;
        if ty == Ty::Member {
            return self.build_member(id, at);
        }
        match n.kind.as_str() {
            "CXXDefaultInitExpr" => self.by_default(id, |b, e| b.build(e, at)),
            "ParenExpr"
            | "ExprWithCleanups"
            | "ConstantExpr"
            | "CXXBindTemporaryExpr"
            | "CXXDefaultArgExpr"
            | "CXXFunctionalCastExpr"
            | "CXXStaticCastExpr"
            | "ImplicitCastExpr"
            | "CStyleCastExpr"
            | "MaterializeTemporaryExpr"
            | "CXXRewrittenBinaryOperator" => {
                let e = *n.inner.last().context("an object")?;
                if n.say("castKind") == Some("LValueToRValue") {
                    let from = self.address(e)?;
                    return self.copied(&ty, at, &from);
                }
                self.build(e, at)
            }
            "CXXConstructExpr" | "CXXTemporaryObjectExpr" => self.construct(id, &ty, at),
            "InitListExpr" | "CXXParenListInitExpr" => self.listed(id, &ty, at),
            "ImplicitValueInitExpr" | "CXXScalarValueInitExpr" => self.zero(&ty, at),
            "LambdaExpr" => {
                let class = n.inner[0];
                let fields: Vec<Id> = self
                    .node(class)
                    .inner
                    .iter()
                    .copied()
                    .filter(|c| self.node(*c).kind == "FieldDecl")
                    .collect();
                for (f, e) in fields.iter().zip(&n.inner[1..]) {
                    self.begin_field(class, *f, at, *e)?;
                }
                Ok(())
            }
            "CXXStdInitializerListExpr" => {
                let Ty::Class(c) = ty else { bail!("a list") };
                let from = self.address(n.inner[0])?;
                let Ty::Array(_, size) = self.ty(n.inner[0])? else { bail!("the size of a list") };
                let fields = self.l.p.class(c)?.parts;
                if fields.len() != 2 {
                    bail!("a list with {} parts", fields.len())
                }
                self.act(format!("store {} {}", paren(at), paren(&from)));
                self.act(format!("store {} ({size} : UInt64)", further(at, 8)));
                Ok(())
            }
            "ConditionalOperator" => {
                let c = self.truth(n.inner[0])?;
                let yes = self.sometimes(|b| b.build(n.inner[1], at))?;
                let no = self.sometimes(|b| b.build(n.inner[2], at))?;
                self.emit(Step::If(c, yes, no));
                Ok(())
            }
            "BinaryOperator" if n.say("opcode") == Some(",") => {
                self.effect(n.inner[0])?;
                self.build(n.inner[1], at)
            }
            // C: `a = b` of two structures copies their bytes, and gives them once more.
            "BinaryOperator" if n.say("opcode") == Some("=") => {
                let to = self.assigned_whole(id)?;
                self.copied(&ty, at, &to)
            }
            "CompoundLiteralExpr" => self.begin(&ty, at, n.inner[0]),
            "StringLiteral" => {
                let Ty::Array(_, size) = ty else { bail!("a text as {ty:?}") };
                self.text_into(id, at, size)
            }
            "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" | "UserDefinedLiteral" => {
                self.call(id, Some(at))?;
                Ok(())
            }
            "ArrayInitLoopExpr" => {
                let Ty::Array(of, size) = &ty else { bail!("an array") };
                let from =
                    self.address(self.node(n.inner[0]).inner.first().copied().unwrap_or(n.inner[0]))?;
                let bytes = self.l.layout(of)?.0;
                for i in 0..*size {
                    self.opaque.push(Spot::Place(from.clone()));
                    self.index.push(i.to_string());
                    let done = self.begin(of, &further(at, i * bytes), n.inner[1]);
                    self.index.pop();
                    self.opaque.pop();
                    done?;
                }
                Ok(())
            }
            "CXXInheritedCtorInitExpr" => {
                // The constructor of a base with the parameters of this one.
                let Ty::Class(c) = ty else { bail!("a base") };
                let own = self.node(self.root).ty.clone();
                let f = self.l.p.constructor(c, &own).context("an inherited constructor")?;
                let (name, _) = self.l.function(f).context("an inherited constructor")?;
                let given = self.given_names.join(" ");
                self.act(format!("{name} {} {given}", paren(at)).trim_end().to_string());
                Ok(())
            }
            "BinaryOperator" if n.say("opcode") == Some("<=>") => {
                // The orders of C++'s library keep one number: -1, 0 or 1.
                let (a, b) = (n.inner[0], n.inner[1]);
                let of = self.ty(a)?;
                if !matches!(of, Ty::Whole(_) | Ty::Double) {
                    bail!("`<=>` of {of:?}")
                }
                let x = self.value(a)?;
                let x = self.kept(x, of.lean(), &[b]);
                let y = self.value(b)?;
                if of == Ty::Double {
                    // Two numbers of which one is no number have no order ([expr.spaceship]): -127 in the class that the library has for it.
                    let (x, y) = (paren(&x), paren(&y));
                    self.act(format!("store {} (if Double.lt {x} {y} then (-1 : Int8) else if Double.lt {y} {x} then 1 else if Double.eq {x} {y} then 0 else -127)", paren(at)));
                    return Ok(());
                }
                self.act(format!("store {} (if toInt {} < toInt {} then (-1 : Int8) else if toInt {} < toInt {} then 1 else 0)", paren(at), paren(&x), paren(&y), paren(&y), paren(&x)));
                Ok(())
            }
            _ if ty.is_scalar() => {
                let v = self.value(id)?;
                self.act(format!("store {} {}", paren(at), paren(&v)));
                Ok(())
            }
            _ if self.is_place(id) => {
                let from = self.address(id)?;
                self.copied(&ty, at, &from)
            }
            _ => bail!("an object from a {}", n.kind),
        }
    }

    /// `a = b` of two structures of C: where the first one is.
    pub fn assigned_whole(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        let ty = self.ty(id)?;
        let from = self.address(n.inner[1])?;
        let from = self.kept(from, "Ptr", &[n.inner[0]]);
        let to = self.address(n.inner[0])?;
        self.copied(&ty, &to, &from)?;
        Ok(to)
    }

    pub fn copied(&mut self, ty: &Ty, to: &str, from: &str) -> Result<()> {
        if let Some(n) = self.l.own_bytes(ty)? {
            self.act(format!("copy {} {} {}", paren(&n), paren(to), paren(from)));
        }
        Ok(())
    }

    pub fn zero(&mut self, ty: &Ty, at: &str) -> Result<()> {
        if ty.is_scalar() {
            let v = super::expr::literal("0", ty)?;
            self.act(format!("store {} {}", paren(at), paren(&v)));
            return Ok(());
        }
        if let Some(n) = self.l.own_bytes(ty)? {
            self.act(format!("zero {} {}", paren(&n), paren(at)));
        }
        Ok(())
    }

    fn listed(&mut self, id: Id, ty: &Ty, at: &str) -> Result<()> {
        let n = self.node(id);
        match ty {
            Ty::Array(of, size) => {
                let mut items = n.inner.clone();
                let filler = n.is("array_filler").then(|| items.remove(0));
                if items.len() == 1 && self.node(items[0]).kind == "StringLiteral" {
                    return self.text_into(items[0], at, *size);
                }
                let bytes = self.l.layout(of)?.0;
                for i in 0..*size {
                    let place = further(at, i * bytes);
                    match items.get(i).copied().or(filler) {
                        Some(e) => self.begin(of, &place, e)?,
                        None => self.zero(of, &place)?,
                    }
                }
                Ok(())
            }
            Ty::Class(c) => {
                let class = self.l.p.class(*c)?;
                if n.inner.len() == 1 && class.parts.len() != 1 && self.ty(n.inner[0])? == *ty {
                    return self.build(n.inner[0], at);
                }
                // The value that a field has where it's declared can ask the object that begins: `int b = a + 1;`.
                let around = self.beginning.replace(paren(at));
                let done = self.listed_class(id, *c, &class, ty, at);
                self.beginning = around;
                done
            }
            _ => {
                let v = self.value(id)?;
                self.act(format!("store {} {}", paren(at), paren(&v)));
                Ok(())
            }
        }
    }

    fn listed_class(
        &mut self,
        id: Id,
        c: Id,
        class: &super::program::Class,
        ty: &Ty,
        at: &str,
    ) -> Result<()> {
        let n = self.node(id);
        if class.is_union {
            let Some(e) = n.inner.first() else { return self.zero(ty, at) };
            let f = self.l.p.referred(n, "field").context("which part of a union")?;
            return self.begin_field(c, f, at, *e);
        }
        let mut items = n.inner.iter();
        for (i, part) in class.parts.iter().enumerate() {
            let place = self.l.part(c, i, at)?;
            match part {
                Part::Table => bail!("a list for a class with virtual functions"),
                Part::Base(b) => {
                    if let Some(e) = items.next() {
                        self.begin(&Ty::Class(*b), &place, *e)?
                    }
                }
                // A bit field without a name has no value in the list.
                Part::Field(f, _) if class.bits.contains_key(f) && self.node(*f).name.is_empty() => {}
                Part::Field(f, t) => match items.next() {
                    Some(e) => self.begin_field(c, *f, at, *e)?,
                    None if class.bits.contains_key(f) => {
                        let (first, width) = self.l.bits_at(c, i)?;
                        self.act(format!("storeBits {first} {width} {place} (0 : UInt8)"));
                    }
                    None => self.zero(t, &place)?,
                },
            }
        }
        Ok(())
    }

    /// An array of characters from a text.
    fn text_into(&mut self, id: Id, at: &str, size: usize) -> Result<()> {
        let (units, unit) = super::expr::units(self.node(id).say("value").context("a text")?)?;
        let i = self.l.text(units.clone(), unit);
        let n = (units.len() / unit).min(size);
        self.act(format!("copy {} {} (Ptr.to {i} 0)", n * unit, paren(at)));
        if n < size {
            self.act(format!("zero {} {}", (size - n) * unit, further(at, n * unit)));
        }
        Ok(())
    }

    /// A field begins. A reference keeps the place that it leads to.
    fn begin_field(&mut self, class: Id, f: Id, at: &str, e: Id) -> Result<()> {
        let (way, f) = if self.node(f).kind == "IndirectFieldDecl" {
            self.l.p.way_to_name(class, &self.node(f).name.to_string())?
        } else {
            (self.l.p.way_to(class, f)?, f)
        };
        let place = self.l.part_of(class, &way, at)?;
        if is_reference_text(self.node(f).whole_type()) {
            let to = self.address(e)?;
            self.act(format!("store {place} {}", paren(&to)));
            return Ok(());
        }
        let ty = self.ty(f)?;
        if ty == (Ty::Array(Box::new(Ty::Whole("Int8")), 0)) {
            return Ok(());
        }
        if let (Ty::Array(_, size), "StringLiteral") = (&ty, self.node(e).kind.as_str()) {
            return self.text_into(e, &place, *size);
        }
        if let Some((first, width)) = self.field_bits(f)? {
            let v = self.value(e)?;
            self.act(format!("storeBits {first} {width} {place} {}", paren(&v)));
            return Ok(());
        }
        self.begin(&ty, &place, e)
    }

    fn construct(&mut self, id: Id, ty: &Ty, at: &str) -> Result<()> {
        let n = self.node(id);
        // The list of the arguments behind `...` begins without a value.
        if ty.is_scalar() && n.inner.is_empty() {
            return Ok(());
        }
        if let Ty::Array(of, size) = ty {
            let bytes = self.l.layout(of)?.0;
            for i in 0..*size {
                self.construct(id, of, &further(at, i * bytes))?;
            }
            return Ok(());
        }
        let Ty::Class(c) = ty else { bail!("an object of {ty:?}") };
        let wanted = n.other_type("ctorType").context("which constructor")?;
        // A value of the same class is made where it's wanted, and not copied.
        if n.is("elidable")
            && let [one] = n.inner[..]
        {
            let mut e = one;
            while matches!(
                self.node(e).kind.as_str(),
                "MaterializeTemporaryExpr" | "ImplicitCastExpr" | "ExprWithCleanups"
            ) && self.is_place(e)
            {
                e = self.node(e).inner[0];
            }
            if !self.is_place(e) {
                return self.build(e, at);
            }
        }
        if n.is("zeroing") {
            self.zero(ty, at)?;
        }
        if n.inner.is_empty() && self.node(*c).is("defaultCtor.trivial") {
            return Ok(());
        }
        let f = match self.l.p.constructor(*c, wanted) {
            Some(f) => f,
            // A copy of the bytes, which clang doesn't declare as long as nobody asks for more than that it is one.
            None if n.inner.len() == 1
                && self.ty(n.inner[0])? == *ty
                && (self.node(*c).is("copyCtor.trivial") || self.node(*c).is("moveCtor.trivial")) =>
            {
                let from = self.address(n.inner[0])?;
                return self.copied(ty, at, &from);
            }
            // Nobody has written one, and clang only says so.
            None if n.inner.is_empty() && !self.node(*c).is("hasUserDeclaredConstructor") => return Ok(()),
            None => bail!("the constructor `{wanted}` of `{}`", self.node(*c).name),
        };
        let decl = self.node(f);
        let params = self.params(f);
        // The compiler writes no body for a constructor that only copies the bytes, or that does nothing. Any other without one is of another file.
        let is_own = decl.is("isImplicit") || decl.say("explicitlyDefaulted").is_some();
        if self.l.p.defined.contains_key(&*decl.mangled) || !is_own || self.l.by_hand(f).is_some() {
            let name = self
                .l
                .outside(f)
                .or_else(|| self.l.function(f).map(|f| f.0))
                .with_context(|| format!("the constructor `{wanted}` of `{}`", self.node(*c).name))?;
            let given = self.given(&n.inner, &params)?;
            self.act(format!("{name} {} {}", paren(at), given.join(" ")).trim_end().to_string());
            return Ok(());
        }
        if n.inner.len() == 1 && params.len() == 1 && self.ty(n.inner[0])? == *ty {
            let from = self.address(n.inner[0])?;
            return self.copied(ty, at, &from);
        }
        if params.is_empty() && decl.say("explicitlyDefaulted").is_some() {
            return Ok(());
        }
        bail!("the constructor `{wanted}` of `{}`", self.node(*c).name)
    }

    /// The parts of an object at the beginning of its constructor.
    pub fn begin_object(&mut self, id: Id) -> Result<()> {
        let class = self.l.p.parent_class(id)?;
        let parts = self.l.p.class(class)?.parts;
        let inits: Vec<Id> = self
            .node(id)
            .inner
            .iter()
            .copied()
            .filter(|c| self.node(*c).kind == "CXXCtorInitializer")
            .collect();
        let this = self.this.clone();
        let mut has_tables = false;
        let is_delegating = inits.iter().any(|i| self.node(*i).other_type("delegatingInit").is_some());
        for i in inits {
            let n = self.node(i);
            let e = n.inner.first().copied();
            if n.other_type("delegatingInit").is_some() {
                self.whole(|b| b.build(e.context("a constructor")?, &this))?;
            } else if let Some(base) = n.other_type("baseInit") {
                let Ty::Class(b) = self.l.p.ty(base, id)? else { bail!("the base `{base}`") };
                let k = parts.iter().position(|p| matches!(p, Part::Base(x) if *x == b)).context("a base")?;
                let place = self.l.part(class, k, &this)?;
                self.whole(|s| s.build(e.context("a base")?, &place))?;
            } else {
                if !has_tables {
                    self.set_tables(id)?;
                    has_tables = true;
                }
                let f = self.l.p.referred(n, "anyInit").context("a field")?;
                let e = e.context("a field")?;
                self.whole(|b| b.begin_field(class, f, &this, e))?;
            }
        }
        if !has_tables && !is_delegating {
            self.set_tables(id)?;
        }
        Ok(())
    }

    /// Which class the object is, from here on.
    pub fn set_tables(&mut self, id: Id) -> Result<()> {
        let class = self.l.p.parent_class(id)?;
        for path in self.l.p.table_places(class)? {
            let i = self.l.table(class, path.clone());
            let at = self.l.part_of(class, &path, &self.this.clone())?;
            let table = self.l.table_text(i);
            self.act(format!("store {} ({table})", paren(&at)));
        }
        Ok(())
    }

    /// Whether nobody has written a destructor, and clang doesn't show its steps either: it ends the parts.
    fn is_made_by_compiler(&self, d: Id) -> bool {
        let n = self.node(d);
        !self.l.p.defined.contains_key(&*n.mangled)
            && (n.is("isImplicit") || n.say("explicitlyDefaulted") == Some("default"))
    }

    /// The parts end behind the body of a destructor, the last one first.
    pub fn end_parts(&mut self, id: Id) -> Result<()> {
        let class = self.l.p.parent_class(id)?;
        let this = self.this.clone();
        self.end_parts_of(class, &this)
    }

    fn end_parts_of(&mut self, class: Id, of: &str) -> Result<()> {
        let c = self.l.p.class(class)?;
        if c.is_union {
            return Ok(());
        }
        for (i, part) in c.parts.iter().enumerate().rev() {
            let ty = match part {
                Part::Table => continue,
                Part::Base(b) => Ty::Class(*b),
                Part::Field(f, t) => {
                    if is_reference_text(self.node(*f).whole_type()) {
                        continue;
                    } else {
                        t.clone()
                    }
                }
            };
            if self.l.p.is_unnamed_union(&ty) {
                continue;
            }
            let place = self.l.part(class, i, of)?;
            self.ended(&ty, &place)?;
        }
        Ok(())
    }

    /// The function of a class that takes the place of `operator new` or `operator delete`.
    fn own_memory(&self, id: Id, key: &str) -> Option<Id> {
        let f = self.l.p.referred(self.node(id), key)?;
        self.l.p.parent_class(f).is_ok().then_some(f)
    }

    pub fn new_(&mut self, id: Id) -> Result<String> {
        let n = self.node(id);
        let t = n.whole_type().trim_end_matches("const").trim_end();
        let of = self.l.p.ty_from(&pointee_text(t).context("the type of `new`")?, id)?;
        let mut parts = n.inner.clone();
        let cell = self.l.blank(&of)?;
        // The places stand behind the value: `new (p) T(v)`. `std::nothrow` is none: it gives null when there is no room, and there always is here.
        let mut place = if n.is("isPlacement") { parts.pop() } else { None };
        if place.is_some_and(|p| self.node(p).whole_type().contains("nothrow_t")) {
            place = None;
        }
        let count = if n.is("isArray") {
            let count = self.value(parts.remove(0))?;
            let t = self.fresh();
            self.emit(Step::Let(t.clone(), "Nat".to_string(), format!("(toInt {}).toNat", paren(&count))));
            Some(t)
        } else {
            None
        };
        let bytes = count.as_ref().map_or(cell.clone(), |count| format!("({count} * {})", paren(&cell)));
        let t = if let Some(f) = self.own_memory(id, "operatorNewDecl") {
            if place.is_some() || count.is_some() {
                bail!("an `operator new` of a class with more than a size")
            }
            let (name, _) = self.l.function(f).context("the `operator new` of a class")?;
            self.bind("Ptr", format!("{name} (UInt64.ofNat {cell})"))
        } else if let Some(place) = place {
            let at = self.value(place)?;
            let t = self.fresh();
            self.emit(Step::Let(t.clone(), "Ptr".to_string(), at));
            if count.is_some() {
                self.act(format!("blankOut {bytes} {t}"));
            } else if let Some(n) = self.l.own_bytes(&of)? {
                self.act(format!("blankOut {} {t}", paren(&n)));
            }
            t
        } else {
            self.bind("Ptr", format!("alloc {bytes}"))
        };
        let Some(e) = parts.first().copied() else { return Ok(t) };
        let Some(count) = count else {
            self.begin(&of, &t, e)?;
            return Ok(t);
        };
        let size = self.l.layout(&of)?.0;
        // The elements behind those of the list begin as the list says, too.
        let (first, rest) = if self.node(e).kind == "InitListExpr" {
            let whole = self.ty(e)?;
            let Ty::Array(_, listed) = whole else { bail!("`new T[n]` with a list") };
            self.listed(e, &whole, &t)?;
            (listed, self.node(e).is("array_filler").then(|| self.node(e).inner[0]))
        } else {
            (0, Some(e))
        };
        let Some(rest) = rest else { return Ok(t) };
        let i = self.fresh();
        let steps = self.apart(|b| {
            let at = b.bind("Ptr", format!("forward {t} ({i} + {first} : Nat) {size}"));
            match b.node(rest).kind.as_str() {
                "CXXConstructExpr" => b.construct(rest, &of, &at),
                _ => b.zero(&of, &at),
            }
        })?;
        if steps.len() > 1 {
            self.emit(Step::Each(i, format!("({count} - {first})"), steps));
        }
        Ok(t)
    }

    pub fn delete(&mut self, id: Id) -> Result<()> {
        let n = self.node(id);
        let e = n.inner[0];
        let v = self.value(e)?;
        let t = self.fresh();
        self.emit(Step::Let(t.clone(), "Ptr".to_string(), v));
        let p = self.node(e).whole_type();
        let of = self.l.p.ty_from(&pointee_text(p).context("the type of `delete`")?, e)?;
        let own = self.own_memory(id, "operatorDeleteDecl");
        let steps = self.apart(|b| {
            if let Some(f) = own {
                if n.is("isArray") || matches!(of, Ty::Class(c) if b.l.p.has_virtual_end(c)?) {
                    bail!("an `operator delete` of a class that an object decides about")
                }
                b.ended(&of, &t)?;
                let size = b.l.blank(&of)?;
                let has_size = b.params(f).len() == 2;
                let (name, _) = b.l.function(f).context("the `operator delete` of a class")?;
                b.act(if has_size {
                    format!("{name} {t} (UInt64.ofNat {size})")
                } else {
                    format!("{name} {t}")
                });
                return Ok(());
            }
            if b.has_end(&of)? {
                if n.is("isArray") {
                    let k = b.fresh();
                    let size = b.l.layout(&of)?.0;
                    let count = b.bind("Nat", format!("countOf {t} {size}"));
                    let inner = b.apart(|b| {
                        let at = b.bind("Ptr", format!("forward {t} ({count} - 1 - {k} : Nat) {size}"));
                        b.ended(&of, &at)
                    })?;
                    b.emit(Step::Each(k, count, inner));
                } else {
                    return b.deleted(&of, &t);
                }
            }
            b.act(format!("free {t}"));
            Ok(())
        })?;
        self.emit(Step::If(format!("{t} != Ptr.null"), steps, vec![]));
        Ok(())
    }

    /// `delete t`, of one object that is there, by its own class when its destructor is virtual ([expr.delete]).
    pub fn deleted(&mut self, of: &Ty, t: &str) -> Result<()> {
        if let Ty::Class(c) = *of
            && self.l.p.has_virtual_end(c)?
        {
            let d = self.destructor(c)?;
            // A pointer to a base that isn't the first leads into the object: what is given back begins where that does.
            let whole = self.bind("Ptr", format!("beginning {t}"));
            let name = self.l.virtual_call(d, c)?;
            self.act(format!("{name} {t}"));
            self.act(format!("free {whole}"));
            return Ok(());
        }
        self.ended(of, t)?;
        self.act(format!("free {t}"));
        Ok(())
    }

    /// The variables that a lambda has kept: its fields, in the order of its captures. Only the steps of its call name them; what makes, copies or ends the lambda is about the object itself.
    pub fn captured(&mut self, id: Id) -> Result<()> {
        if self.node(id).name != "operator()" {
            return Ok(());
        }
        let mut class = self.l.p.parent[id as usize];
        // `[&](const auto& x) { … }`: the function is filled in inside of its template.
        if class != super::program::NONE && self.node(class).kind == "FunctionTemplateDecl" {
            class = self.l.p.parent[class as usize];
        }
        if class == super::program::NONE || !self.node(class).is("isLambda") {
            return Ok(());
        }
        let lambda = self.l.p.parent[class as usize];
        if lambda == super::program::NONE || self.node(lambda).kind != "LambdaExpr" {
            return Ok(());
        }
        let parts = self.node(lambda).inner.clone();
        let fields: Vec<Id> =
            self.node(class).inner.iter().copied().filter(|c| self.node(*c).kind == "FieldDecl").collect();
        let own = self.this.clone();
        for (i, f) in fields.iter().enumerate() {
            let e = parts[i + 1];
            let at = self.field_at(&own, class, *f)?;
            if self.is_this(e) {
                self.this = self.bind("Ptr", format!("load Ptr {at}"));
                continue;
            }
            // The variable of the function around that was kept, or a new one: `[x = f()]`.
            for name in self.l.p.kept_as(lambda, i, e) {
                self.variables.insert(name, Spot::Place(at.clone()));
            }
            if let Some(name) = self.name_of_kept(e) {
                self.kept_names.insert(name, Spot::Place(at));
            }
        }
        Ok(())
    }

    /// The name of the variable that a lambda keeps by itself, or by its place.
    fn name_of_kept(&self, mut e: Id) -> Option<String> {
        loop {
            let n = self.node(e);
            if n.kind == "DeclRefExpr" {
                return n.say("referencedDecl").map(str::to_string);
            }
            let [one] = n.inner[..] else { return None };
            e = one;
        }
    }

    fn is_this(&self, mut e: Id) -> bool {
        loop {
            let n = self.node(e);
            if n.kind == "CXXThisExpr" {
                return true;
            }
            if n.inner.len() != 1 || !matches!(n.kind.as_str(), "ImplicitCastExpr" | "ParenExpr") {
                return false;
            }
            e = n.inner[0];
        }
    }
}
