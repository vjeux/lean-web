//! Expressions of the source as terms of Lean.
//!
//! Much in an expression can be undefined: an index, `!`, a number out of its type's range, a call. Each such
//! part is a step that comes before the term, in the order in which the source evaluates them.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::il::*;
use spectec::int::Z;
use spectec::num::NumTyp::{Int, Nat, Rat, Real};
use spectec::subst::Subst;

use super::code::optional;
use super::names;
use super::parse::{change, code};
use super::types::*;

/// What a function of the source is in Lean.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fun {
    /// A function, which gives an `Option` where it is partial.
    Total,
    Partial,
    /// A proposition over the arguments and the result.
    Graph,
    /// A proposition over the arguments and one of the results that the source allows.
    Set,
}

/// What a definition can refer to, and what it asked for.
pub struct Lang {
    pub types: Types,
    pub funs: RefCell<Map<Fun>>,
    /// Constants that the source leaves open.
    pub choices: BTreeSet<Name>,
    /// The grammars of the text format that are about characters, and not about tokens.
    pub lexical: BTreeSet<Name>,
    /// The grammars with an abbreviation that stands for several phrases.
    pub phrases: BTreeSet<Name>,
    /// The functions that the source names as inverses of others.
    pub inverse: Map<Name>,
    /// The parameters of the semantics that a definition takes first.
    pub open: RefCell<Map<BTreeSet<&'static str>>>,
    /// Functions that compare values of a type they are given.
    pub compares: RefCell<BTreeSet<Name>>,
    /// Uses of one type as a larger one.
    pub coercions: RefCell<Vec<(Name, Name)>>,
    /// Uses of a value of a larger type as one of a smaller one.
    pub inverses: RefCell<Vec<(Name, Name)>>,
    /// Conversions to a smaller type that are left out, as `i : int <:> nat` in a sum of integers.
    pub larger: RefCell<Vec<String>>,
    /// Records that are composed.
    pub appends: RefCell<Vec<Name>>,
    /// Equations between two ways to write a type, with their names.
    pub casts: RefCell<BTreeMap<String, String>>,
    pub extra: RefCell<Map<Extra>>,
    /// What can become of each clause of a function.
    pub asks: RefCell<Map<Vec<Asks>>>,
    /// For the functions with a clause that can lead to the next one: what becomes of the clauses, and that the function is what
    /// the first one gives that applies; and whether one can lead to the next because a premise is undefined.
    pub tried: RefCell<Map<Option<(String, bool)>>>,
    /// The productions of the instructions in the binary format.
    pub instructions: RefCell<Vec<super::con::Con>>,
    /// The productions of the plain instructions in the text format.
    pub keywords: RefCell<Vec<super::con::Con>>,
    /// Their abbreviations.
    pub abbreviations: RefCell<Vec<super::con::Con>>,
    /// The words that stand in the grammars of the text format.
    pub words: RefCell<BTreeSet<String>>,
}

/// What can become of a clause whose patterns match, as far as the steps before its result tell.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Asks {
    /// Whether some value comes to it.
    pub reached: bool,
    pub can_be_false: bool,
    pub can_be_undefined: bool,
}

/// Functions that are defined together, each by recursion on one of its parameters.
pub struct Group {
    pub members: Map<Member>,
}

pub struct Member {
    /// Which parameter gets smaller.
    pub on: usize,
    /// Whether some clause takes it apart. A function that does not is written out where it is called.
    pub consumes: bool,
    pub clauses: Vec<Clause>,
}

/// A function that takes something from a type that depends on a partial function: the value of that function is
/// a parameter of its own.
#[derive(Clone)]
pub struct Extra {
    pub at: usize,
    pub exp: Exp,
    pub params: Vec<Param>,
    pub typ: Typ,
}

#[derive(Clone, Debug)]
pub enum Step {
    /// `term` is defined, and `var` is what it gives.
    Let { var: String, term: String, typ: String },
    /// `prop` holds, or what comes after it is undefined; `name` is the proof, if something needs it.
    Need { name: Option<String>, prop: String },
    /// `prop` holds: a condition that the source writes.
    Cond(String),
    /// `prop var` holds.
    Graph { var: String, typ: String, prop: String },
    /// `var` is any value.
    Any { var: String, typ: String },
    /// `var` is another name for `term`.
    Def { var: String, term: String },
    /// `term` matches `pat`; always, if `sure`.
    Match { pat: String, sure: bool, term: String },
}

/// A variable of the source: a term of Lean, and its type.
#[derive(Clone, Debug)]
pub struct Var {
    pub term: String,
    pub typ: Typ,
}

/// The translation of one phrase, with what is known so far.
#[derive(Clone)]
pub struct Cx<'l> {
    pub lang: &'l Lang,
    pub vars: Map<Var>,
    /// Parameters that are functions, with their names.
    pub defs: Map<(String, Vec<Param>, Typ)>,
    pub used: BTreeSet<String>,
    pub steps: Vec<Step>,
    /// The terms that are known to be defined, and what they give.
    known: Vec<(String, String)>,
    /// The conditions that are known to hold.
    facts: BTreeSet<String>,
    /// The terms that read a variable as a number, with the variable and its type.
    pub reads: Vec<(String, String, Typ)>,
    /// The strings of the symbols of a production.
    pub sizes: Vec<(String, String)>,
    /// What there are proofs of, and their names.
    pub proofs: Vec<(String, String)>,
    /// The function that is defined here: how its recursive calls are written.
    pub open: BTreeSet<&'static str>,
    pub compares: bool,
    /// Whether everything is a value: then proofs are found by computing, and numbers fit.
    pub closed: bool,
    /// What stands for the choices that the source leaves open.
    pub choices: String,
    /// The function that is defined here on a list from its end, and which parameter that is.
    pub reversed: Option<(Name, usize)>,
    /// The functions that are defined together with this one.
    pub group: Option<Rc<Group>>,
    /// What the parameter of the recursion is made of.
    pub parts: BTreeSet<Name>,
    /// The functions of the group that are called, and those that are called on each element of a list.
    pub calls: BTreeSet<Name>,
    pub eaches: BTreeSet<Name>,
}

/// A number, with how it came to be: numbers are computed exactly, and only have to fit where a type says so.
struct Number {
    term: String,
    typ: NumTyp,
    value: Option<Z>,
    /// `a - b` or `a / b`, of natural numbers.
    of: Option<(BinOp, String, String)>,
}

/// How tightly the outermost operator of a term binds, with Lean's numbers.
fn level(s: &str) -> u32 {
    const ATOM: u32 = 1024;
    const OPERATORS: &[(&str, u32)] = &[
        ("↔", 20),
        ("→", 25),
        ("∨", 30),
        ("∧", 35),
        ("=", 50),
        ("≠", 50),
        ("<", 50),
        (">", 50),
        ("≤", 50),
        ("≥", 50),
        ("∈", 50),
        ("∣", 50),
        ("++", 65),
        ("+", 65),
        ("-", 65),
        ("*", 70),
        ("/", 70),
        ("%", 70),
        ("^", 75),
    ];
    if s.starts_with(['∀', '∃']) || ["fun ", "if ", "let ", "match ", "do "].iter().any(|w| s.starts_with(w))
    {
        return 0;
    }
    let mut depth = 0i32;
    let mut found = ATOM;
    let mut word = String::new();
    for c in code(s).map(|(_, c)| c).chain([' ']) {
        match c {
            _ if change(c) != 0 => depth += change(c),
            ' ' if depth == 0 => {
                let word = std::mem::take(&mut word);
                // What a function takes last can be anything.
                if word == "fun" || word == "do" {
                    return 0;
                }
                let of = OPERATORS.iter().find(|(o, _)| *o == word).map_or(100, |(_, n)| *n);
                found = found.min(of);
                continue;
            }
            _ => {}
        }
        word.push(c);
    }
    // One word alone.
    if found == 100 && !has_space(s) {
        if s.starts_with('-') { 75 } else { ATOM }
    } else {
        found.min(if s.starts_with('¬') { 40 } else { ATOM })
    }
}

fn has_space(s: &str) -> bool {
    let mut depth = 0;
    code(s).any(|(_, c)| {
        depth += change(c);
        c == ' ' && depth == 0
    })
}

/// The term in parentheses, if an argument needs them.
pub fn paren(s: &str) -> String {
    if level(s) == 1024 { s.to_string() } else { format!("({s})") }
}

/// The term in parentheses, if it does not bind more tightly than an operator of the level `n`.
pub fn operand(s: &str, n: u32) -> String {
    if level(s) > n { s.to_string() } else { format!("({s})") }
}

/// `a op b`, where the operator associates to the left if `left`.
pub fn infix(a: &str, op: &str, b: &str, n: u32, left: bool) -> String {
    let same = |s: &str| level(s) == n && op_of(s) == Some(op);
    let a = if left && same(a) { a.to_string() } else { operand(a, n) };
    let b = if !left && same(b) { b.to_string() } else { operand(b, n) };
    format!("{a} {op} {b}")
}

/// The operator of a term that has only one, however often.
fn op_of(s: &str) -> Option<&'static str> {
    const OPS: &[&str] = &["++", "+", "*", "∧", "∨"];
    let mut depth = 0i32;
    let mut words = vec![String::new()];
    for (_, c) in code(s) {
        match c {
            _ if change(c) != 0 => depth += change(c),
            ' ' if depth == 0 => {
                words.push(String::new());
                continue;
            }
            _ => {}
        }
        words.last_mut()?.push(c);
    }
    let all = [
        "++", "+", "-", "*", "/", "%", "^", "∧", "∨", "→", "↔", "=", "≠", "<", ">", "≤", "≥", "∈", "∣", "::",
    ];
    let used: Vec<&str> = words.iter().map(String::as_str).filter(|w| all.contains(w)).collect();
    let op = OPS.iter().find(|o| used.first() == Some(o))?;
    // Only these have to be alike: what binds more tightly does not matter.
    let loose = |w: &&str| ["++", "+", "-", "∧", "∨", "→", "↔"].contains(w);
    used.iter().filter(|w| loose(w) || *w == op).all(|w| w == op).then_some(op)
}

pub fn app(f: &str, args: &[String]) -> String {
    args.iter().fold(f.to_string(), |s, a| s + " " + &paren(a))
}

fn bool_op(e: &Exp) -> bool {
    match &e.it {
        BoolE(_) | CmpE(..) | MemE(..) | UnE(UnOp::Not, ..) => true,
        BinE(op, ..) => op.is_bool(),
        _ => false,
    }
}

impl Lang {
    /// The name of a function, which starts with a small letter where a relation has the same.
    pub fn function_name(&self, x: &str) -> String {
        let name = names::def(x);
        if self.types.env.rels.contains_key(x) { name[..1].to_lowercase() + &name[1..] } else { name }
    }

    /// What the strings of a grammar are made of: the names of the text format begin with `T`, and those of the binary format with `B`.
    pub fn letter(&self, x: &Name) -> super::gram::Letter {
        use super::gram::Letter;
        match x {
            _ if !x.starts_with('T') => Letter::Byte,
            _ if self.lexical.contains(x) => Letter::Char,
            _ => Letter::Token,
        }
    }

    /// The arguments of a function, with the value that its types depend on.
    pub fn with_extra(&self, f: &Name, args: &[Arg]) -> Result<Vec<Arg>> {
        let mut args = args.to_vec();
        if let Some(extra) = self.extra.borrow().get(f) {
            let def = self.types.env.defs.get(f).context("a function")?;
            let mut s = Subst::default();
            for (p, a) in def.params.iter().zip(&args) {
                match (&p.it, &a.it) {
                    (ExpP(x, _), ExpA(e)) => s.add_var(x, e.clone()),
                    (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                    _ => bail!("an argument of {f}"),
                }
            }
            args.insert(extra.at, ph(ExpA(s.exp(&extra.exp)), extra.exp.at));
        }
        Ok(args)
    }
}

impl<'l> Cx<'l> {
    pub fn new(lang: &'l Lang) -> Cx<'l> {
        Cx {
            lang,
            vars: Map::new(),
            defs: Map::new(),
            used: BTreeSet::new(),
            steps: vec![],
            known: vec![],
            facts: BTreeSet::new(),
            reads: vec![],
            sizes: vec![],
            proofs: vec![],
            open: BTreeSet::new(),
            compares: false,
            closed: false,
            choices: "P".into(),
            reversed: None,
            group: None,
            parts: BTreeSet::new(),
            calls: BTreeSet::new(),
            eaches: BTreeSet::new(),
        }
    }

    fn types(&self) -> &'l Types {
        &self.lang.types
    }

    /// The same, for a phrase inside of this one: its steps are its own.
    pub fn inner(&self) -> Cx<'l> {
        let mut cx = self.clone();
        cx.steps.clear();
        cx
    }

    /// What a phrase inside of this one asked for is asked for here.
    pub fn leave(&mut self, inner: &Cx) {
        self.used.extend(inner.used.iter().cloned());
        self.open.extend(inner.open.iter().copied());
        self.compares |= inner.compares;
        self.calls.extend(inner.calls.iter().cloned());
        self.eaches.extend(inner.eaches.iter().cloned());
    }

    /// A name that is not in use, as near to `x` as possible.
    pub fn fresh(&mut self, x: &str) -> String {
        let base = names::var(x);
        let mut name = base.clone();
        let mut n = 1;
        while self.used.contains(&name) {
            name = format!("{}_{n}", base);
            n += 1;
        }
        self.used.insert(name.clone());
        name
    }

    /// The variable `x` of the source, under a name of its own.
    pub fn bind(&mut self, x: &str, t: &Typ) -> String {
        let name = if x == "_" { "_".to_string() } else { self.fresh(x) };
        self.vars.insert(x.into(), Var { term: name.clone(), typ: t.clone() });
        name
    }

    /// What `term` gives, where it is defined.
    pub fn step(&mut self, t: &Typ, term: String) -> String {
        let typ = self.typ(t).unwrap_or_else(|_| "_".to_string());
        self.step_of(&hint(t), term, typ)
    }

    pub fn step_of(&mut self, hint: &str, term: String, typ: String) -> String {
        if let Some((_, var)) = self.known.iter().find(|(t, _)| *t == term) {
            return var.clone();
        }
        let var = self.fresh(hint);
        self.known.push((term.clone(), var.clone()));
        self.steps.push(Step::Let { var: var.clone(), term, typ });
        var
    }

    /// Something is only defined if `prop` holds.
    pub fn need(&mut self, prop: String) {
        if prop != "True" && self.facts.insert(prop.clone()) {
            self.steps.push(Step::Need { name: None, prop });
        }
    }

    /// The source asks for `prop`.
    pub fn cond(&mut self, prop: String) {
        if prop != "True" && self.facts.insert(prop.clone()) {
            self.steps.push(Step::Cond(prop));
        }
    }

    /// The name of a proof of `prop`.
    fn proof(&mut self, prop: String) -> String {
        if self.closed {
            // The kernel, since the elaborator does not compute with rational numbers.
            return "(by decide +kernel)".into();
        }
        if let Some((_, h)) = self.proofs.iter().find(|(p, _)| *p == prop) {
            return h.clone();
        }
        let h = self.fresh("h");
        self.proofs.push((prop.clone(), h.clone()));
        self.steps.push(Step::Need { name: Some(h.clone()), prop });
        h
    }

    // Types.

    /// The type with everything resolved that Lean resolves too. A family stays where a variable decides which of
    /// its instances it is.
    pub fn normal(&self, t: &Typ) -> Result<Typ> {
        Ok(match &t.it {
            VarT(x, args) => {
                let Some(ty) = self.types().all.get(&x.it) else { return Ok(t.clone()) };
                match &ty.kind {
                    Kind::Family(_) => {
                        {
                            if self.undecided(args)? {
                                return Ok(ph(VarT(x.clone(), self.unfold_args(args)), t.at));
                            }
                        }
                        let r = self.types().reduce(t)?;
                        if eq_typ(&r, t) { r } else { self.normal(&r)? }
                    }
                    Kind::Inline(u) | Kind::Alias(u) => {
                        let mut s = Subst::default();
                        for (p, a) in ty.params.iter().zip(args) {
                            match (&p.it, &a.it) {
                                (ExpP(x, _), ExpA(e)) => s.add_var(x, e.clone()),
                                (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                                _ => bail!("a parameter of the type {}", x.it),
                            }
                        }
                        self.normal(&s.typ(u))?
                    }
                    _ => {
                        let args = args.iter().map(|a| match &a.it {
                            TypA(t) => Ok(ph(TypA(self.normal(t)?), a.at)),
                            ExpA(e) => Ok(ph(ExpA(self.unfold(e)), a.at)),
                            _ => Ok(a.clone()),
                        });
                        ph(VarT(x.clone(), args.collect::<Result<_>>()?), t.at)
                    }
                }
            }
            TupT(xts) => {
                let xts = xts.iter().map(|(x, t)| Ok((x.clone(), self.normal(t)?)));
                ph(TupT(xts.collect::<Result<_>>()?), t.at)
            }
            IterT(t1, it) => {
                let it = if matches!(it, Iter::Opt) { Iter::Opt } else { Iter::List };
                ph(IterT(self.normal(t1)?, it), t.at)
            }
            _ => t.clone(),
        })
    }

    /// Whether a variable decides which instance of a family it is.
    fn undecided(&self, args: &[Arg]) -> Result<bool> {
        for (x, t) in vars_of_args(args) {
            let t = self.vars.get(&x).map_or(&t, |v| &v.typ);
            if self.types().names_of(t)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn typ(&self, t: &Typ) -> Result<String> {
        Ok(match &t.it {
            BoolT => "Bool".to_string(),
            NumT(Nat) => "Nat".to_string(),
            NumT(Int) => "Int".to_string(),
            NumT(Rat | Real) => "Rat".to_string(),
            TextT => "String".to_string(),
            TupT(xts) if xts.is_empty() => "Unit".to_string(),
            TupT(xts) => {
                let ts = xts.iter().map(|(_, t)| Ok(paren(&self.typ(t)?))).collect::<Result<Vec<_>>>()?;
                ts.join(" × ")
            }
            IterT(t1, Iter::Opt) => app("Option", &[self.typ(t1)?]),
            IterT(t1, _) => app("List", &[self.typ(t1)?]),
            VarT(x, args) => {
                let Some(ty) = self.types().all.get(&x.it) else { return Ok(names::ident(&x.it)) };
                match &ty.kind {
                    Kind::Inline(u) => self.typ(u)?,
                    Kind::Own(own) => app(own.lean, &self.typ_args(args)?),
                    _ => app(&ty.lean, &self.typ_args(args)?),
                }
            }
        })
    }

    pub fn typ_args(&self, args: &[Arg]) -> Result<Vec<String>> {
        let mut out = Vec::new();
        for a in args {
            out.push(match &a.it {
                TypA(t) => self.typ(t)?,
                ExpA(e) => {
                    let mut cx = self.inner();
                    let mut term = cx.exp(e)?.0;
                    if !cx.steps.is_empty() {
                        let args = self.types().reduce_args(std::slice::from_ref(a))?;
                        let ExpA(e) = &args[0].it else { unreachable!() };
                        cx = self.inner();
                        term = cx.exp(e)?.0;
                    }
                    ensure!(cx.steps.is_empty(), "a type that depends on something partial, {term}");
                    term
                }
                _ => bail!("an argument of a type"),
            });
        }
        Ok(out)
    }

    /// `term`, of the type `from`, as one of the type `to`, which is the same type to the source.
    pub fn conv(&self, term: &str, from: &Typ, to: &Typ) -> Result<String> {
        let (from, to) = (self.normal(from)?, self.normal(to)?);
        let (a, b) = (self.typ(&from)?, self.typ(&to)?);
        if a == b {
            return Ok(term.to_string());
        }
        // Two types with the same cases are one to the source.
        if self.other_name(&from, &to) {
            return Ok(self.coerce(term, &from, &to)?.0);
        }
        self.equate(term, &a, &b)
    }

    /// `term`, of the type `a`, as one of the type `b`, where the types are the same for every value of the variables
    /// in them that have a few values.
    fn equate(&self, term: &str, a: &str, b: &str) -> Result<String> {
        let words = [identifiers(a), identifiers(b)].concat();
        let mut variables: Vec<&Var> = Vec::new();
        for w in &words {
            let known = variables.iter().any(|v| v.term == *w);
            variables.extend(self.vars.values().find(|v| v.term == *w).filter(|_| !known));
        }
        // The names are those of the types, so that one equation serves for all.
        let mut names: BTreeMap<&str, String> = BTreeMap::new();
        let mut binders = Vec::new();
        let mut split = Vec::new();
        let mut kinds = Vec::new();
        let mut args = Vec::new();
        for v in variables {
            let base = names::var(&hint(&v.typ));
            let mut new = base.clone();
            let mut n = 2;
            while names.values().any(|x| *x == new) {
                new = format!("{}_{n}", base);
                n += 1;
            }
            if self.types().names_of(&v.typ)?.is_some() {
                split.push(format!("cases {new}"));
                kinds.push(self.typ(&v.typ)?);
            }
            binders.push((new.clone(), self.typ(&v.typ)?));
            args.push(v.term.clone());
            names.insert(&v.term, new);
        }
        // Without such a variable both sides compute to the same.
        if split.is_empty() {
            return Ok(term.to_string());
        }
        for (prop, h) in self.proofs.iter().filter(|(_, h)| words.contains(h)) {
            binders.push((h.clone(), prop.clone()));
            args.push(h.clone());
        }
        let binders: Vec<String> =
            binders.iter().map(|(x, t)| format!("({x} : {})", rename(t, &names))).collect();
        let (a, b) = (rename(a, &names), rename(b, &names));
        let fact = format!("{} : {a} = {b} := by {} <;> rfl", binders.join(" "), split.join(" <;> "));
        let family = |w: &&String| {
            self.types().all.values().any(|t| t.lean == **w && matches!(t.kind, Kind::Family(_)))
        };
        let base = format!(
            "{}_of_{}",
            words.iter().find(family).map_or("same_type", |w| w.as_str()),
            kinds.join("_")
        );
        let mut casts = self.lang.casts.borrow_mut();
        let name = match casts.get(&fact) {
            Some(name) => name.clone(),
            None => {
                let mut name = base.clone();
                let mut n = 2;
                while casts.values().any(|x| *x == name) {
                    name = format!("{base}_{n}");
                    n += 1;
                }
                casts.insert(fact, name.clone());
                name
            }
        };
        Ok(format!("cast ({}) {}", app(&name, &args), paren(term)))
    }

    /// The expression with every function applied that Lean applies too to see whether two types are the same: those
    /// with one clause, which takes any arguments, or takes a value apart that is there.
    fn unfold(&self, e: &Exp) -> Exp {
        let with = |it: ExpK| exp(it, e.at, e.note.clone());
        match &e.it {
            CallE(f, args) => {
                let args: Vec<Arg> = self.unfold_args(args);
                if let Some(def) = self.types().env.defs.get(&f.it)
                    && let [c] = def.clauses.as_slice()
                    && c.prems.is_empty()
                {
                    let mut s = Subst::default();
                    if c.args
                        .iter()
                        .zip(&args)
                        .all(|(p, a)| matches!(self.types().fit(p, a, &mut s), Ok(true)))
                    {
                        return self.unfold(&s.exp(&c.exp));
                    }
                }
                with(CallE(f.clone(), args))
            }
            SubE(e1, s, t) => with(SubE(self.unfold(e1), s.clone(), t.clone())),
            CaseE(op, e1, known) => with(CaseE(op.clone(), self.unfold(e1), *known)),
            TupE(es) => with(TupE(es.iter().map(|e| self.unfold(e)).collect())),
            _ => e.clone(),
        }
    }

    fn unfold_args(&self, args: &[Arg]) -> Vec<Arg> {
        let unfold = |a: &Arg| match &a.it {
            ExpA(e) => ph(ExpA(self.unfold(e)), a.at),
            _ => a.clone(),
        };
        args.iter().map(unfold).collect()
    }

    /// Whether both are types of cases, or sequences of these, with different names.
    fn other_name(&self, a: &Typ, b: &Typ) -> bool {
        match (&a.it, &b.it) {
            (VarT(x, _), VarT(y, _)) => {
                let variant =
                    |x: &Id| matches!(self.types().all.get(&x.it).map(|t| &t.kind), Some(Kind::Variant(_)));
                x.it != y.it && variant(x) && variant(y)
            }
            (IterT(a1, _), IterT(b1, _)) => self.other_name(a1, b1),
            _ => false,
        }
    }

    // Numbers.

    pub fn number_type(&self, t: &Typ) -> Result<Option<NumTyp>> {
        Ok(match &self.types().reduce(t)?.it {
            NumT(n) => Some(*n),
            _ => None,
        })
    }

    /// The conversions of the source are the identity, so they are left out until something asks for a type. The official form asks for the
    /// smaller type in the middle of a sum, too: where nothing does here, it is noted (`hand::larger`).
    fn number(&mut self, e: &Exp) -> Result<Number> {
        let plain = |term: String, typ| Number { term, typ, value: None, of: None };
        Ok(match &e.it {
            CvtE(e1, _, typ) => {
                let n = self.number(e1)?;
                if !n.typ.fits(*typ) {
                    self.lang.larger.borrow_mut().push(spectec::print::exp(e));
                }
                n
            }
            UnE(UnOp::Plus, _, e1) => self.number(e1)?,
            NumE(Num::Nat(n) | Num::Int(n)) => literal(n.clone()),
            NumE(Num::Rat(a, b)) => {
                let (a, b) = (literal(a.clone()), literal(b.clone()));
                plain(format!("{} / {}", as_type(&a, Rat), as_type(&b, Rat)), Rat)
            }
            UnE(UnOp::Minus, _, e1) => {
                let n = self.number(e1)?;
                if let Some(z) = &n.value {
                    return Ok(literal(z.neg()));
                }
                let typ = if n.typ == Rat { Rat } else { Int };
                plain(format!("-{}", operand(&as_type(&n, typ), 75)), typ)
            }
            BinE(op, _, e1, e2) if !op.is_bool() => {
                // An exponent becomes a natural number.
                let e2 = if *op == BinOp::Pow { converted(e2, Nat) } else { e2 };
                let (a, b) = (self.number(e1)?, self.number(e2)?);
                self.arithmetic(*op, a, b)?
            }
            SizeE(g) => {
                let g = spectec::print::sym(g);
                let of = self.sizes.iter().filter(|(h, _)| *h == g).collect::<Vec<_>>();
                let [(_, s)] = of.as_slice() else {
                    bail!("the size of {g}, which is there {} times", of.len())
                };
                plain(format!("{}.length", paren(s)), Nat)
            }
            LenE(e1) => {
                let term = self.exp(e1)?.0;
                plain(format!("{}.length", paren(&term)), Nat)
            }
            _ => {
                let (term, t) = self.other(e)?;
                let typ = self.number_type(&t)?.with_context(|| format!("no number: {term}"))?;
                plain(term, if typ == Real { Rat } else { typ })
            }
        })
    }

    fn arithmetic(&mut self, op: BinOp, a: Number, b: Number) -> Result<Number> {
        let plain = |term: String, typ| Number { term, typ, value: None, of: None };
        if let (Some(x), Some(y)) = (&a.value, &b.value) {
            let small = |z: &Z| z.to_u32().filter(|n| *n <= 6);
            let z = match op {
                BinOp::Add => Some(x.add(y)),
                BinOp::Sub => Some(x.sub(y)),
                BinOp::Mul => Some(x.mul(y)),
                BinOp::Div if !y.is_zero() && x.div_rem(y).1.is_zero() => Some(x.div_rem(y).0),
                // A larger power says more than its digits.
                BinOp::Pow => small(y).map(|n| x.pow(n)),
                _ => None,
            };
            if let Some(z) = z {
                return Ok(literal(z));
            }
        }
        let both = if a.typ.fits(b.typ) { b.typ } else { a.typ };
        let of = |sign: &str, typ, n| infix(&as_type(&a, typ), sign, &as_type(&b, typ), n, true);
        Ok(match op {
            BinOp::Add => plain(of("+", both, 65), both),
            BinOp::Mul => plain(of("*", both, 70), both),
            BinOp::Sub => {
                let typ = if both == Nat { Int } else { both };
                let parts = (both == Nat).then(|| (op, a.term.clone(), b.term.clone()));
                Number { of: parts, ..plain(of("-", typ, 65), typ) }
            }
            BinOp::Div => {
                if b.value.as_ref().is_none_or(Z::is_zero) {
                    self.need(format!("{} ≠ 0", operand(&b.term, 50)));
                }
                let parts = (both == Nat).then(|| (op, a.term.clone(), b.term.clone()));
                Number { of: parts, ..plain(of("/", Rat, 70), Rat) }
            }
            BinOp::Mod => {
                if b.value.as_ref().is_none_or(Z::is_zero) && !b.term.starts_with("2 ^ ") {
                    self.need(format!("{} ≠ 0", operand(&b.term, 50)));
                }
                match both {
                    Nat => plain(of("%", Nat, 70), Nat),
                    Int => plain(
                        format!("Int.tmod {} {}", paren(&as_type(&a, Int)), paren(&as_type(&b, Int))),
                        Int,
                    ),
                    _ => bail!("the rest of a division of rationals"),
                }
            }
            BinOp::Pow => {
                let (typ, base) = (a.typ, operand(&a.term, 75));
                let e = self.convert(b, Nat)?;
                plain(format!("{base} ^ {}", operand(&e, 75)), typ)
            }
            _ => bail!("no arithmetic: {op:?}"),
        })
    }

    /// The number as a term of the type, if it is one.
    fn convert(&mut self, n: Number, typ: NumTyp) -> Result<String> {
        if n.typ.fits(typ) {
            return Ok(as_type(&n, typ));
        }
        if let Some(z) = n.value {
            ensure!(typ != Nat || !z.is_neg(), "{z} is no natural number");
            return Ok(z.to_string());
        }
        Ok(match (typ, n.of) {
            (Nat, Some((BinOp::Sub, a, b))) => {
                self.need(infix(&b, "≤", &a, 50, true));
                infix(&a, "-", &b, 65, true)
            }
            (Nat, Some((_, a, b))) => {
                self.need(infix(&b, "∣", &a, 50, true));
                infix(&a, "/", &b, 70, true)
            }
            (Nat, _) if n.typ == Int => {
                self.step_of("n", format!("Int.toNat? {}", paren(&n.term)), "Nat".into())
            }
            (Nat, _) => self.step_of("n", format!("Rat.toNat? {}", paren(&n.term)), "Nat".into()),
            (Int, _) => self.step_of("n", format!("Rat.toInt? {}", paren(&n.term)), "Int".into()),
            _ => bail!("a conversion to {typ:?}"),
        })
    }

    /// A term that is a number, as one of the type `typ`.
    pub fn convert_term(&mut self, term: &str, from: NumTyp, typ: NumTyp) -> Result<String> {
        self.convert(Number { term: term.into(), typ: from, value: None, of: None }, typ)
    }

    // Expressions.

    /// The term of an expression, and its type.
    pub fn exp(&mut self, e: &Exp) -> Result<(String, Typ)> {
        let numeric = match &e.it {
            CvtE(..) | NumE(_) | LenE(_) | SizeE(_) | UnE(UnOp::Plus | UnOp::Minus, ..) => true,
            BinE(op, ..) => !op.is_bool(),
            _ => false,
        };
        if numeric {
            let want = self.number_type(&e.note)?.context("the type of a number")?;
            let n = self.number(converted(e, want))?;
            return Ok((self.convert(n, want)?, ph(NumT(want), NO_REGION)));
        }
        self.other(e)
    }

    /// The term as one of the type `t`.
    pub fn exp_as(&mut self, e: &Exp, t: &Typ) -> Result<String> {
        // These take the type that is asked for.
        match &e.it {
            ListE(es) if es.is_empty() => return Ok("[]".into()),
            OptE(None) => return Ok("none".into()),
            CaseE(..) => {
                let (term, from) = self.other_as(e, t)?;
                return self.conv(&term, &from, t);
            }
            _ => {}
        }
        let (term, from) = self.exp(e)?;
        self.conv(&term, &from, t)
    }

    pub fn exp_nat(&mut self, e: &Exp) -> Result<String> {
        let n = self.number(converted(e, Nat))?;
        self.convert(n, Nat)
    }

    fn other(&mut self, e: &Exp) -> Result<(String, Typ)> {
        self.other_as(e, &e.note)
    }

    fn other_as(&mut self, e: &Exp, note: &Typ) -> Result<(String, Typ)> {
        if bool_op(e) {
            return Ok((self.boolean(e)?, bool_t(NO_REGION)));
        }
        Ok(match &e.it {
            VarE(x) => {
                let v =
                    self.vars.get(&x.it).with_context(|| format!("the variable `{}` is not known", x.it))?;
                (v.term.clone(), v.typ.clone())
            }
            TextE(s) => {
                (format!("{:?}", std::str::from_utf8(s).context("a text that is no UTF-8")?), note.clone())
            }
            TupE(es) if es.is_empty() => ("()".into(), unit_t(NO_REGION)),
            TupE(es) => {
                let mut terms = Vec::new();
                let mut xts = Vec::new();
                for e in es {
                    let (term, t) = self.exp(e)?;
                    terms.push(term);
                    xts.push((Id { it: "_".into(), at: NO_REGION }, t));
                }
                (format!("({})", terms.join(", ")), ph(TupT(xts), NO_REGION))
            }
            ProjE(e1, i) => {
                if let UncaseE(e2, op) = &e1.it {
                    return self.content(e2, op, *i);
                }
                let (term, t) = self.exp(e1)?;
                let r = self.types().reduce(&t)?;
                let TupT(xts) = &r.it else { bail!("a part of {term}, which is no tuple") };
                (format!("{}{}", paren(&term), projection(*i, xts.len())), xts[*i].1.clone())
            }
            UncaseE(e1, op) => self.content(e1, op, 0)?,
            CaseE(op, e1, _) => self.case(op, e1, note)?,
            OptE(None) => ("none".into(), note.clone()),
            OptE(Some(e1)) => {
                let (term, t) = self.exp(e1)?;
                (app("some", &[term]), sequence(&t, Iter::Opt))
            }
            TheE(e1) => {
                let (term, t) = self.exp(e1)?;
                let t1 = element(&self.types().reduce(&t)?)?.0;
                (self.step(&t1, term), t1)
            }
            ListE(es) => {
                let mut terms = Vec::new();
                let mut typ = element(&self.types().reduce(note)?)?.0;
                for (i, e) in es.iter().enumerate() {
                    if i == 0 {
                        let (term, t) = self.exp(e)?;
                        terms.push(term);
                        typ = t;
                    } else {
                        terms.push(self.exp_as(e, &typ)?);
                    }
                }
                (format!("[{}]", terms.join(", ")), sequence(&typ, Iter::List))
            }
            LiftE(e1) => {
                let (term, t) = self.exp(e1)?;
                let t1 = element(&self.types().reduce(&t)?)?.0;
                (format!("{}.toList", paren(&term)), sequence(&t1, Iter::List))
            }
            CatE(e1, e2) => {
                if matches!(&e1.it, ListE(es) if es.is_empty()) {
                    return self.exp(e2);
                }
                let (a, t) = self.exp(e1)?;
                if matches!(&e2.it, ListE(es) if es.is_empty()) {
                    return Ok((a, t));
                }
                let (b, u) = self.exp(e2)?;
                let b = self.conv(&b, &u, &t)?;
                // Where the types have to be computed to be the same, `++` does not see it.
                let same = matches!((self.typ(&t), self.typ(&u)), (Ok(a), Ok(b)) if a == b);
                let plain = same
                    || matches!(e2.it, ListE(_))
                    || self.typ(&self.normal(&t)?).ok() == self.typ(&t).ok();
                (if plain { infix(&a, "++", &b, 65, true) } else { app("List.append", &[a, b]) }, t)
            }
            IdxE(e1, e2) => {
                let (xs, t) = self.exp(e1)?;
                let i = self.exp_nat(e2)?;
                let t1 = element(&self.types().reduce(&t)?)?.0;
                (self.step(&t1, format!("{}[{i}]?", paren(&xs))), t1)
            }
            SliceE(e1, e2, e3) => {
                let (xs, t) = self.exp(e1)?;
                let (i, n) = (self.exp_nat(e2)?, self.exp_nat(e3)?);
                self.need(format!("{} ≤ {}.length", infix(&i, "+", &n, 65, true), paren(&xs)));
                let (xs, i, n) = (paren(&xs), paren(&i), paren(&n));
                (format!("({xs}.drop {i}).take {n}"), t)
            }
            StrE(efs, _) => {
                let r = self.types().reduce(note)?;
                let mut out = Vec::new();
                for ((a, e), tf) in efs.iter().zip(self.types().fields(&r)?) {
                    let term = self.exp_as(e, &tf.con.typ)?;
                    out.push(format!("{} := {term}", names::atom(a)));
                }
                (format!("{{ {} : {} }}", out.join(", "), self.typ(&r)?), r)
            }
            DotE(e1, a) => {
                let (term, t) = self.exp(e1)?;
                (format!("{}.{}", paren(&term), names::atom(a)), self.field(&t, a)?)
            }
            UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
                let (term, t) = self.exp(e1)?;
                (self.update(&term, &t, p, e2, matches!(e.it, ExtE(..)))?, t)
            }
            CompE(e1, e2) => self.compose(e1, e2)?,
            CallE(x, args) => self.call(x, args)?,
            IterE(e1, ite) => self.iteration(e1, ite)?,
            // A case is written as one of the larger type.
            SubE(e1, _, t2) => {
                if let CaseE(op, e2, _) = &e1.it {
                    return self.case(op, e2, t2);
                }
                let (term, t) = self.exp(e1)?;
                self.coerce(&term, &t, t2)?
            }
            _ => bail!("the expression {}", spectec::print::exp(e)),
        })
    }

    fn field(&self, t: &Typ, a: &Atom) -> Result<Typ> {
        let t = self.types().reduce(t)?;
        let tf = self.types().fields(&t)?.iter().find(|tf| tf.atom.it == a.it);
        Ok(tf.with_context(|| format!("no field {}", a.it.text()))?.con.typ.clone())
    }

    /// A value as one of a type that has all of its cases.
    fn coerce(&self, term: &str, from: &Typ, to: &Typ) -> Result<(String, Typ)> {
        let first = |t: &Typ| -> Result<Typ> {
            let t = self.types().reduce(t)?;
            Ok(match &t.it {
                VarT(x, args) => {
                    ph(VarT(Id { it: self.types().first(&x.it).clone(), at: x.at }, args.clone()), t.at)
                }
                IterT(t1, it) => match &self.types().reduce(t1)?.it {
                    VarT(x, args) => {
                        let x = Id { it: self.types().first(&x.it).clone(), at: x.at };
                        sequence(&ph(VarT(x, args.clone()), t.at), it.clone())
                    }
                    _ => t.clone(),
                },
                _ => t,
            })
        };
        let (a, b) = (first(from)?, first(to)?);
        match (&a.it, &b.it) {
            (VarT(x, _), VarT(y, _)) if x.it == y.it => Ok((term.to_string(), b.clone())),
            (VarT(x, _), VarT(y, _)) => {
                let f = self.coercion(&x.it, &y.it)?;
                Ok((format!("{}.{}", paren(term), f.split_once('.').context("a coercion")?.1), b.clone()))
            }
            (IterT(a1, _), IterT(b1, _)) => {
                let (VarT(x, _), VarT(y, _)) = (&self.types().reduce(a1)?.it, &self.types().reduce(b1)?.it)
                else {
                    bail!("a coercion of sequences")
                };
                if x.it == y.it {
                    return Ok((term.to_string(), b.clone()));
                }
                Ok((format!("{}.map {}", paren(term), self.coercion(&x.it, &y.it)?), b.clone()))
            }
            // A pair, part by part.
            (TupT(xs), TupT(ys)) if xs.len() == 2 && ys.len() == 2 => {
                let mut parts = Vec::new();
                for (i, ((_, x), (_, y))) in xs.iter().zip(ys).enumerate() {
                    let part = format!("{}.{}", paren(term), i + 1);
                    let is_same = eq_typ(&self.types().reduce(x)?, &self.types().reduce(y)?);
                    parts.push(if is_same { part } else { self.coerce(&part, x, y)?.0 });
                }
                Ok((format!("({})", parts.join(", ")), b.clone()))
            }
            _ => bail!("a coercion from {} to {}", spectec::print::typ(&a), spectec::print::typ(&b)),
        }
    }

    /// The function from a type to a larger one.
    pub fn coercion(&self, x: &Name, y: &Name) -> Result<String> {
        let mut all = self.lang.coercions.borrow_mut();
        if !all.iter().any(|(a, b)| a == x && b == y) {
            all.push((x.clone(), y.clone()));
        }
        Ok(format!("{}.to{}", self.types().get(x)?.lean, self.types().get(y)?.lean))
    }

    /// The partial function from a type to a smaller one.
    pub fn inverse(&self, x: &Name, y: &Name) -> Result<String> {
        let (x, y) = (self.types().first(x), self.types().first(y));
        let mut all = self.lang.inverses.borrow_mut();
        if !all.iter().any(|(a, b)| a == x && b == y) {
            all.push((x.clone(), y.clone()));
        }
        Ok(format!("{}.to{}?", self.types().get(x)?.lean, self.types().get(y)?.lean))
    }

    /// The content number `i` of a value of a type with one case.
    pub fn content(&mut self, e: &Exp, op: &Mixop, i: usize) -> Result<(String, Typ)> {
        let (term, t) = self.exp(e)?;
        let r = self.types().reduce(&t)?;
        let term = self.conv(&term, &t, &r)?;
        if let Some(own) = self.types().is_own(&r) {
            let t1 = self.types().own_content(&r)?;
            return Ok((own.read.map_or(term.clone(), |read| format!("{}.{read}", paren(&term))), t1));
        }
        let (v, s) = self.types().variant(&r)?;
        let case = v.cases.first().filter(|c| v.structure && c.op.same(op));
        let case = case.with_context(|| format!("the content of a {}", v.lean))?;
        Ok((format!("{}.{}", paren(&term), case.fields[i]), s.typ(&case.parts()[i].1)))
    }

    /// A value of the case `op`, of the type `note`.
    fn case(&mut self, op: &Mixop, e: &Exp, note: &Typ) -> Result<(String, Typ)> {
        let r = self.types().reduce(note)?;
        if let Some(own) = self.types().is_own(&r) {
            let content = match &e.it {
                TupE(es) if es.len() == 1 => es[0].clone(),
                _ => bail!("the content of {}", own.lean),
            };
            return Ok((self.own_case(own, &content, &r)?, r));
        }
        let (v, s) = self.types().variant(&r)?;
        let case =
            v.cases.iter().find(|c| c.op.same(op)).with_context(|| format!("no case {}", op.text()))?;
        let mut params = self.variant_args(v, &s)?;
        let params_ = s.clone();
        let mut out = self.case_args(case, e, s)?;
        if case.has_proof() {
            params.extend(out.iter().cloned());
            let prop = app(&format!("{}.{}_ok", v.lean, case.lean), &params);
            out.push(self.proof(prop));
        }
        let mut term = app(&format!("{}.{}", v.lean, case.lean), &out);
        // The type of an instance is the family's only when it is known which one it is.
        if let VarT(x, args) = &r.it
            && matches!(self.types().get(&x.it)?.kind, Kind::Family(_))
            && self.undecided(args)?
        {
            let own = app(&v.lean, &self.variant_args(v, &params_)?);
            let all = self.typ(&self.normal(&r)?)?;
            term = self.equate(&term, &own, &all)?;
        }
        Ok((term, r))
    }

    /// A value of a type that Lean has.
    fn own_case(&mut self, own: &Own, content: &Exp, r: &Typ) -> Result<String> {
        let t1 = self.types().own_content(r)?;
        let Some(make) = own.make else { return self.exp_as(content, &t1) };
        let VarT(_, args) = &r.it else { unreachable!() };
        let mut args = self.typ_args(args)?;
        // What was read from such a value is one.
        if let ProjE(e1, 0) = &strip(content).it
            && let UncaseE(e2, _) = &e1.it
        {
            let r2 = self.types().reduce(&e2.note)?;
            if eq_typ(&r2, r) {
                let (term, t) = self.exp(e2)?;
                return self.conv(&term, &t, r);
            }
        }
        let want = self.number_type(&t1)?.context("a number")?;
        let n = self.number(converted(content, want))?;
        if let Some((_, x, u)) = self.reads.iter().find(|(term, _, _)| *term == n.term)
            && eq_typ(&self.types().reduce(u)?, r)
        {
            return Ok(x.clone());
        }
        if let Some(term) = always_fits(own.lean, &args, &n) {
            return Ok(term);
        }
        if let (true, Some(z)) = (self.closed, &n.value) {
            let make = match own.lean {
                "uN" => format!("BitVec.ofNat {}", args[0]),
                "sN" => format!("BitVec.ofInt {}", args[0]),
                "Char" => "Char.ofNat".to_string(),
                _ => bail!("the {} {z}", own.lean),
            };
            return Ok(app(&make, &[z.to_string()]));
        }
        args.push(self.convert(n, want)?);
        let typ = self.typ(r)?;
        Ok(self.step_of("c", app(make, &args), typ))
    }

    /// What the inductive type of an instance depends on.
    pub fn variant_args(&mut self, v: &Variant, s: &Subst) -> Result<Vec<String>> {
        let mut out = Vec::new();
        for p in &v.params {
            match &p.it {
                ExpP(x, t) => out.push(self.exp_as(&s.exp(&var(&x.it, t)), &s.typ(t))?),
                TypP(x) => out.push(self.typ(&s.typ(&ph(VarT(x.clone(), vec![]), NO_REGION)))?),
                _ => bail!("what {} depends on", v.lean),
            }
        }
        Ok(out)
    }

    fn case_args(&mut self, case: &Case, e: &Exp, mut s: Subst) -> Result<Vec<String>> {
        let parts = case.parts();
        let es: Vec<Exp> = match (&case.con.typ.it, &e.it) {
            (TupT(_), TupE(es)) => es.clone(),
            (TupT(_), _) => bail!("the content of {}: {}", case.lean, spectec::print::exp(e)),
            _ => vec![e.clone()],
        };
        ensure!(es.len() == parts.len(), "the content of {}", case.lean);
        let mut out = Vec::new();
        for ((x, t), e) in parts.iter().zip(&es) {
            out.push(self.exp_as(e, &s.typ(t))?);
            s.add_var(x, e.clone());
        }
        Ok(out)
    }

    /// `term` with what the path leads to replaced by `e`, or extended with it.
    fn update(&mut self, term: &str, t: &Typ, p: &Path, e: &Exp, extend: bool) -> Result<String> {
        enum Way {
            Index(String),
            Slice(String, String),
            Field(String),
        }
        let mut path = Vec::new();
        let mut q = p.clone();
        while let IdxP(p1, _) | SliceP(p1, _, _) | DotP(p1, _) = &q.it {
            let next = p1.clone();
            path.push(q);
            q = next;
        }
        path.reverse();
        // From the whole on, each part with what it is a part of.
        let mut ways = Vec::new();
        let (mut part, mut typ) = (term.to_string(), t.clone());
        for (k, p) in path.iter().enumerate() {
            let whole = paren(&part);
            let way = match &p.it {
                IdxP(_, i) => {
                    let i = self.exp_nat(i)?;
                    typ = element(&self.types().reduce(&typ)?)?.0;
                    if k + 1 == path.len() && !extend {
                        self.need(format!("{} < {whole}.length", operand(&i, 50)));
                    } else {
                        part = self.step(&typ, format!("{whole}[{i}]?"));
                    }
                    Way::Index(i)
                }
                SliceP(_, i, n) => {
                    let (i, n) = (self.exp_nat(i)?, self.exp_nat(n)?);
                    self.need(format!("{} ≤ {whole}.length", infix(&i, "+", &n, 65, true)));
                    let (i, n) = (paren(&i), paren(&n));
                    part = format!("({whole}.drop {i}).take {n}");
                    Way::Slice(i, n)
                }
                DotP(_, a) => {
                    typ = self.field(&typ, a)?;
                    part = format!("{whole}.{}", names::atom(a));
                    Way::Field(names::atom(a))
                }
                RootP => unreachable!(),
            };
            ways.push((whole, way));
        }
        let new = self.exp_as(e, &typ)?;
        let mut out = if extend { infix(&part, "++", &new, 65, true) } else { new };
        for (whole, way) in ways.into_iter().rev() {
            out = match way {
                Way::Index(i) => format!("{whole}.set {} {}", paren(&i), paren(&out)),
                Way::Slice(i, n) => {
                    format!("{whole}.take {i} ++ {} ++ {whole}.drop ({i} + {n})", operand(&out, 65))
                }
                Way::Field(name) => format!("{{ {whole} with {name} := {out} }}"),
            };
        }
        Ok(out)
    }

    /// `e1 +++ e2`: each field of the one after that of the other.
    fn compose(&mut self, e1: &Exp, e2: &Exp) -> Result<(String, Typ)> {
        let t = self.types().reduce(&e1.note)?;
        let empty = |e: &Exp| matches!(&e.it, ListE(es) if es.is_empty()) || matches!(e.it, OptE(None));
        // Of a record that is written out, only the fields count that are not empty.
        let (record, other, first) = match (&e1.it, &e2.it) {
            (StrE(efs, _), _) => (Some(efs), e2, true),
            (_, StrE(efs, _)) => (Some(efs), e1, false),
            _ => (None, e2, true),
        };
        if let Some(efs) = record {
            let whole = paren(&self.exp(other)?.0);
            let mut out = Vec::new();
            for ((a, e), tf) in efs.iter().zip(self.types().fields(&t)?).filter(|((_, e), _)| !empty(e)) {
                let name = names::atom(a);
                let term = self.exp_as(e, &tf.con.typ)?;
                let old = format!("{whole}.{name}");
                out.push(if element(&self.types().reduce(&tf.con.typ)?)?.1 {
                    self.need(format!("{old} = none"));
                    format!("{name} := {term}")
                } else if first {
                    format!("{name} := {}", infix(&term, "++", &old, 65, true))
                } else {
                    format!("{name} := {}", infix(&old, "++", &term, 65, true))
                });
            }
            let term = if out.is_empty() { whole } else { format!("{{ {whole} with {} }}", out.join(", ")) };
            return Ok((term, t));
        }
        let VarT(x, _) = &t.it else { bail!("a composition of what is no record") };
        for tf in self.types().fields(&t)? {
            ensure!(!element(&self.types().reduce(&tf.con.typ)?)?.1, "a composition of optional fields");
        }
        let mut appends = self.lang.appends.borrow_mut();
        if !appends.contains(&x.it) {
            appends.push(x.it.clone());
        }
        drop(appends);
        let (a, b) = (self.exp(e1)?.0, self.exp(e2)?.0);
        Ok((infix(&a, "++", &b, 65, true), t))
    }

    fn call(&mut self, x: &Id, args: &[Arg]) -> Result<(String, Typ)> {
        if let Some(done) = self.recursive_call(x, args)? {
            return Ok(done);
        }
        let (term, t, kind) = self.call_term(x, args)?;
        Ok(match kind {
            Fun::Total => (term, t),
            Fun::Partial => (self.step(&t, term), t),
            Fun::Set => bail!("{term} as a value"),
            Fun::Graph => {
                let known = self.known.iter().find(|(u, _)| *u == term);
                if let Some((_, var)) = known {
                    return Ok((var.clone(), t));
                }
                let var = self.fresh(&hint(&t));
                self.known.push((term.clone(), var.clone()));
                self.steps.push(Step::Graph { var: var.clone(), typ: self.typ(&t)?, prop: term });
                (var, t)
            }
        })
    }

    /// A call in a recursive definition: on a part of what the recursion is on, or written out.
    fn recursive_call(&mut self, x: &Id, args: &[Arg]) -> Result<Option<(String, Typ)>> {
        let Some(group) = self.group.clone() else { return Ok(None) };
        let Some(member) = group.members.get(&x.it) else { return Ok(None) };
        let ExpA(on) = &args[member.on].it else { bail!("a recursion on {}", x.it) };
        if member.consumes && self.is_part(on) {
            self.calls.insert(x.it.clone());
            return Ok(None);
        }
        for c in &member.clauses {
            let mut s = Subst::default();
            let mut fits = true;
            for (p, a) in c.args.iter().zip(args) {
                fits = fits && self.types().fit(p, a, &mut s)?;
            }
            if !fits {
                continue;
            }
            ensure!(!c.prems.iter().any(|p| matches!(p.it, ElsePr)), "a clause of {} for what is left", x.it);
            // Its other variables are new.
            for q in &c.quants {
                if let ExpP(y, t) = &q.it
                    && !s.var.contains_key(&y.it)
                {
                    let mut n = 1;
                    let base = y.it.trim_end_matches(['*', '?', '+']);
                    let new = loop {
                        let new = format!("{base}#{n}{}", &y.it[base.len()..]);
                        if !self.vars.contains_key(new.as_str()) {
                            break new;
                        }
                        n += 1;
                    };
                    s.add_var(y, var(&new, t));
                }
            }
            self.premises(&s.prems(&c.prems)).with_context(|| format!("${} written out", x.it))?;
            return Ok(Some(self.exp(&s.exp(&c.exp))?));
        }
        bail!("no clause of ${} fits the arguments", x.it)
    }

    /// Whether the expression is a part of what the recursion is on.
    fn is_part(&self, e: &Exp) -> bool {
        match &e.it {
            VarE(x) => self.parts.contains(&x.it),
            // The content of a type that is Lean's own is the value itself.
            ProjE(e1, 0) => match &e1.it {
                UncaseE(e2, _) => {
                    let own = self.types().reduce(&e2.note).ok().and_then(|t| self.types().is_own(&t));
                    own.is_some_and(|own| own.read.is_none()) && self.is_part(e2)
                }
                _ => false,
            },
            IterE(e1, ite) => match (&e1.it, ite.vars.as_slice()) {
                (VarE(x), [(y, source)]) => x.it == y.it && self.is_part(source),
                (IterE(..), [(y, source)]) => {
                    let mut inner = self.clone();
                    inner.parts.insert(y.it.clone());
                    self.is_part(source) && inner.is_part(e1)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `f(x, …)*`, for the elements of a list that is a part of what the recursion is on.
    fn recursion_on_each(&mut self, e: &Exp, ite: &IterExp) -> Result<Option<(String, Typ)>> {
        let Some(group) = self.group.clone() else { return Ok(None) };
        let (CallE(f, args), [(x, source)]) = (&e.it, ite.vars.as_slice()) else { return Ok(None) };
        let Some(member) = group.members.get(&f.it) else { return Ok(None) };
        let on = matches!(&args[member.on].it, ExpA(e) if matches!(&e.it, VarE(y) if y.it == x.it));
        if !on || !self.is_part(source) {
            return Ok(None);
        }
        ensure!(member.consumes, "{} on each element", f.it);
        let others = args.iter().enumerate().filter(|(i, _)| *i != member.on).map(|(_, a)| a.clone());
        let others: Vec<Arg> = others.collect();
        ensure!(!vars_of_args(&others).iter().any(|(y, _)| *y == x.it), "{} on each element", f.it);
        self.eaches.insert(f.it.clone());
        let def = self.types().env.find_def(f).map_err(|e| anyhow!("{e}"))?;
        let mut terms = Vec::new();
        for (i, (p, a)) in def.params.iter().zip(args).enumerate() {
            let (ExpP(_, t), ExpA(e)) = (&p.it, &a.it) else { bail!("an argument of {}", f.it) };
            terms.push(if i == member.on { self.exp(source)?.0 } else { self.exp_as(e, t)? });
        }
        let term = app(&format!("Spec.{}", names::ident(&format!("{}_each", f.it))), &terms);
        let t = sequence(&def.typ, Iter::List);
        Ok(Some(match self.lang.funs.borrow().get(&f.it) {
            Some(Fun::Total) => (term, t),
            _ => (self.step(&t, term), t),
        }))
    }

    /// A call as it is written, its type and what kind of function it is.
    pub fn call_term(&mut self, x: &Id, args: &[Arg]) -> Result<(String, Typ, Fun)> {
        // What the semantics leaves open is a field of a parameter.
        if self.lang.choices.contains(&x.it) {
            self.open.insert("P");
            let typ = self.types().env.find_def(x).map_err(|e| anyhow!("{e}"))?.typ.clone();
            return Ok((format!("{}.{}", self.choices, names::def(&x.it)), typ, Fun::Total));
        }
        let local = self.defs.get(&x.it).cloned();
        let (name, params, ret, kind) = match local {
            Some((name, ps, t)) => (name, ps, t, Fun::Partial),
            None => {
                let def = self.types().env.find_def(x).map_err(|e| anyhow!("{e}"))?;
                let kind =
                    *self.lang.funs.borrow().get(&x.it).with_context(|| format!("no function {}", x.it))?;
                let name = format!("Spec.{}", self.lang.function_name(&x.it));
                match self.lang.extra.borrow().get(&x.it) {
                    Some(extra) => (name, extra.params.clone(), extra.typ.clone(), kind),
                    None => (name, def.params.clone(), def.typ.clone(), kind),
                }
            }
        };
        let mut args = self.lang.with_extra(&x.it, args)?;
        if let (true, Some(extra)) = (self.closed, self.lang.extra.borrow().get(&x.it)) {
            args[extra.at] = self.types().reduce_args(&args[extra.at..=extra.at])?.remove(0);
        }
        let mut s = Subst::default();
        let (mut front, mut terms) = (Vec::new(), Vec::new());
        if let Some(open) = self.lang.open.borrow().get(&x.it) {
            self.open.extend(open);
            front.extend(open.iter().map(|p| if *p == "P" { self.choices.clone() } else { p.to_string() }));
        }
        self.compares |= self.lang.compares.borrow().contains(&x.it)
            && args.iter().any(|a| matches!(&a.it, TypA(t) if !free_typ(t).typ.is_empty()));
        let mut name = name;
        if kind == Fun::Set {
            self.open.insert("H");
            name = format!("H.{}", names::def(&x.it));
        }
        for (i, (p, a)) in params.iter().zip(&args).enumerate() {
            match (&p.it, &a.it) {
                (ExpP(y, t), ExpA(e)) => {
                    let mut term = self.exp_as(e, &s.typ(t))?;
                    if self.reversed.as_ref().is_some_and(|(f, k)| *f == x.it && *k == i) {
                        name += "_rev";
                        term = match term.strip_suffix(".reverse") {
                            Some(xs) => xs.to_string(),
                            None => format!("{}.reverse", paren(&term)),
                        };
                    }
                    terms.push(term);
                    s.add_var(y, e.clone());
                }
                (TypP(y), TypA(t)) => s.add_typ(y, t.clone()),
                // Functions are the first parameters.
                (DefP(y, ps, _), DefA(f)) => {
                    front.push(self.function(f, ps.len())?);
                    s.add_def(y, f.clone());
                }
                _ => bail!("an argument of {}", x.it),
            }
        }
        front.append(&mut terms);
        Ok((app(&name, &front), s.typ(&ret), kind))
    }

    /// A function as an argument: such a parameter can be partial.
    fn function(&mut self, f: &Id, arity: usize) -> Result<String> {
        if let Some((name, _, _)) = self.defs.get(&f.it) {
            return Ok(name.clone());
        }
        let mut name = format!("Spec.{}", self.lang.function_name(&f.it));
        if let Some(open) = self.lang.open.borrow().get(&f.it) {
            self.open.extend(open);
            name = open.iter().fold(name, |s, p| s + " " + p);
        }
        match self.lang.funs.borrow().get(&f.it) {
            Some(Fun::Partial) => Ok(name),
            Some(Fun::Total) => {
                let xs: Vec<String> = (1..=arity).map(|i| format!("x{i}")).collect();
                Ok(format!("fun {} => some ({name} {})", xs.join(" "), xs.join(" ")))
            }
            _ => bail!("the function {} as an argument", f.it),
        }
    }

    // Iterations.

    fn iteration(&mut self, e: &Exp, ite: &IterExp) -> Result<(String, Typ)> {
        let out = if matches!(ite.iter, Iter::Opt) { Iter::Opt } else { Iter::List };
        // `x*` alone is the sequence it ranges over, and so is `x**`.
        if let Some(source) = ranged_in(e, ite) {
            if let Some(it) = lost(e) {
                bail!("the length of {it} under another iteration");
            }
            let (xs, t) = self.exp(&source)?;
            self.length(&xs, &ite.iter)?;
            if let IterE(_, inner) = &e.it
                && let Iter::ListN(n, _) = &inner.iter
            {
                let n = self.exp_nat(n)?;
                self.need(lengths(&xs, &n));
            }
            return Ok((xs, t));
        }
        if let Some(done) = self.recursion_on_each(e, ite)? {
            return Ok(done);
        }
        let mut inner = self.inner();
        let Some((source, pattern)) = self.sources(ite, &mut inner)? else {
            // Every element is the same.
            let (term, t) = self.exp(e)?;
            if matches!(ite.iter, Iter::List) {
                // Any number of them, as in `(eps)*`.
                let n = self.fresh("k");
                self.steps.push(Step::Any { var: n.clone(), typ: "Nat".into() });
                return Ok((format!("List.replicate {n} {}", paren(&term)), sequence(&t, out)));
            }
            if matches!(ite.iter, Iter::Opt) {
                // `NULL?` is there or not: any of the two.
                let one = matches!(self.types().names_of(&t)?, Some(v) if v.cases.len() == 1);
                ensure!(one, "{term}? as any of two values");
                let t = sequence(&t, Iter::Opt);
                let var = self.fresh(&hint(&t));
                self.steps.push(Step::Any { var: var.clone(), typ: self.typ(&t)? });
                return Ok((var, t));
            }
            let Iter::ListN(n, _) = &ite.iter else { bail!("an iteration over nothing") };
            let n = self.exp_nat(n)?;
            return Ok((format!("List.replicate {} {}", paren(&n), paren(&term)), sequence(&t, out)));
        };
        let (term, t) = inner.exp(e)?;
        self.leave(&inner);
        let source = paren(&source);
        // A coercion of each element is a function by itself.
        if let (SubE(e1, small, large), [(x, _)]) = (&e.it, ite.vars.as_slice())
            && matches!(&e1.it, VarE(y) if y.it == x.it)
            && inner.steps.is_empty()
            && term != pattern
        {
            let of = |t: &Typ| -> Result<Typ> { Ok(sequence(t, out.clone())) };
            return self.coerce(&source, &of(small)?, &of(large)?);
        }
        let t = sequence(&t, out);
        // Where an index is used as a number of another type, Lean would take it for one of that type from the start.
        let is_index = source.starts_with("(List.range ");
        let uses = |s: &str| ["Int", "Rat"].iter().any(|t| s.contains(&format!("({pattern} : {t})")));
        let binder = |body: &str| {
            if is_index && uses(body) { format!("({pattern} : Nat)") } else { pattern.clone() }
        };
        if inner.steps.is_empty() {
            let body = match term.strip_suffix(&format!(" {pattern}")) {
                // `fun x => f x` is `f`.
                Some(f) if !f.contains([' ', '(']) => f.to_string(),
                _ => format!("fun {} => {term}", binder(&term)),
            };
            return Ok((format!("{source}.map {}", paren_fun(&body)), t));
        }
        let body = optional(&inner.steps, &term)?;
        Ok((self.step(&t, format!("{source}.mapM fun {} => {body}", binder(&body))), t))
    }

    /// What the kind of an iteration says of the length of `xs`.
    fn length(&mut self, xs: &str, it: &Iter) -> Result<()> {
        match it {
            Iter::ListN(n, _) => {
                let (n, len) = (self.exp_nat(n)?, format!("{}.length", paren(xs)));
                if n != len {
                    self.need(format!("{len} = {n}"));
                }
            }
            Iter::List1 => self.need(format!("{} ≠ []", paren(xs))),
            _ => {}
        }
        Ok(())
    }

    /// What an iteration ranges over, as one sequence, and the pattern for its elements, whose variables are bound
    /// in `inner`. None if it ranges over nothing.
    pub fn sources(&mut self, ite: &IterExp, inner: &mut Cx) -> Result<Option<(String, String)>> {
        let opt = matches!(ite.iter, Iter::Opt);
        let mut lists = Vec::new();
        let mut patterns = Vec::new();
        for (x, source) in &ite.vars {
            let (xs, t) = self.exp(source)?;
            patterns.push(inner.bind(&x.it, &element(&self.types().reduce(&t)?)?.0));
            lists.push(xs);
        }
        let mut index = None;
        if let Iter::ListN(n, Some(x)) = &ite.iter {
            patterns.push(inner.bind(&x.it, &nat_t(x.at)));
            index = Some(self.exp_nat(n)?);
        }
        let pattern =
            if patterns.len() == 1 { patterns[0].clone() } else { format!("({})", patterns.join(", ")) };
        let Some(first) = lists.first().cloned() else {
            return Ok(index.map(|n| (format!("List.range {}", paren(&n)), pattern)));
        };
        self.length(&first, &ite.iter)?;
        for other in &lists[1..] {
            let (a, b) = (paren(&first), paren(other));
            self.need(match opt {
                true => format!("{a}.isSome = {b}.isSome"),
                false => format!("{a}.length = {b}.length"),
            });
        }
        let mut all = lists.pop().unwrap_or_default();
        if index.is_some() {
            all = format!("{}.zipIdx", paren(&all));
        }
        let zip = if opt { "zip?" } else { "List.zip" };
        for xs in lists.iter().rev() {
            all = format!("{zip} {} {}", paren(xs), paren(&all));
        }
        Ok(Some((all, pattern)))
    }

    // Conditions.

    /// A condition as a proposition that has to hold: that it is defined and true.
    pub fn prop(&mut self, e: &Exp) -> Result<String> {
        self.condition(e, true)
    }

    /// A condition as a proposition. Everything in it is defined first, since the source's connectives are undefined where a
    /// side of them is, whatever the other side says. Only what has to hold as a whole can say itself that it is defined.
    fn condition(&mut self, e: &Exp, whole: bool) -> Result<String> {
        Ok(match &e.it {
            BoolE(b) => if *b { "True" } else { "False" }.to_string(),
            UnE(UnOp::Not, _, e1) => format!("¬ {}", operand(&self.condition(e1, false)?, 40)),
            BinE(BinOp::And, _, e1, e2) => {
                let (a, b) = (self.condition(e1, whole)?, self.condition(e2, whole)?);
                infix(&a, "∧", &b, 35, false)
            }
            BinE(op, _, e1, e2) if op.is_bool() => {
                let (a, b) = (self.condition(e1, false)?, self.condition(e2, false)?);
                let (sign, n) = match op {
                    BinOp::Or => ("∨", 30),
                    BinOp::Impl => ("→", 25),
                    _ => ("↔", 20),
                };
                infix(&a, sign, &b, n, false)
            }
            CmpE(op, _, e1, e2) => self.comparison(*op, e1, e2, whole)?,
            MemE(e1, e2) => {
                if let CallE(f, args) = &e2.it
                    && self.lang.funs.borrow().get(&f.it) == Some(&Fun::Set)
                {
                    let (call, t, _) = self.call_term(f, args)?;
                    let t1 = element(&self.types().reduce(&t)?)?.0;
                    let x = self.exp_as(e1, &t1)?;
                    return Ok(app(&call, &[x]));
                }
                let (xs, t) = self.exp(e2)?;
                let (t1, _) = element(&self.types().reduce(&t)?)?;
                self.compares |= is_open(&t1);
                let x = self.exp_as(e1, &t1)?;
                infix(&x, "∈", &xs, 50, true)
            }
            _ => {
                let term = self.other(e)?.0;
                infix(&term, "=", "true", 50, true)
            }
        })
    }

    fn comparison(&mut self, op: CmpOp, e1: &Exp, e2: &Exp, whole: bool) -> Result<String> {
        let sign = match op {
            CmpOp::Eq => "=",
            CmpOp::Ne => "≠",
            CmpOp::Lt => "<",
            CmpOp::Gt => ">",
            CmpOp::Le => "≤",
            CmpOp::Ge => "≥",
        };
        if self.number_type(&e1.note)?.is_some() {
            let (a, b) = (self.number(e1)?, self.number(e2)?);
            let both = if a.typ.fits(b.typ) { b.typ } else { a.typ };
            return Ok(infix(&as_type(&a, both), sign, &as_type(&b, both), 50, true));
        }
        let before = self.steps.len();
        let (a, t) = self.exp(e1)?;
        self.compares |= is_open(&t);
        let middle = self.steps.len();
        let b = self.exp_as(e2, &t)?;
        if op == CmpOp::Eq && whole {
            // `x = y` for the `x` that a partial term gives is that the term gives `y`.
            for (var, other, range) in [(&a, &b, before..middle), (&b, &a, middle..self.steps.len())] {
                if let Some(Step::Let { var: v, term, .. }) = self.steps[range.clone()].last()
                    && v == var
                {
                    let prop = infix(term, "=", &app("some", std::slice::from_ref(other)), 50, true);
                    self.known.retain(|(_, x)| x != var);
                    self.steps.remove(range.end - 1);
                    return Ok(prop);
                }
            }
        }
        Ok(infix(&a, sign, &b, 50, true))
    }

    /// A condition as a value.
    fn boolean(&mut self, e: &Exp) -> Result<String> {
        if let BoolE(b) = &e.it {
            return Ok(b.to_string());
        }
        Ok(format!("decide {}", paren(&self.condition(e, false)?)))
    }
}

/// That every sequence of a sequence has the length `n`.
pub fn lengths(xss: &str, n: &str) -> String {
    format!("∀ xs ∈ {xss}, xs.length = {n}")
}

/// Whether a type is, or has in it, a type that is a parameter.
fn is_open(t: &Typ) -> bool {
    match &t.it {
        VarT(x, args) => {
            own(&x.it).is_none() && args.is_empty() && x.it.len() == 1 && x.it.starts_with(['X', 'Y'])
                || args.iter().any(|a| matches!(&a.it, TypA(t) if is_open(t)))
        }
        IterT(t1, _) => is_open(t1),
        TupT(xts) => xts.iter().any(|(_, t)| is_open(t)),
        _ => false,
    }
}

/// A term without parentheses around all of it.
fn unparen(s: &str) -> &str {
    match s.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        Some(inner) if level(s) == 1024 => {
            let mut depth = 1;
            let closed = code(inner).any(|(_, c)| {
                depth += i32::from(c == '(') - i32::from(c == ')');
                depth == 0
            });
            if closed { s } else { inner }
        }
        _ => s,
    }
}

/// Whether a name can have the character in it.
fn is_part(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!' | '«' | '»')
}

/// The names in a term that no other name stands before.
pub fn identifiers(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut word = String::new();
    let mut before = ' ';
    for c in code(s).map(|(_, c)| c).chain([' ']) {
        if is_part(c) {
            word.push(c);
            continue;
        }
        if !word.is_empty() && before != '.' {
            out.push(std::mem::take(&mut word));
        }
        word.clear();
        before = c;
    }
    out
}

/// The term with other names for some of its variables.
fn rename(s: &str, names: &BTreeMap<&str, String>) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let mut last = 0;
    for (i, c) in code(s).map(|(i, c)| (i, Some(c))).chain([(s.len(), None)]) {
        // What is in a string stays.
        let text = &s[last..i];
        last = i + c.map_or(0, char::len_utf8);
        if text.is_empty()
            && let Some(c) = c.filter(|c| is_part(*c))
        {
            word.push(c);
            continue;
        }
        let field = out.ends_with('.');
        out += names.get(&*word).filter(|_| !field).unwrap_or(&word);
        word.clear();
        out += text;
        out.extend(c);
    }
    out
}

/// What is under conversions of numbers.
pub fn strip(e: &Exp) -> &Exp {
    match &e.it {
        CvtE(e1, _, _) => strip(e1),
        _ => e,
    }
}

/// How the part `i` of a tuple of `n` is taken.
pub fn projection(i: usize, n: usize) -> String {
    let last = i + 1 == n;
    ".2".repeat(i) + if last && i > 0 { "" } else { ".1" }
}

fn paren_fun(f: &str) -> String {
    f.to_string()
}

/// The number that is converted, where it becomes one of the type `typ` in any case.
fn converted(e: &Exp, typ: NumTyp) -> &Exp {
    match &e.it {
        CvtE(e1, _, to) if typ.fits(*to) => converted(e1, typ),
        _ => e,
    }
}

fn literal(z: Z) -> Number {
    let typ = if z.is_neg() { Int } else { Nat };
    let term = if z.is_neg() { format!("({z})") } else { z.to_string() };
    Number { term, typ, value: Some(z), of: None }
}

fn as_type(n: &Number, typ: NumTyp) -> String {
    let name = |t| match t {
        Nat => "Nat",
        Int => "Int",
        _ => "Rat",
    };
    if n.typ == typ {
        n.term.clone()
    } else if n.value.is_some() || level(&n.term) >= 100 {
        format!("({} : {})", n.term, name(typ))
    } else {
        format!("(({} : {}) : {})", n.term, name(n.typ), name(typ))
    }
}

/// The value itself, for a number that is in the range of its type whatever its variables are: a rest modulo the
/// power of two, 0 or 1 for a truth value, and a literal.
fn always_fits(own: &str, args: &[String], n: &Number) -> Option<String> {
    if own == "Char" {
        let z = n.value.as_ref().filter(|z| !z.is_neg())?.to_u32()?;
        return char::from_u32(z).map(|_| format!("Char.ofNat 0x{z:02X}"));
    }
    let (width, make) = match own {
        "uN" => (args[0].clone(), format!("BitVec.ofNat {} ", paren(&args[0]))),
        "Byte" => ("8".to_string(), "UInt8.ofNat ".to_string()),
        "Bit" => ("1".to_string(), "BitVec.ofNat 1 ".to_string()),
        _ => return None,
    };
    // What `ofNat` does is to take that rest.
    let rest = format!(" % 2 ^ {}", operand(&width, 75));
    let whole = || Some(format!("{make}{}", paren(n.term.strip_suffix(&rest).map_or(&*n.term, unparen))));
    if let Some(z) = &n.value {
        let bits: u32 = width.parse().ok()?;
        return if !z.is_neg() && z.to_u32()? < 1u32.checked_shl(bits).unwrap_or(u32::MAX) {
            whole()
        } else {
            None
        };
    }
    if n.typ == Nat && n.term.ends_with(&format!(" % 2 ^ {}", operand(&width, 75))) {
        return whole();
    }
    if n.term.starts_with("Spec.bool ") { whole() } else { None }
}

/// A name for a value of the type.
pub fn hint(t: &Typ) -> String {
    match &t.it {
        VarT(x, args) if &*x.it == "list" => match args.first().map(|a| &a.it) {
            Some(TypA(t)) => hint(t) + "*",
            _ => "xs".into(),
        },
        VarT(x, _) if x.it.starts_with(|c: char| c.is_ascii_lowercase()) => {
            x.it.trim_end_matches('_').to_string()
        }
        IterT(t1, Iter::Opt) => hint(t1) + "?",
        IterT(t1, _) => hint(t1) + "*",
        NumT(_) => "n".to_string(),
        BoolT => "b".to_string(),
        _ => "v".to_string(),
    }
}

/// The proposition that everything before `p` is defined and holds, and `p` too.
pub fn exists(steps: &[Step], p: &str) -> Result<String> {
    let mut out = p.to_string();
    for step in steps.iter().rev() {
        out = match step {
            Step::Let { term, .. } if out == "True" => format!("{}.isSome = true", paren(term)),
            Step::Let { var, term, .. } => format!("∃ {var} ∈ {}, {out}", operand(term, 50)),
            Step::Cond(prop) | Step::Need { name: None, prop } if out == "True" => prop.clone(),
            Step::Cond(prop) | Step::Need { name: None, prop } => infix(prop, "∧", &out, 35, false),
            Step::Need { name: Some(h), prop } => format!("∃ {h} : {prop}, {out}"),
            Step::Graph { var, typ, prop } => {
                format!(
                    "∃ {var} : {typ}, {}",
                    infix(&app(prop, std::slice::from_ref(var)), "∧", &out, 35, false)
                )
            }
            Step::Any { var, typ } => format!("∃ {var} : {typ}, {out}"),
            Step::Def { .. } | Step::Match { .. } => bail!("a pattern in the middle of a proposition"),
        };
    }
    Ok(out)
}
