//! The steps of an algorithm, read from the Lean that is generated for them: that is what the machine runs.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::value::{self, Name, Ref, Value};
use crate::calls::{name_of, unquoted};
use crate::code::Code;
use crate::term::head;

/// A type, as “_x_ is a T” asks for it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    Any,
    /// All values of these kinds.
    All(u32),
    /// Some of these kinds: an integer is one of the mathematical values.
    Some(u32),
    Lit(Value),
    Record(Name),
    RecordWith(Vec<Name>, Vec<Ty>),
    List(Box<Ty>),
    /// A completion: whether it can be normal, whether it can be abrupt, and what a normal one has.
    Completion(bool, bool, Box<Ty>),
    Either(Vec<Ty>),
    ButNot(Box<Ty>, Box<Ty>),
    /// An object with a slot of this name, which each object has for its interfaces.
    Object(Name),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Required,
    Optional,
    Rest,
}

#[derive(Debug)]
pub struct Closure {
    pub is_job: bool,
    /// Steps that ask for the *this* value outside of a function are the behaviour of one.
    pub is_function: bool,
    pub params: Vec<(Name, Mode)>,
    /// The aliases that its steps ask for and that are none of its parameters.
    pub uses: Vec<Name>,
    pub steps: Vec<Step>,
}

/// Each place that makes something has a number.
type Site = u32;

#[derive(Debug)]
pub enum Exp {
    Var(Name),
    Lit(Value),
    /// What only a run knows: the *this* value, a Parse Node.
    Unknown(Vec<Exp>),
    List(Site, Vec<Exp>),
    Record(Site, Name, Vec<(Name, Exp)>),
    Field(Box<Exp>, Name),
    Index(Box<Exp>, Box<Exp>),
    Call(Site, Name, Vec<Exp>),
    Apply(Box<Exp>, Vec<Exp>),
    Prim(Site, Name, Vec<Exp>),
    Find(Name, Box<Exp>, Box<Cond>),
    Try(Box<Exp>),
    Bang(Box<Exp>),
    Closure(Site, Arc<Closure>),
}

#[derive(Debug)]
pub enum Cond {
    Is(Exp, Exp),
    OneOf(Exp, Vec<Exp>),
    IsA(Exp, Ty),
    Compare(Exp, Exp),
    Not(Box<Cond>),
    And(Vec<Cond>),
    Or(Vec<Cond>),
    Present(Exp),
    HasField(Exp, Name),
    HasSlot(Exp, Name),
    Contains(Exp, Exp),
    /// Whether some element is so, or all, or exactly one: the element, the List, the condition.
    Element(Name, Exp, Box<Cond>),
    Pred(Name, Vec<Exp>),
    Unknown(Vec<Exp>),
}

#[derive(Debug)]
pub enum Kind {
    Let(Name, Exp),
    Lets(Vec<Name>, Exp),
    Set(Exp, Exp),
    If(Cond, Vec<Step>, Vec<Step>),
    /// A loop with the condition that it goes on for.
    While(Option<Cond>, Vec<Step>),
    Until(Cond, Vec<Step>),
    ForEach(Name, Exp, Vec<Step>),
    Return(Exp),
    Throw,
    Assert(Cond),
    Perform(Exp),
    Act(Name, Vec<Exp>),
    Break,
    Continue,
    Nothing,
}

#[derive(Debug)]
pub struct Step {
    /// Its number, `3.1`.
    pub at: Name,
    pub kind: Kind,
}

/// Reads steps, with a number for each place that makes something.
#[derive(Default)]
pub struct Reader {
    sites: u32,
    /// The names of the fields that something gets: in a Record that is made, or by a step that sets one.
    pub given: BTreeSet<Name>,
    /// The enums that stand where a value is given, and those that a condition asks for.
    pub enums: BTreeSet<Name>,
    pub asked: Vec<(Name, Name)>,
}

/// `0x030102` as `3.1.2`. The part of a step on the same line has no number of its own.
fn place(code: &Code) -> Name {
    let Code::Atom(text) = code else { return "" };
    let digits: Vec<String> = text
        .trim_start_matches("0x")
        .as_bytes()
        .chunks(2)
        .filter_map(|two| u32::from_str_radix(std::str::from_utf8(two).ok()?, 16).ok())
        .filter(|digit| *digit > 0)
        .map(|digit| digit.to_string())
        .collect();
    head(&digits.join("."))
}

fn named(code: &Code) -> Name {
    head(&name_of(code).unwrap_or_default())
}

fn listed(code: &Code) -> &[Code] {
    match code {
        Code::List(items) => items,
        _ => &[],
    }
}

fn apply(code: &Code) -> (&str, &[Code]) {
    match code {
        Code::Atom(text) => (text.split(' ').next().unwrap_or(text), &[]),
        Code::Apply(head, parts) => (head, parts),
        _ => ("", &[]),
    }
}

/// The kinds of the values of a `Kind` of the notation, and whether it has all of these.
fn of_kind(name: &str) -> Ty {
    use value::*;
    match name.trim_start_matches('.') {
        "languageValue" => Ty::All(LANGUAGE),
        "propertyKey" => Ty::All(STRING | SYMBOL),
        "mathematicalValue" => Ty::All(MATH),
        // A Number is one by its value (`isOfQuantity`).
        "integer" | "nonNegativeInteger" | "positiveInteger" => Ty::Some(MATH | NUMBER),
        "byte" | "codeUnit" | "codePoint" | "leadingSurrogate" | "trailingSurrogate" => Ty::Some(MATH),
        "integralNumber" | "nonNegativeIntegralNumber" | "nonNegativeFiniteNumber" => Ty::Some(NUMBER),
        "arrayIndex" => Ty::Some(STRING),
        "closure" | "jobClosure" | "algorithmSteps" => Ty::Some(CLOSURE),
        "list" => Ty::All(LIST),
        "record" => Ty::Some(RECORD | COMPLETION),
        "executionContext" | "privateName" | "dataBlock" | "sharedDataBlock" => Ty::Some(RECORD),
        "charSet" | "parseNode" | "nonterminalInstance" => Ty::Some(OTHER),
        "grammarSymbol" | "nonterminal" | "fieldName" => Ty::Some(ENUM | TEXT),
        "sourceText" => Ty::All(TEXT),
        "agentSignifier" => Ty::Any,
        _ => Ty::Some(OBJECT),
    }
}

/// The type that generated Lean has.
pub fn ty(code: &Code) -> Ty {
    use value::*;
    let (head_, parts) = apply(code);
    if let Code::Atom(text) = code
        && let Some(kind) = text.strip_prefix(".kind ")
    {
        return of_kind(kind);
    }
    let inner = |at: usize| Box::new(parts.get(at).map_or(Ty::Any, ty));
    match head_ {
        ".undefined" => Ty::All(UNDEFINED),
        ".null" => Ty::All(NULL),
        ".boolean" => Ty::All(BOOLEAN),
        ".string" => Ty::All(STRING),
        ".symbol" => Ty::All(SYMBOL),
        ".number" => Ty::All(NUMBER),
        ".bigint" => Ty::All(BIGINT),
        ".object" => Ty::All(OBJECT),
        ".kind" => match parts.first() {
            Some(Code::Atom(name)) => of_kind(name),
            _ => Ty::Any,
        },
        ".lit" => parts.first().map_or(Ty::Any, |lit| Ty::Lit(literal(lit))),
        ".record" => Ty::Record(parts.first().map_or("", named)),
        ".recordWith" => Ty::RecordWith(
            parts.first().map(listed).unwrap_or_default().iter().map(named).collect(),
            parts.get(1).map(listed).unwrap_or_default().iter().map(ty).collect(),
        ),
        ".listOf" | ".nonEmptyListOf" => Ty::List(inner(0)),
        ".completion" => {
            let kind = parts.first().map(|kind| apply(kind).0).unwrap_or_default();
            let is_normal = kind == ".normal";
            Ty::Completion(is_normal, !is_normal, inner(1))
        }
        ".either" => Ty::Either(parts.first().map(listed).unwrap_or_default().iter().map(ty).collect()),
        ".butNot" => Ty::ButNot(inner(0), inner(1)),
        ".node" => Ty::Some(OTHER),
        // What is in an interval is some of its type.
        ".interval" => match *inner(0) {
            Ty::All(kinds) => Ty::Some(kinds),
            other => other,
        },
        ".errorObject" => Ty::Some(OBJECT),
        ".withSlot" => Ty::Object(parts.first().map_or("", named)),
        _ => Ty::Any,
    }
}

fn literal(code: &Code) -> Value {
    use value::*;
    let (head_, parts) = apply(code);
    let name = |at: usize| parts.get(at).map_or("", named);
    match head_ {
        ".undefined" => Value::of(UNDEFINED),
        ".null" => Value::of(NULL),
        ".bool" => Value::of(if parts.first() == Some(&Code::Atom("true".into())) { TRUE } else { FALSE }),
        ".string" => match parts.first() {
            Some(Code::Atom(text)) => Value::one(Ref::Text(head(&unquoted(text, "u%").unwrap_or_default()))),
            _ => Value::of(STRING),
        },
        ".number" => Value::of(NUMBER),
        ".bigint" => Value::of(BIGINT),
        ".math" => match parts {
            [Code::Atom(over), Code::Atom(under)] if under == "1" => match over.parse() {
                Ok(n) if n < 16 => Value::one(Ref::Int(n)),
                _ => Value::of(MATH),
            },
            _ => Value::of(MATH),
        },
        ".infinity" | ".codeUnit" | ".codePoint" => Value::of(MATH),
        ".enum" | ".field" | ".nonterminal" => Value::one(Ref::Enum(name(0))),
        ".goal" => Value::of(ENUM),
        ".text" | ".terminal" => Value::of(TEXT),
        ".symbol" => Value::of(SYMBOL),
        ".intrinsic" => Value::of(OBJECT),
        ".algorithm" => Value::one(Ref::Algorithm(name(0))),
        _ => Value::any(),
    }
}

impl Reader {
    fn site(&mut self) -> Site {
        self.sites += 1;
        self.sites
    }

    fn exps(&mut self, code: &Code) -> Vec<Exp> {
        listed(code).iter().map(|one| self.exp(one)).collect()
    }

    fn boxed(&mut self, code: &Code) -> Box<Exp> {
        Box::new(self.exp(code))
    }

    /// An expression whose value is given to something: an enum there is one that there is.
    pub fn exp(&mut self, code: &Code) -> Exp {
        let (head_, parts) = apply(code);
        match (head_, parts) {
            (".var", [name]) => Exp::Var(named(name)),
            (".lit", [lit]) => {
                let value = literal(lit);
                for one in &value.refs {
                    if let Ref::Enum(name) = one {
                        self.enums.insert(name);
                    }
                }
                Exp::Lit(value)
            }
            (".list", [items]) => Exp::List(self.site(), self.exps(items)),
            (".record", [schema, fields, values]) => {
                let names: Vec<Name> = listed(fields).iter().map(named).collect();
                self.given.extend(names.iter().copied());
                let values = self.exps(values);
                Exp::Record(self.site(), named(schema), names.into_iter().zip(values).collect())
            }
            (".field", [of, name]) => Exp::Field(self.boxed(of), named(name)),
            (".index", [of, at]) => Exp::Index(self.boxed(of), self.boxed(at)),
            (".call", [name, args]) => Exp::Call(self.site(), named(name), self.exps(args)),
            (".apply", [of, args]) => Exp::Apply(self.boxed(of), self.exps(args)),
            (".prim", [name, args]) => {
                let name = head(apply(name).0.trim_start_matches('.'));
                Exp::Prim(self.site(), name, self.exps(args))
            }
            (".find", [name, of, cond]) => Exp::Find(named(name), self.boxed(of), Box::new(self.cond(cond))),
            (".returnIfAbrupt", [of]) => Exp::Try(self.boxed(of)),
            (".mustBeNormal", [of]) => Exp::Bang(self.boxed(of)),
            (".closure", [is_job, params, _, steps]) => {
                let is_function = has(steps, &[".thisValue", ".newTarget"]);
                let params: Vec<(Name, Mode)> = listed(params).iter().map(param).collect();
                let mut uses = BTreeSet::new();
                aliases(steps, &mut uses);
                uses.retain(|name| params.iter().all(|(own, _)| own != name));
                let closure = Closure {
                    uses: uses.into_iter().collect(),
                    is_job: *is_job == Code::Atom("true".into()),
                    is_function,
                    params,
                    steps: self.steps(steps),
                };
                Exp::Closure(self.site(), Arc::new(closure))
            }
            (".method" | ".internalMethod", [of, _, args]) => {
                let mut all = vec![self.exp(of)];
                all.extend(self.exps(args));
                Exp::Unknown(all)
            }
            (".sdo", [_, of, args]) => {
                let mut all = vec![self.exp(of)];
                all.extend(self.exps(args));
                Exp::Unknown(all)
            }
            _ => Exp::Unknown(vec![]),
        }
    }

    /// What a condition compares with: an enum there is asked for.
    fn asked(&mut self, code: &Code, at: Name) -> Exp {
        if let (".lit", [lit]) = apply(code) {
            let value = literal(lit);
            for one in &value.refs {
                if let Ref::Enum(name) = one {
                    self.asked.push((name, at));
                }
            }
            return Exp::Lit(value);
        }
        self.exp(code)
    }

    pub fn cond(&mut self, code: &Code) -> Cond {
        let (head_, parts) = apply(code);
        match (head_, parts) {
            (".is", [a, b]) => Cond::Is(self.asked(a, ""), self.asked(b, "")),
            (".isOneOf", [a, all]) => {
                Cond::OneOf(self.exp(a), listed(all).iter().map(|one| self.asked(one, "")).collect())
            }
            (".isA", [of, kind]) => Cond::IsA(self.exp(of), ty(kind)),
            (".compare", [_, a, b]) => Cond::Compare(self.exp(a), self.exp(b)),
            (".not", [of]) => Cond::Not(Box::new(self.cond(of))),
            (".and", [all]) => Cond::And(listed(all).iter().map(|one| self.cond(one)).collect()),
            (".or", [all]) => Cond::Or(listed(all).iter().map(|one| self.cond(one)).collect()),
            (".implies", [a, b]) => Cond::Or(vec![Cond::Not(Box::new(self.cond(a))), self.cond(b)]),
            (".isPresent", [of]) => Cond::Present(self.exp(of)),
            (".hasField", [of, name]) => Cond::HasField(self.exp(of), named(name)),
            (".hasSlot", [of, name]) => Cond::HasSlot(self.exp(of), named(name)),
            (".contains", [all, one]) => Cond::Contains(self.exp(all), self.asked(one, "")),
            (".exists_" | ".forall_" | ".existsOne", [name, all, of]) => {
                Cond::Element(named(name), self.exp(all), Box::new(self.cond(of)))
            }
            (".pred", [name, args]) => {
                Cond::Pred(head(apply(name).0.trim_start_matches('.')), self.exps(args))
            }
            _ => Cond::Unknown(vec![]),
        }
    }

    pub fn steps(&mut self, code: &Code) -> Vec<Step> {
        listed(code).iter().map(|one| self.step(one)).collect()
    }

    fn step(&mut self, code: &Code) -> Step {
        let (head_, parts) = apply(code);
        let at = parts.first().map_or("", place);
        let kind = match (head_, parts.get(1..).unwrap_or_default()) {
            (".let_", [name, of]) => Kind::Let(named(name), self.exp(of)),
            (".lets", [names, of]) => Kind::Lets(listed(names).iter().map(named).collect(), self.exp(of)),
            (".set", [target, of]) => {
                let target = self.exp(target);
                if let Exp::Field(_, name) = &target {
                    self.given.insert(name);
                }
                Kind::Set(target, self.exp(of))
            }
            (".if_", [cond, yes, no]) => Kind::If(self.cond(cond), self.steps(yes), self.steps(no)),
            (".while_", [cond, body]) => Kind::While(Some(self.cond(cond)), self.steps(body)),
            (".until_", [cond, body]) => Kind::Until(self.cond(cond), self.steps(body)),
            (".repeat_", [body]) => Kind::While(None, self.steps(body)),
            (".forEach", [name, all, body]) => Kind::ForEach(named(name), self.exp(all), self.steps(body)),
            (".return_", [of]) => Kind::Return(self.exp(of)),
            (".throw_", _) => Kind::Throw,
            (".assert", [cond]) => Kind::Assert(self.cond(cond)),
            (".perform", [of]) => Kind::Perform(self.exp(of)),
            (".act", [name, args]) => Kind::Act(head(apply(name).0.trim_start_matches('.')), self.exps(args)),
            (".break_", _) => Kind::Break,
            (".continue_", _) => Kind::Continue,
            _ => Kind::Nothing,
        };
        Step { at, kind }
    }
}

/// The algorithms that some steps name: those that they call, and those that they give to something.
pub fn asks(steps: &[Step]) -> BTreeSet<Name> {
    let mut out = BTreeSet::new();
    steps.iter().for_each(|step| asks_in(step, &mut out));
    out
}

fn asks_in(step: &Step, out: &mut BTreeSet<Name>) {
    let mut exp = |of: &Exp| asks_of(of, out);
    match &step.kind {
        Kind::Let(_, of) | Kind::Lets(_, of) | Kind::Return(of) | Kind::Perform(of) => exp(of),
        Kind::Set(target, of) => {
            exp(target);
            exp(of);
        }
        Kind::Act(_, args) => args.iter().for_each(exp),
        Kind::Assert(cond) => asks_if(cond, out),
        Kind::If(cond, yes, no) => {
            asks_if(cond, out);
            yes.iter().chain(no).for_each(|step| asks_in(step, out));
        }
        Kind::While(cond, body) => {
            cond.iter().for_each(|cond| asks_if(cond, out));
            body.iter().for_each(|step| asks_in(step, out));
        }
        Kind::Until(cond, body) => {
            asks_if(cond, out);
            body.iter().for_each(|step| asks_in(step, out));
        }
        Kind::ForEach(_, all, body) => {
            exp(all);
            body.iter().for_each(|step| asks_in(step, out));
        }
        Kind::Throw | Kind::Break | Kind::Continue | Kind::Nothing => {}
    }
}

fn asks_of(of: &Exp, out: &mut BTreeSet<Name>) {
    match of {
        Exp::Var(_) => {}
        Exp::Lit(value) => out.extend(value.refs.iter().filter_map(|one| match one {
            Ref::Algorithm(name) => Some(*name),
            _ => None,
        })),
        Exp::Unknown(all) | Exp::List(_, all) | Exp::Prim(_, _, all) => {
            all.iter().for_each(|one| asks_of(one, out))
        }
        Exp::Record(_, _, fields) => fields.iter().for_each(|(_, one)| asks_of(one, out)),
        Exp::Field(of, _) | Exp::Try(of) | Exp::Bang(of) => asks_of(of, out),
        Exp::Index(of, at) => {
            asks_of(of, out);
            asks_of(at, out);
        }
        Exp::Call(_, name, args) => {
            out.insert(name);
            args.iter().for_each(|one| asks_of(one, out));
        }
        Exp::Apply(of, args) => {
            asks_of(of, out);
            args.iter().for_each(|one| asks_of(one, out));
        }
        Exp::Find(_, of, cond) => {
            asks_of(of, out);
            asks_if(cond, out);
        }
        Exp::Closure(_, closure) => closure.steps.iter().for_each(|step| asks_in(step, out)),
    }
}

fn asks_if(cond: &Cond, out: &mut BTreeSet<Name>) {
    match cond {
        Cond::Is(a, b) | Cond::Compare(a, b) | Cond::Contains(a, b) => {
            asks_of(a, out);
            asks_of(b, out);
        }
        Cond::OneOf(a, all) => {
            asks_of(a, out);
            all.iter().for_each(|one| asks_of(one, out));
        }
        Cond::IsA(of, _) | Cond::Present(of) | Cond::HasField(of, _) | Cond::HasSlot(of, _) => {
            asks_of(of, out)
        }
        Cond::Not(of) => asks_if(of, out),
        Cond::And(all) | Cond::Or(all) => all.iter().for_each(|one| asks_if(one, out)),
        Cond::Element(_, all, of) => {
            asks_of(all, out);
            asks_if(of, out);
        }
        Cond::Pred(_, args) | Cond::Unknown(args) => args.iter().for_each(|one| asks_of(one, out)),
    }
}

/// A parameter: its name, and whether it needs an argument.
pub fn param(code: &Code) -> (Name, Mode) {
    let Code::Fields(fields) = code else { return ("", Mode::Required) };
    let of = |name: &str| fields.iter().find(|(own, _)| *own == name).map(|(_, code)| code);
    let mode = match of("mode").map(|code| apply(code).0) {
        Some(".optional") => Mode::Optional,
        Some(".rest") => Mode::Rest,
        _ => Mode::Required,
    };
    (of("name").map_or("", named), mode)
}

/// The aliases that some code reads.
fn aliases(code: &Code, out: &mut BTreeSet<Name>) {
    match code {
        Code::Apply(head, parts) if head == ".var" => out.extend(parts.first().map(named)),
        Code::Apply(_, parts) | Code::List(parts) => parts.iter().for_each(|part| aliases(part, out)),
        Code::Fields(fields) => fields.iter().for_each(|(_, part)| aliases(part, out)),
        Code::Atom(_) => {}
    }
}

/// Whether some of these atoms stand in some code.
fn has(code: &Code, atoms: &[&str]) -> bool {
    match code {
        Code::Atom(text) => atoms.contains(&text.as_str()),
        Code::Apply(_, parts) | Code::List(parts) => parts.iter().any(|part| has(part, atoms)),
        Code::Fields(fields) => fields.iter().any(|(_, part)| has(part, atoms)),
    }
}
