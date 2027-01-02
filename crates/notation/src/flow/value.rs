//! What a value can be: its kinds, and for some of them which one it is.

use std::sync::Arc;

/// A name of the texts, interned (`crate::term::head`).
pub type Name = &'static str;

/// Nothing is known of it.
pub const ANY: u32 = 1;
pub const UNDEFINED: u32 = 1 << 1;
pub const NULL: u32 = 1 << 2;
pub const TRUE: u32 = 1 << 3;
pub const FALSE: u32 = 1 << 4;
pub const STRING: u32 = 1 << 5;
pub const SYMBOL: u32 = 1 << 6;
pub const NUMBER: u32 = 1 << 7;
pub const BIGINT: u32 = 1 << 8;
/// A mathematical value.
pub const MATH: u32 = 1 << 9;
/// Source text, which a byte sequence is too.
pub const TEXT: u32 = 1 << 10;
pub const ENUM: u32 = 1 << 11;
pub const LIST: u32 = 1 << 12;
pub const RECORD: u32 = 1 << 13;
pub const OBJECT: u32 = 1 << 14;
/// An Abstract Closure or an algorithm.
pub const CLOSURE: u32 = 1 << 15;
/// No value: an optional parameter that is not present, or an alias without one on some way.
pub const ABSENT: u32 = 1 << 16;
/// An abrupt completion.
pub const ABRUPT: u32 = 1 << 17;
/// A Parse Node, a CharSet, an own property.
pub const OTHER: u32 = 1 << 18;
/// A Completion Record of either kind, in what `Value::kinds` gives.
pub const COMPLETION: u32 = 1 << 19;
/// Nothing is known of it because something that it comes from is not written yet: an operation without steps, a slot that another text has to give.
pub const WAITS: u32 = 1 << 20;

pub const BOOLEAN: u32 = TRUE | FALSE;
pub const LANGUAGE: u32 = UNDEFINED | NULL | BOOLEAN | STRING | SYMBOL | NUMBER | BIGINT | OBJECT;

/// One that is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ref {
    Enum(Name),
    Text(Name),
    /// A small mathematical value.
    Int(u32),
    /// A List or a Record, by its number in the store.
    List(u32),
    Record(u32),
    /// A Record of a struct that the texts say the fields of.
    Struct(Name),
    /// An object that implements an interface.
    Object(Name),
    /// The Record of an interface.
    Interface(Name),
    Closure(u32),
    Algorithm(Name),
}

impl Ref {
    pub fn is_a_record(self) -> bool {
        self.kind() == RECORD
    }

    fn kind(self) -> u32 {
        match self {
            Ref::Enum(_) => ENUM,
            Ref::Text(_) => STRING,
            Ref::Int(_) => MATH,
            Ref::List(_) => LIST,
            Ref::Record(_) | Ref::Struct(_) | Ref::Interface(_) => RECORD,
            Ref::Object(_) => OBJECT,
            Ref::Closure(_) | Ref::Algorithm(_) => CLOSURE,
        }
    }
}

/// How many Strings, and how many enums, are told apart. With more it can be any of them.
const MOST_TEXTS: usize = 40;
const MOST_ENUMS: usize = 80;
/// The same for what is in the store.
const MOST_PLACES: usize = 60;

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Value {
    pub bits: u32,
    /// In order.
    pub refs: Vec<Ref>,
    /// What a normal completion can have in it.
    pub inner: Option<Arc<Value>>,
}

impl Value {
    pub fn of(bits: u32) -> Value {
        Value { bits, refs: vec![], inner: None }
    }

    pub fn any() -> Value {
        Value::of(ANY)
    }

    pub fn waits() -> Value {
        Value::of(ANY | WAITS)
    }

    pub fn one(one: Ref) -> Value {
        Value { bits: 0, refs: vec![one], inner: None }
    }

    /// A normal completion with this in it, and an abrupt one as it is: “the returned value is first passed to NormalCompletion” (ECMA-262 §5.2.4.4).
    pub fn completed(&self) -> Value {
        if self.is_any() {
            return Value {
                bits: ABRUPT | self.bits & WAITS,
                refs: vec![],
                inner: Some(Arc::new(self.clone())),
            };
        }
        let plain = self.without(COMPLETION);
        let mut out = self.only(COMPLETION);
        if !plain.is_none() {
            out.join(&Value { bits: 0, refs: vec![], inner: Some(Arc::new(plain)) });
        }
        out
    }

    /// Nothing ever comes there.
    pub fn is_none(&self) -> bool {
        self.bits & !WAITS == 0 && self.refs.is_empty() && self.inner.is_none()
    }

    pub fn is_any(&self) -> bool {
        self.bits & ANY != 0
    }

    /// Whether it comes from something that is not written yet.
    pub fn is_waiting(&self) -> bool {
        self.bits & WAITS != 0
    }

    pub fn kinds(&self) -> u32 {
        let refs = self.refs.iter().fold(0, |all, one| all | one.kind());
        let completion = if self.inner.is_some() || self.bits & ABRUPT != 0 { COMPLETION } else { 0 };
        self.bits & !(ABRUPT | WAITS) | refs | completion
    }

    /// Whether it can be of one of these kinds.
    pub fn can_be(&self, kinds: u32) -> bool {
        self.kinds() & (kinds | ANY) != 0
    }

    /// What of it is of these kinds.
    pub fn only(&self, kinds: u32) -> Value {
        let refs = self.refs.iter().filter(|one| one.kind() & kinds != 0).copied().collect();
        let own = if self.is_any() { kinds & !COMPLETION } else { self.bits & kinds };
        let own = own | self.bits & WAITS;
        let mut out = Value { bits: own, refs, inner: None };
        if kinds & COMPLETION != 0 {
            match self.is_any() {
                true => {
                    out.bits |= ABRUPT;
                    out.inner = Some(Arc::new(Value::any()));
                }
                false => {
                    out.bits |= self.bits & ABRUPT;
                    out.inner = self.inner.clone();
                }
            }
        }
        out.shorten();
        out
    }

    /// What of it is of none of these kinds.
    pub fn without(&self, kinds: u32) -> Value {
        if self.is_any() {
            return self.clone();
        }
        let refs = self.refs.iter().filter(|one| one.kind() & kinds == 0).copied().collect();
        let mut out = Value { bits: self.bits & !kinds, refs, inner: self.inner.clone() };
        if kinds & COMPLETION != 0 {
            out.bits &= !ABRUPT;
            out.inner = None;
        }
        out
    }

    /// The only constant that it can be.
    pub fn constant(&self) -> Option<Value> {
        let is_bit = matches!(self.bits, UNDEFINED | NULL | TRUE | FALSE) && self.refs.is_empty();
        let is_ref = self.bits == 0 && matches!(self.refs.as_slice(), [Ref::Enum(_) | Ref::Text(_)]);
        (self.inner.is_none() && (is_bit || is_ref)).then(|| self.clone())
    }

    /// Together with another one; whether that brings something new.
    pub fn join(&mut self, other: &Value) -> bool {
        if other.is_none() || self == other {
            return false;
        }
        let before = self.clone();
        self.bits |= other.bits;
        for one in &other.refs {
            if let Err(at) = self.refs.binary_search(one) {
                self.refs.insert(at, *one);
            }
        }
        match (&mut self.inner, &other.inner) {
            (own @ None, inner) => own.clone_from(inner),
            (Some(own), Some(inner)) if !Arc::ptr_eq(own, inner) => {
                let mut all = (**own).clone();
                if all.join(inner) {
                    *own = Arc::new(all);
                }
            }
            _ => {}
        }
        self.shorten();
        *self != before
    }

    /// Whether it is the same together with another one.
    pub fn has(&self, other: &Value) -> bool {
        other.is_none() || self.has_all(other) || !self.clone().join(other)
    }

    /// Whether all that another one is made of is there, one by one.
    fn has_all(&self, other: &Value) -> bool {
        self.bits & other.bits == other.bits
            && other.refs.iter().all(|one| self.refs.binary_search(one).is_ok())
            && match (&self.inner, &other.inner) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(own), Some(inner)) => Arc::ptr_eq(own, inner) || own.has_all(inner),
            }
    }

    pub fn with(mut self, other: &Value) -> Value {
        self.join(other);
        self
    }

    fn shorten(&mut self) {
        if self.is_any() {
            *self = Value { bits: ANY | self.bits & (ABSENT | WAITS), refs: vec![], inner: None };
            return;
        }
        for (kind, most, is_one) in [
            (STRING, MOST_TEXTS, (|one: &Ref| matches!(one, Ref::Text(_))) as fn(&Ref) -> bool),
            (ENUM, MOST_ENUMS, |one| matches!(one, Ref::Enum(_))),
            (MATH, 2, |one| matches!(one, Ref::Int(_))),
        ] {
            let known = self.refs.iter().filter(|one| is_one(one)).count();
            if known > most || known > 0 && self.bits & kind != 0 {
                self.refs.retain(|one| !is_one(one));
                self.bits |= kind;
            }
        }
        for kind in [LIST, RECORD, OBJECT, CLOSURE] {
            let known = self.refs.iter().filter(|one| one.kind() == kind).count();
            if known > MOST_PLACES || known > 0 && self.bits & kind != 0 {
                self.refs.retain(|one| one.kind() != kind);
                self.bits |= kind;
            }
        }
    }
}

/// The kinds in words, for a message.
pub fn in_words(value: &Value) -> String {
    const WORDS: &[(u32, &str)] = &[
        (UNDEFINED, "undefined"),
        (NULL, "null"),
        (BOOLEAN, "a Boolean"),
        (STRING, "a String"),
        (SYMBOL, "a Symbol"),
        (NUMBER, "a Number"),
        (BIGINT, "a BigInt"),
        (MATH, "a mathematical value"),
        (TEXT, "a byte sequence or source text"),
        (ENUM, "an enum"),
        (LIST, "a List"),
        (RECORD, "a Record"),
        (OBJECT, "an object"),
        (CLOSURE, "an algorithm"),
        (ABSENT, "not present"),
        (OTHER, "a Parse Node"),
        (COMPLETION, "a Completion Record"),
    ];
    let mut out: Vec<String> = Vec::new();
    let named: u32 = value.refs.iter().fold(0, |all, one| match one {
        Ref::Enum(_) | Ref::Text(_) | Ref::Object(_) | Ref::Struct(_) | Ref::Interface(_) => all | one.kind(),
        _ => all,
    });
    let kinds = value.kinds();
    for one in &value.refs {
        out.extend(match one {
            Ref::Enum(name) => Some(format!("~{name}~")),
            Ref::Text(text) => Some(format!("{text:?}")),
            Ref::Object(name) => Some(format!("an object that implements {name}")),
            Ref::Struct(name) => Some(format!("a Record of {name:?}")),
            Ref::Interface(name) => Some(format!("the interface {name}")),
            _ => None,
        });
    }
    for (kind, word) in WORDS {
        if kinds & kind != 0 && (named & kind == 0 || value.bits & kind != 0) {
            out.push(word.to_string());
        }
    }
    out.dedup();
    if out.len() > 6 {
        let more = out.len() - 5;
        out.truncate(5);
        out.push(format!("{more} others"));
    }
    out.join(" or ")
}
