//! Sentences that say what a process does, read as clauses. The words of these texts are regular: hundreds of sentences give a variable a
//! value in the same few ways, and an `If` has its `Otherwise` behind it. A clause keeps every sign of its sentence, those too that say
//! nothing about what is done, so that it gives the sentence back; what it means is in `processes`.
//!
//! What is not read here is said by hand, by its place, or named as a remark for people (`readings`).

mod clauses;
pub mod cursor;
mod definitions;
pub mod forms;
pub mod phrases;
mod starts;

pub use clauses::{condition, sentences};
pub use definitions::{Body, Definition, Probabilities, definition, made, probabilities};

use anyhow::Result;

use crate::signs::{Form, Piece, Sign};
use crate::tree::Expr;

/// Signs that are kept as they are.
pub type Words = Vec<String>;

/// The numbers that a variable goes through: `for i = 0..n-1`, or in words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Range {
    pub words: Words,
    pub name: String,
    /// Nothing where the next one has the same numbers, `x, y = 0..3`.
    pub how: Words,
    pub from: Expr,
    /// Nothing when it is one number.
    pub to: Option<(Words, Expr)>,
}

/// What a sentence speaks of: `The variables x and y (…)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Subject {
    pub names: Vec<(Words, Expr)>,
    pub ranges: Vec<Range>,
    pub aside: Words,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Is(Expr),
    /// `a copy of x`
    Copy(Words, Expr),
    /// `a reference to x`: what is written to the one is written to the other.
    Reference(Words, Expr),
}

/// A comparison: the words, the mark that they mean, and what is compared with. Of several, one has to hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Test {
    pub words: Words,
    pub mark: &'static str,
    pub with: Vec<(Words, Expr)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    /// An expression that is one by itself, and `is true` behind it.
    Holds(Expr, Words),
    /// `a is greater than b and less than c`
    Compare(Expr, Vec<Test>),
    /// `a and b are both less than c`
    Both(Vec<(Words, Expr)>, Test),
    /// `all of the following are true`: they are the items of a list. Or one of them has to be so.
    All(Words),
    Any(Words),
    /// Whether something was given a value in this frame.
    Written(Expr, Words, bool),
    /// `all samples p[ x ], with x = 0..3, are marked as available`: whether something is there at all, or nothing, at each of these places, or at one of them.
    There {
        words: Words,
        places: Vec<(Expr, Vec<Range>)>,
        is_all: bool,
        is: bool,
    },
    /// Several, each with the words before it.
    Several(Vec<(Words, Condition)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub words: Words,
    /// `x equal to`
    pub name: Option<(String, Words)>,
    pub value: Expr,
}

/// Where the outputs of a process go.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receives {
    pub words: Words,
    /// The output that is meant, when the words name one.
    pub name: Option<String>,
    pub how: Words,
    pub to: Vec<(Words, Expr)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invoke {
    /// Up to the section.
    pub words: Words,
    pub section: String,
    pub how: Words,
    pub inputs: Vec<Input>,
    pub after: Words,
    pub outputs: Option<Receives>,
    pub ranges: Vec<Range>,
    pub aside: Words,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Clause {
    /// `If c, …`, `Otherwise, if c, …`, `Otherwise, …`
    If {
        words: Words,
        is_other: bool,
        condition: Option<Condition>,
        then: Words,
        body: Box<Clause>,
    },
    /// `While c the following applies:` What stands under it is done as long as that holds.
    While {
        words: Words,
        condition: Condition,
        then: Words,
    },
    /// `For i = 0..n, …`
    For {
        ranges: Vec<Range>,
        then: Words,
        body: Box<Clause>,
    },
    /// `x is set equal to v`
    Set {
        words: Words,
        to: Subject,
        how: Words,
        value: Value,
        ranges: Vec<Range>,
        aside: Words,
    },
    /// `x is increased by v`
    Add {
        to: Subject,
        how: Words,
        value: Expr,
        ranges: Vec<Range>,
        aside: Words,
    },
    Invoke(Box<Invoke>),
    /// The same in any wording: by its section, with the variables that stand before `as the input` and those behind that.
    Start(Box<Start>),
    /// One of several processes, by the sections of the first and of the last one: which one says a table by their titles.
    OneOf {
        words: Words,
        from: String,
        to: String,
    },
    /// `invoke B( a ) and B( b )`
    Call {
        words: Words,
        calls: Vec<(Words, Expr)>,
        how: Words,
        ranges: Vec<Range>,
        aside: Words,
    },
    /// The process ends, and gives this back.
    Return {
        words: Words,
        value: Option<Expr>,
        aside: Words,
    },
    /// What stands before steps, before a piece or before a table, with the numbers for which that is done.
    Head {
        words: Words,
        ranges: Vec<Range>,
        after: Words,
    },
    /// Steps that are done again, by the numbers of the first and of the last one.
    Repeat {
        words: Words,
        from: usize,
        between: Words,
        to: usize,
        after: Words,
    },
    /// `The contents of a and b are exchanged`
    Exchange {
        words: Words,
        a: Expr,
        between: Words,
        b: Expr,
        how: Words,
    },
    /// What streams have to keep to.
    Require {
        words: Words,
        condition: Condition,
    },
    Nothing(Words),
    /// `a is marked as not available`: nothing is there any more. The other way round it only says what a value makes true.
    Mark {
        words: Words,
        places: Vec<(Expr, Vec<Range>)>,
        is: bool,
    },
    /// A remark for the reader.
    Remark(Words),
    Several(Vec<(Words, Clause)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sentence {
    pub clause: Clause,
    /// What ends it.
    pub end: Words,
}

/// A process by its section, with what it is given and where its outputs go, each by its name or in their order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Start {
    /// All of its signs.
    pub words: Words,
    pub section: String,
    pub inputs: Vec<(Option<String>, Expr)>,
    pub outputs: Vec<Expr>,
    pub ranges: Vec<Range>,
    /// Arrays that are written out where it is started: a place, what stands there, and for which numbers.
    pub written: Vec<(Expr, Expr, Vec<Range>)>,
}

/// What has no mark of its own: a multiple of something.
pub const MULTIPLE: &str = "multiple";

/// A paragraph with its signs.
#[derive(Clone, Debug)]
pub struct Paragraph {
    /// The mark of an item of a list: `*`, `2.`, `a.`
    pub mark: Option<String>,
    pub piece: Piece,
}

impl Paragraph {
    pub fn cut(source: &str, line: usize) -> Result<Paragraph> {
        let start = source.trim_start();
        let mark = crate::markdown::mark(start).map(|(mark, _)| mark.to_string());
        Ok(Paragraph { mark, piece: Piece::cut(source, Form::Words, line)? })
    }

    /// The signs without the mark.
    pub fn signs(&self) -> &[Sign] {
        let count = self.mark.as_ref().map_or(0, |mark| if mark.ends_with('.') { 2 } else { 1 });
        &self.piece.signs[count..]
    }
}

impl Condition {
    /// Whether its last part is a list that stands below: `a is equal to 1 and any of the following conditions are true`.
    pub fn is_listed(&self) -> bool {
        match self {
            Condition::All(_) | Condition::Any(_) => true,
            Condition::Several(all) => all.last().is_some_and(|(_, own)| own.is_listed()),
            _ => false,
        }
    }
}

impl Clause {
    /// Whether it does something by itself: a head only says when something is done that stands below.
    pub fn does(&self) -> bool {
        match self {
            Clause::Nothing(_) | Clause::Remark(_) | Clause::Head { .. } | Clause::Require { .. } => false,
            Clause::If { body, .. } | Clause::For { body, .. } => body.does(),
            Clause::Several(all) => all.iter().any(|(_, own)| own.does()),
            _ => true,
        }
    }

    /// Whether what stands under it is done in some cases only.
    pub fn has_case(&self) -> bool {
        match self {
            Clause::If { .. } | Clause::While { .. } => true,
            Clause::For { body, .. } => body.has_case(),
            Clause::Several(all) => all.iter().any(|(_, own)| own.has_case()),
            _ => false,
        }
    }

    /// Whether steps follow.
    pub fn is_head(&self) -> bool {
        match self {
            Clause::If { condition: Some(own), .. } if own.is_listed() => true,
            Clause::Head { .. } | Clause::While { .. } => true,
            Clause::If { body, .. } | Clause::For { body, .. } => body.is_head(),
            Clause::Several(all) => all.last().is_some_and(|(_, own)| own.is_head()),
            _ => false,
        }
    }
}

// How each gives its signs again.

fn put(out: &mut Words, words: &Words) {
    out.extend(words.iter().cloned());
}

fn put_all(out: &mut Words, all: &[(Words, Expr)]) {
    for (words, own) in all {
        put(out, words);
        own.signs(out);
    }
}

fn put_ranges(out: &mut Words, all: &[Range]) {
    for own in all {
        if own.how.is_empty() {
            put(out, &own.words);
            out.push(own.name.clone());
            continue;
        }
        put(out, &own.words);
        out.push(own.name.clone());
        put(out, &own.how);
        own.from.signs(out);
        if let Some((until, to)) = &own.to {
            put(out, until);
            to.signs(out);
        }
    }
}

impl Subject {
    fn signs(&self, out: &mut Words) {
        put_all(out, &self.names);
        put_ranges(out, &self.ranges);
        put(out, &self.aside);
    }
}

impl Condition {
    fn signs(&self, out: &mut Words) {
        match self {
            Condition::Holds(own, words) | Condition::Written(own, words, _) => {
                own.signs(out);
                put(out, words);
            }
            Condition::Compare(left, tests) => {
                left.signs(out);
                for test in tests {
                    put(out, &test.words);
                    put_all(out, &test.with);
                }
            }
            Condition::Several(all) => {
                for (words, own) in all {
                    put(out, words);
                    own.signs(out);
                }
            }
            Condition::Both(all, test) => {
                put_all(out, all);
                put(out, &test.words);
                put_all(out, &test.with);
            }
            Condition::All(words) | Condition::Any(words) | Condition::There { words, .. } => put(out, words),
        }
    }
}

impl Clause {
    fn signs(&self, out: &mut Words) {
        match self {
            Clause::If { words, condition, then, body, .. } => {
                put(out, words);
                condition.iter().for_each(|own| own.signs(out));
                put(out, then);
                body.signs(out);
            }
            Clause::While { words, condition, then } => {
                put(out, words);
                condition.signs(out);
                put(out, then);
            }
            Clause::For { ranges, then, body } => {
                put_ranges(out, ranges);
                put(out, then);
                body.signs(out);
            }
            Clause::Set { words, to, how, value, ranges, aside } => {
                put(out, words);
                to.signs(out);
                put(out, how);
                match value {
                    Value::Is(own) => own.signs(out),
                    Value::Copy(words, own) | Value::Reference(words, own) => {
                        put(out, words);
                        own.signs(out);
                    }
                }
                put_ranges(out, ranges);
                put(out, aside);
            }
            Clause::Add { to, how, value, ranges, aside } => {
                to.signs(out);
                put(out, how);
                value.signs(out);
                put_ranges(out, ranges);
                put(out, aside);
            }
            Clause::Invoke(own) => own.signs(out),
            Clause::Start(own) => put(out, &own.words),
            Clause::Mark { words, .. } | Clause::OneOf { words, .. } => put(out, words),
            Clause::Call { words, calls, how, ranges, aside } => {
                put(out, words);
                put_all(out, calls);
                put(out, how);
                put_ranges(out, ranges);
                put(out, aside);
            }
            Clause::Return { words, value, aside } => {
                put(out, words);
                value.iter().for_each(|own| own.signs(out));
                put(out, aside);
            }
            Clause::Head { words, ranges, after } => {
                put(out, words);
                put_ranges(out, ranges);
                put(out, after);
            }
            Clause::Repeat { words, from, between, to, after } => {
                put(out, words);
                out.push(from.to_string());
                put(out, between);
                out.push(to.to_string());
                put(out, after);
            }
            Clause::Exchange { words, a, between, b, how } => {
                put(out, words);
                a.signs(out);
                put(out, between);
                b.signs(out);
                put(out, how);
            }
            Clause::Require { words, condition } => {
                put(out, words);
                condition.signs(out);
            }
            Clause::Nothing(words) | Clause::Remark(words) => put(out, words),
            Clause::Several(all) => {
                for (words, own) in all {
                    put(out, words);
                    own.signs(out);
                }
            }
        }
    }
}

impl Invoke {
    fn signs(&self, out: &mut Words) {
        put(out, &self.words);
        put(out, &self.how);
        for own in &self.inputs {
            put(out, &own.words);
            if let Some((name, words)) = &own.name {
                out.push(name.clone());
                put(out, words);
            }
            own.value.signs(out);
        }
        put(out, &self.after);
        if let Some(own) = &self.outputs {
            put(out, &own.words);
            out.extend(own.name.clone());
            put(out, &own.how);
            put_all(out, &own.to);
        }
        put_ranges(out, &self.ranges);
        put(out, &self.aside);
    }
}

impl Sentence {
    fn signs(&self, out: &mut Words) {
        self.clause.signs(out);
        put(out, &self.end);
    }

    /// How many signs it has.
    pub fn count(&self) -> usize {
        let mut out = Words::new();
        self.signs(&mut out);
        out.len()
    }
}
