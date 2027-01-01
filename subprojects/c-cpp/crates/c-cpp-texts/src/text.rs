//! What the readers of both texts make of them (spec 072 FR2): clauses with their blocks, each of which knows its paragraph, its list and what it is.

use std::collections::BTreeMap;
use std::fmt;

/// How letters look, which says what they are.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Look {
    /// Letters of a typewriter: what a program has.
    pub is_code: bool,
    pub is_italic: bool,
    pub is_bold: bool,
    /// The name of a rule of the grammar.
    pub is_rule: bool,
    pub is_formula: bool,
    /// Above its line, 1, or below it, -1.
    pub script: i8,
}

impl Look {
    pub const CODE: Look = Look { is_code: true, ..Look::PLAIN };
    pub const PLAIN: Look = Look {
        is_code: false,
        is_italic: false,
        is_bold: false,
        is_rule: false,
        is_formula: false,
        script: 0,
    };
}

/// A part of a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Words(String, Look),
    /// A clause by its label, which shows its number.
    Clause(String),
    Table(String),
    Figure(String),
    /// The mark of a footnote.
    Footnote(u32),
}

/// What stands beside the text that asks for something.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Beside {
    Note(u32),
    Example(u32),
    Footnote(u32),
    /// Where the text says more about what it has said.
    References,
}

impl fmt::Display for Beside {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Beside::Note(n) => write!(f, "note {n}"),
            Beside::Example(n) => write!(f, "example {n}"),
            Beside::Footnote(n) => write!(f, "footnote {n}"),
            Beside::References => write!(f, "references"),
        }
    }
}

/// A sign of a rule of the grammar.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Symbol {
    /// What stands for itself.
    Terminal(String),
    Rule(String),
    Optional(Box<Symbol>),
    /// What the text says in words.
    Words(String),
}

/// A rule of the grammar with what it can be.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    /// Whether the text says `one of`, so that each sign by itself is one.
    pub is_one_of: bool,
    /// The clause that it stands in, where a list of all rules names that in front of it.
    pub place: String,
    pub ways: Vec<Vec<Symbol>>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Table {
    pub label: String,
    pub title: Vec<Piece>,
    /// Its heads and its rows, each by its cells.
    pub heads: Vec<Vec<Vec<Piece>>>,
    pub rows: Vec<Vec<Vec<Piece>>>,
    /// All of it in the order of its page, where it stands among the paragraphs of the text and was read there.
    pub shown: Vec<Piece>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum What {
    Words(Vec<Piece>),
    /// Code that is a part of what the text says, or of an example.
    Code(Vec<Piece>),
    /// The declarations that the elements below them are about.
    Declaration(Vec<Piece>),
    Grammar(Vec<Rule>),
    /// Forms that are written as rules are, and are none.
    Forms(Vec<Piece>),
    Table(Table),
    Formula(Vec<Piece>),
    Figure(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// The number of its paragraph; 0 in front of the first one of its clause.
    pub paragraph: u32,
    /// How many paragraphs without a number in the draft stand between that one and this: `3a` is the first one behind `3`.
    pub extra: u32,
    /// Whether a paragraph can begin with it: it begins at the margin, and is no part of a list.
    pub begins: bool,
    /// The places in its lists, from the outermost one on; none outside of a list.
    pub item: Vec<u32>,
    /// How the last of these lists marks its items: with a dash or a dot, with their numbers, `(` or `.`, or with nothing where they have names.
    pub mark: &'static str,
    pub beside: Option<Beside>,
    /// What a page shows in front of its words for what it is: a dash, `(3)`, `note 1`.
    pub front: String,
    /// The element of a function of the library that it says something of: `Effects`.
    pub element: Option<String>,
    /// The declaration above it that it is about, by its place among the blocks of its clause.
    pub of: Option<usize>,
    pub what: What,
    /// A formula in the order of its page, where its source says how its parts stand.
    pub shown: Vec<Piece>,
    /// Where it begins in its source: a line of a file, or a page.
    pub at: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Clause {
    /// Its label in C++, and in C its number.
    pub label: String,
    pub number: String,
    /// 0 for a clause or an annex.
    pub depth: usize,
    pub title: Vec<Piece>,
    pub is_informative: bool,
    /// Whether it defines a term.
    pub is_term: bool,
    /// The file that it is in, or nothing where the text is one.
    pub file: String,
    pub at: usize,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Debug, Default)]
pub struct Text {
    pub clauses: Vec<Clause>,
    /// The number of each table by its label.
    pub tables: BTreeMap<String, String>,
    pub figures: BTreeMap<String, String>,
    /// The clause of each place in a text that has a label of its own.
    pub anchors: BTreeMap<String, String>,
}

/// The words of a line, with the numbers that references stand for where `numbers` has them, and without what its letters look like.
pub fn plain(line: &[Piece], numbers: &impl Fn(&Piece) -> String) -> String {
    let mut out = String::new();
    for piece in line {
        match piece {
            Piece::Words(words, _) => out += words,
            other => out += &numbers(other),
        }
    }
    out
}

/// A reference by its label.
pub fn by_label(piece: &Piece) -> String {
    match piece {
        Piece::Words(words, _) => words.clone(),
        Piece::Clause(label) => format!("[{label}]"),
        Piece::Table(label) => format!("Table [{label}]"),
        Piece::Figure(label) => format!("Figure [{label}]"),
        Piece::Footnote(number) => format!("^{number}"),
    }
}

/// The same with marks for how letters look: `code`, *rule*, _italic_, and `_{…}` and `^{…}` for what is small.
pub fn marked(line: &[Piece]) -> String {
    let mut out = String::new();
    for piece in line {
        let Piece::Words(words, look) = piece else {
            out += &by_label(piece);
            continue;
        };
        let inside = words.trim();
        if inside.is_empty() {
            out += words;
            continue;
        }
        let (front, back) = match () {
            () if look.script < 0 => ("_{", "}"),
            () if look.script > 0 => ("^{", "}"),
            () if look.is_rule => ("*", "*"),
            () if look.is_code => ("`", "`"),
            () if look.is_formula => ("", ""),
            () if look.is_italic => ("_", "_"),
            () => ("", ""),
        };
        let start = words.len() - words.trim_start().len();
        out += &words[..start];
        out += &format!("{front}{inside}{back}");
        out += &words[start + inside.len()..];
    }
    out
}

/// Put words at the end of a line, in the same piece where they look the same.
pub fn push(line: &mut Vec<Piece>, words: &str, look: Look) {
    if words.is_empty() {
        return;
    }
    // White space looks like nothing, and is there once.
    if words.chars().all(char::is_whitespace) && !words.contains('\n') {
        match line.last_mut() {
            Some(Piece::Words(own, last)) => {
                if !own.ends_with(char::is_whitespace) || last.is_code && look.is_code {
                    own.push_str(words);
                }
            }
            Some(_) => line.push(Piece::Words(words.to_string(), Look::PLAIN)),
            None => {}
        }
        return;
    }
    match line.last_mut() {
        Some(Piece::Words(own, last)) if *last == look => own.push_str(words),
        _ => line.push(Piece::Words(words.to_string(), look)),
    }
}

/// A line without white space at its ends.
pub fn trimmed(mut line: Vec<Piece>) -> Vec<Piece> {
    while let Some(Piece::Words(words, _)) = line.last_mut() {
        let length = words.trim_end().len();
        words.truncate(length);
        if length > 0 {
            break;
        }
        line.pop();
    }
    while let Some(Piece::Words(words, _)) = line.first_mut() {
        *words = words.trim_start().to_string();
        if !words.is_empty() {
            break;
        }
        line.remove(0);
    }
    line
}

/// Everything that a symbol shows.
pub fn of_symbol(symbol: &Symbol) -> String {
    match symbol {
        Symbol::Terminal(text) | Symbol::Rule(text) | Symbol::Words(text) => text.clone(),
        Symbol::Optional(inner) => format!("{} opt", of_symbol(inner)),
    }
}

impl Block {
    /// Where it is in its clause: `p3`, `p3a` for one behind it that the draft has not, `p3.2` in a list, `p3 note 1`.
    pub fn place(&self) -> String {
        let letter = self.extra.checked_sub(1).and_then(|at| char::from_u32(u32::from('a') + at));
        let mut place = format!("p{}{}", self.paragraph, letter.map(String::from).unwrap_or_default());
        self.item.iter().for_each(|item| place += &format!(".{item}"));
        if let Some(beside) = self.beside {
            place += &format!(" {beside}");
        }
        place
    }
}
