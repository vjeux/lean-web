//! The phrasebook: which words the standard uses for each construct of the notation.
//!
//! A phrasebook is a text file (`phrasebook/ecma262.txt`). A section names a category; an entry is a
//! pattern in the notation and, under it, one or more templates in the standard's markup:
//!
//! ```text
//! [expr]
//! #listLength($xs)
//!   the number of elements in $xs
//!   the number of elements of $xs {of}
//! ```
//!
//! The first template is the usual wording. The others have a label, and the layout of a clause says
//! where one of them is used. A pattern can have several entries; earlier ones are tried first.
//!
//! In a template, `$x` stands for the words of what the pattern calls `$x`. `$x:sum` asks for a
//! narrower category, and `$xs{,}`, `$xs{,and}`, `$xs{,or}` join a list with commas, with “and” and
//! with “or”. Inside a mark (`_$x_`, `[[$f]]`) it is a name.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::OnceLock;

use anyhow::{Context, Result, bail, ensure};
use notation::prose::{self, Kind, Mark, Token};

use crate::file::{self, Clause, Header, Item};
use crate::lean;
use crate::once::can_repeat;
use crate::parse;
use crate::term::Term;

/// What kind of thing a place in a term holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Name,
    Expr,
    Cond,
    Type,
    Step,
    /// An early error rule.
    Rule,
    Field,
    Param,
    /// A row of a table.
    Entry,
    /// A list of things of one kind.
    Names,
    Exprs,
    Conds,
    Types,
    Steps,
    Fields,
    Params,
    Entries,
}

/// The arguments of each constructor.
pub fn signature(head: &str) -> Option<&'static [Sort]> {
    use Sort::{
        Cond, Conds, Entries, Expr, Exprs, Fields, Name, Names, Params, Rule, Step, Steps, Type, Types,
    };
    Some(match head {
        "var" | "math" | "number" | "bigint" | "string" | "enum" | "intrinsic" | "text" | "fieldname"
        | "symbol" | "terminal" | "algorithm" | "alternative" | "thisnode" | "constant" => &[Name],
        "undefined" | "null" | "true" | "false" | "this" | "newtarget" | "node" => &[],
        "codeunit" | "codepoint" | "child" => &[Name, Name],
        "list" => &[Exprs],
        "listof" => &[Name],
        "record" => &[Name, Fields],
        "init" => &[Name, Expr],
        "field" => &[Expr, Name],
        "index" | "entry" => &[Expr, Expr],
        "lookup" => &[Entries, Expr],
        "call" | "prim" | "fact" => &[Name, Exprs],
        "method" | "internal" => &[Expr, Name, Exprs],
        "apply" => &[Expr, Exprs],
        "sdo" => &[Name, Expr, Exprs],
        "try" | "bang" => &[Expr],
        "closure" | "jobclosure" => &[Params, Names],
        // `steps(given x: perform F(x))`: a closure whose steps are on the line, with what it captures and its parameters.
        "inline" => &[Steps, Names, Params],
        "rest" => &[Params],
        "restfrom" | "stepsof" => &[Exprs],
        // `new request { [[URL]]: x }`: a struct with these items, and the others as they are initially.
        "new" => &[Name, Fields],
        "param" => &[Name, Name, Type],
        "is" | "contains" => &[Expr, Expr],
        "isoneof" => &[Expr, Exprs],
        "isa" => &[Expr, Type],
        "compare" => &[Name, Expr, Expr],
        "not" => &[Cond],
        "and" | "or" => &[Conds],
        "implies" => &[Cond, Cond],
        "present" => &[Expr],
        "hasfield" | "hasslot" | "hasmethod" => &[Expr, Name],
        "some" | "every" | "one" | "find" | "filter" => &[Name, Expr, Cond],
        "derives" => &[Expr, Names],
        "pred" => &[Name, Exprs],
        "teither" => &[Types],
        "tany" => &[],
        "tname" | "tnode" => &[Name],
        "tvalue" | "tamong" => &[Expr],
        "tlist" | "tnonempty" => &[Type],
        "tcompletion" => &[Name, Type],
        "trecord" => &[Fields],
        "tfield" => &[Name, Type],
        "tslot" => &[Name, Name],
        "texcept" => &[Type, Type],
        "tdefault" => &[Type, Expr],
        "tfrom" => &[Type, Name],
        "tinterval" | "tbelow" => &[Type, Expr, Expr],
        "tclosure" => &[Types, Type],
        "closurekind" => &[Name, Types, Type],
        "let" | "foreach" => &[Name, Expr],
        "foreachif" => &[Name, Expr, Cond],
        "foreachdo" => &[Name, Expr, Step],
        "bytype" => &[Expr, Expr],
        "case" => &[Name],
        "foreachpair" => &[Name, Name, Expr],
        "foreachtuple" => &[Names, Expr],
        "ifthrows" => &[Expr, Name],
        "catch" => &[Name, Name],
        "letorjump" => &[Name, Expr, Name, Name],
        "lets" => &[Names, Expr],
        "set" => &[Expr, Expr],
        "return" | "perform" => &[Expr],
        "assert" => &[Cond],
        "throw" | "note" | "claim" | "jumpto" => &[Name],
        "act" | "expand" => &[Name, Exprs],
        "steps" => &[Steps],
        "if" | "elseif" | "while" | "until" | "abortwhen" => &[Cond],
        "ifthen" | "elseifthen" | "ifgoeson" | "elseifgoeson" | "whiledo" => &[Cond, Step],
        "repeatwith" => &[Step],
        "foreachat" => &[Name, Expr, Name],
        "ifthenelse" => &[Cond, Step, Step],
        "else" | "repeat" | "anyorder" | "parts" | "break" | "continue" | "landing" => &[],
        "elsedo" | "goeson" | "earlier" => &[Step],
        "error" => &[Cond],
        "mustcover" => &[Expr, Name],
        "rulesof" => &[Name],
        "when" => &[Cond, Rule],
        _ => return None,
    })
}

/// The categories of phrases. A category takes the phrases of the ones after it in its row: where an
/// expression can stand, a product can; where a product must stand, a sum needs parentheses.
pub const ROWS: &[&[&str]] = &[
    &["expr", "sum", "product", "power", "prefix", "single", "atom"],
    &["cond", "either", "both", "test"],
    &["type", "onetype", "kind"],
    &["kinds"],
    &["bare"],
    &["types"],
    &["signature"],
    &["step"],
    &["line"],
    &["error"],
    &["value"],
    &["fact"],
    &["entry"],
    &["field"],
    &["fieldtype"],
    &["param"],
    &["argument"],
    &["prose"],
    // What a code point _c_ can be, “an ASCII digit or U+002E (.)”, as a condition; and what several are, “ASCII digits”, as a value.
    &["classes", "class"],
    &["plural"],
    &["record"],
    &["closure"],
    &["equation"],
    // What a cell of a table has beside values and calculations.
    &["cell"],
    // What something holds, by the sentence of a web standard about it: “A string, initially *"a"*.”
    &["holds"],
];

/// The category a place of this sort asks for when the template does not say.
fn usual(sort: Sort) -> &'static str {
    match sort {
        Sort::Name | Sort::Names => "name",
        Sort::Expr | Sort::Exprs => "expr",
        Sort::Cond | Sort::Conds => "cond",
        Sort::Type | Sort::Types => "type",
        Sort::Step | Sort::Steps => "step",
        Sort::Rule => "error",
        Sort::Field | Sort::Fields => "field",
        Sort::Param | Sort::Params => "param",
        Sort::Entry | Sort::Entries => "entry",
    }
}

/// How the items of a list are joined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Join {
    /// `a, b, c`
    Commas,
    /// `a`, `a and b`, `a, b, and c`
    And,
    /// `a`, `a or b`, `a, b, or c`
    Or,
    /// `a nor b nor c`
    Nor,
    /// `a, followed by b, followed by c`: the parts of a string, two at least.
    Followed,
    /// `a, and b, and c`
    EachAnd,
    /// `a, or b, or c`
    EachOr,
    /// One line each, after a mark of its own: `• a • b`. The lines are put together again when the
    /// text of a step is read or written (`layout.rs`).
    Bullets,
    /// `$xs{•and}` and `$xs{•or}`: points whose last but one ends with that word.
    BulletsAnd,
    BulletsOr,
    /// The rows of a table, one line each: `¶ a ¶ b`.
    Rows,
}

impl Join {
    /// What stands between item `i` and the next one of `n`.
    fn between(self, i: usize, n: usize) -> Vec<Token> {
        let word = match self {
            Join::Commas => return prose::tokens(","),
            Join::Bullets => return prose::tokens(" •"),
            Join::BulletsAnd if i + 2 == n => return prose::tokens("; and •"),
            Join::BulletsOr if i + 2 == n => return prose::tokens("; or •"),
            Join::BulletsAnd | Join::BulletsOr => return prose::tokens("; •"),
            Join::Rows => return prose::tokens(" ¶"),
            Join::Nor => return prose::tokens(" nor"),
            Join::Followed => return prose::tokens(", followed by"),
            Join::EachAnd => return prose::tokens(", and"),
            Join::EachOr => return prose::tokens(", or"),
            Join::And => " and",
            Join::Or => " or",
        };
        let text = match (n, i + 2 == n) {
            (2, _) => word.to_string(),
            (_, true) => format!(",{word}"),
            (_, false) => ",".to_string(),
        };
        prose::tokens(&text)
    }
}

/// One part of a template.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    /// Words that stand as they are.
    Fixed(Kind),
    /// Such a word where a link to a definition starts: `⟦append⟧(infra#set-append)`.
    Linked(Kind, String),
    /// A name inside a mark, or a plain word for the name of an algorithm.
    Name(Option<Mark>, String),
    /// The words of a part of the term, in a category; the first letter capital when `true`.
    Hole(String, String, bool),
    /// The words of a list's items, each in a category.
    Items(String, String, Join),
    /// The rest of the line, as it is.
    Rest(String),
    /// A number.
    Number(String),
    /// Words in capitals: the Unicode name of a character.
    Capitals(String),
    /// The name of a Record's schema, written in front of its fields.
    Schema(String),
    /// Words that name a schema or a kind of object.
    Title(String),
    /// `$x:words-of`: words as they stand, for a term that keeps them: “an empty list of promises” is `« » of "promises"`.
    WordsOf(String),
    /// `a` or `an`, by the first letter of what follows.
    Article,
}

impl Part {
    /// The place of the pattern that the part shows.
    fn place(&self) -> Option<&String> {
        match self {
            Part::Fixed(_) | Part::Linked(..) | Part::Article => None,
            Part::Name(_, name)
            | Part::Hole(name, ..)
            | Part::Items(name, ..)
            | Part::Rest(name)
            | Part::Number(name)
            | Part::Capitals(name)
            | Part::Schema(name)
            | Part::WordsOf(name)
            | Part::Title(name) => Some(name),
        }
    }
}

/// The category of a place for a flag: something whose words end with “flag”. “Set _x_'s dispatch flag” sets it to true (Infra §5.4), and
/// what else is set is set to something.
pub const FLAG: &str = "flag";

/// The category of a place for an operation in the imperative, whose value the phrase goes on with: “⟦Percent-encode⟧ _byte_ and append
/// the result to _output_” (URL §1.3).
pub const CALL: &str = "call";

/// The category of a place for the rows of a table, as a List of Lists: “the table below: ‖ Code point ‖ Bytes ‖ | U+E78D | 0xA6 0xD9 |”. The
/// headings are part of the phrase.
pub const TABLE: &str = "table";

/// Schemas that a Record value names differently from its type: `PropertyDescriptor { … }` is a
/// Property Descriptor.
const SCHEMAS: &[(&str, &str)] = &[("Property Descriptor", "PropertyDescriptor")];

/// The words of a schema in front of a Record's fields.
pub fn schema_words(schema: &str) -> &str {
    SCHEMAS.iter().find(|(name, _)| *name == schema).map_or(schema, |(_, words)| words)
}

/// The schema that words in front of a Record's fields name.
pub fn schema_named(words: &str) -> &str {
    SCHEMAS.iter().find(|(_, w)| *w == words).map_or(words, |(name, _)| name)
}

/// A part, and whether a space stands before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub part: Part,
    pub space: bool,
}

/// A pattern and one wording.
#[derive(Clone, Debug)]
pub struct Phrase {
    pub category: String,
    pub pattern: Term,
    pub template: Vec<Piece>,
    pub label: Option<String>,
    /// Whether the words are read back as the pattern. `{unread}` after a template says they are
    /// not, because they say it only where the reader can not see: `|X|` is mostly a child.
    pub read: bool,
    /// The line of the phrasebook, for messages.
    pub line: usize,
    /// Whether it comes from another standard's phrasebook, which this one goes on with.
    pub general: bool,
    /// The words as they stand there.
    pub text: String,
    /// The places that the pattern has more than once.
    pub twice: Vec<String>,
}

impl Phrase {
    /// The pattern with its places filled, unless something would be evaluated twice that the words have once.
    pub fn filled(&self, found: &[(String, Term)]) -> Option<Term> {
        let is_twice = |(name, term): &(String, Term)| self.twice.contains(name) && !can_repeat(term);
        (!found.iter().any(is_twice)).then(|| crate::read::fill(&self.pattern, found))
    }
}

/// All the phrases of a standard.
#[derive(Clone, Default)]
pub struct Phrasebook {
    pub phrases: Vec<Phrase>,
    /// Assertions that a run can not check, as the standard words them after “Assert: ”. Only these
    /// are read as claims, so an assertion the phrasebook does not know is not passed over.
    pub claims: Vec<String>,
    /// Host-defined operations that the standard asks for in passing, by the clause that does (“such
    /// an object created in a host-defined manner”). The phrases say where they are called.
    pub host: Vec<(String, String)>,
    /// Operations of our own, for words whose meaning needs steps, by the clause with those words.
    pub operations: Vec<Clause>,
    /// The steps that this implementation has for what the text leaves to an implementation: operations that it declares without any.
    pub implementation: Vec<Clause>,
    /// Which schema of Records extends which: the child, then its parent.
    pub parents: Vec<(String, String)>,
    /// How sentences about objects start that say nothing the data needs: what follows from the
    /// rest, or advice to the reader.
    pub remarks: Vec<String>,
    /// What can follow a sentence for the reader only, such as `(see {x}).`: `{x}` stands for a
    /// reference to a clause, `*` for any text without a tag.
    pub asides: Vec<String>,
    /// The internal slots that objects of a kind are created with.
    pub slots: Vec<(String, Vec<String>)>,
    /// What links to a definition mean, where its own sentence does not say it in a way that the reader knows: the id, and
    /// `field name`, `value expression`, `operation Name(a, optional b)`, `condition Name(a)`, `thing name` or `nothing`.
    pub definitions: Vec<(String, String)>,
    /// The definitions whose links some phrase reads.
    linked: OnceLock<BTreeSet<String>>,
    /// The fields that a sentence gives to the Records of a schema, where no table lists them.
    pub forms: Vec<(String, Vec<String>)>,
    /// Sentences that mean the same wherever they stand, each with its mark in front (`marks.rs`): `…` stands for any text without a
    /// tag, and `{x}` for a reference.
    pub sentences: Vec<(String, String)>,
    /// Sentences in the steps of a text that only explain, word for word: “This stops delaying the load event.” (HTML §4.8.11.5) They are notes
    /// there, and any other sentence is a step.
    pub notes: BTreeSet<String>,
    /// The operations that nothing calls yet, each with the definition whose steps have to: `html#update-the-rendering`. The steps of that one are not
    /// here yet, and the units of the operation wait for them.
    pub callers: Vec<(String, String)>,
    /// The abstract methods that no Record of the program has steps for, `Module Record.GetModuleSourceKind`: those of another text have.
    pub without: Vec<(String, String)>,
    /// What tables list the members of and no type is called, where some word of it is written small: `iterator interface`. The caption of
    /// a table has every word capitalized.
    pub members: Vec<String>,
    /// Captions of tables with members that have none of the usual forms: the kind and the name, as the notation has them, and the caption.
    pub captions: Vec<(String, String)>,
    /// The tables that steps look something up in.
    pub tables: Vec<Looked>,
    /// What the names of types mean that the generator does not know.
    pub types: Vec<(String, Term)>,
    /// The headers of operations whose heading has names and no types, as older proposals have them, each in the notation, with another name that
    /// the heading has for the operation.
    pub headers: Vec<(Header, Option<String>)>,
}

/// What a pattern's places are filled with: the part of the term and its number, counting every
/// part of the line's term in order.
type Filled<'t> = BTreeMap<String, (usize, &'t Term)>;

/// The words chosen in a line where they are not the usual ones: labels by the number of the part
/// they are for.
pub type Choices = Vec<(usize, String)>;

/// Words with a place for a line of a section, and the label of the phrase they make.
type Wording = (&'static str, Option<&'static str>);

/// The sections of a phrasebook that are short for phrases, and the wordings of each line in them. The
/// web standards say in words what an object has, “_event_'s dispatch flag”, and read and initialize IDL
/// attributes, “_event_'s `type` attribute value”.
const MEMBERS: &[(&str, &[Wording])] = &[
    ("slots", &[("$x:single's {}", None), ("the {} of $x", Some("of"))]),
    (
        "attributes",
        &[
            ("$x:single's `{}` attribute value", Some("value")),
            ("$x:single's `{}` attribute", None),
            ("$x:single's `{}`", Some("plain")),
        ],
    ),
];
/// The label of a phrase that is about just the names in it (`Phrasebook::is_by_name`).
const BY_NAME: &str = "by name";

/// The sections that are not a category of phrases.
const SECTIONS: &[&str] = &[
    "typenames",
    "headers",
    "claims",
    "host",
    "operations",
    "implementation",
    "unnamed",
    "parents",
    "remarks",
    "asides",
    "created",
    "definitions",
    "forms",
    "sentences",
    "notes",
    "callers",
    "without",
    "members",
    "captions",
    "tables",
];

/// A table that steps look something up in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Looked {
    pub id: String,
    /// The columns that are there for it, from 0; nothing for all of them.
    pub columns: Vec<usize>,
    /// Whether steps name its columns. They do when there are more than two.
    pub by_name: bool,
    /// Whether the first column has Strings that the text writes without a mark: `fluid-ounce`.
    pub has_plain_keys: bool,
}

impl Looked {
    /// Whether the table is there with all its columns: `limits/table-1: all`.
    pub fn is_whole(&self) -> bool {
        self.columns.is_empty()
    }

    /// `table-white-space-code-points: 1 3`, `table-temporal-rounding-modes: 1 2 by name`, `table-units: 1 with plain keys`, `limits/table-1: all`
    fn read(line: &str) -> Option<Looked> {
        let (id, columns) = line.split_once(": ")?;
        if columns == "all" {
            return Some(Looked {
                id: id.to_string(),
                columns: vec![],
                by_name: true,
                has_plain_keys: false,
            });
        }
        let (columns, has_plain_keys) =
            columns.strip_suffix(" with plain keys").map_or((columns, false), |columns| (columns, true));
        let (columns, by_name) =
            columns.strip_suffix(" by name").map_or((columns, false), |columns| (columns, true));
        let column = |text: &str| text.parse::<usize>().ok()?.checked_sub(1);
        let columns: Vec<usize> = columns.split(' ').map(column).collect::<Option<_>>()?;
        Some(Looked { id: id.to_string(), by_name: by_name || columns.len() > 2, has_plain_keys, columns })
    }
}

impl Phrasebook {
    /// Read a phrasebook.
    pub fn parse(text: &str) -> Result<Phrasebook> {
        Phrasebook::of_texts(&[text.to_string()], true)
    }

    /// The phrasebooks of several texts as one, each after those that it goes on with. Two that know nothing of each other can call different
    /// things by one name of a type. When this is the phrasebook of the last one, `is_of_a_text`, what that one says counts, and it has to say it.
    /// The phrasebook of a program with these texts has no such names: each text says what it means by them (`later::Meanings`).
    pub fn of_texts(texts: &[String], is_of_a_text: bool) -> Result<Phrasebook> {
        let text = &texts.concat();
        // Which of them a line is of.
        let ends: Vec<usize> = texts
            .iter()
            .scan(0, |end, text| {
                *end += text.lines().count();
                Some(*end)
            })
            .collect();
        let mut phrases = Vec::new();
        let mut claims = Vec::new();
        let mut headers = Vec::new();
        let mut host = Vec::new();
        let mut parents = Vec::new();
        let mut remarks = Vec::new();
        let mut asides = Vec::new();
        let mut slots = Vec::new();
        let mut definitions = Vec::new();
        let mut tables = Vec::new();
        let mut types = Vec::new();
        // The operations that are called without being named. A phrasebook without this section calls them by other
        // words than their names, as the web standards do.
        let mut unnamed: Option<Vec<String>> = None;
        let mut forms = Vec::new();
        let mut sentences = Vec::new();
        let mut notes = BTreeSet::new();
        let mut callers: Vec<(String, String)> = Vec::new();
        let mut without = Vec::new();
        let mut members = Vec::new();
        let mut captions = Vec::new();
        let mut mark = String::new();
        let mut implementation = String::new();
        let mut own = String::new();
        // The operations that a phrase calls although its words do not name them, with its line.
        let mut calls = Vec::new();
        let mut category = String::new();
        let mut pattern: Option<Term> = None;
        let mut problems: Vec<String> = Vec::new();
        let phrase = |category: &str, pattern: &Term, template: &str, label: Option<String>, line: usize| {
            let said = template;
            let template = read_template(template, pattern, category)?;
            // `{unread}`, or `{bare, unread}` when it has a label too.
            let labels: Vec<&str> = label.iter().flat_map(|l| l.split(", ")).collect();
            let read = !labels.contains(&"unread");
            let mut sorts = BTreeMap::new();
            places(pattern, whole(category), &mut sorts)?;
            ensure!(!labels.contains(&BY_NAME) || sorts.is_empty(), "a phrase by name has no places");
            for name in sorts.keys().filter(|_| read) {
                let shown = template.iter().any(|piece| piece.part.place() == Some(name));
                ensure!(shown, "the words do not say what `${name}` is");
            }
            let text = said.to_string();
            Ok::<_, anyhow::Error>(Phrase {
                twice: pattern.twice(),
                text,
                category: category.to_string(),
                pattern: pattern.clone(),
                template,
                label: labels.into_iter().find(|l| *l != "unread").map(str::to_string),
                read,
                line,
                general: false,
            })
        };
        for (i, line) in text.lines().enumerate() {
            let at = || format!("phrasebook line {}: {line}", i + 1);
            if line.trim().is_empty() || line.starts_with("# ") || line == "#" {
                continue;
            }
            if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']'))
                && (SECTIONS.contains(&name)
                    || MEMBERS.iter().any(|(member, _)| *member == name)
                    || ROWS.iter().any(|row| row.contains(&name)))
            {
                category = name.to_string();
                pattern = None;
                if category == "unnamed" {
                    unnamed.get_or_insert_default();
                }
                continue;
            }
            if category == "claims" {
                claims.push(line.to_string());
                continue;
            }
            if category == "headers" {
                // `RegExpBuiltInExec | operation RegExpBuiltinExec(…)`, and `Link() | method Link(): …` for a row of a table. A type can have a `|`, too.
                let is_header = file::KINDS.iter().any(|(_, word, _)| line.starts_with(&format!("{word} ")));
                let (named, header) = match line.split_once(" | ").filter(|_| !is_header) {
                    Some((named, header)) => (Some(named.to_string()), header),
                    None => (None, line),
                };
                headers.push((file::header(header).with_context(at)?, named));
                continue;
            }
            if category == "operations" || category == "implementation" {
                let text = if category == "operations" { &mut own } else { &mut implementation };
                *text += line;
                text.push('\n');
                continue;
            }
            if category == "definitions" {
                let (id, what) = line.split_once(": ").with_context(at)?;
                definitions.push((id.to_string(), what.to_string()));
                continue;
            }
            if category == "host" {
                let (clause, header) = line.split_once(": ").with_context(at)?;
                let one = (clause.to_string(), header.to_string());
                // Two texts can ask the host for the same.
                if !host.contains(&one) {
                    host.push(one);
                }
                continue;
            }
            if category == "unnamed" {
                let (operation, _reason) = line.split_once(": ").with_context(at)?;
                unnamed.get_or_insert_default().push(operation.to_string());
                continue;
            }
            if category == "created" || category == "forms" {
                let (kind, names) = line.split_once(": ").with_context(at)?;
                // `[[Pattern]]?`: some have it.
                let slot = |s: &str| {
                    let (name, may) = s.strip_suffix('?').map_or((s, ""), |s| (s, "?"));
                    let name = name.strip_prefix("[[").and_then(|s| s.strip_suffix("]]"))?;
                    Some(format!("{name}{may}"))
                };
                let names = names.split(", ").map(slot).collect::<Option<Vec<_>>>().with_context(at)?;
                let known = if category == "created" { &mut slots } else { &mut forms };
                say(known, kind, names).with_context(at)?;
                continue;
            }
            if category == "asides" {
                // Between quotes, because an aside can start with a space.
                let aside = line.strip_prefix('"').and_then(|l| l.strip_suffix('"')).with_context(at)?;
                asides.push(aside.to_string());
                continue;
            }
            if category == "members" {
                members.push(line.to_string());
                continue;
            }
            if category == "notes" {
                ensure!(!crate::coverage::asks(line), "a note that asks for something: {}", at());
                ensure!(notes.insert(line.to_string()), "a note is there twice: {}", at());
                continue;
            }
            if category == "callers" {
                let (operation, by) = line.split_once(": ").with_context(at)?;
                ensure!(by.contains('#') && !by.contains(' '), "a definition with its text, {}", at());
                ensure!(callers.iter().all(|(name, _)| name != operation), "it is there twice, {}", at());
                callers.push((operation.to_string(), by.to_string()));
                continue;
            }
            if category == "without" {
                let (of, method) = line.split_once('.').with_context(at)?;
                without.push((of.to_string(), method.to_string()));
                continue;
            }
            if category == "captions" {
                let (of, caption) = line.split_once(" | ").with_context(at)?;
                captions.push((of.to_string(), caption.to_string()));
                continue;
            }
            if category == "tables" {
                let looked = Looked::read(line).with_context(at)?;
                // Two texts can look something up in the same table, by the same columns.
                match tables.iter().find(|known: &&Looked| known.id == looked.id) {
                    Some(known) => ensure!(*known == looked, "the table has other columns already, {}", at()),
                    None => tables.push(looked),
                }
                continue;
            }
            if category == "sentences" {
                match line.strip_prefix("  ") {
                    Some(words) => sentences.push((mark.clone(), words.to_string())),
                    None => mark = line.to_string(),
                }
                continue;
            }
            if category == "remarks" {
                remarks.push(line.to_string());
                continue;
            }
            if category == "parents" {
                let (child, parent) = line.split_once(": ").with_context(at)?;
                say(&mut parents, child, parent.to_string()).with_context(at)?;
                continue;
            }
            if let Some((_, wordings)) = MEMBERS.iter().find(|(name, _)| *name == category) {
                // `words`, or `words = field`
                let (words, field) = line.split_once(" = ").unwrap_or((line, line));
                let field = Term::node("field", vec![Term::Meta("x".into()), Term::word(field)]);
                for (template, label) in *wordings {
                    let template = template.replacen("{}", words, 1);
                    let label = label.map(str::to_string);
                    phrases.push(phrase("single", &field, &template, label, i + 1).with_context(at)?);
                }
                continue;
            }
            if category == "typenames" {
                // `name | one | several`, and what it is where the generator does not know it: ` | String`. A name alone, or with
                // ` = String` after it, has the usual words: `a name` and `names`.
                let (name, words, meaning) = if has_usual_words(line) {
                    let (name, meaning) =
                        line.split_once(" = ").map_or((line, None), |(name, m)| (name, Some(m)));
                    let one = format!("{} {name}", if takes_an(name) { "an" } else { "a" });
                    (name, [one, format!("{name}s")], meaning)
                } else {
                    let parts: Vec<&str> = line.splitn(4, " | ").collect();
                    let [name, one, several, meaning @ ..] = parts.as_slice() else {
                        bail!("expected `name | one | several`, {}", at())
                    };
                    (*name, [one.to_string(), several.to_string()], meaning.first().copied())
                };
                if let Some(meaning) = meaning {
                    let of = ends.iter().take_while(|end| **end <= i).count();
                    types.push((of, name.to_string(), parse::ty(meaning).with_context(at)?));
                }
                let name = Term::node("tname", vec![Term::word(name)]);
                for (category, words) in ["kind", "types"].into_iter().zip(&words) {
                    phrases.push(phrase(category, &name, words, None, i + 1).with_context(at)?);
                }
                continue;
            }
            if let Some(template) = line.strip_prefix("  ") {
                let pattern = pattern.clone().with_context(at)?;
                let (template, label) = labelled(template);
                let label = label.map(str::to_string);
                // A paragraph that tells what a function does sums its steps up.
                if category != "prose" {
                    let mut called = Vec::new();
                    operations(&pattern, &mut called);
                    called.retain(|operation| !template.contains(operation.as_str()));
                    calls.extend(called.into_iter().map(|operation| (operation, i + 1)));
                }
                match phrase(&category, &pattern, template, label, i + 1).with_context(at) {
                    Ok(phrase) => phrases.push(phrase),
                    Err(e) => problems.push(format!("{e:#}")),
                }
                continue;
            }
            ensure!(!category.is_empty(), "a pattern before any category, {}", at());
            pattern = Some(read_pattern(&category, line).with_context(at)?);
        }
        let operations = file::parse(&own).context("in [operations]")?;
        let implementation = file::parse(&implementation).context("in [implementation]")?;
        let declared: Vec<&str> = operations
            .iter()
            .flat_map(|clause| &clause.items)
            .filter_map(|item| match item {
                Item::Algorithm(header, _) => Some(header.name.as_str()),
                _ => None,
            })
            .collect();
        for (operation, line) in calls {
            let Some(unnamed) = &unnamed else { break };
            let of_host =
                |(_, header): &(String, String)| header.contains(&format!(" operation {operation}("));
            let of_ours = declared.contains(&operation.as_str());
            if !unnamed.contains(&operation) && !host.iter().any(of_host) && !of_ours {
                problems.push(format!("phrasebook line {line}: the words do not name {operation}"));
            }
        }
        let types = match is_of_a_text {
            true => types_of(types, texts.len() - 1, &mut problems),
            false => vec![],
        };
        problems.extend(
            types
                .iter()
                .filter(|(name, _)| means_itself(name, &types))
                .map(|(name, _)| format!("[typenames] says what `{name}` is with `{name}` itself")),
        );
        ensure!(problems.is_empty(), "{}", problems.join("\n"));
        Ok(Phrasebook {
            phrases,
            claims,
            headers,
            host,
            operations,
            implementation,
            parents,
            remarks,
            asides,
            slots,
            definitions,
            forms,
            sentences,
            notes,
            callers,
            without,
            members,
            linked: OnceLock::new(),
            captions,
            tables,
            types,
        })
    }

    /// Whether some phrase reads a link to this definition. Then only such a phrase reads the words with the link: “append” is one
    /// thing where it leads to a set, and another where it leads nowhere.
    pub fn reads_a_link(&self, target: &str) -> bool {
        let part = |piece: &Piece| match &piece.part {
            Part::Linked(_, target) => Some(target.clone()),
            _ => None,
        };
        self.linked
            .get_or_init(|| self.phrases.iter().flat_map(|p| p.template.iter().filter_map(part)).collect())
            .contains(target)
    }

    /// The phrasebook of a directory: `phrasebook.txt`, and the files `phrasebook-<part>.txt` beside it, which other parts of a long
    /// standard have.
    pub fn of(dir: &std::path::Path) -> Result<Phrasebook> {
        let read = |path: &std::path::Path| -> Result<Phrasebook> {
            Phrasebook::parse(&crate::edition::read(path)?).with_context(|| format!("in {}", path.display()))
        };
        // A text of the web can have only the phrases of single sentences.
        let main = dir.join("phrasebook.txt");
        let mut out = if main.is_file() { read(&main)? } else { Phrasebook::default() };
        for path in crate::edition::sorted(dir)? {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            if name.starts_with("phrasebook-") && name.ends_with(".txt") {
                out = out.with(read(&path)?);
            }
        }
        Ok(out)
    }

    /// This phrasebook with the phrases of another after its own. Who has to call the other's operations is told once, in its own; and so is what the host does, for a program declares an
    /// operation once, whatever others are linked to it.
    pub fn then(self, more: Phrasebook) -> Phrasebook {
        let general = more.phrases.into_iter().map(|p| Phrase { general: true, ..p }).collect();
        // The callers and the tables that a text names are its own, and so is what the host does.
        self.with(Phrasebook { phrases: general, callers: vec![], tables: vec![], host: vec![], ..more })
    }

    /// Two phrasebooks as one.
    fn with(mut self, more: Phrasebook) -> Phrasebook {
        let last = self.phrases.iter().map(|p| p.line).max().unwrap_or(0);
        self.phrases.extend(more.phrases.into_iter().map(|p| Phrase { line: last + p.line, ..p }));
        self.definitions.extend(more.definitions);
        self.linked = OnceLock::new();
        self.claims.extend(more.claims);
        self.headers.extend(more.headers);
        self.host.extend(more.host);
        self.parents.extend(more.parents);
        self.remarks.extend(more.remarks);
        self.asides.extend(more.asides);
        self.slots.extend(more.slots);
        self.sentences.extend(more.sentences);
        self.notes.extend(more.notes);
        self.callers.extend(more.callers);
        self.tables.extend(more.tables);
        self.without.extend(more.without);
        self.members.extend(more.members);
        // What a text says itself of a name holds there: “byte sequence” means what Infra says in every text that says nothing.
        let known: Vec<String> = self.types.iter().map(|(name, _)| name.clone()).collect();
        self.types.extend(more.types.into_iter().filter(|(name, _)| !known.contains(name)));
        self
    }

    /// The phrases that can stand where `category` is asked for, in order: those of narrower
    /// categories come with their row.
    pub fn of_category<'a>(&'a self, category: &str) -> impl Iterator<Item = &'a Phrase> {
        let category = match category {
            FLAG => "single",
            CALL => "step",
            TABLE => "expr",
            category => category,
        };
        let row = ROWS.iter().find_map(|row| {
            let at = row.iter().position(|c| *c == category)?;
            Some(&row[at..])
        });
        let row = row.unwrap_or(&[]);
        self.phrases.iter().filter(move |p| row.contains(&p.category.as_str()))
    }

    /// The phrase without any place that says exactly this text, if there is one: the phrasebook says
    /// what the text means as a whole, and no other reading of it counts.
    pub fn exact(&self, category: &str, text: &str) -> Option<&Phrase> {
        self.exactly(category, &prose::tokens(text))
    }

    /// Whether some words are those of a phrase that is about just these names, which `{by name}` behind it says: the same words with other names mean something else, or can.
    pub fn is_by_name(&self, category: &str, words: &[Token]) -> bool {
        self.exactly(category, words).is_some_and(|phrase| phrase.label.as_deref() == Some(BY_NAME))
    }

    fn exactly(&self, category: &str, tokens: &[Token]) -> Option<&Phrase> {
        let is_it = |phrase: &&Phrase| {
            let same = |(i, (piece, token)): (usize, (&Piece, &Token))| {
                piece.part == Part::Fixed(token.kind.clone()) && (i == 0 || piece.space == token.space)
            };
            phrase.read
                && phrase.template.len() == tokens.len()
                && phrase.template.iter().zip(tokens).enumerate().all(same)
        };
        self.of_category(category).find(is_it)
    }

    /// The usual phrase for a term where a category is asked for: of those without a label the one
    /// with the most specific pattern, or the first of all when every one has a label.
    fn usual<'a>(&'a self, term: &Term, category: &str) -> Option<&'a Phrase> {
        let fits = |p: &&Phrase| unify(&p.pattern, term, 0).is_some();
        let phrases = || self.of_category(category).filter(fits);
        // A phrase for any term at all only wraps the words of another one: of those, parentheses
        // are what lets a wide expression stand where a narrow one must.
        let wraps = |p: &&Phrase| matches!(p.pattern, Term::Meta(_));
        let widest = ROWS.iter().any(|row| row[0] == category);
        // The phrase that says the most about the term, the first of those.
        phrases()
            .filter(|p| p.label.is_none())
            .min_by_key(|p| std::cmp::Reverse(fixed(&p.pattern)))
            .or_else(|| phrases().find(|p| !wraps(p)))
            .or_else(|| phrases().find(|p| !widest && p.label.as_deref() == Some("parens")))
    }

    /// The words of a line, given the labels of the wordings that are not the usual ones.
    pub fn print(&self, term: &Term, category: &str, choices: &Choices) -> Result<String> {
        let mut printer = Printer { book: self, choices: choices.clone() };
        let out = printer.term(term, 0, category)?;
        ensure!(
            printer.choices.is_empty(),
            "no part of `{}` has the wordings {:?}",
            crate::print::any(term),
            printer.choices
        );
        Ok(out.strip_prefix(' ').unwrap_or(&out).to_string())
    }

    /// The labels that make the printed line equal to `text`, if there are any.
    pub fn solve(&self, term: &Term, category: &str, text: &str) -> Option<Choices> {
        let tokens = prose::tokens(text);
        if prose::untokenize(&tokens) != text {
            return None;
        }
        let solver = Solver { book: self, tokens: &tokens, known: RefCell::default() };
        // Two phrases for one term can have the same label, and then the first of them is what it means.
        let is_printed =
            |choices: &Choices| self.print(term, category, choices).is_ok_and(|shown| shown == text);
        let found = solver.term(term, 0, category, 0, false).into_iter();
        found.filter(|(end, _)| *end == tokens.len()).map(|(_, choices)| choices).find(is_printed)
    }
}

/// Note what a line says of a name. Two texts can say the same of it, and nothing else.
fn say<T: PartialEq>(known: &mut Vec<(String, T)>, name: &str, what: T) -> Result<()> {
    match known.iter().find(|(other, _)| other == name) {
        Some((_, other)) => ensure!(*other == what, "another line says something else of `{name}`"),
        None => known.push((name.to_string(), what)),
    }
    Ok(())
}

/// What the names of types mean for the last of some texts, each once, from what each says.
fn types_of(
    said: Vec<(usize, String, Term)>,
    last: usize,
    problems: &mut Vec<String>,
) -> Vec<(String, Term)> {
    let mut out: Vec<(String, Term)> = Vec::new();
    let is_new = |i: &usize| said[..*i].iter().all(|(_, other, _)| *other != said[*i].1);
    for i in (0..said.len()).filter(is_new) {
        let name = &said[i].1;
        let all: Vec<_> = said.iter().filter(|(_, other, _)| other == name).collect();
        let is_twice = all.windows(2).any(|two| two[0].0 == two[1].0);
        if lean::is_known_type(name) || is_twice {
            problems.push(format!("[typenames] says what `{name}` is, which has a meaning already"));
        }
        let own = all.iter().find(|(text, ..)| *text == last);
        match own.or(all.first().filter(|(.., first)| all.iter().all(|(.., meaning)| meaning == first))) {
            Some((_, name, meaning)) => out.push((name.clone(), meaning.clone())),
            None => problems.push(format!(
                "[typenames]: `{name}` means one thing in a text and another in the next, and nothing says what it means here"
            )),
        }
    }
    out
}

/// Whether what the name of a type means has that name in it, or in what one of its names means.
fn means_itself(name: &str, types: &[(String, Term)]) -> bool {
    fn names<'a>(term: &'a Term, out: &mut Vec<&'a str>) {
        if term.is("tname") {
            out.push(term.parts()[0].text());
        }
        term.parts().iter().for_each(|part| names(part, out));
    }
    let mut known: Vec<&str> = vec![name];
    let mut at = 0;
    while at < known.len() {
        let mut inside = Vec::new();
        types.iter().filter(|(of, _)| of == known[at]).for_each(|(_, meaning)| names(meaning, &mut inside));
        if inside.contains(&name) {
            return true;
        }
        for name in inside {
            if !known.contains(&name) {
                known.push(name);
            }
        }
        at += 1;
    }
    false
}

/// How much of a pattern is not a place to fill.
fn fixed(pattern: &Term) -> usize {
    match pattern {
        Term::Meta(_) => 0,
        Term::Word(_) => 1,
        Term::Node(_, parts) | Term::List(parts) => 1 + parts.iter().map(fixed).sum::<usize>(),
    }
}

/// The parts of a term a pattern takes apart, or nothing when it does not fit.
pub fn unify<'t>(pattern: &Term, term: &'t Term, index: usize) -> Option<Filled<'t>> {
    let mut filled = Filled::new();
    fits(pattern, term, index, &mut filled).then_some(filled)
}

fn fits<'t>(pattern: &Term, term: &'t Term, index: usize, filled: &mut Filled<'t>) -> bool {
    match (pattern, term) {
        (Term::Meta(name), _) => match filled.get(name) {
            Some((_, known)) => *known == term && can_repeat(term),
            None => {
                filled.insert(name.clone(), (index, term));
                true
            }
        },
        (Term::Word(a), Term::Word(b)) => a == b,
        (Term::Node(a, xs), Term::Node(b, ys)) => a == b && fit_all(xs, ys, index, filled),
        (Term::List(xs), Term::List(ys)) => fit_all(xs, ys, index, filled),
        _ => false,
    }
}

fn fit_all<'t>(patterns: &[Term], terms: &'t [Term], index: usize, filled: &mut Filled<'t>) -> bool {
    if patterns.len() != terms.len() {
        return false;
    }
    let mut at = index + 1;
    for (pattern, term) in patterns.iter().zip(terms) {
        if !fits(pattern, term, at, filled) {
            return false;
        }
        at += term.size();
    }
    true
}

/// The operations of the standard that a meaning calls.
fn operations(term: &Term, out: &mut Vec<String>) {
    if let Term::Node("call" | "sdo" | "expand", parts) = term
        && let Term::Word(name) = &parts[0]
    {
        out.push(name.clone());
    }
    term.parts().iter().for_each(|part| operations(part, out));
}

/// The items of a list with their numbers.
fn items(list: &Term, index: usize) -> Vec<(usize, &Term)> {
    let mut at = index + 1;
    let mut out = Vec::new();
    for item in list.parts() {
        out.push((at, item));
        at += item.size();
    }
    out
}

struct Printer<'a> {
    book: &'a Phrasebook,
    choices: Choices,
}

impl Printer<'_> {
    /// The words of a term, with a space in front when its phrase has one there.
    fn term(&mut self, term: &Term, index: usize, category: &str) -> Result<String> {
        // The first label queued for this part, when a phrase that fits here has it.
        let queued = self.choices.iter().position(|(i, _)| *i == index);
        let chosen = queued.and_then(|at| {
            let label = Some(&self.choices[at].1);
            let mut phrases = self.book.of_category(category).filter(|p| p.label.as_ref() == label);
            let phrase = phrases.find(|p| unify(&p.pattern, term, index).is_some())?;
            Some((at, phrase))
        });
        let phrase = match chosen {
            Some((at, phrase)) => {
                self.choices.remove(at);
                phrase
            }
            None => self
                .book
                .usual(term, category)
                .with_context(|| format!("no phrase for {category} `{}`", crate::print::any(term)))?,
        };
        let filled = unify(&phrase.pattern, term, index).expect("the phrase fits");
        let mut out = String::new();
        let mut article = None;
        for piece in &phrase.template {
            let words = self.piece(&piece.part, &filled)?;
            if piece.space && !out.is_empty() {
                out.push(' ');
            }
            if let Some(at) = article.take()
                && takes_an(&words)
            {
                out.insert(at, 'n');
            }
            out.push_str(&words);
            if piece.part == Part::Article {
                article = Some(out.len());
            }
        }
        Ok(out)
    }

    fn piece(&mut self, part: &Part, filled: &Filled) -> Result<String> {
        Ok(match part {
            Part::Fixed(kind) | Part::Linked(kind, _) => {
                Token { kind: kind.clone(), space: false, link: None }.text()
            }
            Part::Name(mark, name) => {
                let text = filled[name].1.text();
                mark.map_or_else(|| text.to_string(), |m| m.wrap(text))
            }
            Part::Rest(name)
            | Part::Number(name)
            | Part::Capitals(name)
            | Part::Title(name)
            | Part::WordsOf(name) => filled[name].1.text().to_string(),
            Part::Schema(name) => schema_words(filled[name].1.text()).to_string(),
            Part::Article => "a".to_string(),
            Part::Hole(name, category, capital) => {
                let (index, term) = filled[name];
                let words = self.term(term, index, category)?;
                if *capital { capitalize(&words) } else { words }
            }
            Part::Items(name, category, join) => {
                let (index, list) = filled[name];
                let items = items(list, index);
                let mut out = String::new();
                for (i, (index, item)) in items.iter().enumerate() {
                    if i > 0 {
                        for token in join.between(i - 1, items.len()) {
                            if token.space {
                                out.push(' ');
                            }
                            out.push_str(&token.text());
                        }
                        out.push(' ');
                    }
                    match named(category, item.text()) {
                        Some(kind) => out.push_str(&Token { kind, space: false, link: None }.text()),
                        None => out.push_str(&self.term(item, *index, category)?),
                    }
                }
                out
            }
        })
    }
}

/// The mark of the items of a list that are names: aliases, or productions.
pub fn mark_of(category: &str) -> Option<Mark> {
    match category {
        "name" => Some(Mark::Alias),
        "grammar" => Some(Mark::Grammar),
        "fieldname" => Some(Mark::Field),
        _ => None,
    }
}

/// An item that is a name, in its mark.
fn named(category: &str, text: &str) -> Option<Kind> {
    mark_of(category).map(|mark| Kind::Marked(mark, text.to_string()))
}

/// Whether “an” goes in front of these words: their first letter is a vowel.
fn takes_an(words: &str) -> bool {
    words
        .chars()
        .find(|c| c.is_alphabetic())
        .is_some_and(|c| matches!(c.to_ascii_lowercase(), 'a' | 'e' | 'i' | 'o' | 'u'))
}

/// How many tokens from `at` hold these words, or none when they are not there.
fn words_at(tokens: &[Token], at: usize, words: &str) -> Option<usize> {
    let expected = prose::tokens(words);
    let found = tokens.get(at..at + expected.len())?;
    let same = found
        .iter()
        .zip(&expected)
        .enumerate()
        .all(|(i, (a, b))| a.kind == b.kind && (i == 0 || a.space == b.space));
    (same && !expected.is_empty()).then_some(expected.len())
}

/// The text with a capital first letter.
pub fn capitalize(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().chain(chars).collect(),
        None => String::new(),
    }
}

/// Finds the wordings that make a term's words equal to a text.
struct Solver<'a> {
    book: &'a Phrasebook,
    tokens: &'a [Token],
    /// What was found already. A part can be asked for in as many ways as the parts around it can be said, so without this a line whose
    /// parentheses are in one another takes twice as long for each pair, or more.
    known: RefCell<HashMap<Asked, Vec<Match>>>,
}

/// What `Solver::term` is asked for: the term, by where it is in memory, its index, the category, the token, and whether a capital can be there.
type Asked = (*const Term, usize, String, usize, bool);

/// Where a match ends, and the labels it used.
type Match = (usize, Choices);

/// More matches than this for one part mean the phrasebook is wrong.
const MATCHES: usize = 64;

impl Solver<'_> {
    /// The ways the term's words can start at token `at`.
    fn term(&self, term: &Term, index: usize, category: &str, at: usize, capital: bool) -> Vec<Match> {
        let asked = (std::ptr::from_ref(term), index, category.to_string(), at, capital);
        if let Some(known) = self.known.borrow().get(&asked) {
            return known.clone();
        }
        let found = self.search(term, index, category, at, capital);
        self.known.borrow_mut().insert(asked, found.clone());
        found
    }

    /// The same, looked for.
    fn search(&self, term: &Term, index: usize, category: &str, at: usize, capital: bool) -> Vec<Match> {
        let mut out: Vec<Match> = Vec::new();
        let usual = self.book.usual(term, category).map(|p| p.line);
        for phrase in self.book.of_category(category) {
            let Some(filled) = unify(&phrase.pattern, term, index) else { continue };
            // Without a label, only the usual phrase is printed.
            if phrase.label.is_none() && usual != Some(phrase.line) {
                continue;
            }
            let label = phrase.label.iter().filter(|_| usual != Some(phrase.line));
            let start: Choices = label.map(|l| (index, l.clone())).collect();
            let mut ends = vec![(at, start)];
            for (i, piece) in phrase.template.iter().enumerate() {
                let mut next = Vec::new();
                for (end, choices) in ends {
                    for (end, more) in self.piece(piece, i == 0, &filled, end, capital && i == 0) {
                        next.push((end, choices.iter().cloned().chain(more).collect()));
                    }
                }
                ends = next;
                if ends.is_empty() {
                    break;
                }
            }
            for found in ends {
                if out.len() < MATCHES && !out.iter().any(|(end, _)| *end == found.0) {
                    out.push(found);
                }
            }
        }
        out
    }

    fn piece(&self, piece: &Piece, first: bool, filled: &Filled, at: usize, capital: bool) -> Vec<Match> {
        let one = |ok: bool| if ok { vec![(at + 1, vec![])] } else { vec![] };
        let Some(token) = self.tokens.get(at) else {
            return match &piece.part {
                Part::Items(name, ..) if filled[name].1.parts().is_empty() => vec![(at, vec![])],
                Part::Rest(name) if filled[name].1.text().is_empty() => vec![(at, vec![])],
                _ => vec![],
            };
        };
        let spaced = first || token.space == piece.space;
        match &piece.part {
            Part::Fixed(kind) | Part::Linked(kind, _) => one(spaced && same(kind, &token.kind, capital)),
            Part::Name(mark, name) => {
                let text = filled[name].1.text();
                one(spaced
                    && match (mark, &token.kind) {
                        (Some(m), Kind::Marked(n, inner)) => m == n && inner == text,
                        (None, Kind::Plain(word)) => word == text,
                        _ => false,
                    })
            }
            Part::Rest(name)
            | Part::Number(name)
            | Part::Capitals(name)
            | Part::Schema(name)
            | Part::WordsOf(name)
            | Part::Title(name) => {
                let text = filled[name].1.text();
                let text = if matches!(piece.part, Part::Schema(_)) { schema_words(text) } else { text };
                match spaced.then(|| words_at(self.tokens, at, text)).flatten() {
                    Some(len) => vec![(at + len, vec![])],
                    None => vec![],
                }
            }
            Part::Article => {
                let an = self.tokens.get(at + 1).is_some_and(|t| takes_an(&t.text()));
                one(spaced && token.kind == Kind::Plain(if an { "an" } else { "a" }.to_string()))
            }
            Part::Hole(name, category, big) if spaced => {
                let (index, term) = filled[name];
                self.term(term, index, category, at, *big || capital)
            }
            Part::Items(name, category, join) => {
                let (index, list) = filled[name];
                let items = items(list, index);
                if items.is_empty() {
                    return vec![(at, vec![])];
                }
                if !spaced {
                    return vec![];
                }
                let mut ends: Vec<Match> = vec![(at, vec![])];
                for (i, (index, item)) in items.iter().enumerate() {
                    let mut next = Vec::new();
                    for (end, choices) in ends {
                        let Some(end) = self.separator(*join, i, items.len(), end) else { continue };
                        let found = match named(category, item.text()) {
                            Some(kind) => match self.tokens.get(end).is_some_and(|t| t.kind == kind) {
                                true => vec![(end + 1, vec![])],
                                false => vec![],
                            },
                            None => self.term(item, *index, category, end, false),
                        };
                        next.extend(
                            found
                                .into_iter()
                                .map(|(e, more)| (e, choices.iter().cloned().chain(more).collect())),
                        );
                    }
                    ends = next;
                }
                ends
            }
            Part::Hole(..) => vec![],
        }
    }

    /// The token after what stands before item `i` of `n`, when it is there.
    fn separator(&self, join: Join, i: usize, n: usize, at: usize) -> Option<usize> {
        if i == 0 {
            return Some(at);
        }
        let expected = join.between(i - 1, n);
        let found = self.tokens.get(at..at + expected.len())?;
        (found == expected.as_slice() && self.tokens.get(at + expected.len())?.space)
            .then_some(at + expected.len())
    }
}

/// Whether two tokens are the same, the second with a capital first letter when `capital`.
pub fn same(expected: &Kind, found: &Kind, capital: bool) -> bool {
    match (expected, found) {
        (Kind::Plain(a), Kind::Plain(b)) if capital => capitalize(a) == *b,
        _ => expected == found,
    }
}

/// The pattern of a phrase, in the notation.
pub fn read_pattern(category: &str, text: &str) -> Result<Term> {
    if text.starts_with('@') {
        let (term, rest) = constructor(text)?;
        ensure!(rest.is_empty(), "after the pattern: `{rest}`");
        return Ok(term);
    }
    match category {
        "expr" | "sum" | "product" | "power" | "prefix" | "single" | "atom" | "cell" => parse::expr(text),
        "plural" => parse::expr(text),
        "cond" | "either" | "both" | "test" | "classes" | "class" => parse::cond(text),
        "type" | "types" | "onetype" | "kind" | "kinds" | "bare" | "signature" | "record" | "holds" => {
            parse::ty(text)
        }
        "closure" => parse::closure_kind(text),
        "step" | "line" | "value" | "prose" | "equation" => Ok(parse::line(text)?.0),
        "entry" => parse::entry(text),
        "fact" => parse::fact(text),
        "error" => parse::error(text),
        "field" => parse::field_init(text),
        "fieldtype" => parse::field_type(text),
        "param" | "argument" => parse::param(text),
        _ => bail!("no category `{category}`"),
    }
}

/// A constructor with its arguments written out, for what the notation has no syntax of its own:
/// `@child($n, 1)`, `@isa($x, @teither($ts))`, `@prim(neg, [@var($x)])`. An argument is a place, a constructor, a list or a word.
fn constructor(text: &str) -> Result<(Term, &str)> {
    let (name, rest) = text[1..].split_once('(').context("`@name(` expected")?;
    let sorts = signature(name).with_context(|| format!("no constructor `{name}`"))?;
    let (mut args, rest) = arguments(rest, ')')?;
    // The empty String: `@string()`.
    if args.is_empty() && sorts.len() == 1 {
        args.push(Term::word(""));
    }
    let short = name == "param" && args.len() == 2;
    ensure!(args.len() == sorts.len() || short, "`{name}` has {} arguments", sorts.len());
    Ok((Term::node(name, args), rest))
}

/// Arguments with a comma between any two, up to the mark that ends them.
fn arguments(text: &str, end: char) -> Result<(Vec<Term>, &str)> {
    let mut rest = text.trim_start();
    let mut args = Vec::new();
    if let Some(after) = rest.strip_prefix(end) {
        return Ok((args, after));
    }
    loop {
        rest = rest.trim_start();
        let (arg, after) = if rest.starts_with('@') {
            constructor(rest)?
        } else if let Some(items) = rest.strip_prefix('[') {
            let (items, after) = arguments(items, ']')?;
            (Term::List(items), after)
        } else {
            // A word can have brackets of its own: `ordinary object.[[Get]]`.
            let (word, after) = rest.split_at(rest.find([',', end]).context("an argument without end")?);
            let place = word.strip_prefix('$').map(|place| Term::Meta(place.to_string()));
            (place.unwrap_or_else(|| Term::word(word)), after)
        };
        args.push(arg);
        if let Some(after) = after.strip_prefix(end) {
            return Ok((args, after));
        }
        rest = after.strip_prefix(',').with_context(|| format!("`,` or `{end}` expected"))?;
    }
}

/// The sort of each place of a pattern.
fn places(pattern: &Term, sort: Sort, out: &mut BTreeMap<String, Sort>) -> Result<()> {
    match pattern {
        Term::Meta(name) => {
            out.insert(name.clone(), sort);
        }
        Term::Word(_) => {}
        Term::List(parts) => {
            let item = match sort {
                Sort::Names => Sort::Name,
                Sort::Exprs => Sort::Expr,
                Sort::Conds => Sort::Cond,
                Sort::Types => Sort::Type,
                Sort::Steps => Sort::Step,
                Sort::Fields => Sort::Field,
                Sort::Params => Sort::Param,
                Sort::Entries => Sort::Entry,
                _ => bail!("a list where one {sort:?} goes"),
            };
            for part in parts {
                places(part, item, out)?;
            }
        }
        Term::Node(head, parts) => {
            let sorts = signature(head).with_context(|| format!("no constructor `{head}`"))?;
            for (part, sort) in parts.iter().zip(sorts) {
                places(part, *sort, out)?;
            }
        }
    }
    Ok(())
}

/// The sort of a whole pattern that is one place.
fn whole(category: &str) -> Sort {
    match category {
        "cond" | "either" | "both" | "test" | "classes" | "class" => Sort::Cond,
        "type" | "types" | "onetype" | "kind" | "signature" | "record" | "closure" => Sort::Type,
        "step" | "line" | "prose" | "equation" => Sort::Step,
        "error" => Sort::Rule,
        _ => Sort::Expr,
    }
}

/// Whether a line of `[typenames]` has only a name, and maybe what it is: `Time Record`, `month code = String`.
pub fn has_usual_words(line: &str) -> bool {
    line.split_once(" | ").is_none_or(|(name, _)| name.contains(" = "))
}

/// A template, and its label when it has one: `the value of $x {value}`.
pub fn labelled(template: &str) -> (&str, Option<&str>) {
    match template.strip_suffix('}').and_then(|template| template.rsplit_once(" {")) {
        Some((template, label)) if label.chars().all(|c| c.is_ascii_alphanumeric() || "-, ".contains(c)) => {
            (template, Some(label))
        }
        _ => (template, None),
    }
}

/// The parts of a template.
fn read_template(text: &str, pattern: &Term, category: &str) -> Result<Vec<Piece>> {
    let mut sorts = BTreeMap::new();
    places(pattern, whole(category), &mut sorts)?;
    let mut pieces = Vec::new();
    let mut rest = text;
    let mut space = false;
    while let Some(first) = rest.chars().next() {
        if first == ' ' {
            space = true;
            rest = &rest[1..];
            continue;
        }
        if let Some(linked) = rest.strip_prefix('⟦') {
            // `⟦append⟧(infra#set-append)`: the words with the definition that they link to.
            let (words, after) = linked.split_once("⟧(").context("`⟧(` expected")?;
            let (target, _) = after.split_once(')').context("a link without end")?;
            for (i, token) in prose::tokens(words).into_iter().enumerate() {
                let part = match i {
                    0 => Part::Linked(token.kind, target.to_string()),
                    _ => Part::Fixed(token.kind),
                };
                pieces.push(Piece { part, space: if i == 0 { space } else { token.space } });
            }
            space = false;
            rest = &after[target.len() + 1..];
            continue;
        }
        let (part, len) = match rest.strip_prefix('$') {
            Some(after) => read_hole(after, &sorts).map(|(part, len)| (part, len + 1))?,
            None if rest.starts_with("a(n) ") => (Part::Article, "a(n)".len()),
            None => {
                let (token, len) = prose::first_token(rest);
                let part = match token.kind {
                    // `` `&gt;$t` ``: a text with entities.
                    Kind::Marked(Mark::Entity, name) if name.starts_with(">$") => {
                        ensure!(sorts.contains_key(&name[2..]), "the pattern has no `{name}`");
                        Part::Name(Some(Mark::Entity), name[2..].to_string())
                    }
                    // `*"&$s"*`: a String value with an `&` as it is.
                    Kind::Marked(Mark::Raw, name) if name.starts_with("&$") => {
                        ensure!(sorts.contains_key(&name[2..]), "the pattern has no `{name}`");
                        Part::Name(Some(Mark::Raw), name[2..].to_string())
                    }
                    // A String value can start with a `$` of its own.
                    Kind::Marked(mark, name)
                        if name.starts_with('$')
                            && name[1..].starts_with(|c: char| c.is_ascii_alphabetic()) =>
                    {
                        ensure!(sorts.contains_key(&name[1..]), "the pattern has no `{name}`");
                        Part::Name(Some(mark), name[1..].to_string())
                    }
                    kind => Part::Fixed(kind),
                };
                (part, len)
            }
        };
        pieces.push(Piece { part, space });
        space = false;
        rest = &rest[len..];
    }
    ensure!(!pieces.is_empty(), "an empty template");
    Ok(pieces)
}

/// How the marks after a place say that a list stands there.
const JOINS: &[(&str, Join)] = &[
    ("{,}", Join::Commas),
    ("{,and}", Join::And),
    ("{,or}", Join::Or),
    ("{nor}", Join::Nor),
    ("{followed}", Join::Followed),
    ("{, and}", Join::EachAnd),
    ("{, or}", Join::EachOr),
    ("{•}", Join::Bullets),
    ("{•and}", Join::BulletsAnd),
    ("{•or}", Join::BulletsOr),
    ("{¶}", Join::Rows),
];

/// How long a place of a template is after its `$`.
pub fn hole_len(text: &str) -> usize {
    let word = |text: &str| text.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(text.len());
    let mut len = word(text);
    if let Some(after) =
        text[len..].strip_prefix(':').filter(|after| after.starts_with(|c: char| c.is_ascii_alphabetic()))
    {
        len += 1 + word(after);
    }
    len + JOINS.iter().find(|(mark, _)| text[len..].starts_with(mark)).map_or(0, |(mark, _)| mark.len())
}

/// A place of a template, after its `$`: `x`, `x:sum`, `x:Step`, `xs{,and}`, `xs:test{,or}`,
/// `x:rest`.
fn read_hole(text: &str, sorts: &BTreeMap<String, Sort>) -> Result<(Part, usize)> {
    let word = |t: &str| t.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(t.len());
    let mut len = word(text);
    let name = text[..len].to_string();
    let sort = *sorts.get(&name).with_context(|| format!("the pattern has no `${name}`"))?;
    let mut category = usual(sort).to_string();
    let mut capital = false;
    if let Some(after) = text[len..].strip_prefix(':')
        && after.starts_with(|c: char| c.is_ascii_alphabetic())
    {
        let end = word(after);
        category = after[..end].to_string();
        capital = category.starts_with(|c: char| c.is_ascii_uppercase());
        category = category.to_lowercase();
        len += 1 + end;
    }
    let join = JOINS.iter().find(|(mark, _)| text[len..].starts_with(mark));
    if let Some((mark, join)) = join {
        return Ok((Part::Items(name, category, *join), len + mark.len()));
    }
    let part = match (sort, category.as_str()) {
        (_, "rest") => Part::Rest(name),
        (_, "number") => Part::Number(name),
        (_, "words") => Part::Capitals(name),
        (_, "schema") => Part::Schema(name),
        (_, "title") => Part::Title(name),
        (_, "kind") if matches!(sort, Sort::Name) => Part::WordsOf(name),
        (_, "word") => Part::Name(None, name),
        (Sort::Name, _) => Part::Name(None, name),
        _ => Part::Hole(name, category, capital),
    };
    Ok((part, len))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::names::Names;
    use crate::{print, read};

    const BOOK: &str = "\
[atom]
@var($x)
  _$x_

[single]
$f of $n
  the $f of $n

[test]
$x is not $y
  $x is not $y
some a in $xs satisfies (some b in $xs satisfies (a is not b))
  $xs has two different entries {two}
";

    /// spec 010 FR2: evaluated twice, an operation gives two different Records, and the entries of both
    /// are never the same. A meaning that would do so with the one call of the text has no words.
    #[test]
    fn a_call_is_not_repeated() {
        let two = "some a in $xs satisfies (some b in $xs satisfies (a is not b))";
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let printed = |xs: &str| {
            let term = parse::cond(&two.replace("$xs", xs)).expect("a condition");
            book.print(&term, "test", &vec![])
        };
        assert_eq!(printed("xs").expect("a name can stand twice"), "_xs_ has two different entries");
        assert!(printed("Entries of n").is_err());
        let once = BOOK.replace(
            two,
            &two.replace("$xs", "l")
                .replacen("some a", "some l in « $xs » satisfies (some a", 1)
                .replacen("))", ")))", 1),
        );
        let book = Phrasebook::parse(&once).expect("the phrasebook reads");
        let term = "some l in « Entries of n » satisfies (some a in l satisfies (some b in l satisfies (a is not b)))";
        let term = parse::cond(term).expect("a condition");
        let words = book.print(&term, "test", &vec![]).expect("it is evaluated once");
        assert_eq!(words, "the Entries of _n_ has two different entries");
    }

    /// spec 020 FR1: code with `<` in it is as long as it is written, not as long as it is printed.
    #[test]
    fn code_in_a_template_has_its_own_length() {
        let words = "Let _x_ be `<a>`, and stop.";
        let book = format!("[atom]\n@var($x)\n  _$x_\n[line]\nlet x = Tag()\n  {words}\n");
        let book = Phrasebook::parse(&book).expect("the phrasebook reads");
        let vocabulary = crate::vocabulary::Vocabulary::default();
        let language = read::Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
        let readings = read::every(language, "line", &words.into()).expect("it is short");
        assert_eq!(readings.iter().map(|(term, _)| print::step(term)).collect::<Vec<_>>(), ["let x = Tag()"]);
    }

    /// spec 010 FR2, FR3: where the words name no operation, the meaning calls none, unless the phrasebook
    /// says why it does.
    #[test]
    fn a_call_is_named() {
        let phrase = "[step]\nperform Define($x)\n  create the property $x\n";
        let of = |more: &str| Phrasebook::parse(&format!("{more}{phrase}")).map(|_| ());
        let error = of("[unnamed]\n").expect_err("the words do not name it").to_string();
        assert_eq!(error, "phrasebook line 4: the words do not name Define");
        assert!(of("").is_ok(), "it calls operations by other words than their names");
        assert!(of("[unnamed]\nDefine: “create the property”\n").is_ok());
        assert!(of("[unnamed]\n[host]\nsec-a: host operation Define(x: String): ~unused~\n").is_ok());
        let named = phrase.replace("create the property $x", "perform Define($x)");
        assert!(Phrasebook::parse(&named).is_ok());
    }

    /// spec 020 FR1: `[slots]` and `[attributes]` are short for the phrases about what an object has, and a phrasebook goes
    /// on with the one of the Infra Standard.
    #[test]
    fn members_are_short_for_phrases() {
        let own = "[slots]\ndispatch flag\nrealm = Realm\n[attributes]\ntype\n";
        let infra = "[atom]\n@var($x)\n  _$x_\n[single]\nthe other $x\n  $x\n";
        let infra = infra.split("[single]").next().expect("the part before it");
        let book =
            Phrasebook::parse(own).expect("it reads").then(Phrasebook::parse(infra).expect("it reads"));
        for (words, term) in [
            ("_event_'s dispatch flag", "event.[[dispatch flag]]"),
            ("_event_'s realm", "event.[[Realm]]"),
            ("_event_'s `type` attribute value", "event.[[type]]"),
            ("_event_'s `type` attribute", "event.[[type]]"),
            ("_event_'s `type`", "event.[[type]]"),
        ] {
            let readings = read::read(&book, &Names::default(), "single", words).expect("it is short");
            assert_eq!(readings.iter().map(print::expr).collect::<Vec<_>>(), [term], "{words}");
        }
    }

    /// spec 010 FR2: the name of a type alone has the usual words, and what it is can stand behind it. What it is does not have the name itself
    /// in it, on no way round.
    #[test]
    fn a_type_has_a_name_and_a_meaning() {
        let of = |types: &str| Phrasebook::parse(&format!("[typenames]\n{types}\n"));
        let book = of("hat\numbrella = String | hat\ntie | the tie | ties of silk | hat").expect("it reads");
        let print = |category: &str, name: &str| {
            book.print(&parse::ty(name).expect("a type"), category, &vec![]).expect("it has words")
        };
        assert_eq!((print("type", "hat"), print("types", "hat")), ("a hat".to_string(), "hats".to_string()));
        assert_eq!(print("type", "umbrella"), "an umbrella");
        assert_eq!(
            (print("type", "tie"), print("types", "tie")),
            ("the tie".to_string(), "ties of silk".to_string())
        );
        let names: Vec<&str> = book.types.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["umbrella", "tie"]);
        let error = of("hat = List of tie\ntie = hat | String").err().expect("it goes round").to_string();
        assert!(error.contains("says what `hat` is with `hat` itself"), "{error}");
        assert!(of("hat = hat").is_err());
        // Another meaning for a name that has one, from the generator or from a phrasebook before this one.
        for twice in ["code unit = String", "hat = String\nhat = List of String"] {
            let error = of(twice).err().expect("it has one").to_string();
            assert!(error.contains("which has a meaning already"), "{error}");
        }
    }

    /// spec 020 FR1: what the Infra Standard says of the name of a type holds in every text that says nothing else of it.
    #[test]
    fn a_name_of_a_type_means_the_same_in_the_texts_after() {
        let of = |types: &str| Phrasebook::parse(&format!("[typenames]\n{types}\n")).expect("it reads");
        let infra = of("byte sequence = source text\nhat = String");
        let book = of("hat = Number\ntie = String").then(infra);
        let types: Vec<String> =
            book.types.iter().map(|(name, meaning)| format!("{name}: {}", print::ty(meaning))).collect();
        assert_eq!(types, ["hat: Number", "tie: String", "byte sequence: source text"]);
    }

    /// spec 010 FR2, FR3: a list can be joined with “, and” or “, or” between any two of its items.
    #[test]
    fn a_list_is_joined_in_several_ways() {
        let text = format!(
            "{BOOK}\n[both]\n@and($cs)\n  $cs:test{{, and}}\n\n[either]\n@or($cs)\n  $cs:both{{, or}}\n"
        );
        let book = Phrasebook::parse(&text).expect("the phrasebook reads");
        let term = parse::cond("a is not b and b is not c and c is not d").expect("a condition");
        let words = book.print(&term, "both", &vec![]).expect("it has words");
        assert_eq!(words, "_a_ is not _b_, and _b_ is not _c_, and _c_ is not _d_");
        let read = read::read(&book, &crate::names::Names::default(), "cond", &words).expect("it reads");
        assert_eq!(read, std::slice::from_ref(&term));
        assert_eq!(book.solve(&term, "both", &words), Some(vec![]));
    }

    /// spec 010 FR2: a meaning that the notation has no syntax of its own for is written with constructors, and an argument of one can be a list.
    #[test]
    fn a_constructor_has_lists() {
        let text = format!("{BOOK}\n[line]\n@set($x, @prim(neg, [@var($n)]))\n  Set $x:atom to minus $n.\n");
        let book = Phrasebook::parse(&text).expect("the phrasebook reads");
        let term = parse::line("set a = - b").expect("a step").0;
        assert_eq!(book.print(&term, "line", &vec![]).expect("it has words"), "Set _a_ to minus b.");
        for (wrong, why) in [
            ("@set($x, @prim(neg, @var($n)", "`,` or `)` expected"),
            ("@set($x, @prim(neg, [@var($n)))", "`,` or `]` expected"),
            ("@set($x)", "`set` has 2 arguments"),
        ] {
            let error = read_pattern("line", wrong).expect_err("it is no pattern").to_string();
            assert!(error.contains(why) || error.contains("without end"), "{wrong}: {error}");
        }
    }

    /// spec 010 FR3, spec 002 FR10: a part is looked for once at each place, however many ways there are to say what is around it. Without that,
    /// this line takes longer than anybody waits: each pair of parentheses made it take 2.7 times as long.
    #[test]
    fn parentheses_in_one_another_are_solved_once() {
        let book = "[atom]\n@var($x)\n  _$x_\n$x\n  ($x:sum) {parens}\n\n[product]\n$a * $b\n  $a:product × $b:power\n\n[sum]\n$a + $b\n  $a:sum + $b:product\n";
        let book = Phrasebook::parse(book).expect("the phrasebook reads");
        let term = |depth| {
            let code = (0..depth).fold("a".to_string(), |code, _| format!("({code} + b) * c"));
            parse::expr(&code).expect("a term")
        };
        let words = book.print(&term(2), "sum", &vec![]).expect("it has words");
        assert_eq!(words, "((_a_ + _b_) × _c_ + _b_) × _c_");
        let term = term(60);
        let words = book.print(&term, "sum", &vec![]).expect("it has words");
        assert_eq!(book.solve(&term, "sum", &words), Some(vec![]));
        assert_eq!(book.solve(&term, "sum", &words.replacen("_a_", "_d_", 1)), None);
    }

    /// spec 010 FR2: a table that steps look something up in, with the numbers of its columns, and whether steps name them.
    #[test]
    fn tables_have_columns() {
        let of =
            |line: &str| Phrasebook::parse(&format!("[tables]\n{line}\n")).map(|book| book.tables[0].clone());
        let looked = |columns: &[usize], by_name| Looked {
            id: "table-a".into(),
            columns: columns.to_vec(),
            by_name,
            has_plain_keys: false,
        };
        assert_eq!(of("table-a: 1 3").expect("it reads"), looked(&[0, 2], false));
        assert_eq!(of("table-a: 1 3 by name").expect("it reads"), looked(&[0, 2], true));
        assert_eq!(of("table-a: 2 3 5").expect("it reads"), looked(&[1, 2, 4], true));
        assert!(of("table-a: 0 1").is_err() && of("table-a").is_err());
    }

    /// spec 010 FR10: what a schema is below, which fields objects have and which columns a table has is said once of each name. Two texts can say the
    /// same of one, and not two things.
    #[test]
    fn two_lines_about_a_name_say_the_same() {
        let of = |section: &str, one: &str, two: &str| {
            let texts = [format!("[{section}]\n{one}\n"), format!("[{section}]\n{two}\n")];
            Phrasebook::of_texts(&texts, false).map_err(|error| format!("{error:#}"))
        };
        assert_eq!(of("parents", "Top Hat: Hat", "Top Hat: Hat").expect("they agree").parents.len(), 1);
        assert_eq!(of("created", "a hat: [[Size]]", "a hat: [[Size]]").expect("they agree").slots.len(), 1);
        assert_eq!(of("tables", "table-a: 1 3", "table-a: 1 3").expect("they agree").tables.len(), 1);
        for (section, one, two, expected) in [
            ("parents", "Top Hat: Hat", "Top Hat: Lid", "another line says something else of `Top Hat`"),
            (
                "created",
                "a hat: [[Size]]",
                "a hat: [[Weight]]",
                "another line says something else of `a hat`",
            ),
            ("forms", "a hat: [[Size]]", "a hat: [[Size]]?", "another line says something else of `a hat`"),
            ("tables", "table-a: 1 3", "table-a: 1 2", "the table has other columns already"),
        ] {
            let error = of(section, one, two).err().expect("they do not agree");
            assert!(error.contains(expected), "{error}");
        }
    }

    /// spec 010 FR3: a wording is only used where it prints as itself: one without a label that is not the usual one, or with the label of an
    /// earlier phrase for the same term, does not.
    #[test]
    fn a_wording_that_would_not_be_printed_is_none() {
        let with = |more: &str| {
            let book =
                Phrasebook::parse(&format!("{BOOK}\n[test]\n$x is not $y\n{more}\n")).expect("it reads");
            let term = parse::cond("a is not b").expect("a condition");
            let choices = book.solve(&term, "test", "_a_ differs from _b_");
            choices.map(|choices| book.print(&term, "test", &choices).expect("it has words"))
        };
        assert_eq!(with("  $x differs from $y"), None);
        assert_eq!(with("  $x and $y differ {differ}\n  $x differs from $y {differ}"), None);
        let shown = with("  $x and $y differ {differ}\n  $x differs from $y {from}");
        assert_eq!(shown.as_deref(), Some("_a_ differs from _b_"));
    }
}
