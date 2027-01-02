//! Reading the standard's prose with the phrasebook: words to terms.
//!
//! This is the phrasebook used backwards. It gives a first draft when a clause is transcribed; what
//! it gives is not trusted. The notation that is committed is, and it is checked by printing
//! (`check.rs`).
//!
//! The phrases are a grammar whose categories are levels of precedence (`phrase::ROWS`). A phrase
//! that ends in a place, such as “the substring of S from i to $b”, takes as much as that place can
//! hold: nothing of the same row can follow it unless it could not be a part of the place.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use anyhow::{Result, ensure};
use notation::prose::{self, Kind, Mark, Text, Token};
use notation::whatwg;

use crate::names::Names;
use crate::once;
use crate::parse;
use crate::phrase::{
    CALL, FLAG, Join, Part, Phrase, Phrasebook, Piece, ROWS, TABLE, mark_of, same, schema_named,
};
use crate::term::{NOT_GIVEN, Term};
use crate::trace::{self, Cost};
use crate::vocabulary::{self, CONNECTIVES, Meaning, Operation, Vocabulary};

/// What the places of a pattern were found to be.
type Found = Vec<(String, Term)>;

/// For each row of categories, the level of the widest place that is open at the end of a reading:
/// something of the row can only follow at a narrower one. `CLOSED` where nothing is open.
pub type Open = [u8; ROWS.len()];

pub const CLOSED: Open = [u8::MAX; ROWS.len()];

/// A term read from some tokens: where it ends, what it is, how narrow its category is, and what is
/// open at its end.
#[derive(Clone)]
pub struct Read {
    pub end: usize,
    pub term: Term,
    level: usize,
    pub open: Open,
    /// How much of the text its phrases do not say themselves.
    pub cost: Cost,
    /// Whether its last words are what an “of” is about: in “the origin of _window_'s associated `Document`” (HTML §7.2.2.6) the `'s` belongs to
    /// _window_.
    of: bool,
}

/// More readings than this for one place mean the phrasebook is too loose. The line is refused then:
/// those that were not looked at could be others that fit.
pub const READINGS: usize = 4000;

/// Reads one line of prose.
pub struct Reader<'a> {
    book: &'a Phrasebook,
    /// What the links of the line mean, and the standard that it is in.
    links: Option<(&'a Vocabulary, &'a str)>,
    own: Option<&'a Own>,
    /// The operations that there are, when a word that is none can not be one.
    names: Option<&'a Names>,
    tokens: Vec<Token>,
    /// Readings by row of categories and place.
    known: RefCell<HashMap<(usize, usize), Readings>>,
    /// Its number, while the parts of readings are kept (`trace.rs`).
    id: usize,
    /// The reader that asked this one, and where each token comes from there: another one reads a sentence that says one thing of several with
    /// each of them. None for a word that the text does not have.
    asked_by: Option<usize>,
    origin: Vec<Option<usize>>,
    /// Whether a place had more than `READINGS`.
    pub too_many: Cell<bool>,
    /// The furthest token that a part of a phrase was looked for at.
    furthest: Cell<usize>,
    /// Whether the sentence says what something holds.
    asks_what_is_held: Cell<bool>,
}

type Readings = Rc<Vec<Read>>;

/// A list that was read: where it ends, its items, what is open at its end, and its cost.
type Items = (usize, Vec<Term>, Open, Cost);

/// A token, and where it stands in the line when it does.
type Placed = (Token, Option<usize>);

/// Several things that one predicate is said of.
struct Several {
    /// The tokens of each with their places in the line, and whether it is an argument that can be left out.
    subjects: Vec<(Vec<Placed>, bool)>,
    /// Whether it is said of one of them, or of all.
    any: bool,
    /// “neither _a_ nor _b_ is …”: its opposite is said of all.
    denied: bool,
    /// The place of the verb.
    end: usize,
}

/// The words in front of several things, whether what follows holds for one of them or for all, whether it is denied, and the words
/// that can stand in front of the last one.
const QUANTIFIERS: &[(&[&str], bool, bool, &[&str])] = &[
    (&["either", "of"], true, false, &["or", "and"]),
    (&["either"], true, false, &["or"]),
    (&["any", "of"], true, false, &["or", "and"]),
    (&["one", "of"], true, false, &["or", "and"]),
    (&["one", "or", "more", "of"], true, false, &["or", "and"]),
    (&["one", "or", "both", "of"], true, false, &["or", "and"]),
    (&["at", "least", "one", "of"], true, false, &["or", "and"]),
    (&["both", "of"], false, false, &["and"]),
    (&["both"], false, false, &["and"]),
    (&["all", "of"], false, false, &["and"]),
    (&["each", "of"], false, false, &["and"]),
    (&["neither", "of"], false, true, &["nor", "or", "and"]),
    (&["neither"], false, true, &["nor"]),
    (&["none", "of"], false, true, &["nor", "or", "and"]),
];

/// The row of a category, and its level in it.
fn row_of(category: &str) -> Option<(usize, usize)> {
    ROWS.iter().enumerate().find_map(|(r, row)| row.iter().position(|c| *c == category).map(|at| (r, at)))
}

/// The readings of a text as a category. More than one means that the phrasebook is ambiguous there.
pub fn read(book: &Phrasebook, names: &Names, category: &str, text: &str) -> Result<Vec<Term>> {
    let readings =
        counted(book, Some(names), None, None, category, &text.into())?.into_iter().map(|(term, _)| term);
    // In ECMA-262 only an alias holds a closure that is called.
    Ok(readings.filter(|term| !applies_a_field(term)).collect())
}

/// What a phrase costs in a reading, and a name that it only has a place for.
const PHRASE: usize = 1000;
const NAME: usize = 1;
/// What a link says as its definition has it. It is what the standard itself says about the words, so it comes first.
const LINK: usize = PHRASE - 100;
/// An optional argument that is not there, in front of one that is.
const LEFT_OUT: usize = 20;

/// The words of a web standard: its phrasebook, and what its links mean.
#[derive(Clone, Copy)]
pub struct Language<'a> {
    pub book: &'a Phrasebook,
    pub vocabulary: &'a Vocabulary,
    pub standard: &'a str,
    /// Whose steps a line is of, when they are those of an interface's member.
    pub own: Option<&'a Own>,
}

/// Whose steps some lines are: what “this”, a slot without an object and the names of arguments are about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Own {
    /// The interface that has the member: `CanvasRenderingContext2D`. Empty for other algorithms, which have only arguments.
    pub interface: String,
    /// Whether there is an object: a static member has none.
    pub has_this: bool,
    /// The arguments in order, and whether each can be left out.
    pub arguments: Vec<(String, bool)>,
    /// What “it” and “its” are in the only step of an algorithm that a sentence says, where nothing in the step is meant: “A node is ⟦alone⟧ if its
    /// parent is null.”
    pub it: Option<String>,
}

impl<'a> Language<'a> {
    /// The same words in the steps of a member.
    pub fn of(self, own: Option<&'a Own>) -> Language<'a> {
        Language { own, ..self }
    }
}

/// Whether a type of Web IDL has strings as its values.
fn of_strings(name: &str) -> bool {
    matches!(name, "DOMString" | "USVString" | "ByteString" | "CSSOMString")
}

/// All readings with what they cost, the least first. The readings with the largest phrases cost least: where a phrase says as a whole
/// what others say together, it is the one that is meant. The web standards need this rule, because their words leave to the reader
/// what a thing is: “append _attribute_ to _element_” is not about a list. An operation can be one of another standard, so an unknown
/// one is a reading here. Where a line has several readings, somebody has to look at which one is meant.
pub fn every(language: Language, category: &str, text: &Text) -> Result<Vec<(Term, Cost)>> {
    let Language { book, vocabulary, standard, own } = language;
    let mut readings = counted(book, None, Some((vocabulary, standard)), own, category, text)?;
    readings.sort_by_key(|(_, cost)| *cost);
    Ok(readings)
}

/// Where the readings of a line end that do not get to its end: the words after the longest parts of it that are read, which are
/// the ones that nothing is known for.
pub fn stuck(language: Language, text: &Text) -> String {
    let Language { book, vocabulary, standard, own } = language;
    let (known, too_many, asks_what_is_held) = Default::default();
    let furthest = Cell::new(0);
    let tokens = prepared(Some((vocabulary, standard)), own, text.tokens());
    let reader = Reader {
        book,
        links: Some((vocabulary, standard)),
        own,
        names: None,
        tokens,
        known,
        id: 0,
        asked_by: None,
        origin: vec![],
        too_many,
        furthest,
        asks_what_is_held,
    };
    reader.readings("line", 0, true);
    let at = reader.furthest.get();
    if reader.too_many.get() {
        return "(too many readings)".to_string();
    }
    let from = at.min(reader.tokens.len());
    let words = |tokens: &[Token]| prose::untokenize(tokens);
    let linked = reader.tokens[from..].first().and_then(|t| t.link.as_ref()).map(|link| {
        let target = vocabulary::target(standard, &link.target);
        let what = match vocabulary.meaning(&target) {
            Some(Meaning::Operation(op)) if op.by_hand => "by hand",
            Some(Meaning::Operation(_)) => "operation",
            Some(Meaning::Condition(_)) => "condition",
            Some(Meaning::Member(_) | Meaning::Entry(_) | Meaning::Called(_)) => "member",
            Some(Meaning::Value(_)) => "value",
            Some(Meaning::Interface(_) | Meaning::Thing(_) | Meaning::Kind(_)) => "thing",
            Some(Meaning::Element(_)) => "element",
            Some(Meaning::Attribute(_)) => "attribute",
            None => "unknown",
        };
        format!(" ⟨{target}: {what}⟩")
    });
    format!(
        "{}{}",
        words(&reader.tokens[from..(from + 6).min(reader.tokens.len())]),
        linked.unwrap_or_default()
    )
}

/// A term as a line has it, with what only the whole of it says: `in_place` and `of_idl`.
pub fn finished(vocabulary: &Vocabulary, term: &Term) -> Term {
    of_idl(&in_place(term), vocabulary)
}

/// The readings of a text as a category, each with its cost.
fn counted(
    book: &Phrasebook,
    names: Option<&Names>,
    links: Option<(&Vocabulary, &str)>,
    own: Option<&Own>,
    category: &str,
    text: &Text,
) -> Result<Vec<(Term, Cost)>> {
    let (known, too_many, furthest) = Default::default();
    let asks_what_is_held = Cell::new(category == "holds");
    let tokens = prepared(links, own, text.tokens());
    let origin = (0..tokens.len()).map(Some).collect();
    let reader = Reader {
        book,
        links,
        own,
        names,
        tokens,
        known,
        id: trace::reader(),
        asked_by: None,
        origin,
        too_many,
        furthest,
        asks_what_is_held,
    };
    let end = reader.tokens.len();
    let mut out: Vec<(Term, Cost)> = Vec::new();
    if category == "line"
        && let Some(claim) = text.strip_prefix("Assert: ").and_then(|t| t.strip_suffix('.'))
        && book.claims.iter().any(|known| known == claim)
    {
        return Ok(vec![(Term::node("claim", vec![Term::word(claim)]), Cost::of(PHRASE))]);
    }
    // “Let _a_ be a new map and let _b_ be a new map” says it twice.
    let lets = reader.tokens.iter().filter(|token| token.text().eq_ignore_ascii_case("let")).count();
    for read in reader.readings(category, 0, true).iter().filter(|r| r.end == end) {
        let term =
            links.map_or_else(|| in_place(&read.term), |(vocabulary, _)| finished(vocabulary, &read.term));
        let read = Read { term, ..read.clone() };
        match out.iter_mut().find(|(term, _)| *term == read.term) {
            Some((_, cost)) => *cost = read.cost.min(*cost),
            None if sensible(&read.term) && (lets > 1 || !calls_for_each(&read.term)) => {
                out.push((read.term.clone(), read.cost))
            }
            None => {}
        }
    }
    ensure!(!reader.too_many.get(), "more than {READINGS} readings of a part as {category}: {text}");
    reader.keep();
    Ok(out)
}

/// The name of the operation that says whether something is of a kind: `IsAClassicScript`, `IsAnOrigin`, and `IsEditable` for what has no article.
fn asks_for(kind: &str, has_article: bool) -> String {
    let mut letters = kind.chars();
    let (first, second) = (letters.next().unwrap_or_default(), letters.next().unwrap_or_default());
    // The letters of an abbreviation are read by their names: “an HTTPS scheme”, “an SVG element”, but “a MIME type”.
    let is_spelled = second.is_ascii_uppercase() && !kind.starts_with("MIME");
    let has_vowel = match first {
        'A' | 'E' | 'I' | 'O' => true,
        'U' => second == 'n' && letters.next() != Some('i'),
        _ => is_spelled && "FHLMNRSX".contains(first),
    };
    format!(
        "Is{}{kind}",
        if !has_article {
            ""
        } else if has_vowel {
            "An"
        } else {
            "A"
        }
    )
}

/// “_x_'s ⟦`usage`⟧”, for a member of a dictionary, which is an ordered map.
fn entry_of(map: &Term, name: &str) -> Term {
    Term::node("index", vec![map.clone(), Term::node("string", vec![Term::word(name)])])
}

/// “_x_ is a `double`”, “_x_ is a `FooInit` dictionary”: a value of such a type is no object with a slot, so what it is comes from Web IDL.
/// And “_x_[*"y"*] is present” asks whether the map has that entry (Infra §5.2): nothing is there to look at when it does not.
fn of_idl(term: &Term, vocabulary: &Vocabulary) -> Term {
    let has_entry = |term: &Term| match term {
        Term::Node("present", parts) => match &parts[0] {
            Term::Node("index", of) if !of[1].is("math") => Some(Term::node(
                "call",
                vec![
                    Term::word("MapHas"),
                    Term::List(of.iter().map(|part| of_idl(part, vocabulary)).collect()),
                ],
            )),
            _ => None,
        },
        _ => None,
    };
    // “(_a_, _b_) is (true, false)”, “_x_ is « »”: a tuple is its items, and a list that a step makes is none that was there before.
    let is_like = |term: &Term| match term {
        Term::Node("is", parts) => {
            let [a, b] = [&parts[0], &parts[1]].map(|part| of_idl(part, vocabulary));
            match (&a, &b) {
                (thing, Term::Node("list", items)) | (Term::Node("list", items), thing)
                    if items[0].parts().is_empty() =>
                {
                    Some(Term::node("pred", vec![Term::word("isEmpty"), Term::List(vec![thing.clone()])]))
                }
                (Term::Node("list", _), _) | (_, Term::Node("list", _)) => {
                    let same = Term::node("call", vec![Term::word("AreTheSame"), Term::List(vec![a, b])]);
                    Some(Term::node("is", vec![same, Term::node("true", vec![])]))
                }
                _ => None,
            }
        }
        _ => None,
    };
    match term {
        Term::Node("is", _) if let Some(like) = is_like(term) => like,
        Term::Node("not", parts) if let Some(like) = is_like(&parts[0]) => match like {
            Term::Node("is", of) => Term::node("is", vec![of[0].clone(), Term::node("false", vec![])]),
            other => Term::node("not", vec![other]),
        },
        Term::Node("present", _) if let Some(has) = has_entry(term) => {
            Term::node("is", vec![has, Term::node("true", vec![])])
        }
        Term::Node("not", parts) if let Some(has) = has_entry(&parts[0]) => {
            Term::node("is", vec![has, Term::node("false", vec![])])
        }
        // `SVGPoint` is another name of `DOMPoint`, whose objects have the slot.
        Term::Node("tslot", parts) if parts[0].text() == "Object" => {
            let name = vocabulary.interface_named(parts[1].text()).unwrap_or(parts[1].text());
            Term::node("tslot", vec![parts[0].clone(), Term::word(name)])
        }
        Term::Node("call", parts)
            if parts[0].text() == "TheInterface"
                && let [Term::Node("string", name)] = parts[1].parts()
                && let Some(own) = vocabulary.interface_named(name[0].text()) =>
        {
            let own = Term::node("string", vec![Term::word(own)]);
            Term::node("call", vec![parts[0].clone(), Term::List(vec![own])])
        }
        // “a new `GPUExtent3DDict`”: a dictionary is no object of an interface (Web IDL §2.7).
        Term::Node("call", parts)
            if parts[0].text() == "NewObject"
                && let [Term::Node("call", of)] = parts[1].parts()
                && of[0].text() == "TheInterface"
                && let [name @ Term::Node("string", words)] = of[1].parts()
                && vocabulary.is_a_dictionary(words[0].text()) =>
        {
            Term::node("call", vec![Term::word("ANewDictionary"), Term::List(vec![name.clone()])])
        }
        Term::Node("isa", parts) => {
            let name = match &parts[1] {
                Term::Node("tslot", of) => Some(of[1].text()).filter(|name| vocabulary.is_a_value_type(name)),
                _ => None,
            };
            let Some(name) = name else {
                return Term::Node("isa", parts.iter().map(|part| of_idl(part, vocabulary)).collect());
            };
            let ty = Term::node(
                "call",
                vec![
                    Term::word("TheIDLType"),
                    Term::List(vec![Term::node("string", vec![Term::word(name)])]),
                ],
            );
            let asks = Term::node(
                "call",
                vec![Term::word("IsAValueOfTheIDLType"), Term::List(vec![of_idl(&parts[0], vocabulary), ty])],
            );
            Term::node("is", vec![asks, Term::node("true", vec![])])
        }
        // “is not a `double`”
        Term::Node("not", parts) if parts[0].is("isa") => match of_idl(&parts[0], vocabulary) {
            Term::Node("is", of) => Term::node("is", vec![of[0].clone(), Term::node("false", vec![])]),
            inner => Term::node("not", vec![inner]),
        },
        Term::Node(head, parts) => {
            Term::Node(head, parts.iter().map(|part| of_idl(part, vocabulary)).collect())
        }
        Term::List(parts) => Term::List(parts.iter().map(|part| of_idl(part, vocabulary)).collect()),
        other => other.clone(),
    }
}

/// “append _x_ to _y_” makes _y_ what it is with _x_ at its end: `set y = Appended(y, x)`, for a string, a byte sequence or a list. What
/// an operation gives has no place where another value can be put, so there it can only be a list, which gets the item.
fn in_place(term: &Term) -> Term {
    if let Term::Node("set", parts) = term
        && let Term::Node("call", call) = &parts[1]
        && matches!(call[0].text(), "Appended" | "Prepended")
        && !matches!(&parts[0], Term::Node("var" | "field" | "index", _))
    {
        let act = if call[0].text() == "Appended" { "append" } else { "prepend" };
        let item = call[1].parts()[1].clone();
        return Term::node("act", vec![Term::word(act), Term::List(vec![item, parts[0].clone()])]);
    }
    match term {
        // A string that is one string: “starts with *"?"*”.
        Term::Node("call", parts)
            if parts[0].text() == "ConcatenationOf" && string_of(&parts[1]).is_some() =>
        {
            string_of(&parts[1]).expect("just seen").clone()
        }
        // “_method_ starts with ``x``” is about bytes.
        Term::Node("call", parts)
            if matches!(parts[0].text(), "StartsWith")
                && string_of(&Term::List(vec![parts[1].parts()[1].clone()]))
                    .is_some_and(|s| s.is("text"))
                || matches!(parts[0].text(), "StartsWith")
                    && parts[1].parts()[1]
                        .parts()
                        .get(1)
                        .and_then(string_of)
                        .is_some_and(|s| s.is("text")) =>
        {
            Term::node("call", vec![Term::word("ByteSequenceStartsWith"), in_place(&parts[1])])
        }
        // “_s_ contains U+003A (:)”: a list has no code point in it by itself, and a string has them as its parts.
        Term::Node("contains", parts) if parts[1].is("codepoint") => {
            let c = Term::node("var", vec![Term::word("c")]);
            let all = Term::node(
                "call",
                vec![Term::word("StringToCodePoints"), Term::List(vec![in_place(&parts[0])])],
            );
            Term::node("some", vec![Term::word("c"), all, Term::node("is", vec![c, parts[1].clone()])])
        }
        // “_s_, _t_ and _u_” can be put together in two ways, and says one thing.
        Term::Node("steps", parts) => {
            let flat = parts[0].parts().iter().map(in_place).flat_map(|step| match step {
                Term::Node("steps", parts) => parts[0].parts().to_vec(),
                one => vec![one],
            });
            let mut steps: Vec<Term> = flat.collect();
            // “throw a `QuotaExceededError` and terminate the algorithm”: the second only says what the first does.
            let ends = Term::node("return", vec![Term::node("enum", vec![Term::word("unused")])]);
            if steps.last() == Some(&ends) && steps.iter().rev().nth(1).is_some_and(parse::leaves) {
                steps.pop();
            }
            match steps.len() {
                1 => steps.remove(0),
                _ => Term::node("steps", vec![Term::List(steps)]),
            }
        }
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(in_place).collect()),
        Term::List(parts) => Term::List(parts.iter().map(in_place).collect()),
        _ => term.clone(),
    }
}

/// Two aliases with one call each: “Let _a_ and _b_ be the result of …” calls once.
fn calls_for_each(term: &Term) -> bool {
    let same_call = |steps: &[Term]| match steps {
        [a @ Term::Node("let", x), b @ Term::Node("let", y)] => {
            a != b && x[1] == y[1] && matches!(x[1], Term::Node("call" | "try" | "bang" | "method", _))
        }
        _ => false,
    };
    matches!(term, Term::Node("steps", parts) if same_call(parts[0].parts()))
        || term.parts().iter().any(calls_for_each)
}

/// Whether a reading asks for an object with the slot of an interface that nothing declares. A type of values stands there until `finished`.
fn asks_for_no_interface(term: &Term, vocabulary: &Vocabulary) -> bool {
    match term {
        Term::Node("tslot", parts) if parts[0].text() == "Object" => {
            let name = parts[1].text();
            let is_there = vocabulary.interface_named(name).is_some() || vocabulary.is_a_value_type(name);
            !matches!(parts[1], Term::Meta(_)) && !is_there
        }
        _ => term.parts().iter().any(|part| asks_for_no_interface(part, vocabulary)),
    }
}

/// “either a or b” and “is one of …” with only one side.
fn is_a_choice_of_one(term: &Term) -> bool {
    match term {
        Term::Node("and" | "or" | "teither", parts) => {
            matches!(&parts[0], Term::List(items) if items.len() < 2)
        }
        Term::Node("isoneof", parts) => matches!(&parts[1], Term::List(items) if items.len() < 2),
        _ => false,
    }
}

/// The string or the byte sequence that is the only one of a list.
fn string_of(items: &Term) -> Option<&Term> {
    let items = match items {
        Term::List(items) => items.as_slice(),
        Term::Node("list", parts) => parts[0].parts(),
        _ => return None,
    };
    match items {
        [one @ Term::Node("string" | "text", _)] => Some(one),
        [Term::Node("list", parts)] => match parts[0].parts() {
            [one @ Term::Node("string" | "text", _)] => Some(one),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a condition about _c_ is one about a code point: what it is compared with is one too, or a class asks for it.
fn is_about_a_code_point(condition: &Term) -> bool {
    let is_c = |term: &Term| matches!(term, Term::Node("var", name) if name[0].text() == "c");
    match condition {
        Term::Node("is", parts) if is_c(&parts[0]) => parts[1].is("codepoint"),
        Term::Node("isoneof", parts) if is_c(&parts[0]) => {
            parts[1].parts().iter().all(|item| item.is("codepoint"))
        }
        Term::Node("and" | "or", parts) => parts[0].parts().iter().all(is_about_a_code_point),
        Term::Node("not", parts) => is_about_a_code_point(&parts[0]),
        _ => true,
    }
}

/// Whether what a field holds is called in a term.
fn applies_a_field(term: &Term) -> bool {
    let here = matches!(term, Term::Node("apply", parts) if parts[0].is("field"));
    here || term.parts().iter().any(applies_a_field)
}

/// The names of the errors of the language (ECMA-262 §20.5.5 to §20.5.7, and the draft's §20.5.8), and those that WebAssembly adds in the same form (JavaScript Interface, “Error Objects”; JS Promise
/// Integration).
const NATIVE_ERRORS: &[&str] = &[
    "EvalError",
    "RangeError",
    "ReferenceError",
    "SyntaxError",
    "TypeError",
    "URIError",
    "AggregateError",
    "SuppressedError",
    "CompileError",
    "LinkError",
    "RuntimeError",
    "SuspendError",
];

/// The names of the exceptions of the web (Web IDL §2.8.1). `SyntaxError` is one of both: the link says which.
const DOM_EXCEPTIONS: &[&str] = &[
    "IndexSizeError",
    "HierarchyRequestError",
    "WrongDocumentError",
    "InvalidCharacterError",
    "NoModificationAllowedError",
    "NotFoundError",
    "NotSupportedError",
    "InUseAttributeError",
    "InvalidStateError",
    "SyntaxError",
    "InvalidModificationError",
    "NamespaceError",
    "InvalidAccessError",
    "TypeMismatchError",
    "SecurityError",
    "NetworkError",
    "AbortError",
    "URLMismatchError",
    "TimeoutError",
    "InvalidNodeTypeError",
    "DataCloneError",
    "EncodingError",
    "NotReadableError",
    "UnknownError",
    "ConstraintError",
    "DataError",
    "TransactionInactiveError",
    "ReadOnlyError",
    "VersionError",
    "OperationError",
    "NotAllowedError",
    "OptOutError",
];

/// The tokens of a line in one form. The name of an exception of the web is a string: “throw a `DataError`” is “throw a *"DataError"*”, as
/// Web IDL has them. A number in the marks of code is a number, and the name of an argument in them is that argument.
fn prepared(links: Option<(&Vocabulary, &str)>, own: Option<&Own>, tokens: Vec<Token>) -> Vec<Token> {
    let Some((_, standard)) = links else { return tokens };
    let word = |token: Option<&Token>| match token.map(|t| &t.kind) {
        Some(Kind::Plain(word)) => word.clone(),
        _ => String::new(),
    };
    let mut out: Vec<Token> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let mut token = token.clone();
        if let Kind::Marked(Mark::Code, name) = &token.kind {
            let is_linked = |target: &str| {
                token.link.as_ref().is_some_and(|link| vocabulary::target(standard, &link.target) == target)
            };
            let is_exception = DOM_EXCEPTIONS.contains(&name.as_str());
            let before = word(i.checked_sub(1).and_then(|i| tokens.get(i)));
            // “_options_'s `signal`”, “the `signal` member” are about something else that has the same name, and so are “the `x` and `y`
            // members of _corner_”.
            let is_code = |token: &&Token| {
                matches!(&token.kind, Kind::Marked(Mark::Code, _))
                    || matches!(&token.kind, Kind::Plain(word) if matches!(word.as_str(), "," | "and" | "or"))
            };
            let noun = tokens[i..].iter().find(|token| !is_code(token)).map(|token| word(Some(token)));
            let is_of_several = noun.is_some_and(|noun| {
                matches!(
                    noun.as_str(),
                    "attributes"
                        | "members"
                        | "properties"
                        | "fields"
                        | "slots"
                        | "methods"
                        | "events"
                        | "elements"
                )
            });
            // “An event named `message`” is no argument of that name either.
            let is_of_another = is_of_several
                || matches!(before.as_str(), "'s" | "." | "named")
                || matches!(
                    word(tokens.get(i + 1)).as_str(),
                    "attribute"
                        | "member"
                        | "property"
                        | "field"
                        | "slot"
                        | "method"
                        | "event"
                        | "element"
                        | "object"
                        | "."
                );
            if is_exception
                && (!NATIVE_ERRORS.contains(&name.as_str())
                    || is_linked(&format!("webidl#{}", name.to_lowercase())))
            {
                token.kind = Kind::Marked(Mark::Str, name.clone());
            } else if !name.is_empty() && name.len() < 16 && name.chars().all(|c| c.is_ascii_digit()) {
                token.kind = Kind::Plain(name.clone());
            } else if !is_of_another
                && own.is_some_and(|own| {
                    !own.interface.is_empty() && own.arguments.iter().any(|(known, _)| known == name)
                })
            {
                token.kind = Kind::Marked(Mark::Alias, name.clone());
            }
        }
        // “_settings_' origin”
        let is_plural = matches!(i.checked_sub(1).and_then(|i| tokens.get(i)).map(|t| &t.kind), Some(Kind::Marked(Mark::Alias, name)) if name.ends_with('s'));
        if is_plural
            && !token.space
            && token.kind == Kind::Plain("'".into())
            && tokens.get(i + 1).is_some_and(|next| next.space)
        {
            token.kind = Kind::Plain("'s".into());
        }
        out.push(token);
    }
    out
}

/// Whether a reading says something in the way the notation says it: a value is compared with `is`,
/// not with a type.
fn sensible(term: &Term) -> bool {
    let is_value = |t: &Term| t.is("tvalue");
    let is_node = |t: &Term| t.is("child") || t.is("thisnode");
    let odd = match term {
        Term::Node("isa", parts) => {
            is_value(&parts[1])
                || (parts[1].is("teither") && parts[1].parts()[0].parts().iter().all(is_value))
        }
        // “_s_ contains an ASCII digit or U+002E (.)”: the classes of code points.
        Term::Node("some" | "every", parts) if parts[0].text() == "c" => !is_about_a_code_point(&parts[2]),
        // “either a or b” has two sides.
        Term::Node("teither" | "and" | "or", parts) => parts[0].parts().len() < 2,
        Term::Node("isoneof", parts) => {
            parts[1].parts().len() < 2
                || is_node(&parts[0]) && parts[1].parts().iter().any(|t| t.is("string"))
        }
        // The text of a Parse Node is what can be a String, and what has code points. No node is one.
        Term::Node("is", parts) => is_node(&parts[0]) && parts[1].is("string"),
        Term::Node("call", parts) if parts[0].text() == "CodePointsToString" => {
            parts[1].parts().first().is_some_and(is_node)
        }
        // `! F(_x_).[[Y]]` is about the call: no field ends abruptly.
        Term::Node("bang" | "try", parts) => parts[0].is("field") && parts[0].parts()[0].is("call"),
        // “Perform ClearKeptObjects()” does what it says, and does not call what that gives.
        Term::Node("apply", parts) if parts[0].is("call") => true,
        // “running this's serialize steps” runs the steps: what “this” is has none of its own.
        Term::Node("apply", parts)
            if parts[1].parts().is_empty()
                && matches!(&parts[0], Term::Node("var", name) if name[0].text() == "thisObject") =>
        {
            true
        }
        // “running _node_'s x” runs x and not _node_, and a list of steps is run by its name.
        Term::Node("field", parts)
            if parts[0].is("apply")
                && parts[0].parts()[1].parts().is_empty()
                && parts[0].parts()[0].is("var") =>
        {
            true
        }
        // “Let _a_ and _b_ be null” gives both the same value, and “be the result of …” one each. A list of names in the notation takes one.
        Term::Node("lets", parts) => {
            let gives_several = |t: &Term| {
                let t = if matches!(t, Term::Node("try" | "bang", _)) { &t.parts()[0] } else { t };
                matches!(
                    t,
                    Term::Node(
                        "call"
                            | "method"
                            | "internal"
                            | "apply"
                            | "prim"
                            | "sdo"
                            | "field"
                            | "index"
                            | "list",
                        _
                    )
                ) || matches!(t, Term::Node("var", _)) && parts[0].parts().len() > 2
            };
            !gives_several(&parts[1])
        }
        // “a new `TypeError`” is an error of the language, and “a new `Event`” an object of an interface.
        Term::Node("prim", parts) if parts[0].text() == "newError" => {
            parts[1].parts().iter().any(|e| e.is("enum") && !NATIVE_ERRORS.contains(&e.parts()[0].text()))
        }
        Term::Node("call", parts) if parts[0].text() == "TheInterface" => {
            parts[1].parts().iter().any(|e| e.is("string") && NATIVE_ERRORS.contains(&e.parts()[0].text()))
        }
        // An interface has no fields: “`Document`'s page showing” is said of an object.
        Term::Node("field", parts) if matches!(&parts[0], Term::Node("call", inner) if inner[0].text() == "TheInterface") => {
            true
        }
        // “throw a *"open"*”, “a new *"x"*”: only the names of exceptions are.
        Term::Node("call", parts) if parts[0].text() == "NewDOMException" => {
            parts[1].parts().first().is_some_and(|e| {
                e.is("string")
                    && !DOM_EXCEPTIONS.contains(&e.parts()[0].text())
                    && e.parts()[0].text() != "QuotaExceededError"
            })
        }
        _ => false,
    };
    !odd && term.parts().iter().all(sensible)
}

/// Whether the last words of a phrase are something that a `'s` after them is said of: “the origin of _window_'s associated `Document`” (HTML
/// §7.2.2.6) is about the document's origin, and “_x_ plus _y_'s height” adds the height.
fn ends_with_of(template: &[Piece]) -> bool {
    let is_expression = |category: &str| {
        matches!(
            category,
            "expr" | "sum" | "product" | "power" | "prefix" | "single" | "cond" | "either" | "both" | "test"
        )
    };
    match template {
        [_, .., last] => match &last.part {
            Part::Hole(_, category, _) => is_expression(category),
            Part::Items(..) => true,
            _ => false,
        },
        _ => false,
    }
}

/// Whether a phrase goes on from its first part with `'s`, or with a `.` or a `[` right behind it: “the size of _x_.[[Items]]” is that of the items.
fn starts_with_possessive(phrase: &Phrase) -> bool {
    match phrase.template.get(1) {
        Some(Piece { part: Part::Fixed(Kind::Plain(word)), space }) => {
            word == "'s" || !space && phrase.template.len() > 2 && matches!(word.as_str(), "." | "[")
        }
        _ => false,
    }
}

/// Whether a phrase is a line that a standard's own phrasebook has. It is about sentences of that standard, so its words are read whatever
/// their links are. In any other phrase a word that some phrase reads by its link is not read without it.
fn is_own_line(phrase: &Phrase) -> bool {
    phrase.category == "line" && !phrase.general
}

/// What is open at the end of a phrase whose last part has the category and is open itself.
pub fn opened(category: &str, inner: Open) -> Open {
    let mut open = inner;
    if let Some((row, level)) = row_of(category) {
        open[row] = open[row].min(u8::try_from(level).expect("a row is short"));
    }
    open
}

impl Reader<'_> {
    /// The readings of a category at a token. Unless they are `last` in their phrase, something can
    /// follow them.
    pub fn readings(&self, category: &str, at: usize, last: bool) -> Vec<Read> {
        let Some((row, level)) = row_of(category) else { return vec![] };
        let all = self.row(row, at);
        let part = |(nth, read): (usize, &Read)| Read {
            cost: read.cost.as_part(trace::Part { reader: self.id, row, at, nth }),
            ..read.clone()
        };
        all.iter()
            .enumerate()
            .filter(|(_, r)| r.level >= level && (last || usize::from(r.open[row]) >= level))
            .map(part)
            .collect()
    }

    /// Keep what the reader has, when it is done.
    fn keep(&self) {
        let source = || trace::Source {
            known: self.known.borrow().clone(),
            asked_by: self.asked_by,
            origin: self.origin.clone(),
        };
        trace::done(self.id, source);
    }

    /// The readings of a row of categories at a token: first the phrases that do not start with a
    /// part of the same row, then, again and again, those that start with one already read.
    fn row(&self, row: usize, at: usize) -> Readings {
        let key = (row, at);
        if let Some(known) = self.known.borrow().get(&key) {
            return known.clone();
        }
        // While the row is being read at this place, a phrase that comes back to it finds nothing.
        self.known.borrow_mut().insert(key, Rc::new(vec![]));
        let mut reads: Vec<Read> = Vec::new();
        let phrases: Vec<(&Phrase, usize)> = self
            .book
            .phrases
            .iter()
            .filter(|p| p.read)
            .filter_map(|p| ROWS[row].iter().position(|c| *c == p.category).map(|level| (p, level)))
            .collect();
        let starts_with_row = |p: &Phrase| match &p.template[0].part {
            Part::Hole(_, category, _) | Part::Items(_, category, _) => {
                let category = match category.as_str() {
                    FLAG => "single",
                    CALL => "step",
                    category => category,
                };
                ROWS[row].iter().position(|c| *c == category)
            }
            _ => None,
        };
        let add = |reads: &mut Vec<Read>, mut read: Read| {
            // “_source_.⟦`buffer`⟧.⟦`size`⟧”: what the link leads to says whether it is a member of a dictionary, which is a map, or a slot of an object.
            if let Term::Node("field", parts) = &read.term
                && self.links.is_some()
                && let Some((Meaning::Entry(name), end)) =
                    read.end.checked_sub(1).and_then(|at| self.link(at))
                && end == read.end
                && name == parts[1].text()
            {
                read.term = entry_of(&parts[0], name);
            }
            // A choice of one is none. In a list each item would double the readings.
            if is_a_choice_of_one(&read.term) {
                return;
            }
            let covers = |r: &Read| {
                r.end == read.end
                    && r.level >= read.level
                    && r.open.iter().zip(&read.open).all(|(a, b)| a >= b)
                    && r.cost <= read.cost
                    && r.term == read.term
            };
            // “the length of _s_” is not an operation called `length`.
            if reads.iter().any(covers) || self.names.is_some_and(|names| !names.know(&read.term)) {
                return;
            }
            // In a text of the web `[[x]]` alone is what the object has, but in a list of names (`linked`).
            if self.links.is_some() && read.term.is("fieldname") && !self.is_a_slots_name(at) {
                return;
            }
            // “is a `u`” asks for an element, and no object has a slot of that name: a kind of object is an interface that some IDL declares.
            if self.links.is_some_and(|(vocabulary, _)| asks_for_no_interface(&read.term, vocabulary)) {
                return;
            }
            if reads.len() < READINGS {
                reads.push(read);
            } else {
                self.too_many.set(true);
            }
        };
        for (phrase, level) in &phrases {
            if starts_with_row(phrase).is_some() {
                continue;
            }
            // Words with their link say more than the same words without.
            let linked = phrase.template.iter().any(|piece| matches!(piece.part, Part::Linked(..)));
            let start = Cost::of(match (linked, phrase.general) {
                (true, _) => LINK - 10,
                (_, false) => PHRASE - 10,
                (_, true) => PHRASE,
            });
            for (end, found, open, cost) in
                self.pieces(&phrase.template, is_own_line(phrase), true, at, vec![], start)
            {
                if let Some(term) = self.filled(phrase, &found) {
                    let of = ends_with_of(&phrase.template);
                    add(&mut reads, Read { end, term, level: *level, open, cost, of });
                }
            }
        }
        for (read, category) in self.linked(row, at) {
            if let Some((_, level)) = row_of(category) {
                add(&mut reads, Read { level, ..read });
            }
        }
        let mut next = 0;
        while next < reads.len() {
            let part = trace::Part { reader: self.id, row, at, nth: next };
            let first = Read { cost: reads[next].cost.as_part(part), ..reads[next].clone() };
            next += 1;
            for (read, level) in self.linked_after(row, at, &first) {
                add(&mut reads, Read { level, ..read });
            }
            for (phrase, level) in &phrases {
                let Some(asked) = starts_with_row(phrase) else { continue };
                if first.level < asked || usize::from(first.open[row]) < asked {
                    continue;
                }
                if first.of && starts_with_possessive(phrase) {
                    continue;
                }
                let is_flag =
                    matches!(&phrase.template[0].part, Part::Hole(_, category, _) if category == FLAG);
                if is_flag && !words_of(&self.tokens[at..first.end]).to_lowercase().ends_with("flag") {
                    continue;
                }
                // The start of the phrase is what was just read: a part, or the first item of a list.
                let starts: Vec<(usize, Found, Open, Cost)> = match &phrase.template[0].part {
                    Part::Hole(name, ..) if phrase.template.len() > 1 => {
                        let term = match (&phrase.template[0].part, &first.term) {
                            (Part::Hole(_, category, _), Term::Node("perform", parts))
                                if category == CALL =>
                            {
                                parts[0].clone()
                            }
                            (Part::Hole(_, category, _), _) if category == CALL => continue,
                            (_, term) => term.clone(),
                        };
                        vec![(
                            first.end,
                            vec![(name.clone(), term)],
                            first.open,
                            first.cost + if phrase.general { PHRASE } else { PHRASE - 10 },
                        )]
                    }
                    Part::Items(name, category, join) => {
                        let mut lists = Vec::new();
                        let items = vec![first.term.clone()];
                        let so_far =
                            (first.open, first.cost + if phrase.general { PHRASE } else { PHRASE - 10 });
                        self.items_after(category, *join, first.end, items, so_far, &mut lists);
                        lists.retain(|(_, items, ..)| items.len() > 1);
                        let list = |items| vec![(name.clone(), Term::List(items))];
                        lists.into_iter().map(|(end, l, open, n)| (end, list(l), open, n)).collect()
                    }
                    _ => continue,
                };
                // A place at the start is open to the left.
                let level = (*level).min(asked);
                for (end, found, open, cost) in starts {
                    let whole = match phrase.template.len() {
                        1 => vec![(end, found, open, cost)],
                        _ => self.pieces(&phrase.template[1..], is_own_line(phrase), false, end, found, cost),
                    };
                    for (end, found, open, cost) in whole {
                        if let Some(term) = self.filled(phrase, &found) {
                            let of = ends_with_of(&phrase.template);
                            add(&mut reads, Read { end, term, level, open, cost, of });
                        }
                    }
                }
            }
        }
        let reads = Rc::new(reads);
        self.known.borrow_mut().insert(key, reads.clone());
        reads
    }

    /// What a phrase means with these parts. In a text of the web, what the words have once and the meaning twice is computed once.
    fn filled(&self, phrase: &Phrase, found: &[(String, Term)]) -> Option<Term> {
        let term = phrase.filled(found).or_else(|| self.links.and_then(|_| once::filled(phrase, found)))?;
        // “When the `pause()` method is invoked, … If the media element's `networkState` attribute has the value …” (HTML §4.8.11.8): in the steps of a
        // member of an element, the element is the object itself, unless an argument is called so.
        let is_the_element = matches!(&term, Term::Node("var", name) if name[0] == Term::word("element"));
        let own = self.own.filter(|own| {
            own.has_this
                && own.interface.ends_with("Element")
                && !own.arguments.iter().any(|(name, _)| name == "element")
        });
        match own.filter(|_| is_the_element) {
            Some(_) => Some(Term::node("var", vec![Term::word("thisObject")])),
            None => Some(term),
        }
    }

    /// What the link at a token means, and the category of that.
    pub fn link(&self, at: usize) -> Option<(&Meaning, usize)> {
        let (vocabulary, standard) = self.links?;
        let link = self.tokens.get(at)?.link.as_ref()?;
        let target = vocabulary::target(standard, &link.target);
        let meaning = vocabulary.meaning(&target)?;
        let end = (at + link.len).min(self.tokens.len());
        // `*"javascript"*` is that string, also where it leads to the section about such URLs.
        let is_string = end == at + 1 && matches!(self.tokens[at].kind, Kind::Marked(Mark::Str, _));
        if is_string && !matches!(meaning, Meaning::Value(_)) {
            return None;
        }
        vocabulary.covers(&target, &self.tokens[at..end]).then_some((meaning, end))
    }

    /// The one that has the field that the link at a place is about, of something that the words say has it (`Vocabulary::that_has`).
    fn that_has(&self, at: usize, of: Term) -> Term {
        match (self.links, self.tokens.get(at).and_then(|token| token.link.as_ref())) {
            (Some((vocabulary, standard)), Some(link)) => {
                vocabulary.that_has(&vocabulary::target(standard, &link.target), of)
            }
            _ => of,
        }
    }

    /// A condition whose link has the “not” in it: “_x_ ⟦does not contain⟧ _y_”.
    fn denied(&self, at: usize) -> Option<(&Meaning, usize)> {
        let (vocabulary, standard) = self.links?;
        let link = self.tokens.get(at)?.link.as_ref()?;
        let target = vocabulary::target(standard, &link.target);
        let end = (at + link.len).min(self.tokens.len());
        let words = &self.tokens[at..end];
        let only_not = vocabulary
            .extra(&target, words)
            .iter()
            .all(|word| matches!(word.as_str(), "does" | "do" | "not" | "cannot" | "no"));
        let meaning =
            vocabulary.meaning(&target).filter(|meaning| matches!(meaning, Meaning::Condition(_)))?;
        (only_not && vocabulary.denies(&target, words)).then_some((meaning, end))
    }

    /// The place after a link to where Web IDL says how to invoke a callback function.
    fn callback_at(&self, at: usize) -> Option<usize> {
        let (_, standard) = self.links?;
        let link = self.tokens.get(at)?.link.as_ref()?;
        (vocabulary::target(standard, &link.target) == "webidl#invoke-a-callback-function")
            .then_some((at + link.len).min(self.tokens.len()))
    }

    pub fn token(&self, at: usize) -> Option<&Token> {
        self.tokens.get(at)
    }

    /// Whether a name in IDL is a dictionary's.
    pub fn is_a_dictionary(&self, name: &str) -> bool {
        self.links.is_some_and(|(vocabulary, _)| vocabulary.is_a_dictionary(name))
    }

    /// The dictionary that has the member whose definition a token leads to.
    pub fn dictionary_of_the_member_at(&self, at: usize) -> Option<String> {
        let (vocabulary, standard) = self.links?;
        let link = self.tokens.get(at)?.link.as_ref()?;
        vocabulary.dictionary_with(&vocabulary::target(standard, &link.target)).map(str::to_string)
    }

    /// Whether “is”, “are” or “is not” stands right in front of a token: what follows is said of something.
    fn is_said_at(&self, at: usize) -> bool {
        let is = |at: usize| matches!(self.plain_at(at), "is" | "are" | "was" | "were" | "isn't");
        at > 0 && (is(at - 1) || at > 1 && self.plain_at(at - 1) == "not" && is(at - 2))
    }

    pub fn plain_at(&self, at: usize) -> &str {
        match self.tokens.get(at).map(|t| &t.kind) {
            Some(Kind::Plain(text)) => text,
            _ => "",
        }
    }

    /// A code point as the web standards write it, with the places where its words can end: `U+0020 SPACE`, `U+002C (,)`,
    /// `U+002C COMMA (,)`, `U+002C COMMA character (,)`, each also with “character” or “code point” behind it.
    fn code_point(&self, at: usize) -> Vec<(usize, Term)> {
        let close = |i: usize| self.tokens.get(i).is_some_and(|t| !t.space);
        let hex = |text: &str| {
            (4..=6).contains(&text.len()) && text.chars().all(|c| c.is_ascii_hexdigit() && !c.is_lowercase())
        };
        let (number, mut end) =
            if self.plain_at(at) == "U" && self.plain_at(at + 1) == "+" && close(at + 1) && close(at + 2) {
                (self.plain_at(at + 2).to_string(), at + 3)
            } else if let Some(number) = self.plain_at(at).strip_prefix("U+") {
                (number.to_string(), at + 1)
            } else {
                return vec![];
            };
        if !hex(&number) {
            return vec![];
        }
        let mut names: Vec<&str> = Vec::new();
        let capital = |text: &str| {
            text.len() > 1 && text.chars().all(|c| c.is_ascii_uppercase() || c == '-' || c.is_ascii_digit())
        };
        while capital(self.plain_at(end)) {
            names.push(self.plain_at(end));
            end += 1;
        }
        let is_named = !names.is_empty();
        let word = |i: usize| match self.plain_at(i) {
            "character" | "characters" => 1,
            "code" if matches!(self.plain_at(i + 1), "point" | "points") => 2,
            _ => 0,
        };
        // `(,)`, `(FF)`, and a quotation mark, which stands in a mark of its own.
        let shown = |i: usize| match (self.plain_at(i), self.plain_at(i + 2), self.plain_at(i + 3)) {
            ("(", ")", _) => 3,
            ("(", _, ")") => 4,
            _ => 0,
        };
        let mut ends = vec![end];
        let first = word(end);
        if first > 0 {
            ends.push(end + first);
        }
        for place in ends.clone() {
            if shown(place) > 0 {
                let behind = place + shown(place);
                ends.push(behind);
                if word(behind) > 0 {
                    ends.push(behind + word(behind));
                }
            }
        }
        // Without a name of its own it has the character, which `>` can not be.
        let name = match (is_named, self.tokens.get(end + 1).map(Token::text)) {
            (true, _) => names.join(" "),
            (false, Some(c)) if shown(end) > 0 && !c.contains('>') => format!("({c})"),
            _ if number == "003E" => "GREATER-THAN SIGN".to_string(),
            _ => "CODE POINT".to_string(),
        };
        let term = Term::node("codepoint", vec![Term::word(format!("U+{number}")), Term::word(name)]);
        // One with the character behind it is the whole.
        ends.into_iter().map(|end| (end, term.clone())).collect()
    }

    /// A byte as the web standards write it (Infra §4.4): `0x2D`, or `0x2D (-)` and `0x0A (LF)` with the character that has its value.
    fn byte(&self, at: usize) -> Option<(usize, Term)> {
        let number = self.plain_at(at);
        let is_hex = |c: char| c.is_ascii_digit() || ('A'..='F').contains(&c);
        if !number.strip_prefix("0x").is_some_and(|hex| hex.len() == 2 && hex.chars().all(is_hex)) {
            return None;
        }
        let term = Term::node("math", vec![Term::word(number)]);
        let shown = self.tokens.get(at + 2).map(Token::text).unwrap_or_default();
        let is_name = shown.len() < 4 && shown.chars().all(|c| c.is_ascii_uppercase());
        let is_shown = self.plain_at(at + 1) == "("
            && self.plain_at(at + 3) == ")"
            && (shown.chars().count() == 1 || is_name);
        // “0x28 (left parenthesis)” and “0x29 (right parenthesis)”, which can not stand between parentheses themselves.
        let is_parenthesis = matches!(number, "0x28" | "0x29")
            && self.plain_at(at + 1) == "("
            && self.plain_at(at + 2) == if number == "0x28" { "left" } else { "right" }
            && self.plain_at(at + 3) == "parenthesis"
            && self.plain_at(at + 4) == ")";
        Some((
            if is_parenthesis {
                at + 5
            } else if is_shown {
                at + 4
            } else {
                at + 1
            },
            term,
        ))
    }

    /// What can start at a token by what a link means there.
    fn linked(&self, row: usize, at: usize) -> Vec<(Read, &'static str)> {
        let mut out = Vec::new();
        let read = |end: usize, term: Term, open: Open, cost: Cost| Read {
            end,
            term,
            level: 0,
            open,
            cost,
            of: false,
        };
        let (link, name) = (Cost::of(LINK), Cost::of(NAME));
        let is_row = |category: &str| row_of(category).is_some_and(|(r, _)| r == row);
        if is_row("single") && self.links.is_some() {
            out.extend(
                self.algorithm_said(at)
                    .into_iter()
                    .map(|(end, term, open, cost)| (read(end, term, open, PHRASE + cost), "single")),
            );
            for (end, term, cost) in self.map_matching(at).into_iter().filter(|_| !self.is_said_at(at)) {
                // “… with the `id` field set to _x_'s id” is about the id of _x_.
                out.push((Read { of: true, ..read(end, term, CLOSED, LINK + cost) }, "single"));
            }
            let words = ["error", "with", "error", "code"];
            let start = if self.plain_at(at) == "an" { at + 1 } else { at };
            if words.iter().enumerate().all(|(i, word)| self.plain_at(start + i) == *word)
                && let Some(link) = self.tokens.get(start + 4).and_then(|t| t.link.as_ref())
            {
                let end = (start + 4 + link.len).min(self.tokens.len());
                let code = Term::node("enum", vec![Term::word(words_of(&self.tokens[start + 4..end]))]);
                let term = Term::node("call", vec![Term::word("ErrorWithErrorCode"), Term::List(vec![code])]);
                out.push((read(end, term, CLOSED, Cost::of(LINK)), "single"));
            }
        }
        // “the value of _x_'s ⟦`href`⟧ attribute”: a content attribute has a value, and an IDL attribute is one.
        if is_row("single")
            && self.links.is_some()
            && self.plain_at(at) == "the"
            && self.plain_at(at + 1) == "value"
            && self.plain_at(at + 2) == "of"
        {
            for inner in self.readings("single", at + 3, true) {
                let is_attribute = self.plain_at(inner.end - 1) == "attribute";
                let term = match &inner.term {
                    Term::Node("call", parts) if is_attribute && parts[0].text() == "AttributeWith" => {
                        Term::node("field", vec![inner.term.clone(), Term::word("value")])
                    }
                    Term::Node("field", _) if is_attribute => inner.term.clone(),
                    _ => continue,
                };
                out.push((
                    Read { of: true, ..read(inner.end, term, inner.open, LINK + inner.cost) },
                    "single",
                ));
            }
        }
        if is_row("atom") && self.links.is_some() {
            // “a U+002E (.)”, “an U+002F (/)”
            let one = if matches!(self.plain_at(at), "a" | "an") { at + 1 } else { at };
            out.extend(
                self.code_point(one).into_iter().map(|(end, term)| (read(end, term, CLOSED, name), "atom")),
            );
            out.extend(self.byte(at).into_iter().map(|(end, term)| (read(end, term, CLOSED, name), "atom")));
            // A slot without an object in front of it is one of the object that the steps are about.
            if let Some(Kind::Marked(Mark::Field, name)) = self.tokens.get(at).map(|t| &t.kind) {
                let this = Term::node("var", vec![Term::word("thisObject")]);
                let term = match self.is_a_slots_name(at) {
                    // “MakeBasicObject(« [[Prototype]], [[Extensible]] »)” names them.
                    true => Term::node("fieldname", vec![Term::word(name.clone())]),
                    false => Term::node("field", vec![this, Term::word(name.clone())]),
                };
                out.push((read(at + 1, term, CLOSED, Cost::of(NAME)), "atom"));
            }
            out.extend(self.this_object(at).map(|(end, term)| (read(end, term, CLOSED, link), "atom")));
            // “the rest of this algorithm starting with the step labeled _Fetch_” (HTML §4.8.8)
            let words = "the rest of this algorithm starting with the step labeled";
            if words.split(' ').enumerate().all(|(i, word)| self.plain_at(at + i) == word) {
                let start = at + words.split(' ').count();
                let end = (start..self.tokens.len()).find(|&i| matches!(self.plain_at(i), "." | ","));
                let end = end.unwrap_or(self.tokens.len());
                let label = whatwg::label_of(&words_of(&self.tokens[start..end]));
                let label = Term::node("string", vec![Term::word(label)]);
                let term = Term::node("restfrom", vec![Term::List(vec![label])]);
                out.push((read(end, term, CLOSED, Cost::of(PHRASE)), "atom"));
            }
            if let Some(Kind::Marked(Mark::Bytes, text)) = self.tokens.get(at).map(|t| &t.kind) {
                let bytes = Term::node("text", vec![Term::word(text.clone())]);
                out.push((read(at + 1, bytes, CLOSED, name), "atom"));
            }
        }
        if is_row("single") && self.links.is_some() {
            // “the result of ⟦invoking⟧ _f_ with « _x_ »”, “the result of calling _x_'s `next()` method”, “a new `X` whose `y` member is _z_”.
            let said =
                |words: &[&str]| words.iter().enumerate().all(|(i, word)| self.plain_at(at + i) == *word);
            let starts: [&[&str]; 4] = [
                &["the", "result", "of"],
                &["the", "return", "value", "of"],
                &["the", "value", "returned", "by"],
                &["the", "value", "returned", "from"],
            ];
            let start = starts.iter().find(|words| said(words)).map_or(at, |words| at + words.len());
            if let Some(end) = self.callback_at(start) {
                out.extend(self.callback(end).into_iter().map(|(end, term, open, cost)| {
                    (Read { of: true, ..read(end, term, open, LINK + cost) }, "single")
                }));
            }
            let calls = self.plain_at(start);
            if start > at && matches!(calls, "calling" | "invoking" | "running" | "executing" | "performing")
            {
                out.extend(self.method(start + 1).into_iter().map(|(end, term, open, cost)| {
                    (Read { of: true, ..read(end, term, open, NAME + cost) }, "single")
                }));
            }
            for (end, term, open, cost) in self.made(at) {
                out.push((Read { of: true, ..read(end, term, open, NAME + cost) }, "single"));
            }
            for (end, term, open, cost) in self.map(at) {
                out.push((read(end, term, open, NAME + cost), "single"));
            }
        }
        if is_row("single") {
            // “the result of running ⟦x⟧ given _y_”, “the ⟦root⟧ of _x_”, “⟦creating an element⟧ given …”.
            let mut place = at;
            let mut asked = false;
            // “the result of executing § 6.8.1 ⟦Get the effective directive for request⟧ on _request_” (CSP §2.4.2)
            let mut is_new = false;
            // WebDriver: “the result of ⟦trying⟧ to ⟦x⟧” gives the error on that x returns.
            let mut tries = false;
            for words in [
                &["the", "result", "of", "trying", "to"][..],
                &["result", "of", "trying", "to"],
                &["trying", "to"],
            ] {
                if !tries && words.iter().enumerate().all(|(i, word)| self.plain_at(place + i) == *word) {
                    place += words.len();
                    (tries, asked) = (true, true);
                }
            }
            for words in [
                &["the", "result", "of"][..],
                &["the", "return", "value", "of"],
                &["running"],
                &["calling"],
                &["executing"],
                &["performing"],
                &["invoking"],
                &["applying"],
                &["the"],
                &["a", "new"],
                &["a"],
                &["an"],
            ] {
                let here = words.iter().enumerate().all(|(i, word)| self.plain_at(place + i) == *word);
                if here {
                    place += words.len();
                    asked = true;
                    is_new |= words.len() == 2 && words[1] == "new";
                }
            }
            place = self.section_number(place);
            // “_x_ is a ⟦URL⟧ whose ⟦fragment⟧ is null” says two things of _x_, and that it is a ⟦source list⟧ asks what it is (`conditions`).
            let is_kind = self.is_said_at(at)
                && (place == at || place == at + 1 && matches!(self.plain_at(at), "a" | "an"));
            if let Some((Meaning::Thing(name), end)) = self.link(place)
                && place > at
                && !is_kind
            {
                for (end, items, cost) in self.items_of_a_struct(end) {
                    if is_new || !items.is_empty() {
                        // “… whose request is _x_ and controller is _y_'s controller” ends with a value of its own.
                        let of = !items.is_empty() && self.plain_at(end - 1) != "}";
                        let term = Term::node("new", vec![Term::word(name.clone()), Term::List(items)]);
                        out.push((Read { of, ..read(end, term, CLOSED, LINK + cost) }, "single"));
                    }
                }
            }
            if let Some((Meaning::Operation(op), end)) = self.link(place)
                && op.name == "FireAnEvent"
            {
                for (end, args, cost) in self.event(end) {
                    out.push((read(end, call(op, args.parts().to_vec()), CLOSED, LINK + cost), "single"));
                }
            }
            // “A new” is said of a kind of thing. In front of anything else it would be a word that the reading does not have.
            if let Some((meaning, end)) = self.link(place).filter(|_| !is_new) {
                match meaning {
                    // A sentence that starts with the verb is a step: “⟦Initialize⟧ this with _x_.” gives nothing back.
                    // One with its arguments as a program has them is a value anywhere: “⟦validating X⟧(_x_) must succeed.”
                    Meaning::Operation(op)
                        if !op.by_hand
                            && (at > 0 || asked || !self.in_parentheses(op, end).is_empty())
                            && !is_kind =>
                    {
                        for (end, args, open, cost) in self.arguments(op, end, asked) {
                            let mut term = call(op, args);
                            if tries && !term.is("try") {
                                term = Term::node("try", vec![term]);
                            }
                            out.push((read(end, term, open, LINK + cost), "single"));
                        }
                    }
                    // “the ⟦navigable id⟧ for _x_”, “the ⟦origin⟧ of _y_”
                    Meaning::Member(field) if matches!(self.plain_at(end), "of" | "for" | "in") => {
                        for of in self.readings("single", end + 1, true) {
                            let of_it = self.that_has(at, of.term.clone());
                            let term = Term::node("field", vec![of_it, Term::word(field.clone())]);
                            let whole = read(of.end, term, opened("single", of.open), LINK + of.cost);
                            out.push((Read { of: true, ..whole }, "single"));
                        }
                    }
                    Meaning::Entry(name)
                        if matches!(self.plain_at(end), "of" | "for" | "in")
                            || self.plain_at(end) == "member" && self.plain_at(end + 1) == "of" =>
                    {
                        let start = end + 1 + usize::from(self.plain_at(end) == "member");
                        for of in self.readings("single", start, true) {
                            let whole = read(
                                of.end,
                                entry_of(&of.term, name),
                                opened("single", of.open),
                                LINK + of.cost,
                            );
                            out.push((Read { of: true, ..whole }, "single"));
                        }
                    }
                    Meaning::Value(value) if !tries => {
                        out.push((read(end, value.clone(), CLOSED, link), "atom"))
                    }
                    // “a ⟦`WebGLContextAttributes`⟧”, and “a new …”: a dictionary that has nothing yet.
                    Meaning::Interface(name)
                        if place > at
                            && !is_kind
                            && matches!(self.plain_at(at), "a" | "an")
                            && self.is_a_dictionary(name) =>
                    {
                        let name = Term::node("string", vec![Term::word(name.clone())]);
                        let term = Term::node(
                            "call",
                            vec![
                                Term::word("NewDictionary"),
                                Term::List(vec![
                                    name,
                                    Term::node("call", vec![Term::word("MapOf"), Term::List(vec![])]),
                                ]),
                            ],
                        );
                        out.push((
                            read(end + usize::from(self.plain_at(end) == "dictionary"), term, CLOSED, link),
                            "single",
                        ));
                    }
                    // With an article it is some object of the interface: “the `Document`'s viewport”.
                    Meaning::Interface(name)
                        if place == at || matches!(self.plain_at(end), "interface" | "constructor") =>
                    {
                        let is_named = place > at;
                        let name = Term::node("string", vec![Term::word(name.clone())]);
                        let term =
                            Term::node("call", vec![Term::word("TheInterface"), Term::List(vec![name])]);
                        out.push((read(end + usize::from(is_named), term, CLOSED, link), "atom"));
                    }
                    _ => {}
                }
            }
        }
        if is_row("kind") {
            // “a ⟦shadow root⟧”, “an ⟦`Element`⟧ node”, “a ⟦response⟧”.
            let place = if matches!(self.plain_at(at), "a" | "an") { at + 1 } else { at };
            if let Some((meaning, end)) = self.link(place) {
                let name = match meaning {
                    Meaning::Interface(name) | Meaning::Thing(name) => Some(name),
                    _ => None,
                };
                if let Some(name) = name.filter(|_| place > at) {
                    let kind = match meaning {
                        // Web IDL gives these an id as it does interfaces, and their values are no objects of one.
                        Meaning::Interface(_) if of_strings(name) => {
                            Term::node("tname", vec![Term::word("String")])
                        }
                        Meaning::Interface(_) => {
                            Term::node("tslot", vec![Term::word("Object"), Term::word(name.clone())])
                        }
                        _ => Term::node("tname", vec![Term::word(name.clone())]),
                    };
                    out.push((read(end, kind.clone(), CLOSED, link), "kind"));
                    if matches!(self.plain_at(end), "object" | "node" | "element" | "dictionary") {
                        out.push((read(end + 1, kind, CLOSED, link), "kind"));
                    }
                }
            }
        }
        // What something holds, by the definition of its kind: “a list of ⟦requests⟧”, “a nullable ⟦origin⟧”, “a ⟦policy container⟧”. A kind whose
        // definition is no struct's has its name too: whoever makes one says what it is.
        let of_holds = self.asks_what_is_held.get();
        if (is_row("kinds") || is_row("bare") || of_holds && is_row("kind")) && self.links.is_some() {
            let has_article = matches!(self.plain_at(at), "a" | "an");
            let place = if has_article { at + 1 } else { at };
            if has_article == is_row("kind")
                && let Some((meaning, end)) = self.link(place)
            {
                let kind = match meaning {
                    Meaning::Interface(name) if of_strings(name) => {
                        Some(Term::node("tname", vec![Term::word("String")]))
                    }
                    // “[[count]], of type `GPUSize32`”: a typedef, an enumeration and a dictionary say what their values are.
                    Meaning::Interface(name)
                        if of_holds && self.links.is_some_and(|(words, _)| words.held_by(name).is_some()) =>
                    {
                        self.links.and_then(|(words, _)| words.held_by(name)).cloned()
                    }
                    Meaning::Interface(name) => {
                        Some(Term::node("tslot", vec![Term::word("Object"), Term::word(name.clone())]))
                    }
                    Meaning::Thing(name) | Meaning::Kind(name) => {
                        Some(Term::node("tname", vec![Term::word(name.clone())]))
                    }
                    // “a ⟦method⟧”, whose definition says when a byte sequence is one.
                    Meaning::Condition(op) => op.name.strip_prefix("Is").map(|name| {
                        let own = name
                            .strip_prefix("An")
                            .or(name.strip_prefix("A"))
                            .filter(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase()));
                        Term::node("tname", vec![Term::word(own.unwrap_or(name))])
                    }),
                    _ => None,
                };
                let category = if is_row("kinds") {
                    "kinds"
                } else if is_row("bare") {
                    "bare"
                } else {
                    "kind"
                };
                let words = match category {
                    "kinds" => &["objects", "nodes", "elements"][..],
                    _ => &["object", "node", "element"][..],
                };
                let end = end + usize::from(words.contains(&self.plain_at(end)));
                out.extend(kind.map(|kind| (read(end, kind, CLOSED, link), category)));
            }
        }
        if is_row("cond") {
            out.extend(self.conditions(at));
            out.extend(self.of_several(at));
        }
        // A class of code points by its definition: “an ⟦ASCII digit⟧” is a condition about _c_, and “⟦ASCII digits⟧” is the algorithm
        // that asks it.
        let article = matches!(self.plain_at(at), "a" | "an");
        if (is_row("class") || is_row("plural"))
            && let Some((Meaning::Condition(op), end)) = self.link(if article { at + 1 } else { at })
            && op.params.len() == 1
        {
            let c = Term::node("var", vec![Term::word("c")]);
            let is = Term::node("is", vec![call(op, vec![c]), Term::node("true", vec![])]);
            let (term, category) = match is_row("class") {
                true => (is, "class"),
                false => (Term::node("algorithm", vec![Term::word(op.name.clone())]), "plural"),
            };
            out.push((read(end, term, CLOSED, link), category));
        }
        if is_row("step") {
            // “⟦Insert⟧ _node_ into _parent_ before null” (DOM §4.2.3), “run ⟦the steps⟧ given _x_”. A sentence that starts with the words of a
            // definition does it, and one that starts with “the” names what it gives: “The ⟦descendant text content⟧ of _node_.” (DOM §4.4)
            let mut place = at;
            let mut runs = false;
            for words in [
                &["run"][..],
                &["perform"],
                &["call"],
                &["execute"],
                &["invoke"],
                &["apply"],
                &["the"],
                &["steps", "to"],
                &["algorithm", "to"],
            ] {
                if words
                    .iter()
                    .enumerate()
                    .all(|(i, word)| self.plain_at(place + i).eq_ignore_ascii_case(word))
                {
                    place += words.len();
                    runs |= words != ["the"];
                }
            }
            // “cropped to the source rectangle” is said of something, and “crop” does it.
            let said_of_something = |at: usize| {
                let word = self.plain_at(at).to_lowercase();
                let own = self.links.and_then(|(vocabulary, standard)| {
                    let link = self.tokens.get(at)?.link.as_ref()?;
                    vocabulary.first_word(&vocabulary::target(standard, &link.target))
                });
                (word.ends_with("ed") || word.ends_with("ing")) && own.is_some_and(|own| own != word)
            };
            let runs = runs || place == at && !said_of_something(place);
            place = self.section_number(place);
            // “⟦Invoke⟧ _f_ with « _x_ » and *"report"*”, “run _x_'s `next()` method, given _y_”
            if let Some(end) = self.callback_at(at) {
                let step = |(end, term, open, cost)| {
                    (read(end, Term::node("perform", vec![term]), open, LINK + cost), "step")
                };
                out.extend(self.callback(end).into_iter().map(step));
            }
            if self.links.is_some()
                && ["run", "call", "invoke", "execute", "perform"]
                    .iter()
                    .any(|word| self.plain_at(at).eq_ignore_ascii_case(word))
            {
                let step = |(end, term, open, cost)| {
                    (read(end, Term::node("perform", vec![term]), open, NAME + cost), "step")
                };
                out.extend(self.method(at + 1).into_iter().map(step));
            }
            // “jump to the step below labeled _fallback_” (HTML §4.8.7)
            out.extend(self.jump(at).map(|(end, label)| {
                (read(end, Term::node("jumpto", vec![Term::word(label)]), CLOSED, Cost::of(PHRASE)), "step")
            }));
            if let Some((Meaning::Operation(op), end)) = self.link(place)
                && op.name == "FireAnEvent"
            {
                for (end, args, cost) in self.event(end) {
                    let step = Term::node("perform", vec![call(op, args.parts().to_vec())]);
                    out.push((read(end, step, CLOSED, LINK + cost), "step"));
                }
            }
            if let Some((Meaning::Operation(op), end)) = self.link(place)
                && is_a_queue(op)
            {
                for (end, args, open, cost) in self.queued(op, end) {
                    let step = Term::node("perform", vec![call(op, args)]);
                    out.push((read(end, step, open, LINK + cost), "step"));
                }
            }
            if let Some((Meaning::Operation(op), end)) = self.link(place)
                && !op.by_hand
                && runs
                && !is_a_queue(op)
            {
                for (end, args, open, cost) in self.arguments(op, end, true) {
                    let step = Term::node("perform", vec![call(op, args)]);
                    out.push((read(end, step, open, LINK + cost), "step"));
                }
            }
        }
        out
    }

    /// The step that some words say to go to, and the place after them.
    fn jump(&self, at: usize) -> Option<(usize, String)> {
        if !whatwg::JUMPS.iter().any(|verb| self.plain_at(at).eq_ignore_ascii_case(verb)) {
            return None;
        }
        let words = words_of(&self.tokens[at..]);
        let (start, end, label) = whatwg::jump(&words)?;
        // The end in tokens: as many as give the same words.
        let place = (at + 1..=self.tokens.len()).find(|&to| words_of(&self.tokens[at..to]).len() >= end)?;
        (start == 0).then_some((place, label))
    }

    /// What stands after the name of an operation that queues steps, in any order: “on the _s_ task source given _g_ to run the following
    /// steps:”, “to resolve _p_ with _x_, on _l_'s event loop, using the _s_ task source”. What is not said is not given.
    fn queued(&self, op: &Operation, at: usize) -> Vec<(usize, Vec<Term>, Open, Cost)> {
        let steps_at = op.params.iter().position(takes_steps).expect("it takes steps");
        let named = |names: &[&str]| op.params.iter().position(|p| names.contains(&p.alias.as_str()));
        let (source_at, loop_at) = (named(&["source", "taskSource"]), named(&["eventLoop"]));
        let mut out = Vec::new();
        type Said = (usize, Vec<Option<Term>>, Open, Cost);
        let mut open: Vec<Said> = vec![(at, vec![None; op.params.len()], CLOSED, Cost::NOTHING)];
        let mut seen = 0;
        while let Some((at, args, is_open, cost)) = open.pop() {
            seen += 1;
            if seen > READINGS {
                self.too_many.set(true);
                break;
            }
            if args[steps_at].is_some() {
                let given: Vec<Term> = args.iter().map(|arg| arg.clone().unwrap_or_else(missing)).collect();
                let last = args.iter().rposition(Option::is_some).map_or(0, |i| i + 1);
                // A source that the words do not name is one that they leave open.
                let has_all = op
                    .params
                    .iter()
                    .zip(&args)
                    .enumerate()
                    .all(|(i, (p, arg))| arg.is_some() || p.optional || Some(i) == source_at);
                let mut given = given[..last].to_vec();
                if let Some(source) = source_at.filter(|i| args[*i].is_none() && *i < given.len()) {
                    given[source] = Term::node("enum", vec![Term::word("unnamed task source")]);
                }
                if has_all {
                    out.push((at, given, is_open, cost));
                }
                // Nothing follows steps that go on to the end of the line.
                if row_of("step").is_some_and(|(row, level)| usize::from(is_open[row]) < level)
                    || self.plain_at(at) == ":"
                {
                    continue;
                }
            }
            let mut place = at;
            while matches!(self.plain_at(place), "," | "and" | "that" | "which") {
                place += 1;
            }
            let give = |i: usize, term: Term| {
                let mut args = args.clone();
                args[i] = Some(term);
                args
            };
            let word = self.plain_at(place);
            if args[steps_at].is_none() {
                // “for _device_ with the following steps:”
                let after_with = if word == "with" { place + 1 } else { place };
                for (end, steps, is_open, more) in self.steps_said(after_with) {
                    open.push((end, give(steps_at, steps), is_open, cost + more));
                }
            }
            if !matches!(word, "on" | "in" | "given" | "with" | "using" | "for" | "as") {
                continue;
            }
            for read in self.readings("single", place + 1, true) {
                let ends_with = |words: &str| words_of(&self.tokens[place + 1..read.end]).ends_with(words);
                let is_source = ends_with("task source");
                let is_loop = ends_with("event loop") || ends_with("task queue");
                let slot = match () {
                    () if is_source => source_at,
                    () if is_loop => loop_at,
                    // The first of the others that nothing was said about yet.
                    () => (0..op.params.len()).find(|i| {
                        args[*i].is_none() && *i != steps_at && Some(*i) != source_at && Some(*i) != loop_at
                    }),
                };
                // “to resolve _p_ with _x_”: what follows steps without a comma is a part of them.
                let is_after_steps =
                    args[steps_at].is_some() && self.plain_at(at) != "," && !is_source && !is_loop;
                if let Some(slot) = slot.filter(|slot| args[*slot].is_none() && !is_after_steps) {
                    open.push((
                        read.end,
                        give(slot, read.term.clone()),
                        opened("single", read.open),
                        cost + NAME + read.cost,
                    ));
                }
            }
        }
        out
    }

    /// Steps in a sentence: “to run the following steps:”, “that performs these substeps:”, “and the following steps:”, “to:”, “to fire an
    /// event named `load` at _x_”, “to run _steps_”.
    fn steps_said(&self, at: usize) -> Vec<(usize, Term, Open, Cost)> {
        let mut out = Vec::new();
        let mut place = at;
        let to = self.plain_at(place) == "to";
        if to {
            place += 1;
        }
        let is_run = |word: &str| {
            matches!(
                word,
                "run"
                    | "runs"
                    | "perform"
                    | "performs"
                    | "execute"
                    | "executes"
                    | "do"
                    | "running"
                    | "invoke"
            )
        };
        let runs = is_run(self.plain_at(place));
        if runs {
            place += 1;
        }
        let mut words = place;
        while matches!(
            self.plain_at(words),
            "the"
                | "these"
                | "following"
                | "steps"
                | "step"
                | "substeps"
                | "sub-steps"
                | "algorithm"
                | "this"
                | "below"
                | "sub"
        ) {
            words += 1;
        }
        // “to perform the remaining steps”
        let rest = ["the remaining steps", "the rest of these steps", "the rest of the steps"];
        if let Some(said) = rest
            .iter()
            .find(|said| said.split(' ').enumerate().all(|(i, word)| self.plain_at(place + i) == word))
            && runs
        {
            out.push((
                place + said.split(' ').count(),
                Term::node("rest", vec![Term::List(vec![])]),
                CLOSED,
                Cost::NOTHING,
            ));
        }
        // The steps under the line, when nothing else is said.
        if (words > place || to) && self.plain_at(words) == ":" && words + 1 == self.tokens.len() {
            let closure = Term::node("closure", vec![Term::List(vec![]), Term::List(vec![])]);
            out.push((words, closure, CLOSED, Cost::NOTHING));
        }
        while (runs || !to)
            && matches!(self.plain_at(place), "the" | "given" | "a" | "steps" | "algorithm" | "series" | "of")
        {
            place += 1;
        }
        if let Some(Kind::Marked(Mark::Alias, name)) = self.tokens.get(place).map(|t| &t.kind)
            && (runs || to || place > at)
        {
            out.push((place + 1, Term::node("var", vec![Term::word(name.clone())]), CLOSED, Cost::NOTHING));
        }
        if to {
            for read in self.readings("step", at + 1, true) {
                let steps = match &read.term {
                    Term::Node("steps", parts) => parts[0].clone(),
                    one => Term::List(vec![one.clone()]),
                };
                // “Queue a task to fire an event at _x_, and return.”: what returns is the algorithm.
                if steps.parts().len() > 1 && steps.parts().last().is_some_and(|step| step.is("return")) {
                    continue;
                }
                let inline = parse::inline(steps, Term::List(vec![]));
                out.push((read.end, inline, opened("step", read.open), read.cost));
            }
        }
        out
    }

    /// An algorithm that a sentence describes: “an algorithm that returns 1”, “an algorithm which takes a _chunk_ argument and runs ⟦x⟧ with
    /// _chunk_”, “a function which, given _y_, returns _y_”, and as the value of something “these steps, given _x_:”.
    fn algorithm_said(&self, at: usize) -> Vec<(usize, Term, Open, Cost)> {
        let says = |at: usize, words: &[&str]| {
            words.iter().enumerate().all(|(i, word)| self.plain_at(at + i) == *word)
        };
        let is_a_value = at > 0 && matches!(self.plain_at(at - 1), "be" | "to" | "is" | "are");
        for (words, is_open) in ALGORITHMS {
            let place = at + words.len();
            if !says(at, words) {
                continue;
            }
            if *is_open {
                let (end, names) = self.parameters_said(place);
                let is_last = self.plain_at(end) == ":" && end + 1 == self.tokens.len();
                return if is_a_value && is_last {
                    vec![(end, closure_with(&names), CLOSED, Cost::of(NAME))]
                } else {
                    vec![]
                };
            }
            if matches!(self.plain_at(place), "that" | "which") {
                let (verb, names) = self.parameters_said(place + 1);
                return self.does(verb, &names);
            }
        }
        vec![]
    }

    /// What an algorithm with some parameters does, from its verb: “returns 1”, “aborts _x_ with _reason_, given _reason_”, “runs these steps:”.
    fn does(&self, verb: usize, names: &[String]) -> Vec<(usize, Term, Open, Cost)> {
        let Some(base) = in_the_plural(self.plain_at(verb)) else { return vec![] };
        let with = |more: Vec<String>| names.iter().cloned().chain(more).collect::<Vec<_>>();
        let one_step = |read: &Read, names: &[String]| {
            let steps = match &read.term {
                Term::Node("steps", parts) => parts[0].clone(),
                one => Term::List(vec![one.clone()]),
            };
            parse::inline(steps, params_of(names))
        };
        let mut out = Vec::new();
        if matches!(base.as_str(), "run" | "perform" | "execute" | "do" | "follow") {
            let is_said = |at: usize| {
                matches!(
                    self.plain_at(at),
                    "the" | "these" | "following" | "step" | "steps" | "substeps" | "sub-steps"
                )
            };
            let place = (verb + 1..).find(|at| !is_said(*at)).unwrap_or(verb + 1);
            let (end, more) = self.parameters_said(place);
            if place > verb + 1 && self.plain_at(end) == ":" {
                let names = with(more);
                if end + 1 == self.tokens.len() {
                    return vec![(end, closure_with(&names), CLOSED, Cost::of(NAME))];
                }
                // “runs the following step given _response_: set _x_ to _response_”
                let steps = self.readings("step", end + 1, true);
                return steps
                    .iter()
                    .map(|read| {
                        (read.end, one_step(read, &names), opened("step", read.open), NAME + read.cost)
                    })
                    .collect();
            }
        }
        // Its verb as a step has it: “returns” is “return”.
        let mut tokens = vec![Token { kind: Kind::Plain(base), ..self.tokens[verb].clone() }];
        tokens.extend(self.tokens[verb + 1..].iter().cloned());
        let (known, too_many, furthest) = Default::default();
        let origin = (verb..self.tokens.len()).map(Some).collect();
        let reader = Reader {
            book: self.book,
            links: self.links,
            names: self.names,
            own: self.own,
            tokens,
            known,
            id: trace::reader(),
            asked_by: Some(self.id),
            origin,
            too_many,
            furthest,
            asks_what_is_held: self.asks_what_is_held.clone(),
        };
        let read = reader.readings("step", 0, true);
        reader.keep();
        for read in read {
            let end = read.end + verb;
            out.push((end, one_step(&read, names), opened("step", read.open), NAME + read.cost));
            let (behind, more) = self.parameters_said(end);
            if !more.is_empty() {
                out.push((behind, one_step(&read, &with(more)), opened("step", read.open), NAME + read.cost));
            }
        }
        if reader.too_many.get() {
            self.too_many.set(true);
        }
        self.furthest.set(self.furthest.get().max(reader.furthest.get() + verb));
        out
    }

    /// The names of what an algorithm takes, and the place after them: “, given _x_ (a response) and _y_,”, “takes a _chunk_ argument and”,
    /// “when called with argument _x_,”, “takes no arguments and”.
    fn parameters_said(&self, at: usize) -> (usize, Vec<String>) {
        let nothing = (at, vec![]);
        let start = if self.plain_at(at) == "," { at + 1 } else { at };
        let starts: [&[&str]; 8] = [
            &["given"],
            &["taking"],
            &["with"],
            &["when", "called", "with"],
            &["takes"],
            &["accepts"],
            &["that", "take"],
            &["that", "takes"],
        ];
        let Some(words) = starts
            .iter()
            .find(|words| words.iter().enumerate().all(|(i, word)| self.plain_at(start + i) == *word))
        else {
            return nothing;
        };
        let goes_on = matches!(words[0], "takes" | "accepts");
        let mut place = start + words.len();
        let mut names: Vec<String> = Vec::new();
        if self.plain_at(place) == "no" && matches!(self.plain_at(place + 1), "argument" | "arguments") {
            place += 2;
        } else {
            let mut next = place;
            loop {
                // “a value _x_”, “an argument _x_”, “a `Subscriber` _x_”
                let describes = |at: usize| match self.tokens.get(at).map(|t| &t.kind) {
                    Some(Kind::Marked(Mark::Code, _)) => true,
                    Some(Kind::Plain(word)) => {
                        word != "and" && word.chars().all(|c| c.is_alphabetic() || c == '-')
                    }
                    _ => false,
                };
                let first = self.plain_at(next);
                let mut end = next;
                if matches!(first, "a" | "an" | "the" | "either" | "optional" | "argument" | "arguments") {
                    while end < next + 8 && describes(end) {
                        end += 1;
                    }
                }
                let Some(Kind::Marked(Mark::Alias, name)) = self.tokens.get(end).map(|t| &t.kind) else {
                    break;
                };
                names.push(name.clone());
                place = end + 1;
                if self.plain_at(place) == "("
                    && let Some(close) = (place..self.tokens.len()).find(|at| self.plain_at(*at) == ")")
                {
                    place = close + 1;
                }
                if matches!(self.plain_at(place), "argument" | "arguments" | "parameter" | "parameters") {
                    place += 1;
                }
                next = place + usize::from(self.plain_at(place) == ",");
                next += usize::from(self.plain_at(next) == "and");
                if next == place {
                    break;
                }
            }
            if names.is_empty() {
                return nothing;
            }
        }
        match (goes_on, self.plain_at(place)) {
            (true, "and") => (place + 1, names),
            (true, _) => nothing,
            (false, ",") if start > at || words.len() == 3 => (place + 1, names),
            _ => (place, names),
        }
    }

    /// Whether a slot is one of a list of names: behind `«`, with nothing but other names between.
    fn is_a_slots_name(&self, at: usize) -> bool {
        let before = self.tokens[..at]
            .iter()
            .rev()
            .find(|t| !matches!(t.kind, Kind::Marked(Mark::Field, _)) && plain_word(t) != ",");
        before.is_some_and(|token| plain_word(token) == "«") && matches!(self.plain_at(at + 1), "," | "»")
    }

    /// The object that the steps are about, by the name of its interface, and their first argument: “this `AudioContext` object”, “the
    /// `AudioContext`”, “the `PaymentRequest` object on which the method is called”, “the method's first argument”.
    fn this_object(&self, at: usize) -> Option<(usize, Term)> {
        let own = self.own?;
        let says = |at: usize, words: &[&str]| {
            words.iter().enumerate().all(|(i, word)| self.plain_at(at + i) == *word)
        };
        let var = |name: &str| Term::node("var", vec![Term::word(name)]);
        for (i, first) in ["first", "second", "third"].iter().enumerate() {
            for words in
                [&["the", "method's", first, "argument"][..], &["the", "method", "'s", first, "argument"]]
            {
                if says(at, words) {
                    return own.arguments.get(i).map(|(name, _)| (at + words.len(), var(name)));
                }
            }
        }
        if !own.has_this || own.interface.is_empty() || !matches!(self.plain_at(at), "this" | "the") {
            return None;
        }
        let mut place = at + 1;
        while matches!(self.plain_at(place), "current" | "given") {
            place += 1;
        }
        let Kind::Marked(Mark::Code, name) = &self.tokens.get(place)?.kind else { return None };
        let (vocabulary, _) = self.links?;
        if !vocabulary.is_kind_of(&own.interface, name) {
            return None;
        }
        place += 1;
        if matches!(self.plain_at(place), "object" | "instance" | "interface") {
            // “the `X` interface” is no object.
            if self.plain_at(place) == "interface" {
                return None;
            }
            place += 1;
        }
        // As DOM §4.5, WebRTC, Media Capture and Web Animations §6.10 say it.
        for words in [
            &["on", "which", "the", "method", "was", "invoked"][..],
            &["on", "which", "the", "method", "is", "called"],
            &["on", "which", "this", "method", "is", "called"],
            &["on", "which", "this", "method", "was", "invoked"],
            &["on", "which", "it", "was", "invoked"],
            &["on", "which", "this", "method", "is", "invoked"],
            &["on", "which", "the", "method", "is", "invoked"],
        ] {
            if says(place, words) {
                place += words.len();
                break;
            }
        }
        Some((place, var("thisObject")))
    }

    /// The place after the number of a section in front of its title: `§ 6.7.1.1 ⟦Script directives pre-request check⟧`.
    fn section_number(&self, at: usize) -> usize {
        if self.plain_at(at) != "§" || self.tokens.get(at).is_some_and(|t| t.link.is_some()) {
            return at;
        }
        let is_number = |i: usize| {
            self.plain_at(i).chars().all(|c| c.is_ascii_digit() || c == '.') && !self.plain_at(i).is_empty()
        };
        let mut end = at + 1;
        while is_number(end) && self.tokens.get(end).is_some_and(|t| t.link.is_none()) {
            end += 1;
        }
        end
    }

    /// WebDriver BiDi's maps: “a new map matching the `X` production, with the `a` field set to _b_, and the `c` field set to _d_”.
    fn map_matching(&self, at: usize) -> Vec<(usize, Term, Cost)> {
        let mut out = Vec::new();
        let mut place = at;
        for word in ["a", "new", "map"] {
            if self.plain_at(place) == word {
                place += 1;
            } else if word == "map" {
                return out;
            }
        }
        if self.plain_at(place) != "matching" || self.plain_at(place + 1) != "the" {
            return out;
        }
        let code = |at: usize| match self.tokens.get(at).map(|t| &t.kind) {
            Some(Kind::Marked(Mark::Code | Mark::Str, name)) => Some(name.clone()),
            _ => None,
        };
        let Some(production) = code(place + 2) else { return out };
        place += 3;
        if self.plain_at(place) == "production" {
            place += 1;
        }
        // “in the `local end definition`”: which of two modules has it.
        let mut production = production;
        if self.plain_at(place) == "in"
            && self.plain_at(place + 1) == "the"
            && let Some(module) = code(place + 2)
        {
            production = format!("{production} in the {module}");
            place += 3;
        }
        // The production that it says to match is an argument, as every word that says something.
        let map = |entries: Vec<Term>| {
            let mut args = vec![Term::node("string", vec![Term::word(production.clone())])];
            args.extend(entries);
            Term::node("call", vec![Term::word("MapMatching"), Term::List(args)])
        };
        out.push((place, map(vec![]), Cost::NOTHING));
        let mut open = vec![(place, Vec::<Term>::new(), Cost::NOTHING)];
        while let Some((at, entries, cost)) = open.pop() {
            let mut place = at;
            while matches!(self.plain_at(place), "," | "and" | "with" | "the" | "field" | "fields" | "whose")
            {
                place += 1;
            }
            let Some(name) = code(place).filter(|_| place > at) else { continue };
            place += 1;
            if matches!(self.plain_at(place), "field" | "property") {
                place += 1;
            }
            if self.plain_at(place) != "set" || self.plain_at(place + 1) != "to" {
                continue;
            }
            for value in self.readings("expr", place + 2, true) {
                let mut entries = entries.clone();
                let key = Term::node("string", vec![Term::word(name.clone())]);
                entries.push(Term::node("list", vec![Term::List(vec![key, value.term.clone()])]));
                let cost = cost + NAME + value.cost;
                out.push((value.end, map(entries.clone()), cost));
                open.push((value.end, entries, cost));
            }
            if out.len() > READINGS {
                self.too_many.set(true);
                break;
            }
        }
        out
    }

    /// The end of the words after `'s` that no link says anything about, as many as can be the name of what something has.
    fn unlinked(&self, at: usize) -> Option<usize> {
        const ENDS: &[&str] = &[
            "is",
            "are",
            "was",
            "to",
            "with",
            "and",
            "or",
            "in",
            "on",
            "of",
            "as",
            "then",
            "given",
            "if",
            "has",
            "have",
            "does",
            "by",
            "for",
            "from",
            "at",
            "into",
            "contains",
            "exists",
            "until",
            "that",
            "which",
            "whose",
            "do",
            "not",
            "a",
            "an",
            "the",
            "be",
            "must",
            "using",
            "when",
            "otherwise",
            "equals",
            "matches",
            "starts",
            "ends",
            "includes",
            "implements",
            "relative",
            "before",
            "after",
            "itself",
        ];
        let is_word = |token: &Token| match &token.kind {
            Kind::Plain(text) => {
                text.starts_with(|c: char| c.is_ascii_alphabetic())
                    && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                    && !ENDS.contains(&text.as_str())
            }
            Kind::Marked(..) => false,
        };
        let mut end = at;
        while end < at + 5
            && self.tokens.get(end).is_some_and(|t| t.space && is_word(t) && (end == at || t.link.is_none()))
        {
            end += 1;
            // `top-level`: the hyphen is a token of its own.
            if self.plain_at(end) == "-" && self.tokens.get(end + 1).is_some_and(|t| !t.space && is_word(t)) {
                end += 2;
            }
        }
        (end > at && end < at + 5).then_some(end)
    }

    /// “⟦fire an event⟧ named `x` at _y_, using `XEvent`, with the `a` attribute initialized to _b_”: the name, the target, the interface and
    /// the attributes, by which DOM §2.10 describes an event.
    fn event(&self, at: usize) -> Vec<(usize, Term, Cost)> {
        let mut out = Vec::new();
        if self.plain_at(at) != "named" {
            return out;
        }
        let name = match self.tokens.get(at + 1).map(|t| &t.kind) {
            Some(Kind::Marked(Mark::Code, name)) => Term::node("string", vec![Term::word(name.clone())]),
            Some(Kind::Marked(Mark::Alias, name)) => Term::node("var", vec![Term::word(name.clone())]),
            Some(Kind::Marked(Mark::Str, name)) => Term::node("string", vec![Term::word(name.clone())]),
            _ => return out,
        };
        let string = |text: &str| Term::node("string", vec![Term::word(text)]);
        let interface =
            |name: &str| Term::node("call", vec![Term::word("TheInterface"), Term::List(vec![string(name)])]);
        // The parts can stand in any order: what is found so far, up to the token.
        type Said = (usize, Option<Term>, Option<Term>, Vec<Term>, bool, Cost);
        let mut open: Vec<Said> = vec![(at + 2, None, None, vec![], false, Cost::NOTHING)];
        let mut seen = 0;
        while let Some((at, target, constructor, fields, legacy, cost)) = open.pop() {
            seen += 1;
            if seen > READINGS {
                self.too_many.set(true);
                break;
            }
            if let Some(target) = &target {
                let kind = constructor.clone().unwrap_or_else(|| interface("Event"));
                let record = Term::node("record", vec![Term::word("Record"), Term::List(fields.clone())]);
                let mut args = vec![name.clone(), target.clone(), kind, record];
                if legacy {
                    args.push(Term::node("true", vec![]));
                }
                out.push((at, Term::List(args), cost));
            }
            let mut place = at;
            while matches!(self.plain_at(place), "," | "and" | "with" | "the") {
                place += 1;
            }
            match self.plain_at(place) {
                "at" if target.is_none() => {
                    for read in self.readings("single", place + 1, true) {
                        open.push((
                            read.end,
                            Some(read.term.clone()),
                            constructor.clone(),
                            fields.clone(),
                            legacy,
                            cost + NAME + read.cost,
                        ));
                    }
                }
                "using" if constructor.is_none() => {
                    if let Some(Kind::Marked(Mark::Code, name)) = self.tokens.get(place + 1).map(|t| &t.kind)
                    {
                        open.push((
                            place + 2,
                            target.clone(),
                            Some(interface(name)),
                            fields.clone(),
                            legacy,
                            cost + NAME,
                        ));
                    }
                }
                "legacy" if self.plain_at(place + 1) == "target" => {
                    let end = place + 5;
                    if self.plain_at(end - 1) == "set" {
                        open.push((end, target.clone(), constructor.clone(), fields.clone(), true, cost));
                    }
                }
                _ => {}
            }
            // “its `a` and `b` attributes initialized to true”
            let mut names: Vec<String> = Vec::new();
            let mut here = if self.plain_at(place) == "its" { place + 1 } else { place };
            while let Some(Kind::Marked(Mark::Code, name)) = self.tokens.get(here).map(|t| &t.kind) {
                names.push(name.clone());
                here += 1;
                while matches!(self.plain_at(here), "," | "and")
                    && matches!(
                        self.tokens.get(here + 1).map(|t| &t.kind),
                        Some(Kind::Marked(Mark::Code, _)) | Some(Kind::Plain(_))
                    )
                {
                    if !matches!(
                        self.tokens.get(here + 1).map(|t| &t.kind),
                        Some(Kind::Marked(Mark::Code, _))
                    ) && self.plain_at(here + 1) != "and"
                    {
                        break;
                    }
                    here += 1;
                }
            }
            if !names.is_empty() && matches!(self.plain_at(here), "attribute" | "attributes") {
                here += 1;
            }
            if !names.is_empty() && self.plain_at(here) == "initialized" && self.plain_at(here + 1) == "to" {
                for read in self.readings("expr", here + 2, true) {
                    let mut fields = fields.clone();
                    fields.extend(
                        names.iter().map(|name| {
                            Term::node("init", vec![Term::word(name.clone()), read.term.clone()])
                        }),
                    );
                    open.push((
                        read.end,
                        target.clone(),
                        constructor.clone(),
                        fields,
                        legacy,
                        cost + NAME + read.cost,
                    ));
                }
            }
        }
        out
    }

    /// The items that a new struct gets, behind its name: “whose ⟦URL⟧ is _x_ and ⟦client⟧ is null”, “with { ⟦URL⟧ → _x_ ⁏ … }”, or none.
    fn items_of_a_struct(&self, at: usize) -> Vec<(usize, Vec<Term>, Cost)> {
        let mut out = vec![(at, vec![], Cost::NOTHING)];
        let mut place = at;
        if self.plain_at(place) == "," {
            place += 1;
        }
        let (between, ends): (&str, Option<&str>) = match self.plain_at(place) {
            "whose" => ("is", None),
            "with" if self.plain_at(place + 1) == "{" => {
                place += 1;
                ("→", Some("}"))
            }
            // “a new value-with-size with ⟦value⟧ _value_ and ⟦size⟧ _size_” (Streams §8.1)
            "with" if matches!(self.link(place + 1), Some((Meaning::Member(_), end)) if matches!(self.tokens.get(end).map(|t| &t.kind), Some(Kind::Marked(Mark::Alias, _)))) => {
                ("", None)
            }
            _ => return out,
        };
        // Each has one reading at a place, or the line is not read.
        let mut found: Vec<(usize, Vec<Term>, Cost)> = vec![(place + 1, vec![], Cost::NOTHING)];
        while let Some((at, items, cost)) = found.pop() {
            let mut at = at;
            for word in ["and", "its", "the"] {
                if self.plain_at(at) == word {
                    at += 1;
                }
            }
            let Some((Meaning::Member(field), end)) = self.link(at) else { continue };
            if !between.is_empty() && self.plain_at(end) != between {
                continue;
            }
            let end = end + usize::from(!between.is_empty());
            for value in self.readings("expr", end, true) {
                let mut items = items.clone();
                items.push(Term::node("init", vec![Term::word(field.clone()), value.term.clone()]));
                let cost = cost + NAME + value.cost;
                match (ends, self.plain_at(value.end)) {
                    (Some(_), "⁏") | (None, "," | "and") => {
                        found.push((value.end + 1, items.clone(), cost))
                    }
                    _ => {}
                }
                match ends {
                    Some(mark) if self.plain_at(value.end) == mark => out.push((value.end + 1, items, cost)),
                    None => out.push((value.end, items, cost)),
                    _ => {}
                }
            }
            if out.len() + found.len() > READINGS {
                self.too_many.set(true);
                break;
            }
        }
        out
    }

    /// The conditions that a link at a token starts: “⟦scripting is disabled⟧ for _x_”.
    fn conditions(&self, at: usize) -> Vec<(Read, &'static str)> {
        let mut out = Vec::new();
        if let Some((Meaning::Operation(op), end)) = self.link(at)
            && !op.by_hand
        {
            // “⟦determine nosniff⟧ with _x_ is false”
            for (end, args, _, cost) in self.arguments(op, end, true) {
                for (word, value) in [("true", "true"), ("false", "false")] {
                    let verb = self.plain_at(end);
                    if matches!(verb, "is" | "returns" | "returned") && self.plain_at(end + 1) == word {
                        let is = Term::node("is", vec![call(op, args.clone()), Term::node(value, vec![])]);
                        out.push((
                            Read {
                                end: end + 2,
                                term: is,
                                level: 0,
                                open: CLOSED,
                                cost: LINK + cost,
                                of: false,
                            },
                            "test",
                        ));
                    }
                }
            }
        }
        // “_x_ is ⟦connected⟧”, “_x_ is not a ⟦y⟧ of _z_”: what stands in front is read first.
        // “the character indicated by _position_ is ⟦an ASCII digit⟧” (HTML §2.3.4.3): a verb ends whatever is open.
        for subject in self.readings("single", at, true) {
            let mut place = subject.end;
            let is_closed = usize::from(subject.open[row_of("single").expect("a category").0])
                >= row_of("single").expect("a category").1;
            let verbs = ["is", "are", "was", "has", "does", "do", "must"];
            if !is_closed && !verbs.contains(&self.plain_at(place)) {
                continue;
            }
            if !self.tokens.get(place).is_some_and(|t| t.space) {
                continue;
            }
            out.extend(self.in_a_state(&subject).into_iter().map(|read| (read, "test")));
            // “_x_ has a ⟦`src`⟧ attribute”, “does not have an ⟦`open`⟧ attribute” (HTML §4.11.1).
            let words =
                |words: &[&str]| words.iter().enumerate().all(|(i, w)| self.plain_at(place + i) == *w);
            let has = [
                (&["has", "a"][..], true),
                (&["has", "an"], true),
                (&["has", "no"], false),
                (&["does", "not", "have", "a"], false),
                (&["does", "not", "have", "an"], false),
            ];
            if let Some((said, answer)) = has.iter().find(|(said, _)| words(said))
                && let Some((Meaning::Attribute(name), end)) = self.link(place + said.len())
            {
                let end = if self.plain_at(end) == "content" { end + 1 } else { end };
                if self.plain_at(end) == "attribute" {
                    let there = attribute_of(&subject.term, name);
                    let null = Term::node("null", vec![]);
                    let is = Term::node("is", vec![there, null]);
                    let term = if *answer { Term::node("not", vec![is]) } else { is };
                    out.push((
                        Read {
                            end: end + 1,
                            term,
                            level: 0,
                            open: CLOSED,
                            cost: subject.cost + LINK,
                            of: false,
                        },
                        "test",
                    ));
                }
            }
            let has_the_verb = matches!(self.link(place), Some((Meaning::Condition(_), _)));
            // “_x_ must be ⟦valid⟧”, “_x_ must not be ⟦lost⟧”: what a requirement asks for is that it is so.
            let asks = match (self.plain_at(place), self.plain_at(place + 1), self.plain_at(place + 2)) {
                ("must", "be", _) => Some((place + 2, false)),
                ("must", "not", "be") => Some((place + 3, true)),
                _ => None,
            };
            if asks.is_none() && !matches!(self.plain_at(place), "is" | "are" | "was") || has_the_verb {
                // The words of the definition have the verb.
                let negated =
                    matches!(self.plain_at(place), "does" | "do") && self.plain_at(place + 1) == "not";
                let at = if negated { place + 2 } else { place };
                let (found, negated) = match self.denied(place) {
                    Some(found) => (Some(found), true),
                    None => (self.link(at), negated),
                };
                let Some((Meaning::Condition(op), end)) = found else { continue };
                let answer = Term::node(if negated { "false" } else { "true" }, vec![]);
                for (end, args, open, cost) in self.others(op, end) {
                    let args = std::iter::once(subject.term.clone()).chain(args).collect();
                    let term = Term::node("is", vec![call(op, args), answer.clone()]);
                    out.push((
                        Read { end, term, level: 0, open, cost: subject.cost + LINK + cost, of: false },
                        "test",
                    ));
                }
                continue;
            }
            let negated = match asks {
                Some((after, negated)) => {
                    place = after;
                    negated
                }
                None => {
                    place += 1;
                    let negated = self.plain_at(place) == "not";
                    place += usize::from(negated);
                    negated
                }
            };
            let start = place;
            let article = self.plain_at(place).to_string();
            if matches!(article.as_str(), "a" | "an" | "the") {
                place += 1;
            }
            let answer = Term::node(if negated { "false" } else { "true" }, vec![]);
            // “_x_ is a map matching the `y` production”: whether it does, and not whether it is a new one.
            if place > 0
                && let Some((end, Term::Node("call", parts), _)) =
                    self.map_matching(place - 1).into_iter().next()
            {
                let args =
                    std::iter::once(subject.term.clone()).chain(parts[1].parts().iter().cloned()).collect();
                let is = Term::node("call", vec![Term::word("IsAMapMatching"), Term::List(args)]);
                let term = Term::node("is", vec![is, answer.clone()]);
                out.push((
                    Read { end, term, level: 0, open: CLOSED, cost: subject.cost + LINK, of: false },
                    "test",
                ));
            }
            out.extend(self.elements_named(&subject, start, negated).map(|read| (read, "test")));
            // “_x_ is a ⟦network error⟧”: its definition in words says which are. A section about a kind of thing defines it too: “is an
            // ⟦environment settings object⟧”.
            let kind = match self.link(place) {
                Some((Meaning::Kind(name), end)) => Some((asks_for(&vocabulary::name_of(name), true), end)),
                Some((Meaning::Operation(op), end)) if op.params.is_empty() && article != "the" => {
                    let is_there = ["Is", "Are", "Has"].iter().any(|word| op.name.starts_with(word));
                    // “a ⟦source list⟧” can lead to the section “Source lists”.
                    let name = vocabulary::name_of(&words_of(&self.tokens[place..end]));
                    Some((if is_there { op.name.clone() } else { asks_for(&name, !article.is_empty()) }, end))
                }
                _ => None,
            };
            if let Some((name, end)) = kind {
                let is = Term::node("call", vec![Term::word(name), Term::List(vec![subject.term.clone()])]);
                let term = Term::node("is", vec![is, answer.clone()]);
                out.push((
                    Read { end, term, level: 0, open: CLOSED, cost: subject.cost + LINK, of: false },
                    "test",
                ));
            }
            let (op, end) = match self.link(place) {
                Some((Meaning::Condition(op), end)) => (op, end),
                // “_x_ is ⟦potentially trustworthy⟧”, by the name of an algorithm that determines it. With an article it is a thing: “is a ⟦top-level
                // traversable⟧” does not ask what the top-level traversable of _x_ is.
                Some((Meaning::Operation(op), end))
                    if !op.params.is_empty() && !op.by_hand && article.is_empty() =>
                {
                    (op, end)
                }
                _ => continue,
            };
            for (end, args, open, cost) in self.others(op, end) {
                let args = std::iter::once(subject.term.clone()).chain(args).collect();
                let term = Term::node("is", vec![call(op, args), answer.clone()]);
                out.push((
                    Read { end, term, level: 0, open, cost: subject.cost + LINK + cost, of: false },
                    "test",
                ));
            }
        }
        out
    }

    /// “_x_ is a ⟦`p`⟧ element”, “is an ⟦`a`⟧ or ⟦`area`⟧ element” (HTML §4.6.5), “is an ⟦`iframe`⟧”, “is either a ⟦`thead`⟧ or a ⟦`tbody`⟧”: what
    /// stands at `start`, behind “is” or “is not”. The text that defines an element says which namespace it is in.
    fn elements_named(&self, subject: &Read, start: usize, negated: bool) -> Option<Read> {
        let mut at = start;
        let (is_either, is_neither) =
            (self.plain_at(at) == "either", !negated && self.plain_at(at) == "neither");
        at += usize::from(is_either || is_neither);
        at += usize::from(matches!(self.plain_at(at), "a" | "an" | "the"));
        let (mut names, mut end, mut kind) = (Vec::new(), start, None);
        while let Some((Meaning::Element(name), after)) = self.link(at) {
            let own = self.element_kind(at)?;
            if *kind.get_or_insert(own) != own {
                return None;
            }
            names.push(Term::node("string", vec![Term::word(name.clone())]));
            (at, end) = (after, after);
            while matches!(self.plain_at(at), "," | "or" | "nor" | "a" | "an") {
                at += 1;
            }
        }
        // “either” and “neither” are for several.
        if names.is_empty() || (is_either || is_neither) && names.len() < 2 {
            return None;
        }
        // “an ⟦`iframe`⟧ ⟦`srcdoc`⟧ document” is none.
        let ends = [",", ".", ":", ";", ")", "and", "or", "but", "then", "that", "whose", "with"];
        match self.plain_at(end) {
            "element" | "elements" => end += 1,
            word if self.tokens.get(end).is_none() || ends.contains(&word) => {}
            _ => return None,
        }
        let kind = kind?;
        let (name, given) = match names.len() {
            1 => (format!("IsAn{kind}ElementNamed"), names.remove(0)),
            _ => (format!("IsAn{kind}ElementNamedOneOf"), Term::node("list", vec![Term::List(names)])),
        };
        let is = Term::node("call", vec![Term::word(name), Term::List(vec![subject.term.clone(), given])]);
        let answer = Term::node(if negated || is_neither { "false" } else { "true" }, vec![]);
        let term = Term::node("is", vec![is, answer]);
        Some(Read { end, term, level: 0, open: CLOSED, cost: subject.cost + LINK, of: false })
    }

    /// The kind of the element that the link at a token leads to: `HTML`, `SVG`, `MathML`.
    fn element_kind(&self, at: usize) -> Option<&'static str> {
        let (_, standard) = self.links?;
        let target = vocabulary::target(standard, &self.tokens.get(at)?.link.as_ref()?.target);
        vocabulary::element_kind(&target)
    }

    /// “_x_'s ⟦`type`⟧ attribute is in the ⟦Checkbox⟧ state”, “… is not in the ⟦A⟧ state or the ⟦B⟧ state”: which state its value stands for
    /// (HTML §2.3.3). The `subject` is the attribute.
    fn in_a_state(&self, subject: &Read) -> Option<Read> {
        let Term::Node("call", parts) = &subject.term else { return None };
        let [element, _, Term::Node("string", name)] = parts[1].parts() else { return None };
        if parts[0].text() != "AttributeWith" || self.plain_at(subject.end) != "is" {
            return None;
        }
        let mut place = subject.end + 1;
        let negated = matches!(self.plain_at(place), "not" | "neither");
        place += usize::from(negated);
        if self.plain_at(place) != "in" {
            return None;
        }
        let mut states: Vec<Term> = Vec::new();
        let mut end = None;
        loop {
            while matches!(self.plain_at(place), "in" | "the" | "or" | "nor" | "either" | "an" | "a") {
                place += 1;
            }
            let Some(link) = self.tokens.get(place).and_then(|t| t.link.as_ref()) else { break };
            let after = place + link.len;
            let name = words_of(&self.tokens[place..after]).to_lowercase();
            states.push(Term::node("enum", vec![Term::word(name.trim_end_matches(" state"))]));
            place = after;
            if matches!(self.plain_at(place), "state" | "State") {
                place += 1;
                end = Some(place);
            } else if name.ends_with(" state") {
                end = Some(place);
            }
            if !matches!(self.plain_at(place), "or" | "nor" | ",") {
                break;
            }
            place += 1;
        }
        let end = end.filter(|end| *end >= place || self.plain_at(place) != "state")?;
        let state = Term::node(
            "call",
            vec![
                Term::word("StateOfTheAttribute"),
                Term::List(vec![element.clone(), Term::node("string", name.clone())]),
            ],
        );
        let is = match states.as_slice() {
            [one] => Term::node("is", vec![state, one.clone()]),
            _ => Term::node("isoneof", vec![state, Term::List(states)]),
        };
        let term = if negated { Term::node("not", vec![is]) } else { is };
        Some(Read { end, term, level: 0, open: CLOSED, cost: subject.cost + LINK, of: false })
    }

    /// One predicate that is said of several things: “either _a_ or _b_ is null”, “neither _a_ nor _b_ is present”, “any of _x_, _y_, or _w_ are
    /// infinite or NaN”, “any of the arguments are …”. It is read with each of them in front of it, as if it were said of that one alone. So
    /// what only says something about them together is none: “_a_ and _b_ are the same” (HTML §7.1.1), “_a_ and _b_ are ⟦same origin⟧” (HTML §7.1.1).
    fn of_several(&self, at: usize) -> Vec<(Read, &'static str)> {
        let mut out = Vec::new();
        if self.links.is_none() {
            return out;
        }
        for Several { subjects, mut any, mut denied, end } in self.several(at) {
            // “If _isReady_ and _x_'s state is "closed"” says it of the second one alone: the first is a condition by itself.
            let verb = self.plain_at(end);
            if !any && !denied && !is_plural(verb) {
                continue;
            }
            let mut rest = end + 1;
            // “_a_ and _b_ are both null”, and “are not both null”, which one of them that is not makes true.
            let all = |at: usize| matches!(self.plain_at(at), "both" | "all" | "each");
            if !any && !denied && all(rest) {
                rest += 1;
            } else if !any && !denied && self.plain_at(rest) == "not" && all(rest + 1) {
                rest += 2;
                (any, denied) = (true, true);
            }
            if let Some(verb) = in_the_singular(verb) {
                let read: Vec<Vec<Read>> =
                    subjects.iter().map(|(subject, _)| self.said_of(subject, (&verb, end), rest)).collect();
                let ends = |reads: &[Read]| {
                    reads.iter().map(|read| read.end).collect::<std::collections::BTreeSet<_>>()
                };
                for end in ends(&read[0]) {
                    let read: Vec<Vec<&Read>> = read
                        .iter()
                        .map(|reads| reads.iter().filter(|read| read.end == end).collect())
                        .collect();
                    if read.iter().any(Vec::is_empty) {
                        continue;
                    }
                    // Where it says two things about one of them, both are readings.
                    for n in 0..read.iter().map(Vec::len).max().unwrap_or(0) {
                        let chosen: Vec<&Read> =
                            read.iter().map(|reads| reads[n.min(reads.len() - 1)]).collect();
                        if chosen.iter().any(|read| kind_of_test(&read.term) != kind_of_test(&chosen[0].term))
                        {
                            continue;
                        }
                        let tests = chosen.iter().zip(&subjects).map(|(read, (subject, optional))| {
                            let test = if denied { opposite(&read.term) } else { read.term.clone() };
                            match (optional, &subject[0].0.kind) {
                                (true, Kind::Marked(Mark::Alias, name)) => if_given(name, test, any),
                                _ => test,
                            }
                        });
                        let mut tests: Vec<Term> = tests.collect();
                        let term = match tests.len() {
                            1 => tests.remove(0),
                            _ => Term::node(if any { "or" } else { "and" }, vec![Term::List(tests)]),
                        };
                        let cost = PHRASE + chosen.iter().map(|read| read.cost).sum::<Cost>();
                        out.push((
                            Read { end, term, level: 0, open: chosen[0].open, cost, of: false },
                            "test",
                        ));
                    }
                }
            }
        }
        out
    }

    /// The things that can be listed at a token, each list with the verb behind it.
    fn several(&self, at: usize) -> Vec<Several> {
        let mut out = Vec::new();
        let quantified = QUANTIFIERS.iter().filter(|(words, ..)| {
            words.iter().enumerate().all(|(i, word)| self.plain_at(at + i).eq_ignore_ascii_case(word))
        });
        for (words, any, denied, last) in quantified {
            let start = at + words.len();
            let of = words.last() == Some(&"of");
            if of
                && self.plain_at(start) == "the"
                && matches!(self.plain_at(start + 1), "arguments" | "parameters")
                && let Some(own) = self.own.filter(|own| !own.arguments.is_empty())
            {
                let alias = |name: &String| {
                    (Token { kind: Kind::Marked(Mark::Alias, name.clone()), space: true, link: None }, None)
                };
                let subjects =
                    own.arguments.iter().map(|(name, optional)| (vec![alias(name)], *optional)).collect();
                out.push(Several { subjects, any: *any, denied: *denied, end: start + 2 });
            }
            for (subjects, _, end) in self.listed(start, last) {
                out.push(Several { subjects, any: *any, denied: *denied, end });
            }
        }
        for (subjects, word, end) in self.listed(at, &["or", "and"]) {
            out.push(Several { subjects, any: word == "or", denied: false, end });
        }
        out
    }

    /// Two or more things at a token, with commas and one of the words in front of the last: what each says, that word, and the place behind.
    #[allow(clippy::type_complexity)]
    fn listed(&self, at: usize, words: &[&str]) -> Vec<(Vec<(Vec<Placed>, bool)>, String, usize)> {
        // “the _x_ and _y_ arguments”
        let named = self.plain_at(at) == "the"
            && matches!(self.tokens.get(at + 1).map(|t| &t.kind), Some(Kind::Marked(Mark::Alias, _)));
        let mut out = Vec::new();
        let mut open: Vec<(Vec<(usize, usize)>, usize)> = vec![(vec![], if named { at + 1 } else { at })];
        while let Some((items, start)) = open.pop() {
            for end in self.ends_of_things(start, named) {
                let items: Vec<(usize, usize)> = items.iter().copied().chain([(start, end)]).collect();
                let comma = self.plain_at(end) == "," && !self.tokens[end].space;
                let behind = if comma { end + 1 } else { end };
                let word = self.plain_at(behind);
                if words.contains(&word) && (items.len() > 1 || !comma) {
                    for last in self.ends_of_things(behind + 1, named) {
                        let all: Vec<(usize, usize)> =
                            items.iter().copied().chain([(behind + 1, last)]).collect();
                        let place = match (named, self.plain_at(last)) {
                            (false, _) => last,
                            (true, "arguments" | "argument" | "parameters" | "parameter") => last + 1,
                            _ => continue,
                        };
                        out.push((
                            all.iter().map(|item| (self.whole_thing(all[0], *item), false)).collect(),
                            word.to_string(),
                            place,
                        ));
                    }
                } else if comma && items.len() < 12 {
                    open.push((items, behind));
                }
            }
        }
        out
    }

    /// Where something that a predicate can be said of ends: an expression, or by its link a member that has its owner in front of the first:
    /// “_x_'s ⟦width⟧ or ⟦height⟧”.
    fn ends_of_things(&self, at: usize, named: bool) -> std::collections::BTreeSet<usize> {
        let Some(token) = self.tokens.get(at) else { return Default::default() };
        if named {
            return matches!(token.kind, Kind::Marked(Mark::Alias, _))
                .then_some(at + 1)
                .into_iter()
                .collect();
        }
        let mut ends: std::collections::BTreeSet<usize> =
            self.readings("single", at, false).into_iter().map(|read| read.end).collect();
        if ends.is_empty()
            && let Some((Meaning::Member(_) | Meaning::Entry(_), end)) = self.link(at)
        {
            ends.insert(end);
        }
        ends
    }

    /// The tokens of one of several things, with the owner that stands only in front of the first.
    fn whole_thing(&self, first: (usize, usize), (start, end): (usize, usize)) -> Vec<Placed> {
        let own: Vec<Placed> = (start..end).map(|at| (self.tokens[at].clone(), Some(at))).collect();
        let has_owner = start == first.0 || !self.readings("single", start, false).is_empty();
        let owner = (first.0..first.1).rev().find(|at| self.plain_at(*at) == "'s");
        match owner.filter(|_| !has_owner) {
            Some(at) => {
                self.tokens[first.0..=at].iter().map(|token| (token.clone(), None)).chain(own).collect()
            }
            None => own,
        }
    }

    /// “_x_ is a ⟦P⟧ whose ⟦q⟧ is …”, “_x_ is a ⟦P⟧ that has …”: both are said of _x_. `first` is what is read up to the “whose”.
    fn whose(&self, at: usize, first: &Read) -> Vec<Read> {
        let word = self.plain_at(first.end);
        if !matches!(word, "whose" | "that") {
            return vec![];
        }
        let verb = |i: usize| matches!(self.plain_at(i), "is" | "are");
        let subject = self.readings("single", at, true).into_iter().map(|read| read.end);
        let Some(end) = subject
            .filter(|end| *end < first.end && verb(*end) && matches!(self.plain_at(end + 1), "a" | "an"))
            .max()
        else {
            return vec![];
        };
        // It is named once.
        let thing: Vec<Placed> = self.tokens[at..end].iter().map(|token| (token.clone(), None)).collect();
        let rest = first.end + 1;
        let said = match word {
            "whose" => {
                let mut tokens = thing;
                tokens.push((Token { kind: Kind::Plain("'s".into()), space: false, link: None }, None));
                self.said_after(&tokens, rest)
            }
            _ if matches!(self.plain_at(rest), "is" | "has" | "does") => self.said_after(&thing, rest),
            _ => vec![],
        };
        let both = |read: Read| Read {
            term: Term::node("and", vec![Term::List(vec![first.term.clone(), read.term])]),
            cost: first.cost + read.cost,
            ..read
        };
        said.into_iter().map(both).collect()
    }

    /// What stands at `rest`, behind a verb, read as if it were said of one thing alone: for each end the readings that cost least.
    fn said_of(&self, subject: &[Placed], (verb, place): (&str, usize), rest: usize) -> Vec<Read> {
        let verb = Token {
            kind: Kind::Plain(verb.to_string()),
            space: true,
            link: self.tokens[rest - 1].link.clone(),
        };
        let subject: Vec<Placed> = subject.iter().cloned().chain([(verb, Some(place))]).collect();
        self.said_after(&subject, rest)
    }

    /// The tests that some words and those at `rest` are together: for each end the readings that cost least.
    fn said_after(&self, words: &[Placed], rest: usize) -> Vec<Read> {
        let word = |word: &str| Token { kind: Kind::Plain(word.to_string()), space: true, link: None };
        // Not at the start of a line, where a word can be a step.
        let mut tokens = vec![word("If")];
        tokens.extend(words.iter().map(|(token, _)| token.clone()));
        tokens[1].space = true;
        let shift = tokens.len();
        tokens.extend(self.tokens[rest..].iter().cloned());
        let (known, too_many, furthest) = Default::default();
        let origin = [None]
            .into_iter()
            .chain(words.iter().map(|(_, place)| *place))
            .chain((rest..self.tokens.len()).map(Some))
            .collect();
        let reader = Reader {
            book: self.book,
            links: self.links,
            names: self.names,
            own: self.own,
            tokens,
            known,
            id: trace::reader(),
            asked_by: Some(self.id),
            origin,
            too_many,
            furthest,
            asks_what_is_held: self.asks_what_is_held.clone(),
        };
        let read = reader.readings("test", 1, true);
        reader.keep();
        let mut out: Vec<Read> = Vec::new();
        for read in read.into_iter().filter(|read| read.end >= shift) {
            let read = Read { end: read.end - shift + rest, ..read };
            match out.iter().find(|other| other.end == read.end).map(|other| other.cost) {
                Some(least) if least < read.cost => continue,
                Some(least) if least > read.cost => out.retain(|other| other.end != read.end),
                _ => {}
            }
            if !out.iter().any(|other| other.end == read.end && other.term == read.term) {
                out.push(read);
            }
        }
        if reader.too_many.get() {
            self.too_many.set(true);
        }
        let furthest = reader.furthest.get();
        if furthest >= shift {
            self.furthest.set(self.furthest.get().max(furthest - shift + rest));
        }
        out
    }

    /// What a condition asks for besides what stands in front of it: “is an inclusive ancestor of _x_”, “is ⟦same origin⟧ with _y_”.
    fn others(&self, op: &Operation, at: usize) -> Vec<(usize, Vec<Term>, Open, Cost)> {
        let wanted = op.params.len().saturating_sub(1);
        if wanted == 0 {
            return vec![(at, vec![], CLOSED, Cost::NOTHING)];
        }
        let mut out = Vec::new();
        // “is ⟦exposed for paint timing⟧, given _document_”
        let at = if self.plain_at(at) == "," && self.plain_at(at + 1) == "given" { at + 1 } else { at };
        let word = self.plain_at(at);
        let start = if CONNECTIVES.contains(&word) || word == "than" { at + 1 } else { at };
        if wanted == 1 {
            for read in self.readings("single", start, true) {
                out.push((read.end, vec![read.term.clone()], opened("single", read.open), NAME + read.cost));
            }
        }
        out
    }

    /// What can go on from something read, by what a link means there: “_x_'s ⟦root⟧”, “_x_ is ⟦connected⟧”.
    fn linked_after(&self, row: usize, at: usize, first: &Read) -> Vec<(Read, usize)> {
        let mut out = Vec::new();
        let is_row = |category: &str| row_of(category).filter(|(r, _)| *r == row).map(|(_, level)| level);
        let Some(token) = self.tokens.get(first.end) else { return out };
        // “set _a_ to _x_, _b_ to _y_, and _c_ to _z_”, “set _a_'s ⟦scheme⟧ to _x_, ⟦host⟧ to _y_, and ⟦port⟧ to _z_”: one “set” for all.
        if let Some(level) = is_row("step")
            && self.links.is_some()
            && first.level >= level
            && self.plain_at(at).eq_ignore_ascii_case("set")
        {
            let sets = |term: &Term| matches!(term, Term::Node("set", _));
            let steps = match &first.term {
                Term::Node("steps", parts) if parts[0].parts().iter().all(sets) => parts[0].parts().to_vec(),
                one if sets(one) => vec![one.clone()],
                _ => vec![],
            };
            let mut place = first.end;
            for word in [",", "and"] {
                if self.plain_at(place) == word {
                    place += 1;
                }
            }
            let mut targets: Vec<(usize, Term, Cost)> = Vec::new();
            if place > first.end && !steps.is_empty() {
                let is_place = |term: &Term| matches!(term, Term::Node("var" | "field" | "index", _));
                let whole =
                    self.readings("single", place, false).into_iter().filter(|target| is_place(&target.term));
                targets.extend(whole.map(|target| (target.end, target.term, target.cost)));
                // What the first one is a field of has the others too.
                if let Some((Meaning::Member(field), end)) = self.link(place)
                    && let Term::Node("field", parts) = &steps[0].parts()[0]
                {
                    targets.push((
                        end,
                        Term::node("field", vec![parts[0].clone(), Term::word(field.clone())]),
                        Cost::of(LINK),
                    ));
                }
                if let Some((Meaning::Entry(name), end)) = self.link(place)
                    && let Term::Node("index", parts) = &steps[0].parts()[0]
                {
                    targets.push((end, entry_of(&parts[0], name), Cost::of(LINK)));
                }
            }
            for (end, target, more) in targets.into_iter().filter(|(end, ..)| self.plain_at(*end) == "to") {
                for value in self.readings("expr", end + 1, true) {
                    let set = Term::node("set", vec![target.clone(), value.term.clone()]);
                    let term =
                        Term::node("steps", vec![Term::List(steps.iter().cloned().chain([set]).collect())]);
                    let cost = first.cost + NAME + more + value.cost;
                    out.push((
                        Read {
                            end: value.end,
                            term,
                            level,
                            open: opened("expr", value.open),
                            cost,
                            of: false,
                        },
                        level,
                    ));
                }
            }
        }
        // “_x_, ⟦serialized⟧”, “_x_ ⟦converted⟧ to a string”: an operation on what stands in front.
        if let Some(level) = is_row("single")
            && first.level >= level
            && usize::from(first.open[row]) >= level
        {
            let mut place = first.end;
            let comma = self.plain_at(place) == ",";
            if comma {
                place += 1;
            }
            if let Some((Meaning::Operation(op), end)) = self.link(place)
                && !op.by_hand
                && (self.plain_at(place).ends_with("ed") || self.plain_at(end - 1).ends_with("ed"))
                && !op.params.is_empty()
                && op.params.iter().skip(1).all(|p| p.optional)
            {
                let rest =
                    Operation { params: op.params[1..].to_vec(), fixed: vec![], order: vec![], ..op.clone() };
                for (end, args, open, cost) in self.arguments(&rest, end, true) {
                    let args = std::iter::once(first.term.clone()).chain(args).collect();
                    out.push((
                        Read {
                            end,
                            term: call(op, args),
                            level,
                            open,
                            cost: first.cost + LINK + cost,
                            of: false,
                        },
                        level,
                    ));
                }
            }
        }
        if is_row("test").is_some()
            && let Some(level) = is_row("both")
            && self.links.is_some()
        {
            out.extend(self.whose(at, first).into_iter().map(|read| (read, level)));
        }
        // What something has by the words themselves: they lead to what it is, or nowhere.
        if let Some(level) = is_row("single")
            && self.links.is_some()
            && first.level >= level
            && usize::from(first.open[row]) >= level
            && !token.space
            && !first.of
            && matches!(self.plain_at(first.end), "'s" | "'")
        {
            let at = first.end + 1;
            let known = self.link(at);
            let end = match known {
                Some((Meaning::Thing(_) | Meaning::Kind(_) | Meaning::Interface(_), end)) => Some(end),
                Some(_) => None,
                None => match self.tokens.get(at).and_then(|t| t.link.as_ref()) {
                    Some(link) => Some(at + link.len),
                    None => self.unlinked(at),
                },
            };
            if let Some(end) = end.filter(|end| *end <= self.tokens.len()) {
                let field = words_of(&self.tokens[at..end]);
                let field = field
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { ' ' })
                    .collect::<String>();
                let field = field.split_whitespace().collect::<Vec<_>>().join(" ");
                // Words with a link have a definition. Others have to be a name that some definition gives to a member: “first child” would be
                // read as a field that nothing has.
                let linked = self.tokens[at].link.is_some();
                if !field.is_empty()
                    && (linked || self.links.is_some_and(|(vocabulary, _)| vocabulary.is_member(&field)))
                {
                    let cost = if self.tokens[at].link.is_some() { PHRASE + 100 } else { PHRASE + 500 };
                    let term = Term::node("field", vec![first.term.clone(), Term::word(field)]);
                    out.push((
                        Read { end, term, level, open: CLOSED, cost: first.cost + cost, of: false },
                        level,
                    ));
                }
            }
        }
        // “_extent_.⟦width⟧” (WebGPU §27.1), where the text says how it is computed.
        if let Some(level) = is_row("single")
            && !token.space
            && !first.of
            && self.plain_at(first.end) == "."
            && self.tokens.get(first.end + 1).is_some_and(|next| !next.space)
            && let Some((Meaning::Operation(op), end)) = self.link(first.end + 1)
            && !op.by_hand
            && op.params.len() == 1
        {
            let term = call(op, vec![first.term.clone()]);
            out.push((Read { end, term, level, open: CLOSED, cost: first.cost + LINK, of: false }, level));
        }
        // “_x_.⟦reader type⟧”
        if let Some(level) = is_row("single")
            && matches!(first.term, Term::Node("var" | "field", _))
            && !token.space
            && self.plain_at(first.end) == "."
            && self
                .tokens
                .get(first.end + 1)
                .is_some_and(|next| !next.space && !matches!(next.kind, Kind::Marked(..)))
            && let Some((Meaning::Member(field), end)) = self.link(first.end + 1)
        {
            let term = Term::node("field", vec![first.term.clone(), Term::word(field.clone())]);
            out.push((Read { end, term, level, open: CLOSED, cost: first.cost + LINK, of: false }, level));
        }
        // “_options_.⟦`signal`⟧”, “_device_.⟦[[limits]]⟧.⟦`maxBindGroups`⟧”, where an operation gives the limits.
        if let Some(level) = is_row("single")
            && matches!(first.term, Term::Node("var" | "field" | "index" | "call", _))
            && !token.space
            && self.plain_at(first.end) == "."
            && self.tokens.get(first.end + 1).is_some_and(|next| !next.space)
            && let Some((Meaning::Entry(name), end)) = self.link(first.end + 1)
        {
            out.push((
                Read {
                    end,
                    term: entry_of(&first.term, name),
                    level,
                    open: CLOSED,
                    cost: first.cost + LINK,
                    of: false,
                },
                level,
            ));
        }
        if let Some(level) = is_row("single")
            && first.level >= level
            && usize::from(first.open[row]) >= level
            && !token.space
            && !first.of
            && self.plain_at(first.end) == "'s"
            && let Some((meaning, end)) = self.link(first.end + 1)
        {
            let mut end = end;
            let term = match meaning {
                Meaning::Member(field) => {
                    // “_x_'s ⟦`readyState`⟧ attribute”
                    if self.tokens.get(end - 1).is_some_and(|t| matches!(t.kind, Kind::Marked(Mark::Code, _)))
                        && self.plain_at(end) == "attribute"
                    {
                        end += 1;
                    }
                    Some(Term::node(
                        "field",
                        vec![self.that_has(first.end + 1, first.term.clone()), Term::word(field.clone())],
                    ))
                }
                Meaning::Entry(name) => {
                    end += usize::from(self.plain_at(end) == "member");
                    Some(entry_of(&first.term, name))
                }
                Meaning::Called(field) => {
                    let field = Term::node("field", vec![first.term.clone(), Term::word(field.clone())]);
                    Some(Term::node("apply", vec![field, Term::List(vec![])]))
                }
                Meaning::Attribute(name) => {
                    let start = end;
                    for word in ["content", "attribute"] {
                        if self.plain_at(end) == word {
                            end += 1;
                        }
                    }
                    let mut term = attribute_of(&first.term, name);
                    if self.plain_at(end) == "'s" && self.plain_at(end + 1) == "value" {
                        end += 2;
                        term = Term::node("field", vec![term, Term::word("value")]);
                    } else if self.plain_at(end) == "value" {
                        end += 1;
                        term = Term::node("field", vec![term, Term::word("value")]);
                    }
                    (end > start).then_some(term)
                }
                Meaning::Operation(op)
                    if !op.by_hand
                        && op.params.iter().skip(1).all(|p| p.optional)
                        && !op.params.is_empty() =>
                {
                    Some(call(op, vec![first.term.clone()]))
                }
                _ => None,
            };
            if let Some(term) = term {
                out.push((
                    Read { end, term, level, open: CLOSED, cost: first.cost + LINK, of: false },
                    level,
                ));
            }
        }
        out
    }

    /// What stands after the name of an operation: its arguments, by what its definition says about them.
    fn arguments(&self, op: &Operation, at: usize, whole: bool) -> Vec<(usize, Vec<Term>, Open, Cost)> {
        let called = self.in_parentheses(op, at);
        if !called.is_empty() {
            return called;
        }
        let mut starts = vec![at];
        // “⟦create⟧ a `Request` object, given”: the words of the definition can come again.
        if !op.fixed.is_empty() {
            let same = op
                .fixed
                .iter()
                .enumerate()
                .all(|(i, kind)| self.tokens.get(at + i).is_some_and(|t| t.kind == *kind));
            if same {
                starts = vec![at + op.fixed.len()];
            }
        }
        let mut out = Vec::new();
        for start in starts {
            self.arguments_from(op, 0, start, true, vec![], CLOSED, Cost::NOTHING, &mut out);
        }
        // “on _url_ with _base_, if given” (URL §6.1): an argument that is not there is not there for the operation either.
        for (end, args, ..) in &mut out {
            let given =
                [",", "if", "given"].iter().enumerate().all(|(i, word)| self.plain_at(*end + i) == *word);
            if given && args.last().is_some_and(|last| last.is("var")) {
                *end += 3;
            }
        }
        // “passing _x_ as its argument”
        for (end, ..) in &mut out {
            if self.plain_at(*end) == "as"
                && matches!(self.plain_at(*end + 1), "its" | "the")
                && self.plain_at(*end + 2).starts_with("argument")
            {
                *end += 3;
            }
        }
        // Without its arguments it is a name that is only spoken of.
        out.retain(|(_, args, ..)| args.len() >= op.params.iter().filter(|p| !p.optional).count());
        if !whole && op.params.is_empty() {
            // “For each _x_ in ⟦active BiDi sessions⟧”
            out.iter_mut().for_each(|(.., cost)| *cost += LEFT_OUT);
        }
        out
    }

    /// The arguments of an operation as a program has them, right behind its name: “⟦validating GPUTexelCopyTextureInfo⟧(_source_, _copySize_)”.
    fn in_parentheses(&self, op: &Operation, at: usize) -> Vec<(usize, Vec<Term>, Open, Cost)> {
        if self.plain_at(at) != "(" || self.tokens.get(at).is_none_or(|t| t.space) {
            return vec![];
        }
        let mut found: Vec<(usize, Vec<Term>, Cost)> = vec![(at + 1, vec![], Cost::NOTHING)];
        let mut out = Vec::new();
        while let Some((place, args, cost)) = found.pop() {
            if self.plain_at(place) == ")" && args.is_empty() {
                out.push((place + 1, args, CLOSED, cost));
                continue;
            }
            for read in self.readings("expr", place, true) {
                let mut args = args.clone();
                args.push(read.term.clone());
                let cost = cost + NAME + read.cost;
                match self.plain_at(read.end) {
                    "," if args.len() < op.params.len() => found.push((read.end + 1, args, cost)),
                    ")" => out.push((read.end + 1, args, CLOSED, cost)),
                    _ => {}
                }
            }
            if out.len() + found.len() > READINGS {
                self.too_many.set(true);
                break;
            }
        }
        let needed = op.params.iter().filter(|p| !p.optional).count();
        out.retain(|(_, args, ..)| (needed..=op.params.len()).contains(&args.len()));
        out
    }

    /// The parameter of an operation, from `next` on, whose name stands at a place: how many are in front of it, all of them optional,
    /// and where the name ends. Its words can be the definition's, “state override”, or a link to where the definition names it.
    fn parameter(&self, op: &Operation, next: usize, at: usize) -> Option<(usize, usize)> {
        let named = |param: &vocabulary::Param| {
            let len = (1..=4).find(|n| {
                let words = self.tokens.get(at..at + n).unwrap_or_default();
                !words.is_empty() && notation::whatwg::alias(&words_of(words)) == param.alias
            })?;
            Some(at + len)
        };
        let params = op.params.iter().skip(next).enumerate();
        let (place, end) = params.filter_map(|(i, param)| Some((i, named(param)?))).next()?;
        op.params[next..next + place].iter().all(|p| p.optional).then_some((place, end))
    }

    #[allow(clippy::too_many_arguments)]
    fn arguments_from(
        &self,
        op: &Operation,
        next: usize,
        at: usize,
        first: bool,
        args: Vec<Term>,
        open: Open,
        cost: Cost,
        out: &mut Vec<(usize, Vec<Term>, Open, Cost)>,
    ) {
        out.push((at, args.clone(), open, cost));
        let Some(param) = op.params.get(next) else { return };
        if out.len() > READINGS {
            self.too_many.set(true);
            return;
        }
        // Something can follow an argument only when no wider place is open at its end.
        if !first && row_of("expr").is_some_and(|(row, level)| usize::from(open[row]) < level) {
            return;
        }
        // The words between it and what is before it: a comma, “and”, a word that says what it is for, and what it is.
        let mut place = at;
        let mut said = false;
        if self.plain_at(place) == "," {
            place += 1;
            said = true;
        }
        if self.plain_at(place) == "and" {
            // “⟦Serialize⟧ and ⟦isomorphic encode⟧ _x_”: another name follows, and no argument.
            if first && next == 0 {
                return;
            }
            place += 1;
            said = true;
        }
        // “relative to _x_”, “with arguments _x_”, “algorithm given _x_”.
        for word in ["algorithm", "steps", "operation", "relative"] {
            if self.plain_at(place) == word && (word != "relative" || self.plain_at(place + 1) == "to") {
                place += 1;
            }
        }
        let word = self.plain_at(place);
        let connective = CONNECTIVES.contains(&word);
        let is_steps = param
            .words
            .iter()
            .any(|w| matches!(w, Kind::Plain(w) if matches!(w.as_str(), "steps" | "algorithm")))
            || param.alias.ends_with("teps")
            || param.alias.starts_with("process")
            || param.alias == "algorithm";
        if is_steps {
            self.steps_as_argument(op, next, place, &args, cost, out);
        }
        // “with _x_ set to …”, where _x_ is the name that the definition gives to a parameter.
        let named = if matches!(self.plain_at(place), "with" | "and") { place + 1 } else { place };
        if (said || named > place)
            && let Some((at, end)) = self.parameter(op, next, named)
            && self.plain_at(end) == "set"
            && self.plain_at(end + 1) == "to"
        {
            let mut before = args.clone();
            before.extend((0..at).map(|_| missing()));
            let given = next + at;
            let mut words = end + 2;
            while matches!(
                self.plain_at(words),
                "the" | "these" | "following" | "steps" | "step" | "algorithm"
            ) {
                words += 1;
            }
            if words > end + 2 {
                // “set to the following steps given _response_:” (HTML §4.2.4.3)
                let (_, params) = vocabulary::parameters(&self.tokens[words.min(self.tokens.len())..]);
                if self.tokens.last().is_some_and(|t| t.kind == Kind::Plain(":".to_string())) {
                    let one = |p: &vocabulary::Param| {
                        Term::node("param", vec![Term::word("required"), Term::word(p.alias.clone())])
                    };
                    let closure = Term::node(
                        "closure",
                        vec![Term::List(params.iter().map(one).collect()), Term::List(vec![])],
                    );
                    before.push(closure);
                    out.push((self.tokens.len() - 1, before, CLOSED, cost + NAME));
                }
            } else {
                self.argument(op, given, end + 2, false, &before, cost, out);
            }
        }
        // “with _x_ as ⟦url⟧ and host state as ⟦state override⟧”
        if said || named > place {
            for value in self.readings("single", named, true) {
                if self.plain_at(value.end) != "as" {
                    continue;
                }
                let Some((at, end)) = self.parameter(op, next, value.end + 1) else { continue };
                let mut given = args.clone();
                given.extend((0..at).map(|_| missing()));
                given.push(value.term.clone());
                self.arguments_from(
                    op,
                    next + at + 1,
                    end,
                    false,
                    given,
                    CLOSED,
                    cost + NAME + value.cost,
                    out,
                );
            }
        }
        let fits = match (connective, param.connective.as_str()) {
            // “given”, “with” and “using” are said for each other, and “for”, “of”, “on” and “in”.
            (true, "") => matches!(
                word,
                "given"
                    | "with"
                    | "using"
                    | "passing"
                    | "on"
                    | "for"
                    | "to"
                    | "of"
                    | "from"
                    | "in"
                    | "as"
                    | "at"
            ),
            (true, wanted) => {
                word == wanted
                    || matches!(word, "given" | "with" | "using" | "passing")
                    || matches!(
                        (word, wanted),
                        (
                            "on" | "of" | "for" | "to" | "in",
                            "given" | "with" | "on" | "of" | "for" | "to" | "in"
                        ) | ("in", "into")
                            | ("into", "in")
                    )
            }
            (false, "") => true,
            (false, _) => said || first && next == 0,
        };
        if fits {
            let mut start = if connective { place + 1 } else { place };
            if connective && self.plain_at(start) == "arguments" {
                start += 1;
            }
            if (connective || said || first) && !(is_steps && word == "to") {
                self.argument(op, next, start, first && !connective, &args, cost, out);
            }
        }
        // What is optional can be left out in front of what has a word of its own.
        if param.optional && op.params.len() > next + 1 {
            let mut args = args.clone();
            args.push(missing());
            let mut more = Vec::new();
            self.arguments_from(op, next + 1, at, first, args, open, cost + LEFT_OUT, &mut more);
            out.extend(more.into_iter().filter(|(_, args, ..)| args.len() > next + 1));
        }
    }

    /// Steps that an operation gets: “to fire an event named `load` at _x_”, “to run the following steps:”, “and these steps:”.
    fn steps_as_argument(
        &self,
        op: &Operation,
        next: usize,
        at: usize,
        args: &[Term],
        cost: Cost,
        out: &mut Vec<(usize, Vec<Term>, Open, Cost)>,
    ) {
        let mut go = |end: usize, steps: Term, open: Open, more: Cost| {
            let mut args = args.to_vec();
            args.push(steps);
            self.arguments_from(op, next + 1, end, false, args, open, cost + NAME + more, out);
        };
        let mut place = at;
        for word in ["with", "given", "to", "run", "perform", "execute"] {
            if self.plain_at(place) == word {
                place += 1;
            }
        }
        // “the following steps:” at the end of the line.
        let mut words = place;
        while matches!(
            self.plain_at(words),
            "the" | "these" | "following" | "steps" | "step" | "substeps" | "algorithm" | "this" | "below"
        ) {
            words += 1;
        }
        if words > place && self.plain_at(words) == ":" && words + 1 == self.tokens.len() {
            let closure = Term::node("closure", vec![Term::List(vec![]), Term::List(vec![])]);
            go(words, closure, CLOSED, Cost::NOTHING);
            return;
        }
        if place > at
            && let Some(Kind::Marked(Mark::Alias, name)) = self.tokens.get(place).map(|t| &t.kind)
        {
            go(place + 1, Term::node("var", vec![Term::word(name.clone())]), CLOSED, Cost::NOTHING);
        }
        if self.plain_at(at) == "to" {
            for read in self.readings("step", at + 1, true) {
                let steps = match &read.term {
                    Term::Node("steps", parts) => parts[0].clone(),
                    one => Term::List(vec![one.clone()]),
                };
                go(read.end, parse::inline(steps, Term::List(vec![])), opened("step", read.open), read.cost);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn argument(
        &self,
        op: &Operation,
        next: usize,
        start: usize,
        first: bool,
        args: &[Term],
        cost: Cost,
        out: &mut Vec<(usize, Vec<Term>, Open, Cost)>,
    ) {
        let Some(token) = self.tokens.get(start) else { return };
        if !token.space && !first {
            return;
        }
        for read in self.readings("expr", start, true) {
            let mut args = args.to_vec();
            args.push(read.term.clone());
            self.arguments_from(
                op,
                next + 1,
                read.end,
                false,
                args,
                opened("expr", read.open),
                cost + NAME + read.cost,
                out,
            );
        }
    }

    /// The ways the pieces of a template can stand at a token, with what their places hold and what
    /// is open at the end. `cost` is what the reading costs before them.
    fn pieces(
        &self,
        pieces: &[Piece],
        own: bool,
        first: bool,
        at: usize,
        found: Found,
        cost: Cost,
    ) -> Vec<(usize, Found, Open, Cost)> {
        let Some((piece, rest)) = pieces.split_first() else { return vec![(at, found, CLOSED, cost)] };
        let mut out = Vec::new();
        for (end, name, term, open, more) in self.piece(piece, own, first, at, rest.is_empty()) {
            let mut found = found.clone();
            if let Some(name) = name {
                match found.iter().find(|(n, _)| *n == name) {
                    Some((_, known)) if *known != term => continue,
                    Some(_) => {}
                    None => found.push((name, term)),
                }
            }
            if rest.is_empty() {
                out.push((end, found, open, cost + more));
            } else {
                out.extend(self.pieces(rest, own, false, end, found, cost + more));
            }
            if out.len() > READINGS {
                self.too_many.set(true);
                break;
            }
        }
        out
    }

    /// The ways one piece can stand at a token. `last` when nothing of its phrase follows.
    fn piece(
        &self,
        piece: &Piece,
        own: bool,
        first: bool,
        at: usize,
        last: bool,
    ) -> Vec<(usize, Option<String>, Term, Open, Cost)> {
        if at > self.furthest.get() {
            self.furthest.set(at);
        }
        let nothing = Term::List(vec![]);
        let closed = |end: usize, name: Option<&String>, term: Term| {
            let cost = Cost::of(if name.is_some() { NAME } else { 0 });
            (end, name.cloned(), term, CLOSED, cost)
        };
        let Some(token) = self.tokens.get(at) else {
            return match &piece.part {
                Part::Items(name, _, Join::Commas) => vec![closed(at, Some(name), nothing)],
                _ => vec![],
            };
        };
        let spaced = first || token.space == piece.space;
        match &piece.part {
            Part::Fixed(kind) => {
                // A sentence starts with a capital letter, also after “Assert:”.
                let starts = at == 0 || self.tokens[at - 1].text() == ":";
                let equal = same(kind, &token.kind, false) || (starts && same(kind, &token.kind, true));
                let linked = |l: &prose::LinkFrom| {
                    self.links.is_some_and(|(_, standard)| {
                        self.book.reads_a_link(&vocabulary::target(standard, &l.target))
                    })
                };
                let equal = equal && (own || !token.link.as_ref().is_some_and(linked));
                if spaced && equal { vec![closed(at + 1, None, nothing)] } else { vec![] }
            }
            Part::Linked(kind, wanted) => {
                let starts = at == 0 || self.tokens[at - 1].text() == ":";
                let equal = same(kind, &token.kind, false) || (starts && same(kind, &token.kind, true));
                let leads = |standard: &str| {
                    token.link.as_ref().is_some_and(|l| vocabulary::target(standard, &l.target) == *wanted)
                };
                let linked = self.links.is_some_and(|(_, standard)| leads(standard));
                if spaced && equal && linked { vec![closed(at + 1, None, nothing)] } else { vec![] }
            }
            Part::Name(mark, name) => {
                let text = match (mark, &token.kind) {
                    (Some(m), Kind::Marked(n, text)) if m == n => text,
                    (None, Kind::Plain(text)) if is_name(text) => text,
                    _ => return vec![],
                };
                if spaced { vec![closed(at + 1, Some(name), Term::word(text))] } else { vec![] }
            }
            Part::Rest(name) => {
                let text = prose::untokenize(&self.tokens[at..]);
                if spaced { vec![closed(self.tokens.len(), Some(name), Term::word(text))] } else { vec![] }
            }
            Part::Number(name) => match &token.kind {
                Kind::Plain(text) if spaced && text.starts_with(|c: char| c.is_ascii_digit()) => {
                    vec![closed(at + 1, Some(name), Term::word(text))]
                }
                _ => vec![],
            },
            Part::Capitals(name) => {
                let capital = |c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '-';
                let words = self.while_words(at, spaced, |text| text.chars().all(capital));
                words.map(|(end, text)| closed(end, Some(name), Term::word(text))).into_iter().collect()
            }
            Part::Schema(name) | Part::Title(name) => {
                let words = self.while_words(at, spaced, |text| {
                    text.starts_with(|c: char| c.is_ascii_uppercase())
                        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                });
                let named = |text: String| match &piece.part {
                    Part::Title(_) => text,
                    _ => schema_named(&text).to_string(),
                };
                words
                    .map(|(end, text)| closed(end, Some(name), Term::word(named(text))))
                    .into_iter()
                    .collect()
            }
            Part::WordsOf(name) => {
                // One to four words. The term has them, so that a reading says all that the sentence does.
                let is_word = |token: &Token| match &token.kind {
                    Kind::Plain(text) => {
                        text.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                            && !matches!(
                                text.as_str(),
                                "and"
                                    | "or"
                                    | "in"
                                    | "on"
                                    | "with"
                                    | "is"
                                    | "whose"
                                    | "that"
                                    | "given"
                                    | "for"
                                    | "to"
                                    | "of"
                                    | "from"
                                    | "containing"
                            )
                    }
                    Kind::Marked(Mark::Code, _) => true,
                    Kind::Marked(..) => false,
                };
                let len = self.tokens[at..].iter().take_while(|token| is_word(token)).count().min(4);
                let words = |n: usize| Term::word(words_of(&self.tokens[at..at + n]));
                (1..=len)
                    .filter(|_| spaced)
                    .map(|n| (at + n, Some(name.clone()), words(n), CLOSED, Cost::of(n * 2)))
                    .collect()
            }
            Part::Article => {
                let article = matches!(&token.kind, Kind::Plain(text) if text == "a" || text == "an");
                if spaced && article { vec![closed(at + 1, None, nothing)] } else { vec![] }
            }
            // A flag that is only set or unset is one by its name.
            Part::Hole(name, category, _) if category == FLAG => match spaced {
                true => self
                    .readings("single", at, last)
                    .into_iter()
                    .filter(|r| words_of(&self.tokens[at..r.end]).to_lowercase().ends_with("flag"))
                    .map(|r| (r.end, Some(name.clone()), r.term, opened("single", r.open), r.cost))
                    .collect(),
                false => vec![],
            },
            // “⟦Percent-encode⟧ _byte_ and append the result to _output_” (URL §1.3): what an operation gives, asked for as a step.
            Part::Hole(name, category, _) if category == CALL => {
                let called = |r: Read| match &r.term {
                    Term::Node("perform", parts) => {
                        Some((r.end, Some(name.clone()), parts[0].clone(), opened("step", r.open), r.cost))
                    }
                    _ => None,
                };
                if spaced {
                    self.readings("step", at, last).into_iter().filter_map(called).collect()
                } else {
                    vec![]
                }
            }
            Part::Hole(name, category, _) if category == TABLE => {
                let table = self.table(at).filter(|_| spaced);
                table
                    .map(|(end, rows)| (end, Some(name.clone()), rows, CLOSED, Cost::of(NAME)))
                    .into_iter()
                    .collect()
            }
            Part::Hole(name, category, _) => match spaced {
                true => self
                    .readings(category, at, last)
                    .into_iter()
                    .map(|r| (r.end, Some(name.clone()), r.term, opened(category, r.open), r.cost))
                    .collect(),
                false => vec![],
            },
            Part::Items(name, category, join) => {
                let mut out = Vec::new();
                if *join == Join::Commas {
                    out.push(closed(at, Some(name), nothing));
                }
                if spaced {
                    let mut lists = Vec::new();
                    self.items(category, *join, at, vec![], Cost::NOTHING, &mut lists);
                    let lists = lists.into_iter();
                    out.extend(
                        lists.map(|(end, items, open, n)| {
                            (end, Some(name.clone()), Term::List(items), open, n)
                        }),
                    );
                }
                out
            }
        }
    }

    /// The rows of a table from here to the end of the line: a List with a List of its cells for each.
    fn table(&self, at: usize) -> Option<(usize, Term)> {
        let is_mark = |at: usize| self.plain_at(at) == whatwg::CELL;
        let mut rows = Vec::new();
        let mut place = at;
        while is_mark(place) {
            let mut cells = Vec::new();
            loop {
                let start = place + 1;
                let end = (start..self.tokens.len()).find(|at| is_mark(*at))?;
                cells.push(self.cell(start, end));
                place = end;
                // The row ends where another one starts, or the line does.
                if place + 1 == self.tokens.len() || is_mark(place + 1) {
                    break;
                }
            }
            rows.push(Term::node("list", vec![Term::List(cells)]));
            place += 1;
        }
        (place == self.tokens.len() && !rows.is_empty())
            .then(|| (place, Term::node("list", vec![Term::List(rows)])))
    }

    /// What some words say when they are one value: a string, a number, a code point, bytes, or what a link stands for.
    fn value(&self, start: usize, end: usize) -> Option<Term> {
        let reads = self.readings("expr", start, true);
        let mut whole = reads.iter().filter(|read| read.end == end && is_a_value(&read.term));
        let least = whole.clone().map(|read| read.cost).min()?;
        whole.find(|read| read.cost == least).map(|read| read.term.clone())
    }

    /// What the words of a cell are: `~empty~`, a number, a byte pattern as a byte sequence, bytes or code points as a List of them, what one
    /// value is, or for other words their text.
    fn cell(&self, start: usize, end: usize) -> Term {
        let tokens = &self.tokens[start..end];
        let words: Vec<String> = tokens.iter().map(Token::text).collect();
        let is_plain =
            tokens.iter().all(|token| matches!(token.kind, Kind::Plain(_)) && token.link.is_none());
        let is_hex = |word: &String| {
            word.len() == 2 && word.chars().all(|c| c.is_ascii_digit() || ('A'..='F').contains(&c))
        };
        match words.as_slice() {
            [one] if one == whatwg::EMPTY => return Term::node("enum", vec![Term::word("empty")]),
            [one] if is_plain && one.chars().all(|c| c.is_ascii_digit()) => {
                return Term::node("math", vec![Term::word(one.clone())]);
            }
            all if is_plain && all.iter().all(is_hex) => {
                let bytes = all
                    .iter()
                    .map(|byte| Term::node("math", vec![Term::word(format!("0x{byte}"))]))
                    .collect();
                let list = Term::node("list", vec![Term::List(bytes)]);
                return Term::node("call", vec![Term::word("ByteSequenceOf"), Term::List(vec![list])]);
            }
            _ => {}
        }
        // “0xEF 0xBB 0xBF”, “U+00CA U+0304”
        let mut parts = Vec::new();
        let mut place = start;
        while let Some((next, term)) = self.byte(place).or_else(|| self.code_point(place).into_iter().next())
        {
            parts.push(term);
            place = next;
        }
        if place == end && parts.len() > 1 {
            return Term::node("list", vec![Term::List(parts)]);
        }
        self.value(start, end).unwrap_or_else(|| Term::node("string", vec![Term::word(words_of(tokens))]))
    }

    /// As many plain words as `fits` takes.
    fn while_words(&self, at: usize, spaced: bool, fits: impl Fn(&str) -> bool) -> Option<(usize, String)> {
        let len = self.tokens[at..]
            .iter()
            .enumerate()
            .take_while(|(i, t)| (*i == 0 || t.space) && matches!(&t.kind, Kind::Plain(text) if fits(text)))
            .count();
        let words: Vec<String> = self.tokens[at..at + len].iter().map(Token::text).collect();
        (len > 0 && spaced).then(|| (at + len, words.join(" ")))
    }

    /// The lists that can stand at a token, given the items before it.
    pub fn items(
        &self,
        category: &str,
        join: Join,
        at: usize,
        items: Vec<Term>,
        cost: Cost,
        out: &mut Vec<Items>,
    ) {
        if out.len() > READINGS {
            self.too_many.set(true);
            return;
        }
        for (end, item, open, more) in self.item(category, at) {
            let mut items = items.clone();
            items.push(item);
            self.items_after(category, join, end, items, (open, cost + more), out);
        }
    }

    /// The lists that start with some items, the last of which ended at `end`.
    fn items_after(
        &self,
        category: &str,
        join: Join,
        end: usize,
        items: Vec<Term>,
        (open, cost): (Open, Cost),
        out: &mut Vec<Items>,
    ) {
        let n = items.len();
        // Something of the row can follow an item only when no wider place is open at its end.
        let can_go_on = row_of(category).is_none_or(|(row, level)| usize::from(open[row]) >= level);
        let last = |word: &str| -> Option<usize> {
            // `a and b` for two, `a, b, and c` for more.
            let at = if n == 1 { end } else { self.follows(end, ",", false)? };
            self.follows(at, word, true)
        };
        let word = match join {
            Join::Commas
            | Join::Bullets
            | Join::BulletsAnd
            | Join::BulletsOr
            | Join::Nor
            | Join::Followed
            | Join::Rows => None,
            Join::And => Some("and"),
            Join::Or => Some("or"),
            Join::EachAnd | Join::EachOr => None,
        };
        if let Some(at) = word.and_then(last).filter(|_| can_go_on) {
            for (end, item, open, more) in self.item(category, at) {
                let mut items = items.clone();
                items.push(item);
                out.push((end, items, opened(category, open), cost + more));
            }
        }
        let next = match join {
            Join::Bullets => self.bullet(end, None),
            Join::BulletsAnd => self.bullet(end, Some("and")),
            Join::BulletsOr => self.bullet(end, Some("or")),
            Join::Rows => self.follows(end, "¶", true),
            Join::Nor => self.follows(end, "nor", true),
            Join::Followed => self.followed(end, n),
            Join::EachAnd => self.follows(end, ",", false).and_then(|at| self.follows(at, "and", true)),
            Join::EachOr => self.follows(end, ",", false).and_then(|at| self.follows(at, "or", true)),
            _ => self.follows(end, ",", false),
        };
        if let Some(at) = next
            && can_go_on
            && self.tokens.get(at).is_some_and(|t| t.space)
        {
            self.items(category, join, at, items.clone(), cost, out);
        }
        // A list ends with its last word, and what is followed by nothing is no such list.
        let is_whole = if join == Join::Followed { n > 1 } else { word.is_none() || n == 1 };
        if is_whole {
            out.push((end, items, opened(category, open), cost));
        }
    }

    /// The place after the next `•`. The web standards end each point with a semicolon, and the last but one with “; or” or “; and”, which
    /// has to be the word of the list: “any of the following: • a; and • b” says neither.
    fn bullet(&self, end: usize, word: Option<&str>) -> Option<usize> {
        let mut at = end;
        if self.links.is_some() {
            if matches!(self.plain_at(at), ";" | "," | ".") {
                at += 1;
            }
            if word.is_some_and(|word| self.plain_at(at) == word) {
                at += 1;
            }
        }
        self.follows(at, "•", true)
    }

    fn item(&self, category: &str, at: usize) -> Vec<(usize, Term, Open, Cost)> {
        if let Some(mark) = mark_of(category) {
            return match self.tokens.get(at).map(|t| &t.kind) {
                Some(Kind::Marked(m, name)) if *m == mark => {
                    vec![(at + 1, Term::word(name), CLOSED, Cost::NOTHING)]
                }
                _ => vec![],
            };
        }
        self.readings(category, at, true).into_iter().map(|r| (r.end, r.term, r.open, r.cost)).collect()
    }

    /// The place after what stands between two parts of a string: “_a_, followed by _b_”, “_a_ followed by _b_ and _c_”.
    fn followed(&self, end: usize, parts: usize) -> Option<usize> {
        let at = self.follows(end, ",", false).unwrap_or(end);
        match self.follows(at, "followed", true) {
            Some(at) => self.follows(at, "by", true),
            None if parts > 1 => self.follows(at, "and", true),
            None => None,
        }
    }

    /// The place after `word`, when it is at `at`.
    fn follows(&self, at: usize, word: &str, space: bool) -> Option<usize> {
        let token = self.tokens.get(at)?;
        (token.space == space && token.kind == Kind::Plain(word.to_string())).then_some(at + 1)
    }
}

/// Whether a term is a value that needs nothing else to be known.
fn is_a_value(term: &Term) -> bool {
    match term {
        Term::Node(
            "string" | "number" | "math" | "codepoint" | "enum" | "undefined" | "null" | "true" | "false"
            | "text" | "algorithm",
            _,
        ) => true,
        Term::Node("list", parts) => parts[0].parts().iter().all(is_a_value),
        _ => false,
    }
}

/// How a sentence starts that says an algorithm where it is needed, and whether the steps follow without a verb.
const ALGORITHMS: &[(&[&str], bool)] = &[
    (&["an", "algorithm", "step"], false),
    (&["an", "algorithm"], false),
    (&["a", "function"], false),
    (&["a", "fulfillment", "handler"], false),
    (&["a", "rejection", "handler"], false),
    (&["these", "steps"], true),
    (&["these", "substeps"], true),
    (&["the", "following", "steps"], true),
    (&["the", "following", "step"], true),
    (&["the", "following", "substeps"], true),
    (&["the", "following", "algorithm"], true),
    (&["the", "following"], true),
];

/// The parameters of a closure, all required.
fn params_of(names: &[String]) -> Term {
    Term::List(
        names
            .iter()
            .map(|name| Term::node("param", vec![Term::word("required"), Term::word(name.clone())]))
            .collect(),
    )
}

/// A closure whose steps are under the line.
fn closure_with(names: &[String]) -> Term {
    Term::node("closure", vec![params_of(names), Term::List(vec![])])
}

/// The form of a verb in a step: “returns” is “return”, and “does” is “do”. None for a word that is no such verb.
fn in_the_plural(verb: &str) -> Option<String> {
    let es = ["sses", "shes", "ches", "xes", "zes", "oes"];
    match verb.strip_suffix("ies") {
        Some(rest) => Some(format!("{rest}y")),
        None if es.iter().any(|end| verb.ends_with(end)) => Some(verb[..verb.len() - 2].to_string()),
        None => {
            verb.strip_suffix('s').filter(|rest| rest.len() > 1 && !rest.ends_with('s')).map(str::to_string)
        }
    }
}

/// Whether a verb is about several things.
fn is_plural(verb: &str) -> bool {
    matches!(verb, "are" | "were" | "have" | "do") || !verb.ends_with('s') && verb != "has"
}

/// The form that a verb has for one thing: “are” is “is”, and “contain” is “contains”. None for what is no verb.
fn in_the_singular(verb: &str) -> Option<String> {
    Some(match verb {
        "is" | "are" => "is".to_string(),
        "was" | "were" => "was".to_string(),
        "has" | "have" => "has".to_string(),
        "does" | "do" => "does".to_string(),
        "exist" | "contain" | "include" | "equal" | "implement" | "match" => {
            format!("{verb}{}", if verb == "match" { "es" } else { "s" })
        }
        "exists" | "contains" | "includes" | "equals" | "implements" | "matches" => verb.to_string(),
        _ => return None,
    })
}

/// What a test is, whatever it is about: what one predicate says of two things are tests of one kind.
fn kind_of_test(term: &Term) -> Vec<&'static str> {
    match term {
        Term::Node("not", parts) => ["not"].into_iter().chain(kind_of_test(&parts[0])).collect(),
        Term::Node(head, _) => vec![head],
        _ => vec![],
    }
}

/// The opposite of a test, with the word that says it: “is not”. An operation that answers whether something holds answers `false`.
fn opposite(term: &Term) -> Term {
    match term {
        Term::Node("not", parts) => parts[0].clone(),
        Term::Node("is", parts) if parts[0].is("call") && (parts[1].is("true") || parts[1].is("false")) => {
            Term::node(
                "is",
                vec![
                    parts[0].clone(),
                    Term::node(if parts[1].is("true") { "false" } else { "true" }, vec![]),
                ],
            )
        }
        // “neither _a_ nor _b_ is null or undefined”
        Term::Node("or", parts) => {
            Term::node("and", vec![Term::List(parts[0].parts().iter().map(opposite).collect())])
        }
        Term::Node("and", parts) => {
            Term::node("or", vec![Term::List(parts[0].parts().iter().map(opposite).collect())])
        }
        _ => Term::node("not", vec![term.clone()]),
    }
}

/// A test about an argument that can be left out: one that is not there is none of them.
fn if_given(name: &str, test: Term, any: bool) -> Term {
    let present = Term::node("present", vec![Term::node("var", vec![Term::word(name)])]);
    match any {
        true => Term::node("and", vec![Term::List(vec![present, test])]),
        false => Term::node("or", vec![Term::List(vec![Term::node("not", vec![present]), test])]),
    }
}

/// The words of some tokens, without marks and as they stand.
fn words_of(tokens: &[Token]) -> String {
    let mut out = String::new();
    for (i, token) in tokens.iter().enumerate() {
        if i > 0 && token.space {
            out.push(' ');
        }
        match &token.kind {
            Kind::Plain(text) | Kind::Marked(_, text) => out.push_str(text),
        }
    }
    out
}

/// The content attribute of an element, or null.
fn attribute_of(element: &Term, name: &str) -> Term {
    let args =
        vec![element.clone(), Term::node("null", vec![]), Term::node("string", vec![Term::word(name)])];
    Term::node("call", vec![Term::word("AttributeWith"), Term::List(args)])
}

/// The word that a token is, or nothing.
fn plain_word(token: &Token) -> &str {
    match &token.kind {
        Kind::Plain(word) => word,
        Kind::Marked(..) => "",
    }
}

/// Whether a parameter is steps that the operation runs later.
fn takes_steps(param: &vocabulary::Param) -> bool {
    param.words.iter().any(|w| matches!(w, Kind::Plain(w) if matches!(w.as_str(), "steps" | "algorithm")))
        || param.alias.ends_with("teps")
        || param.alias == "algorithm"
}

/// Whether an operation puts steps into a queue: HTML's “queue a task” and what other texts make of it.
fn is_a_queue(op: &Operation) -> bool {
    (op.name.starts_with("Queue") || op.name.starts_with("Enqueue")) && op.params.iter().any(takes_steps)
}

/// What stands for an optional argument that is not given, in front of one that is.
fn missing() -> Term {
    Term::node("enum", vec![Term::word(NOT_GIVEN)])
}

/// A call of an operation, which passes on what it throws. The arguments are in the order in which its transcription has them.
fn call(op: &Operation, mut args: Vec<Term>) -> Term {
    if !op.order.is_empty() {
        let given: Vec<Term> = args;
        args =
            op.order.iter().map(|&i| i.and_then(|i| given.get(i).cloned()).unwrap_or_else(missing)).collect();
    }
    while args.last() == Some(&missing()) {
        args.pop();
    }
    let call = Term::node("call", vec![Term::word(op.name.clone()), Term::List(args)]);
    if op.throws { Term::node("try", vec![call]) } else { call }
}

/// Whether a word can be the name of an algorithm.
fn is_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic())
        && text.chars().all(|c| c.is_ascii_alphanumeric() || ":_/.".contains(c))
}

/// A pattern with its places filled.
pub fn fill(pattern: &Term, found: &[(String, Term)]) -> Term {
    match pattern {
        Term::Meta(name) => {
            found.iter().find(|(n, _)| n == name).map_or_else(|| pattern.clone(), |(_, t)| t.clone())
        }
        Term::Word(_) => pattern.clone(),
        Term::List(parts) => Term::List(parts.iter().map(|p| fill(p, found)).collect()),
        // “_a_, _b_ and _c_” can be read as one step and two others: they are three all the same.
        Term::Node("steps", parts) => {
            let flat = |step: Term| match step {
                Term::Node("steps", mut inner) => inner.remove(0).parts().to_vec(),
                step => vec![step],
            };
            Term::Node(
                "steps",
                vec![Term::List(parts[0].parts().iter().flat_map(|p| flat(fill(p, found))).collect())],
            )
        }
        // “? ⟦operation⟧(_x_)” and “! ⟦operation⟧(_x_)”: a call has the mark that its operation's header gives it, and the one in the words stands for it.
        Term::Node(head @ ("try" | "bang"), parts) => match fill(&parts[0], found) {
            Term::Node("try", inner) => Term::Node(head, inner),
            term => Term::Node(head, vec![term]),
        },
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|p| fill(p, found)).collect()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::print;

    const BOOK: &str = "\
[atom]
@var($x)
  _$x_
@enum($x)
  _$x_ {enum}

[single]
$f($xs...)
  $f($xs{,})
#length($x)
  the length of $x

[sum]
$a + $b
  $a:sum + $b:product
";

    fn sum(terms: usize) -> String {
        (0..terms).map(|i| format!("_x{i}_")).collect::<Vec<_>>().join(" + ")
    }

    /// spec 010 FR3, spec 002 FR13: a line with more readings than are looked at is refused. It is not
    /// taken for one of those that were, nor for one without a reading.
    #[test]
    fn too_many_readings_are_refused() {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let readings = |text: &str| read(&book, &Names::default(), "sum", text);
        assert_eq!(readings(&sum(3)).expect("they are few").len(), 8);
        let error = readings(&sum(12)).expect_err("4096 are too many");
        assert!(error.to_string().starts_with(&format!("more than {READINGS} readings")), "{error}");
    }

    /// spec 020 FR1, spec 010 FR3: a call has one mark, that of the words, whether its operation's header gives it one or not.
    #[test]
    fn a_call_has_the_mark_of_the_words() {
        let try_it = |inner: &str| crate::parse::expr(inner).expect("it reads");
        let mark = |pattern: &str, inner: &str| {
            print::expr(&fill(
                &crate::parse::expr(&format!("{pattern} $e")).expect("it reads"),
                &[("e".to_string(), try_it(inner))],
            ))
        };
        assert_eq!(mark("?", "? Get(x)"), "? Get(x)");
        assert_eq!(mark("!", "? Get(x)"), "! Get(x)");
        assert_eq!(mark("?", "Get(x)"), "? Get(x)");
    }

    /// spec 020 FR1 (Web IDL §2.7): what the link behind a dot leads to says what is meant: a member of a dictionary is an entry of a map, a slot is a slot.
    #[test]
    fn a_member_behind_a_dot_is_what_its_link_says() {
        let mut vocabulary = Vocabulary::default();
        vocabulary.give("s#buffer", "`buffer`", Meaning::Entry("buffer".to_string()));
        vocabulary.give("s#size", "`size`", Meaning::Member("size".to_string()));
        // The phrase of the general book, which takes any name in the marks of code for a slot.
        let book = "[atom]\n@var($x)\n  _$x_\n$x.[[$f]]\n  $x:atom.`$f`\n[single]\n[expr]\n[line]\nreturn $x\n  Return $x.\n";
        let book = Phrasebook::parse(book).expect("it reads");
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "s", own: None };
        let read = |words: &str| {
            let found = every(language, "line", &Text::marked(words)).expect("it is short");
            found
                .iter()
                .map(|(term, _)| print::step(term))
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
        };
        assert_eq!(
            read("Return _source_.⟦`buffer`⟧(s#buffer).⟦`size`⟧(s#size)."),
            ["return source[\"buffer\"].[[size]]"]
        );
        assert_eq!(
            read("Return _source_.⟦`size`⟧(s#size).⟦`buffer`⟧(s#buffer)."),
            ["return source.[[size]][\"buffer\"]"]
        );
    }

    /// spec 010 FR3: words that would call an operation nobody declares are not read so, however often
    /// they stand in a line.
    #[test]
    fn unknown_operations_are_no_readings() {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let text = "length(_x_)";
        assert_eq!(read(&book, &Names::default(), "single", text).expect("it is short"), vec![]);
        let names = Names::of(&["length"]);
        assert_eq!(read(&book, &names, "single", text).expect("it is short").len(), 2);
    }

    /// spec 020 FR1: “When the `pause()` method is invoked, … If the media element's `networkState` attribute has the value …” (HTML §4.8.11.8): where a phrase
    /// says “the element” in the steps of a member of an element, it is the object itself. It is not in other interfaces, in an algorithm, or beside an
    /// argument with that name.
    #[test]
    fn the_element_is_the_object_in_the_members_of_an_element() {
        let book = "[atom]\nelement\n  the element\n[test]\n$x is null\n  $x is null\n[step]\nreturn ~unused~\n  return\n[line]\nif $c then $s\n  If $c, then $s.\n";
        let book = Phrasebook::parse(book).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let read_as = |own: Option<Own>| {
            let language =
                Language { book: &book, vocabulary: &vocabulary, standard: "html", own: own.as_ref() };
            let readings =
                every(language, "line", &"If the element is null, then return.".into()).expect("it is short");
            readings.iter().map(|(term, _)| print::step(term)).collect::<Vec<_>>()
        };
        let of = |interface: &str, has_this: bool, argument: &str| {
            let arguments = vec![(argument.to_string(), false)];
            Some(Own { interface: interface.to_string(), has_this, arguments, it: None })
        };
        let (object, given) =
            (["if thisObject is null then return ~unused~"], ["if element is null then return ~unused~"]);
        assert_eq!(read_as(of("HTMLMediaElement", true, "x")), object);
        for own in [
            of("HTMLMediaElement", true, "element"),
            of("HTMLMediaElement", false, "x"),
            of("CustomElementRegistry", true, "x"),
            None,
        ] {
            assert_eq!(read_as(own), given);
        }
    }

    /// spec 020 FR1: the name of an argument in the marks of code is that argument, but not where it is the name of something's member; and an
    /// algorithm without an interface has arguments too, for “any of the arguments”, and no “this”.
    #[test]
    fn names_in_code_are_arguments_or_members() {
        let of = |interface: &str| Own {
            interface: interface.to_string(),
            has_this: true,
            arguments: vec![("x".to_string(), false), ("y".to_string(), false)],
            it: None,
        };
        let vocabulary = Vocabulary::default();
        let kinds = |own: &Own, words: &str| {
            let tokens = prepared(Some((&vocabulary, "html")), Some(own), Text::from(words).tokens());
            tokens
                .iter()
                .filter_map(|token| match &token.kind {
                    Kind::Marked(mark, name) => Some(format!("{mark:?} {name}")),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        let member = of("Path2D");
        assert_eq!(kinds(&member, "If `x` is null"), ["Alias x"]);
        for words in [
            "the `x` member of _p_",
            "the `x` and `y` members of _p_",
            "the `x`, `y` attributes",
            "Fire an event named `x` at _p_.",
        ] {
            assert!(
                kinds(&member, words)
                    .iter()
                    .all(|kind| !kind.starts_with("Alias x") && !kind.starts_with("Alias y")),
                "{words}"
            );
        }
        // The names of an algorithm that is no member's are not written so.
        assert_eq!(kinds(&of(""), "If `x` is null"), ["Code x"]);
        let book = Phrasebook::parse(
            "[atom]\n@var($x)\n  _$x_\nnull\n  null\nthisObject\n  this\n[test]\n$x is $y\n  $x is $y\n[step]\nreturn ~unused~\n  return\n[line]\nif $c then $s\n  If $c, then $s.\n",
        );
        let book = book.expect("it reads");
        let read = |own: &Own, words: &str| {
            every(
                Language { book: &book, vocabulary: &vocabulary, standard: "html", own: Some(own) },
                "line",
                &words.into(),
            )
            .expect("it is short")
            .first()
            .map(|(term, _)| print::step(term))
        };
        assert_eq!(
            read(&of(""), "If any of the arguments are null, then return.").as_deref(),
            Some("if x is null or y is null then return ~unused~")
        );
    }

    /// spec 020 FR1 (Web IDL §3.12): steps that invoke a callback function pass on what it throws and name the exception behavior, and where a text names none, the callback's own return type says
    /// what that means: “a callback whose return type is a promise type” must not get one.
    #[test]
    fn a_callback_is_invoked_with_the_behavior_that_is_said() {
        let book = "[atom]\n@var($x)\n  _$x_\n@string($s)\n  *\"$s\"*\n« $xs... »\n  « $xs{,} »\n[single]\n[expr]\n[line]\nreturn $x\n  Return $x.\n";
        let book = Phrasebook::parse(book).expect("it reads");
        let vocabulary = Vocabulary::default();
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "s", own: None };
        let read = |words: &str| {
            let words =
                format!("Return the result of ⟦invoking⟧(webidl#invoke-a-callback-function) {words}.");
            let found = every(language, "line", &Text::marked(&words)).expect("it is short");
            found.first().map(|(term, _)| print::step(term).replace("return ", ""))
        };
        for (words, expected) in [
            (
                "_f_ with « _x_ »",
                "? InvokeACallbackFunction(f, « x », TheExceptionBehaviorWhenNoneIsSaid(f))",
            ),
            (
                "_f_ with « _x_ » and callback this value _y_",
                "? InvokeACallbackFunction(f, « x », TheExceptionBehaviorWhenNoneIsSaid(f), y)",
            ),
            ("_f_ with « _x_ » and *\"rethrow\"*", "? InvokeACallbackFunction(f, « x », \"rethrow\")"),
            ("_f_ with « _x_ » and *\"report\"*", "! InvokeACallbackFunction(f, « x », \"report\")"),
        ] {
            assert_eq!(read(words).as_deref(), Some(expected), "{words}");
        }
    }

    /// spec 020 FR1: “_x_ is an origin” asks the operation for that kind, whose name has the article of the words.
    #[test]
    fn a_kind_is_asked_for_by_its_name() {
        for (kind, has_article, name) in [
            ("ClassicScript", true, "IsAClassicScript"),
            ("Origin", true, "IsAnOrigin"),
            ("Editable", false, "IsEditable"),
            ("HTTPSScheme", true, "IsAnHTTPSScheme"),
            ("SVGElement", true, "IsAnSVGElement"),
            ("MIMEType", true, "IsAMIMEType"),
            ("URLString", true, "IsAURLString"),
            ("UniqueOrigin", true, "IsAUniqueOrigin"),
            ("UnsafeName", true, "IsAnUnsafeName"),
        ] {
            assert_eq!(asks_for(kind, has_article), name);
        }
    }

    /// spec 010 FR3, spec 020 FR1: a predicate that is said of several things holds for each of them, for one, or for none; and what only
    /// says something about them together is not read as if it did.
    #[test]
    fn a_predicate_of_several_things_is_said_of_each() {
        let book = "[atom]\n@var($x)\n  _$x_\n@string($s)\n  *\"$s\"*\nnull\n  null\nundefined\n  undefined\ntrue\n  true\n@math($n)\n  $n:number\n[single]\n\
            @index($m, $k)\n  $m:single[$k]\n$x.[[size]]\n  $x:single's size\n$x.[[item]]\n  $x:single's item\n\
            [test]\n$x is $y\n  $x is $y\n$x is not $y\n  $x is not $y\n$x is present\n  $x is given\n$x is one of ($ys...)\n  $x is one of $ys{,or}\n  $x is $ys{,or} {plain}\n\
            $x < 0\n  $x is negative\n$a is $b\n  $a and $b are the same\n$xs contains $x\n  $xs contains $x\n\
            [both]\n@and($cs)\n  $cs:test{,and}\n[either]\n@or($cs)\n  $cs:both{,or}\n[step]\nreturn ~unused~\n  return\n[line]\nif $c then $s\n  If $c, then $s.\n";
        let book = Phrasebook::parse(book).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let own = Own {
            interface: "Path2D".to_string(),
            has_this: true,
            arguments: vec![("x".to_string(), false), ("y".to_string(), true)],
            it: None,
        };
        let read_as = |own: Option<&Own>, words: &str| {
            let language = Language { book: &book, vocabulary: &vocabulary, standard: "html", own };
            let readings = every(language, "line", &format!("If {words}, then return.").as_str().into())
                .expect("it is short");
            let least = readings.first().map(|(_, cost)| *cost);
            let shown = |(term, _): &(Term, Cost)| {
                print::step(term)
                    .trim_start_matches("if ")
                    .trim_end_matches(" then return ~unused~")
                    .to_string()
            };
            readings.iter().filter(|(_, cost)| Some(*cost) == least).map(shown).collect::<Vec<_>>()
        };
        for (words, meaning) in [
            ("_a_ or _b_ is null", "a is null or b is null"),
            ("either _a_ or _b_ are null", "a is null or b is null"),
            (
                "any of _a_, _b_, or _c_ are null or undefined",
                "a is one of (null, undefined) or b is one of (null, undefined) or c is one of (null, undefined)",
            ),
            ("one or both of _a_ and _b_ are negative", "a < 0 or b < 0"),
            ("one of the _a_ or _b_ arguments is null", "a is null or b is null"),
            ("_a_ and _b_ are null", "a is null and b is null"),
            ("_a_ and _b_ are both null", "a is null and b is null"),
            ("both _a_ and _b_ are not null", "a is not null and b is not null"),
            ("_a_ and _b_ are not both null", "a is not null or b is not null"),
            (
                "neither _a_ nor _b_ is null or undefined",
                "a is not one of (null, undefined) and b is not one of (null, undefined)",
            ),
            (
                "none of _a_, _b_, and _c_ is given",
                "a is not present and b is not present and c is not present",
            ),
            ("_c_ is null and _a_ and _b_ are null", "c is null and (a is null and b is null)"),
            ("either _a_ or _b_ contains _c_", "a contains c or b contains c"),
            // These say it of the last thing alone, or of all of them together.
            ("_a_ and _b_ are the same", "a is b"),
            ("_a_ is null or _b_ is null", "a is null or b is null"),
        ] {
            assert_eq!(read_as(None, words), [meaning], "{words}");
        }
        for words in [
            "_a_ and _b_ is null",
            "either _a_ or _b_ are the same",
            "any of the arguments are null",
            "_a_, _b_, and _c_ are the same",
            "one of _a_ or _b_ is null and the other is not null",
        ] {
            assert_eq!(read_as(None, words), [""; 0], "{words}");
        }
        // The names of the arguments come from the member that the steps are of, and one that is left out is none of them.
        assert_eq!(
            read_as(Some(&own), "any of the arguments are null"),
            ["x is null or y is present and y is null"]
        );
        assert_eq!(
            read_as(Some(&own), "all of the arguments are null"),
            ["x is null and (y is not present or y is null)"]
        );
    }

    /// spec 020 FR1: where a phrase says as a whole what others say together, `every` gives that reading first, and `read`,
    /// which ECMA-262 is read with, gives both, so that the phrasebook has to be corrected.
    #[test]
    fn the_largest_phrase_is_meant() {
        let book = "[atom]\n@var($x)\n  _$x_\n[step]\n#append($x, $y)\n  append $x to $y\n\
            perform AppendAnAttribute(attribute, $e)\n  append _attribute_ to $e\n[line]\n$s\n  $s:Step.\n";
        let book = Phrasebook::parse(book).expect("the phrasebook reads");
        let shown = |terms: Vec<Term>| terms.iter().map(print::step).collect::<Vec<_>>();
        let words = "Append _attribute_ to _element_.";
        let names = Names::of(&["AppendAnAttribute"]);
        assert_eq!(shown(read(&book, &names, "line", words).expect("it is short")).len(), 2);
        let vocabulary = Vocabulary::default();
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "dom", own: None };
        let largest = |words: &str| {
            let readings = every(language, "line", &words.into()).expect("it is short");
            let least = readings[0].1;
            shown(readings.into_iter().filter(|(_, cost)| *cost == least).map(|(term, _)| term).collect())
        };
        assert_eq!(largest(words), ["perform AppendAnAttribute(attribute, element)"]);
        assert_eq!(largest("Append _x_ to _list_."), ["#append(x, list)"]);
    }

    /// spec 010 FR3: of two readings, one says something that is never so, and the other counts: a Parse Node is no String and has no code
    /// points, its text has; and it is a call that can end abruptly, not a field of what it gives.
    #[test]
    fn what_is_never_so_is_no_reading() {
        let book = "\
[unnamed]
CodePointsToString: a Parse Node is compared by its text

[atom]
@var($x)
  _$x_
@child($n, )
  |$n|
@string($s)
  *\"$s\"*
$x.[[$f]]
  $x:atom.[[$f]]
$f($xs...)
  $f($xs{,})
CodePointsToString(#sourceText(|$n|))
  CodePointsToString(|$n|) {source-text}

[prefix]
! $x
  ! $x:prefix
? $x
  ? $x:prefix
(! $x).[[$f]]
  ! $x:atom.[[$f]] {field-of-the-value}
(? $x).[[$f]]
  ? $x:atom.[[$f]] {field-of-the-value}

[test]
$x is $y
  $x is $y
CodePointsToString(#sourceText(|$n|)) is $s
  |$n| is $s {source-text}
";
        let book = Phrasebook::parse(book).expect("the phrasebook reads");
        let names = Names::of(&["CodePointsToString", "F"]);
        for (category, words, means) in [
            ("test", "|A| is *\"b\"*", "CodePointsToString(#sourceText(|A|)) is \"b\""),
            ("test", "_a_ is *\"b\"*", "a is \"b\""),
            ("single", "CodePointsToString(|A|)", "CodePointsToString(#sourceText(|A|))"),
            ("prefix", "! F(_x_).[[Y]]", "(! F(x)).[[Y]]"),
            ("prefix", "? F(_x_).[[Y]]", "(? F(x)).[[Y]]"),
        ] {
            let found = read(&book, &names, category, words).expect("it reads");
            let found: Vec<String> = found.iter().map(crate::print::any).collect();
            assert_eq!(found, [means], "{words}");
        }
    }

    /// A vocabulary with a text that defines some elements, one that defines others, and some IDL.
    fn elements() -> Vocabulary {
        let mut vocabulary = Vocabulary::default();
        for (text, names) in [
            ("html", &["a", "area", "iframe", "thead", "tbody", "u"][..]),
            ("svg2", &["a", "text", "tspan"]),
            ("ropes", &["rope"]),
        ] {
            let page: String = names
                .iter()
                .map(|name| format!("<p>The <dfn id=the-{name} data-dfn-type=element><code>{name}</code></dfn> element.</p>"))
                .collect();
            let page = notation::whatwg::Standard::parse(&page).expect("the page reads");
            vocabulary.add(text, &page.definitions());
        }
        let mut idl = notation::idl::Idl::default();
        idl.read_text(
            "[LegacyWindowAlias=SVGPoint] interface DOMPoint { attribute double x; }; interface HTMLCanvasElement { attribute long width; };",
        )
        .expect("it reads");
        vocabulary.declared(&idl);
        vocabulary
    }

    /// spec 020 FR1: `SVGPoint` is another name of `DOMPoint` (Web IDL §3.4.8): the objects have the slot of the interface, and the constructor is its.
    #[test]
    fn another_name_of_an_interface_is_that_interface() {
        let vocabulary = elements();
        let shown =
            |text: &str| print::cond(&finished(&vocabulary, &crate::parse::cond(text).expect("it reads")));
        assert_eq!(shown("x is an Object with slot [[SVGPoint]]"), "x is an Object with slot [[DOMPoint]]");
        assert_eq!(shown("x is TheInterface(\"SVGPoint\")"), "x is TheInterface(\"DOMPoint\")");
        assert_eq!(shown("x is TheInterface(y)"), "x is TheInterface(y)");
        // No IDL has these: that they are missing is said elsewhere.
        assert_eq!(shown("x is an Object with slot [[SVGRope]]"), "x is an Object with slot [[SVGRope]]");
        let asks =
            |text: &str| asks_for_no_interface(&crate::parse::cond(text).expect("it reads"), &vocabulary);
        assert!(
            asks("x is an Object with slot [[u]]")
                && asks("x is null or x is not an Object with slot [[canvas]]")
        );
        assert!(
            !asks("x is an Object with slot [[SVGPoint]]") && !asks("x is an Object with slot [[double]]")
        );
    }

    /// spec 020 FR1 (Web IDL §2.7): a map whose keys lead to the members of one dictionary is a value of it, however many it has. Without links, or
    /// with those of two dictionaries, it is a map.
    #[test]
    fn a_map_with_the_members_of_a_dictionary_is_one() {
        let mut idl = notation::idl::Idl::default();
        // A block has the address of a link between two marks in front of the word (`idl::text_of`).
        let block = "dictionary Result { any @s#value@value; boolean @s#done@done; }; dictionary Other { any @s#x@x; };";
        idl.read_text(&block.replace('@', "\u{1}")).expect("it reads");
        let mut vocabulary = Vocabulary::default();
        vocabulary.declared(&idl);
        let book = "[atom]\n@var($x)\n  _$x_\n@string($s)\n  *\"$s\"*\nfalse\n  false\n[expr]\n[line]\nreturn $x\n  Return $x.\n";
        let book = Phrasebook::parse(book).expect("it reads");
        let read = |words: &str| {
            let language = Language { book: &book, vocabulary: &vocabulary, standard: "s", own: None };
            let found =
                every(language, "line", &Text::marked(&format!("Return {words}."))).expect("it is short");
            let found: Vec<String> =
                found.iter().map(|(term, _)| print::step(term).replace("return ", "")).collect();
            found.join(" ∥ ")
        };
        for (words, expected) in [
            (
                "«[ ⟦*\"value\"*⟧(s#value) → _chunk_, ⟦*\"done\"*⟧(s#done) → false ]»",
                "NewDictionary(\"Result\", MapOf(« \"value\", chunk », « \"done\", false »))",
            ),
            ("«[ ⟦*\"x\"*⟧(s#x) → _a_ ]»", "NewDictionary(\"Other\", MapOf(« \"x\", a »))"),
            ("«[ *\"value\"* → _a_, *\"done\"* → _b_ ]»", "MapOf(« \"value\", a », « \"done\", b »)"),
            ("«[ ⟦*\"value\"*⟧(s#value) → _a_, *\"y\"* → _b_ ]»", "MapOf(« \"value\", a », « \"y\", b »)"),
            (
                "«[ ⟦*\"value\"*⟧(s#value) → _a_, ⟦*\"x\"*⟧(s#x) → _b_ ]»",
                "MapOf(« \"value\", a », « \"x\", b »)",
            ),
            (
                "«[ *\"a\"* → _a_, *\"b\"* → _b_, *\"c\"* → _c_, *\"d\"* → _d_ ]»",
                "MapOf(« \"a\", a », « \"b\", b », « \"c\", c », « \"d\", d »)",
            ),
        ] {
            assert_eq!(read(words), expected, "{words}");
        }
    }

    /// spec 020 FR1: an element is asked for by its name and by the text that defines it, and one of several by a list, “either” or not. “an
    /// ⟦`iframe`⟧” alone is an element too, and “an ⟦`iframe`⟧ ⟦`srcdoc`⟧ document” is none.
    #[test]
    fn elements_are_asked_for_by_their_names() {
        let vocabulary = elements();
        let book = "[atom]\n@var($x)\n  _$x_\n[either]\n$a or $b\n  $a:either or $b:both\n[line]\nif $c then return x\n  If $c, then return.\n";
        let book = Phrasebook::parse(book).expect("it reads");
        let read = |words: &str| {
            let language = Language { book: &book, vocabulary: &vocabulary, standard: "dom", own: None };
            let found = every(language, "line", &Text::marked(&format!("If {words}, then return.")))
                .expect("it is short");
            found.first().map(|(term, _)| print::step(term).replace("if ", "").replace(" then return x", ""))
        };
        for (words, expected) in [
            ("_x_ is a ⟦`thead`⟧(html#the-thead) element", "IsAnHTMLElementNamed(x, \"thead\") is true"),
            ("_x_ is not an ⟦`iframe`⟧(html#the-iframe)", "IsAnHTMLElementNamed(x, \"iframe\") is false"),
            ("_x_ is an ⟦`a`⟧(svg2#the-a) element", "IsAnSVGElementNamed(x, \"a\") is true"),
            (
                "_x_ is an ⟦`a`⟧(html#the-a) or ⟦`area`⟧(html#the-area) element",
                "IsAnHTMLElementNamedOneOf(x, « \"a\", \"area\" ») is true",
            ),
            (
                "_x_ is either a ⟦`text`⟧(svg2#the-text) or a ⟦`tspan`⟧(svg2#the-tspan)",
                "IsAnSVGElementNamedOneOf(x, « \"text\", \"tspan\" ») is true",
            ),
            (
                "_x_ is neither an ⟦`a`⟧(html#the-a) nor an ⟦`area`⟧(html#the-area) element",
                "IsAnHTMLElementNamedOneOf(x, « \"a\", \"area\" ») is false",
            ),
        ] {
            assert_eq!(read(words).as_deref(), Some(expected), "{words}");
        }
        for words in [
            "_x_ is an ⟦`iframe`⟧(html#the-iframe) document",
            "_x_ is either a ⟦`thead`⟧(html#the-thead) element",
            // Nobody said of which namespace the elements of this text are.
            "_x_ is a ⟦`rope`⟧(ropes#the-rope) element",
            // HTML's and SVG's are two kinds, and no question of one name asks for both.
            "_x_ is an ⟦`a`⟧(html#the-a) or an ⟦`text`⟧(svg2#the-text) element",
        ] {
            assert_eq!(read(words), None, "{words}");
        }
    }
}
