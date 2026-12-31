//! What a process is called and what goes into it and comes out of it, by the sentences at its beginning.

use std::collections::BTreeSet;

use crate::markdown::Section;
use crate::parse;
use crate::signs::Sign;
use crate::tree::Expr;
use crate::words::cursor;
use crate::words::phrases::{GIVES, Phrases};

/// A process: its name, its inputs, and the names that can be its outputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub name: String,
    pub inputs: Vec<String>,
    pub outputs: Vec<String>,
}

const INPUTS: &[&str] = &["The? input|inputs|Input|Inputs to|for|of this process|filter|block is|are"];

const OUTPUTS: &[&str] = &[
    "The? output|outputs|Output|Outputs of|from|for this|the process is|are",
    "The process returns|outputs",
    "The output is",
];

/// What an input is called: other words speak of samples, which are there for all.
const KINDS: &[&str] =
    &["variable", "variables", "array", "arrays", "size", "strength", "direction", "reference"];

/// Words that are not the name of an input or an output.
const NOUNS: &[&str] = &[
    "a",
    "an",
    "the",
    "The",
    "variable",
    "variables",
    "array",
    "arrays",
    "reference",
    "and",
    "length",
    "following",
    "initial",
    "global",
    "is",
    "are",
];

/// What stands behind the names of inputs and outputs.
const BEHIND: &[&str] = &[
    "specifying",
    "containing",
    "representing",
    "giving",
    "describing",
    "indicating",
    "that",
    "which",
    "proportional",
    "between",
    "equal",
    "of",
    "to",
    "with",
    "from",
    "for",
    "in",
    "based",
    "(",
    ".",
    "used",
];

/// Whether a section describes a process, by its title: `General` has that of the one above it.
pub fn is_process(sections: &[Section], own: &Section) -> bool {
    let is_process = |title: &str| title.to_lowercase().contains("process") && !title.contains("Informative");
    let above = own.number.rsplit_once('.').filter(|_| own.title == "General").map(|(above, _)| above);
    let is_above = |one: &Section| Some(&*one.number) == above && is_process(&one.title);
    is_process(&own.title) || sections.iter().any(is_above)
}

/// The name of a process as a function: that of its section, `process_7_11_3`, for its title is one of the text's words (spec 003 FR14).
pub fn name_of(section: &str) -> String {
    format!("process_{}", section.replace('.', "_"))
}

/// Whether what is said of an input or an output names one.
pub fn names_one(signs: &[Sign], is_input: bool) -> bool {
    !is_input || signs.iter().any(|sign| KINDS.contains(&&*sign.text))
}

/// The names in what says an input or an output, also behind its first remark, where others can follow with their kind.
pub fn named(signs: &[Sign]) -> Vec<String> {
    let mut all = named_first(signs);
    for (at, both) in signs.windows(2).enumerate() {
        if both[0].text == "and" && ["variables", "arrays"].contains(&&*both[1].text) {
            all.extend(named_first(&signs[at + 1..]));
        }
    }
    let mut seen = BTreeSet::new();
    all.retain(|own| seen.insert(own.clone()));
    all
}

/// The same up to the first remark. Of several words the last one is the name.
fn named_first(signs: &[Sign]) -> Vec<String> {
    let end = signs.iter().position(|own| BEHIND.contains(&&*own.text)).unwrap_or(signs.len());
    let own = &signs[..end];
    let names =
        own.iter().map(|sign| &sign.text).filter(|own| parse::is_name(own) && !NOUNS.contains(&&***own));
    let all: Vec<String> = names.cloned().collect();
    let is_several = own.iter().any(|own| own.text == "variables" || own.text == "arrays");
    if is_several { all } else { all.last().cloned().into_iter().collect() }
}

/// The signs of a sentence that says something about the inputs or the outputs, behind its verb.
pub fn about<'s>(signs: &'s [Sign], is_input: bool, phrases: &Phrases) -> Option<&'s [Sign]> {
    let word = |at: usize| signs.get(at).map(|sign| &*sign.text);
    let mut starts = (0..signs.len()).filter(|&at| at == 0 || word(at - 1) == Some("."));
    let end = starts.find_map(|at| {
        let what = if is_input { INPUTS } else { OUTPUTS };
        let own = what.iter().find_map(|own| cursor::behind(at, own, word));
        own.or_else(|| if is_input { None } else { phrases.behind(GIVES, at, word) })
    })?;
    let end = cursor::behind(end, "equal to", word).unwrap_or(end);
    Some(&signs[end..])
}

/// The expression that the words about its output say that a process gives back.
pub fn given_back(signs: &[Sign], phrases: &Phrases) -> Option<Expr> {
    let rest = about(signs, false, phrases)?;
    let start = cursor::behind(0, "given by", |at| rest.get(at).map(|sign| &*sign.text)).unwrap_or(0);
    let (own, end) = parse::in_words(rest, start).ok()?;
    let is_all = rest.get(end).is_none_or(|sign| sign.text == ".");
    (is_all && !matches!(own, Expr::Name(_) | Expr::Number(_))).then_some(own)
}
