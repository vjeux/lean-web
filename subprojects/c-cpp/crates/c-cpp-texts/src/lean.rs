//! Both grammars and the lists of what the texts leave open, as Lean (spec 072 FR5, FR8): names, numbers and places, and no sentence of the texts.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use generated::Files;

use crate::coverage::paragraphs;
use crate::entries::Entry;
use crate::show;
use crate::text::{Block, Clause, Rule, Symbol, Text, What, by_label, plain};

/// How long a line of generated Lean is at most.
const WIDTH: usize = 160;

/// A rule with the place that defines it.
struct Defined<'a> {
    name: String,
    constructor: String,
    rule: Cow<'a, Rule>,
    place: (String, u32),
}

/// Words that Lean takes for its own.
const KEYWORDS: [&str; 12] = [
    "attribute",
    "declaration",
    "if",
    "else",
    "do",
    "for",
    "prefix",
    "constant",
    "class",
    "module",
    "namespace",
    "template",
];

/// Categories that have no production, for the text says in words what they are: those that a directive makes of a word, those of ECMAScript, and those that depend on the locale.
const IN_WORDS: [&str; 8] = [
    "import-keyword",
    "module-keyword",
    "export-keyword",
    "SourceCharacter",
    "ClassAtomNoDash",
    "adigit",
    "decimal-point",
    "thousands-sep",
];

/// `additive-expression` as `additiveExpression`.
fn constructor(name: &str) -> String {
    let mut out = String::new();
    for (i, part) in name.split(['-', ' ', '_']).filter(|part| !part.is_empty()).enumerate() {
        let is_capitals = part.len() > 1 && part.bytes().all(|b| b.is_ascii_uppercase());
        let part = if is_capitals { part.to_lowercase() } else { part.to_string() };
        let (first, rest) = part.split_at(1);
        out += &if i == 0 { first.to_lowercase() } else { first.to_uppercase() };
        out += rest;
    }
    if KEYWORDS.contains(&out.as_str()) { format!("«{out}»") } else { out }
}

/// The rules of the clauses that ask for something, in their order, each once; and every rule of the annex that has them all once more has to be one of them.
fn rules(text: &Text) -> Result<Vec<Defined<'_>>> {
    let mut found: Vec<Defined> = Vec::new();
    let mut again: Vec<(&Clause, &Rule)> = Vec::new();
    for clause in &text.clauses {
        for block in &clause.blocks {
            let What::Grammar(rules) = &block.what else { continue };
            if block.beside.is_some() {
                continue;
            }
            for rule in rules {
                if clause.is_informative {
                    again.push((clause, rule));
                    continue;
                }
                let same = found.iter().find(|own| own.rule.name == rule.name && own.rule.ways == rule.ways);
                if same.is_some() {
                    continue;
                }
                // The little languages of the library have names that the language has, too.
                let is_taken = found.iter().any(|own| own.constructor == constructor(&rule.name));
                let name = if is_taken {
                    format!("{} {}", clause.label.replace('.', " "), rule.name)
                } else {
                    rule.name.clone()
                };
                let constructor = constructor(&name);
                ensure!(found.iter().all(|own| own.constructor != constructor), "two rules `{name}`");
                found.push(Defined {
                    name,
                    constructor,
                    rule: Cow::Borrowed(rule),
                    place: (clause.label.clone(), block.paragraph),
                });
            }
        }
    }
    // Every category that a production names has to be one.
    fn named<'a>(symbol: &'a Symbol, found: &mut Vec<&'a str>) {
        match symbol {
            Symbol::Rule(name) => found.push(name),
            Symbol::Optional(inner) => named(inner, found),
            _ => {}
        }
    }
    let mut unknown: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut in_words: Vec<(String, (String, u32))> = Vec::new();
    for own in &found {
        let mut names = Vec::new();
        own.rule.ways.iter().flatten().for_each(|symbol| named(symbol, &mut names));
        for name in names {
            if found.iter().any(|other| other.rule.name == name) {
                continue;
            }
            if IN_WORDS.contains(&name) {
                if in_words.iter().all(|(own, _)| own != name) {
                    in_words.push((name.to_string(), own.place.clone()));
                }
                continue;
            }
            unknown.entry(name.to_string()).or_default().push(own.name.clone());
        }
    }
    ensure!(unknown.is_empty(), "categories that nothing defines, and who names them: {unknown:?}");
    // What the annex has otherwise, for somebody to look at.
    let mut other = Vec::new();
    for (clause, rule) in again {
        match found.iter().filter(|own| own.rule.name == rule.name).map(|own| &own.rule).collect::<Vec<_>>()[..]
        {
            [] => other.push(format!("{} has `{}` alone", clause.number, rule.name)),
            ref all if !all.iter().any(|own| own.ways == rule.ways) => {
                other.push(format!(
                    "{} has `{}` otherwise:\n{}{}",
                    clause.number,
                    rule.name,
                    show::rule(rule),
                    show::rule(all[0])
                ));
            }
            _ => {}
        }
    }
    ensure!(other.is_empty(), "{}", other.join("\n"));
    for (name, place) in in_words {
        let rule = Rule { name: name.clone(), is_one_of: false, place: String::new(), ways: vec![] };
        found.push(Defined { constructor: constructor(&name), name, rule: Cow::Owned(rule), place });
    }
    Ok(found)
}

/// Lean's string.
fn string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out + "\""
}

/// Some terms one behind the other, in lines that are not too long, each but the first `indent` to the right.
fn filled(terms: &[String], first: usize, indent: usize) -> String {
    let mut out = String::new();
    let mut length = first;
    for (i, term) in terms.iter().enumerate() {
        let comma = if i + 1 < terms.len() { "," } else { "" };
        let own = term.chars().count() + comma.len();
        if i > 0 {
            if length + 1 + own > WIDTH {
                let _ = write!(out, "\n{}", " ".repeat(indent));
                length = indent;
            } else {
                out.push(' ');
                length += 1;
            }
        }
        let _ = write!(out, "{term}{comma}");
        length += own;
    }
    out
}

/// What of a grammar the text says in words: it has a number, and its place is in the comment.
struct Prose {
    count: usize,
    places: Vec<(usize, String)>,
}

fn sign(
    symbol: &Symbol,
    by_name: &BTreeMap<&str, Vec<&str>>,
    of: &Defined,
    prose: &mut Prose,
) -> Result<String> {
    Ok(match symbol {
        // `sizeof (` is two tokens.
        Symbol::Terminal(text) => {
            text.split_whitespace().map(|one| format!(".word {}", string(one))).collect::<Vec<_>>().join(", ")
        }
        Symbol::Rule(name) => {
            let all = by_name
                .get(name.as_str())
                .with_context(|| format!("`{}` has the unknown rule `{name}`", of.name))?;
            // A rule of a little language means the one of its own clause.
            let front = constructor(&of.place.0.replace('.', " "));
            let own = all.iter().find(|own| own.starts_with(&front)).or(all.first()).context("a rule")?;
            format!(".rule .{own}")
        }
        Symbol::Optional(inner) => format!(".optional ({})", sign(inner, by_name, of, prose)?),
        Symbol::Words(_) => {
            prose.count += 1;
            prose.places.push((prose.count, of.name.clone()));
            format!(".prose {}", prose.count)
        }
    })
}

/// The grammar of a text.
fn grammar(text: &Text, namespace: &str, title: &str, cited: &str) -> Result<String> {
    let rules = rules(text)?;
    let mut by_name: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for own in &rules {
        by_name.entry(&own.rule.name).or_default().push(&own.constructor);
    }
    let mut out = format!(
        "import IsoC.Text\n\n/-!\n# The grammar of {title}\n\nWritten by `cargo xtask gen` from the text. Do not edit.\n-/\n\nnamespace {namespace}\n\nopen IsoC\n\n\
         /-- The syntactic categories, in the order of the text. -/\ninductive Rule where\n"
    );
    for Defined { constructor, .. } in &rules {
        let _ = writeln!(out, "  | {constructor}");
    }
    out += "deriving DecidableEq, Repr, Hashable, Inhabited\n\nnamespace Rule\n\n/-- What the text calls it. -/\ndef name : Rule → String\n";
    for Defined { name, constructor, .. } in &rules {
        let _ = writeln!(out, "  | .{constructor} => {}", string(name));
    }
    out += "\n/-- The paragraph that defines it. -/\ndef place : Rule → Place\n";
    for Defined { constructor, place: (clause, paragraph), .. } in &rules {
        let _ = writeln!(out, "  | .{constructor} => ⟨{}, {paragraph}⟩", string(clause));
    }
    let mut prose = Prose { count: 0, places: vec![] };
    let mut ways = String::new();
    for own in &rules {
        let _ = write!(ways, "  | .{} => [", own.constructor);
        let of = |way: &Vec<Symbol>, prose: &mut Prose| -> Result<String> {
            let signs =
                way.iter().map(|symbol| sign(symbol, &by_name, own, prose)).collect::<Result<Vec<_>>>()?;
            Ok(format!("[{}]", signs.join(", ")))
        };
        let all = own.rule.ways.iter().map(|way| of(way, &mut prose)).collect::<Result<Vec<_>>>()?;
        ensure!(!all.is_empty() || IN_WORDS.contains(&own.rule.name.as_str()), "`{}` is nothing", own.name);
        let _ = writeln!(ways, "\n      {}]", filled(&all, 6, 6));
    }
    let said: Vec<String> = prose.places.iter().map(|(number, name)| format!("{number} `{name}`")).collect();
    let _ = write!(
        out,
        "\n/-- What it can be: its productions ({cited}). What the text says in words has a number: {}. -/\ndef ways : Rule → List (List (Sign Rule))\n{ways}",
        filled(&said, 100, 0)
    );
    let names: Vec<String> = rules.iter().map(|own| format!(".{}", own.constructor)).collect();
    let _ = write!(
        out,
        "\n/-- All of them. -/\ndef all : List Rule := [\n  {}]\n\nend Rule\n\nend {namespace}\n",
        filled(&names, 2, 2)
    );
    Ok(out)
}

/// An entry with the paragraphs that it is about.
fn entry(own: &Entry) -> String {
    let places: Vec<String> = own
        .places
        .iter()
        .map(|(clause, paragraph, _)| format!("⟨{}, {paragraph}⟩", string(clause)))
        .collect();
    format!("⟨{}, [{}]⟩", own.number, places.join(", "))
}

/// What the words of a paragraph say that it leaves open.
const KINDS: [(&str, &str, &[&str]); 6] = [
    ("saysUndefined", "whose sentences call a behavior undefined", &["undefined"]),
    ("saysUnspecified", "whose sentences call something unspecified", &["unspecified"]),
    (
        "saysImplementationDefined",
        "whose sentences call something implementation-defined",
        &["implementation-defined", "implementationdefined"],
    ),
    (
        "saysLocaleSpecific",
        "whose sentences call something locale-specific",
        &["locale-specific", "localespecific"],
    ),
    ("saysIllFormed", "whose sentences call a program ill-formed", &["ill-formed", "illformed"]),
    ("saysNoDiagnostic", "whose sentences ask for no diagnostic", &["no diagnostic"]),
];

/// The paragraphs that say that they leave something open, by what they call it.
fn places_by_words(text: &Text) -> Vec<(&'static str, &'static str, Vec<String>)> {
    let mut found: Vec<(&'static str, &'static str, Vec<String>)> =
        KINDS.iter().map(|(name, says, _)| (*name, *says, vec![])).collect();
    for own in paragraphs(text).iter().filter(|own| !own.clause.is_informative) {
        let asks = own.blocks.iter().filter(|block| block.beside.is_none());
        let words: String = asks.map(|block| words_of(block).to_lowercase() + "\n").collect();
        for ((.., signs), (.., places)) in KINDS.iter().zip(&mut found) {
            if signs.iter().any(|sign| words.contains(sign)) {
                places.push(place(own.clause, own.blocks[0]));
            }
        }
    }
    found.retain(|(.., places)| !places.is_empty());
    found
}

fn words_of(block: &Block) -> String {
    match &block.what {
        What::Words(line) | What::Formula(line) => plain(line, &by_label),
        What::Table(table) => table
            .heads
            .iter()
            .chain(&table.rows)
            .flatten()
            .map(|cell| plain(cell, &by_label))
            .collect::<Vec<_>>()
            .join(" "),
        _ => String::new(),
    }
}

fn place(clause: &Clause, block: &Block) -> String {
    format!("⟨{}, {}⟩", string(&clause.label), block.paragraph)
}

fn module(imports: &str, namespace: &str, title: &str) -> String {
    format!(
        "import {imports}\n\n/-!\n# {title}\n\nWritten by `cargo xtask gen` from the text. Do not edit.\n-/\n\nnamespace {namespace}\n\nopen IsoC\n\n"
    )
}

fn list(out: &mut String, comment: &str, name: &str, of: &str, terms: &[String]) {
    let _ = write!(out, "/-- {comment} -/\ndef {name} : List {of} := [\n  {}]\n\n", filled(terms, 2, 2));
}

/// What C leaves open: the lists of Annex J, and the paragraphs that say so.
fn lists_of_c(text: &Text, annex: &[Entry]) -> Result<String> {
    let mut out = module(
        "IsoC.Text",
        "IsoC.Lists",
        "What C23 leaves open, by the lists of its Annex J and by its paragraphs",
    );
    let of_list =
        |label: &str| -> Vec<String> { annex.iter().filter(|own| own.list == label).map(entry).collect() };
    let simple = [
        ("J.1", "unspecified", "The list of what is unspecified"),
        ("J.2", "undefined", "The list of what is undefined"),
        ("J.4", "localeSpecific", "The list of what depends on the locale"),
    ];
    for (label, name, says) in simple {
        let comment = format!("{says} (C23 {label}), each entry with the paragraphs that it is about.");
        list(&mut out, &comment, name, "Entry", &of_list(label));
    }
    let mut groups: Vec<&str> =
        annex.iter().map(|own| own.list.as_str()).filter(|own| own.starts_with("J.3.")).collect();
    groups.dedup();
    ensure!(groups.len() > 10, "Annex J.3 has {} lists", groups.len());
    let groups: Vec<String> = groups
        .into_iter()
        .map(|label| format!("({}, [\n    {}])", string(label), filled(&of_list(label), 4, 4)))
        .collect();
    let _ = write!(
        out,
        "/-- The lists of what is implementation-defined, by their subclauses (C23 J.3). -/\ndef implementationDefined : List (String × List Entry) := [\n  {}]\n\n",
        groups.join(",\n  ")
    );
    // What stands under a head, which is set in a line of its own.
    let heads: BTreeSet<&str> = text
        .clauses
        .iter()
        .flat_map(|own| &own.blocks)
        .filter_map(|block| block.element.as_deref())
        .collect();
    for (head, name, says) in [
        ("Constraints", "constraints", "constraints"),
        ("Runtime-constraints", "runtimeConstraints", "runtime-constraints"),
    ] {
        ensure!(heads.contains(head), "no paragraph is under `{head}`");
        let of_head = |block: &&Block| block.element.as_deref() == Some(head) && block.beside.is_none();
        let under = text
            .clauses
            .iter()
            .flat_map(|own| own.blocks.iter().filter(of_head).map(move |block| place(own, block)));
        let mut places: Vec<String> = under.collect();
        places.dedup();
        list(&mut out, &format!("The paragraphs that are {says}."), name, "Place", &places);
    }
    for (name, says, places) in places_by_words(text) {
        list(&mut out, &format!("The paragraphs {says}."), name, "Place", &places);
    }
    Ok(out + "end IsoC.Lists\n")
}

/// What C++ leaves open: its index of what is implementation-defined, by the places that it has in the source, and the paragraphs that say so.
fn lists_of_cpp(text: &Text, defined: &[(String, u32)]) -> Result<String> {
    let mut out = module(
        "IsoC.Text",
        "IsoCpp.Lists",
        "What C++23 leaves open, by its index of implementation-defined behavior, by Annex B and by its paragraphs",
    );
    let terms: Vec<String> =
        defined.iter().map(|(label, paragraph)| format!("⟨{}, {paragraph}⟩", string(label))).collect();
    ensure!(!terms.is_empty(), "nothing is implementation-defined");
    list(
        &mut out,
        "Where something is called so that the index of implementation-defined behavior has, an entry for each.",
        "implementationDefined",
        "Place",
        &terms,
    );
    let limits =
        text.clauses.iter().find(|clause| clause.label == "implimits").context("no clause [implimits]")?;
    let mut numbers = Vec::new();
    for block in limits.blocks.iter().filter(|block| !block.item.is_empty()) {
        let What::Words(line) = &block.what else { bail!("something else than words in [implimits]") };
        let words = plain(line, &by_label).replace(['’', ' '], "");
        let number = words
            .rsplit_once('[')
            .and_then(|(_, rest)| rest.split_once(']'))
            .map(|(number, _)| number.replace('\'', ""));
        let number = number.and_then(|own| own.parse::<u64>().ok());
        numbers.push(
            number
                .with_context(|| format!("no number in the entry {} of [implimits]", numbers.len() + 1))?
                .to_string(),
        );
    }
    list(
        &mut out,
        "How much of each of its quantities an implementation should allow at least, in the order of the list (C++23 [implimits]p2).",
        "quantities",
        "Nat",
        &numbers,
    );
    for (name, says, places) in places_by_words(text) {
        list(&mut out, &format!("The paragraphs {says}."), name, "Place", &places);
    }
    Ok(out + "end IsoCpp.Lists\n")
}

/// The modules of C, by their paths in `lean/IsoC/Gen/`.
pub fn of_c(text: &Text, annex: &[Entry]) -> Result<Files> {
    generated::files([
        ("Grammar.lean".to_string(), grammar(text, "IsoC.Grammar", "C23", "C23 6.1p1")?),
        ("Lists.lean".to_string(), lists_of_c(text, annex)?),
        ("Headers.lean".to_string(), crate::headers::file(text)?),
    ])
}

/// The modules of C++, by their paths in `lean/IsoCpp/Gen/`.
pub fn of_cpp(text: &Text, defined: &[(String, u32)]) -> Result<Files> {
    generated::files([
        ("Grammar.lean".to_string(), grammar(text, "IsoCpp.Grammar", "C++23", "C++23 [syntax]p1")?),
        ("Lists.lean".to_string(), lists_of_cpp(text, defined)?),
    ])
}
