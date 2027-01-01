//! What the texts give formally, as Lean (spec 073 FR2, FR5, FR7): both grammars, and what they leave open.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use generated::Files;

use crate::notation::{Choice, End, Is, Item, Member, Piece, Times, Way, What};
use crate::open::{ALL, How, Names};
use crate::text::Text;
use crate::{grammar, phrases, syntax};

/// The words that Lean has for itself, and that a production is called too.
const RESERVED: [&str; 1] = ["Type"];

/// How a text writes what is between its signs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    Reference,
    /// The FLS writes `\n` for a line feed in a set, and for these two signs everywhere else.
    Fls,
}

/// The modules by their paths in `Gen/`.
pub fn modules(reference: &Text, fls: &Text, open: &Names) -> Result<Files> {
    generated::files([
        ("Reference/Grammar.lean".to_string(), of_grammar(reference, Of::Reference)?),
        ("Reference/Precedence.lean".to_string(), of_precedence(reference)),
        ("Reference/Features.lean".to_string(), of_features(reference)?),
        ("Fls/Grammar.lean".to_string(), of_grammar(fls, Of::Fls)?),
        ("Open.lean".to_string(), of_open(reference, fls, open)?),
    ])
}

const HEAD: &str = "/- Written by `rust-texts gen`, and edited by nobody. -/\n";

fn name(production: &str) -> String {
    if RESERVED.contains(&production) { format!("«{production}»") } else { production.to_string() }
}

/// Words that stand in a comment.
fn in_a_comment(words: &str) -> Result<&str> {
    ensure!(!words.contains("-/") && !words.contains("/-"), "`{words}` can't stand in a comment");
    Ok(words)
}

/// Names of ours for what the library's own source has beside the Reference's grammar, each with the feature that it is of. `Rust/Syntax/Library.lean` says what they are.
const LIBRARY: [(&str, &str); 7] = [
    ("BoundConstness", "const_trait_impl"),
    ("BuiltinSyntax", "forced_keywords"),
    ("Defaultness", "min_specialization, final_associated_functions"),
    ("ImplRestriction", "impl_restriction"),
    ("MacroDefinition", "decl_macro"),
    ("TraitAlias", "trait_alias"),
    ("TryBlockExpression", "try_blocks"),
];

fn of_grammar(text: &Text, of: Of) -> Result<String> {
    let (space, title, of_text) = match of {
        Of::Reference => ("Reference", "The grammar of the Reference", "The Rust Reference"),
        Of::Fls => ("Fls", "The grammar of the FLS", "the FLS"),
    };
    let mut out = format!("{HEAD}import Rust.Grammar.Notation\n\n");
    let _ = write!(
        out,
        "/-!\n# {title}\n\nThe {} productions of {of_text}, each as it stands there, with the rule or the section that it is in and its term below.\n-/\n\n\
         namespace Rust.Grammar.{space}\n\nopen Expr\n\n",
        text.productions.len()
    );
    out += "/-- The names of the productions. -/\ninductive Name where\n";
    let mut category = "";
    for (own, production, _) in &text.productions {
        if own != category {
            category = own;
            let _ = writeln!(out, "  -- {category}");
        }
        let _ = writeln!(out, "  | {}", name(&production.name));
    }
    if !text.in_words.is_empty() {
        out += "  -- What is said in words.\n";
    }
    for (own, ..) in &text.in_words {
        let _ = writeln!(out, "  | {}", name(own));
    }
    if matches!(of, Of::Reference) {
        out += "  -- What only the library's own source has, by features that are not stable.\n";
        LIBRARY.iter().for_each(|(own, _)| out += &format!("  | {own}\n"));
    }
    out += "  deriving DecidableEq, Repr\n\n";
    out += "/-- What each production says. -/\ndef rule : Name → Expr Name\n";
    for (_, production, unit) in &text.productions {
        let shown = match of {
            Of::Reference => grammar::print(std::slice::from_ref(production)),
            Of::Fls => syntax::print(&syntax::Syntax::Productions(vec![production.clone()])),
        };
        let _ = writeln!(out, "  -- {unit}:");
        for line in shown.trim().lines() {
            let _ = writeln!(out, "  -- {line}");
        }
        let term = Writer { of, names: text }.choice(&production.body);
        let term = term.with_context(|| format!("the production {}", production.name))?;
        let _ = writeln!(out, "  | .{} =>\n    {term}", name(&production.name));
    }
    for (own, unit, words) in &text.in_words {
        let term = phrases::in_words(own, words)
            .with_context(|| format!("no term for {own}, of which {unit} says: {words}"))?;
        let term = if term == phrases::FEATURES { features(text)? } else { term.to_string() };
        let _ = writeln!(out, "  -- {unit}:\n  -- {words}\n  | .{} =>\n    {term}", name(own));
    }
    if matches!(of, Of::Reference) {
        for (own, feature) in LIBRARY {
            let _ = writeln!(out, "  -- {feature}\n  | .{own} =>\n    choice []");
        }
    }
    out += &about_names(text, of);
    let _ = write!(out, "\nend Rust.Grammar.{space}\n");
    Ok(out)
}

/// Of which part of the language each production is, and where it stands.
fn about_names(text: &Text, of: Of) -> String {
    let library: &[(&str, &str)] = if matches!(of, Of::Reference) { &LIBRARY } else { &[] };
    let in_words = text.in_words.iter().map(|(own, unit, _)| (own.as_str(), unit.as_str()));
    let of_text = text.productions.iter().map(|(_, own, unit)| (own.name.as_str(), unit.as_str()));
    let all: Vec<(&str, &str)> =
        of_text.chain(in_words).chain(library.iter().map(|(own, _)| (*own, ""))).collect();
    let mut out =
        "\n/-- All productions, in the order of the text. -/\ndef names : Array Name := #[\n".to_string();
    let shown: Vec<String> = all.iter().map(|(own, _)| format!(".{}", name(own))).collect();
    out += &shown.chunks(10).map(|row| format!("  {}", row.join(", "))).collect::<Vec<_>>().join(",\n");
    out += "]\n\n/-- The part of the language that a production is of. -/\ndef part : Name → String\n";
    let mut parts: Vec<(&str, Vec<String>)> = Vec::new();
    for (own, production, _) in &text.productions {
        let shown = format!(".{}", name(&production.name));
        match parts.iter_mut().find(|(part, _)| part == own) {
            Some((_, names)) => names.push(shown),
            None => parts.push((own, vec![shown])),
        }
    }
    for (part, names) in parts {
        let _ = writeln!(out, "  | {} => {}", names.join(" | "), string(part));
    }
    for (own, unit, _) in &text.in_words {
        let _ = writeln!(out, "  | .{} => {}", name(own), string(unit.split('.').next().unwrap_or_default()));
    }
    for (own, _) in library {
        let _ = writeln!(out, "  | .{own} => \"library\"");
    }
    out += "\n/-- The rule or the section that a production stands in. -/\ndef unit : Name → String\n";
    for (own, unit) in &all {
        let _ = writeln!(out, "  | .{} => {}", name(own), string(unit));
    }
    out
}

/// The table of precedence.
fn of_precedence(text: &Text) -> String {
    let mut out = format!(
        "{HEAD}\n/-!\n# The precedence of expressions (expr.precedence)\n-/\n\nnamespace Rust.Grammar.Reference\n\n"
    );
    out += "/-- \"The precedence of Rust operators and expressions is ordered as follows, going from strong to weak. Binary Operators at the same precedence level are grouped in the order\n";
    out += "given by their associativity.\" Each row has the operators and expressions that it is about, by their signs where the table shows one and by the rules that it names, and how they\n";
    out += "associate. -/\ndef precedence : List (List (String × String) × String) := [\n";
    let row = |(about, how): &crate::text::Row| {
        let about: Vec<String> =
            about.iter().map(|(sign, rule)| format!("({}, {})", string(sign), string(rule))).collect();
        format!("  ({}, {})", list(&about), string(how))
    };
    out += &text.precedence.iter().map(row).collect::<Vec<_>>().join(",\n");
    out + "]\n\nend Rust.Grammar.Reference\n"
}

/// The rules under which the Reference has a table of features for each architecture.
const FEATURES_OF: &str = "attributes.codegen.target_feature.";

/// The tables of features of the Reference.
fn of_features(text: &Text) -> Result<String> {
    let mut out = format!(
        "{HEAD}\n/-!\n# What a processor can do (attributes.codegen.target_feature)\n-/\n\nnamespace Rust.Grammar.Reference\n\n"
    );
    out += "/-- \"The following is a list of the available feature names.\" For each architecture, by the end of its rule's name, every feature with those that it \"implicitly enables\". -/\n";
    out += "def targetFeatures : List (String × List (String × List String)) := [\n";
    let mut tables = Vec::new();
    for unit in &text.units {
        let Some(architecture) = unit.name.strip_prefix(FEATURES_OF) else { continue };
        for table in unit.parts.iter().filter(|part| part.is == crate::text::Is::Table) {
            let mut rows = table.words.lines();
            ensure!(
                rows.next().is_some_and(|head| head.starts_with("Feature | Implicitly Enables | ")),
                "a table of {architecture} has other columns"
            );
            let of_row = |row: &str| {
                let mut cells = row.split(" | ").map(str::trim);
                let (own, implied) = (cells.next().unwrap_or_default(), cells.next().unwrap_or_default());
                let plain = |cell: &str| string(cell.trim_matches('`'));
                let implied = implied.split(", ").filter(|other| !other.is_empty()).map(plain);
                format!("    ({}, {})", plain(own), list(&implied.collect::<Vec<_>>()))
            };
            let rows = rows.map(of_row).collect::<Vec<_>>();
            tables.push(format!("  ({}, [\n{}])", string(architecture), rows.join(",\n")));
        }
    }
    ensure!(tables.len() == 6, "{} architectures with a table of features", tables.len());
    Ok(out + &tables.join(",\n") + "]\n\nend Rust.Grammar.Reference\n")
}

/// What stands in the column "Feature" of the tables under `target_feature`: names of what a processor can do.
fn features(text: &Text) -> Result<String> {
    let is_one = |unit: &&crate::text::Unit| {
        unit.under.last().is_some_and(|title| title.starts_with("Attribute `target_feature`:"))
    };
    let rows = text
        .units
        .iter()
        .filter(is_one)
        .flat_map(|unit| &unit.parts)
        .filter(|part| part.is == crate::text::Is::Table);
    let cells: Vec<&str> = rows.filter_map(|row| row.words.split(" | ").next()).collect();
    let (heads, names): (Vec<&str>, Vec<&str>) = cells.into_iter().partition(|cell| *cell == "Feature");
    ensure!(heads.len() == 3, "{} tables with a column `Feature`", heads.len());
    let names: std::collections::BTreeSet<&str> = names.into_iter().collect();
    Ok(format!(
        "choice {}",
        list(&names.into_iter().map(|own| format!("text {}", string(own))).collect::<Vec<_>>())
    ))
}

struct Writer<'a> {
    of: Of,
    names: &'a Text,
}

/// The term in parentheses where it has several words.
fn inside(term: &str) -> String {
    if term.contains(' ') { format!("({term})") } else { term.to_string() }
}

fn list(terms: &[String]) -> String {
    format!("[{}]", terms.join(", "))
}

fn string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\n' => out += "\\n",
            '\r' => out += "\\r",
            '\t' => out += "\\t",
            c => out.push(c),
        }
    }
    out + "\""
}

fn character(c: char) -> String {
    match c {
        '\'' | '\\' => format!("'\\{c}'"),
        '\n' => "'\\n'".to_string(),
        '\r' => "'\\r'".to_string(),
        '\t' => "'\\t'".to_string(),
        c if (' '..='~').contains(&c) => format!("'{c}'"),
        c if u32::from(c) < 0x100 => format!("'\\x{:02x}'", u32::from(c)),
        c if u32::from(c) < 0x10000 => format!("'\\u{:04x}'", u32::from(c)),
        // Lean has no such character in quotation marks but itself.
        c => format!("(Char.ofNat 0x{:x})", u32::from(c)),
    }
}

/// The one character that is meant between the signs of a set: `\n` is a line feed there.
fn meant(text: &str) -> Option<char> {
    let mut letters = text.chars();
    let (first, second, third) = (letters.next()?, letters.next(), letters.next());
    match (first, second, third) {
        (first, None, _) => Some(first),
        ('\\', Some('n'), None) => Some('\n'),
        ('\\', Some('r'), None) => Some('\r'),
        ('\\', Some('t'), None) => Some('\t'),
        ('\\', Some(sign @ ('\\' | '\'' | '"')), None) => Some(sign),
        _ => None,
    }
}

impl Writer<'_> {
    fn choice(&self, Choice(ways): &Choice) -> Result<String> {
        let ways: Vec<String> = ways.iter().map(|way| self.way(way)).collect::<Result<_>>()?;
        Ok(match &ways[..] {
            [way] => way.clone(),
            _ => format!("choice {}", list(&ways)),
        })
    }

    fn way(&self, Way { items, .. }: &Way) -> Result<String> {
        let mut parts = Vec::new();
        for Item { is, .. } in items {
            match is {
                Is::Comment(_) => {}
                Is::Cut => parts.push("cut".to_string()),
                Is::Piece(piece) => parts.push(self.piece(piece)?),
            }
        }
        Ok(match &parts[..] {
            [part] => part.clone(),
            _ => format!("seq {}", list(&parts)),
        })
    }

    fn piece(&self, Piece { is_not_next, what, times, suffix, .. }: &Piece) -> Result<String> {
        let own = self.what(what)?;
        let own = match times {
            Times::Once => own,
            Times::Optional => format!("optional {}", inside(&own)),
            Times::Any => format!("any {}", inside(&own)),
            Times::Some => format!("some {}", inside(&own)),
            Times::As(number) => format!("again {} {}", string(number), inside(&own)),
            Times::Range { name, from, to, has_last } => {
                // Without the last one the end is one more than the most.
                let most = match to {
                    None => "none".to_string(),
                    Some(0) if !has_last => bail!("a range that has nothing"),
                    Some(to) => format!("(some {})", if *has_last { *to } else { to - 1 }),
                };
                let least = from.unwrap_or(0);
                match name {
                    Some(name) => format!("counted {} {} {least} {most}", string(name), inside(&own)),
                    None => format!("times {} {least} {most}", inside(&own)),
                }
            }
        };
        let own = match suffix {
            None => own,
            Some(words) => {
                let phrase =
                    phrases::suffix(words).with_context(|| format!("no meaning for the words `{words}`"))?;
                let these = phrase.these.iter().map(|these| self.term(these)).collect::<Result<Vec<_>>>()?;
                match phrase.that {
                    Some(that) => format!("such {} {that} {}", inside(&own), list(&these)),
                    // That something follows is a part of the sequence.
                    None => format!("seq [{own}, isNext {}]", inside(&these[0])),
                }
            }
        };
        Ok(if *is_not_next { format!("notNext {}", inside(&own)) } else { own })
    }

    /// A term that a phrase names: a production, or signs between backticks.
    fn term(&self, own: &str) -> Result<String> {
        match own.strip_prefix('`').and_then(|own| own.strip_suffix('`')) {
            Some(text) => Ok(format!("text {}", string(text))),
            None => self.named(own),
        }
    }

    /// Another production, or a name that is defined in words; one that the text has in no such way is meant by another.
    fn named(&self, own: &str) -> Result<String> {
        let is_there = |own: &str| {
            self.names.productions.iter().any(|(_, production, _)| production.name == own)
                || self.names.in_words.iter().any(|(name, ..)| name == own)
        };
        let meant = crate::fls::meant_production(own).filter(|_| self.of == Of::Fls).unwrap_or(own);
        ensure!(is_there(meant), "no production is called `{own}`");
        Ok(format!("name .{}", name(meant)))
    }

    fn what(&self, what: &What) -> Result<String> {
        Ok(match what {
            What::Name(own) => self.named(own)?,
            What::Text(own) => format!("text {}", string(own)),
            What::Code(number, _) => {
                let own = char::from_u32(*number).context("no character has this number")?;
                format!("range {0} {0}", character(own))
            }
            What::Words(words) => {
                let property =
                    phrases::words(words).with_context(|| format!("no meaning for the words `{words}`"))?;
                format!("property {property}")
            }
            What::Group(inside) => self.choice(inside)?,
            What::Except(own) => format!("except {}", inside(&self.what(own)?)),
            What::Set(members) => {
                let members: Vec<String> = members
                    .iter()
                    .filter(|own| !matches!(own, Member::Spaces(_)))
                    .map(|own| self.member(own))
                    .collect::<Result<_>>()?;
                match &members[..] {
                    [member] => member.clone(),
                    _ => format!("choice {}", list(&members)),
                }
            }
        })
    }

    fn member(&self, member: &Member) -> Result<String> {
        let end = |end: &End| -> Result<char> {
            match end {
                End::Sign(sign) => Ok(*sign),
                End::Code(number, _) => char::from_u32(*number).context("no character has this number"),
                End::Number(..) => bail!("a number beside a character"),
            }
        };
        Ok(match member {
            Member::Range(End::Number(from, _), End::Number(to, _)) => format!("number {from} {to}"),
            Member::Range(from, to) => format!("range {} {}", character(end(from)?), character(end(to)?)),
            Member::Name(own) => self.named(own)?,
            Member::One(own) => {
                let sign = match self.of {
                    Of::Fls => meant(own),
                    Of::Reference => syntax::one(own),
                };
                match sign {
                    Some(sign) => format!("range {0} {0}", character(sign)),
                    None => format!("text {}", string(own)),
                }
            }
            Member::Spaces(_) => bail!("spaces are no member"),
        })
    }
}

/// What each text says of each name, by the kind and the name.
fn of_open(reference: &Text, fls: &Text, names: &Names) -> Result<String> {
    let mut out = format!("{HEAD}\n");
    out += OPEN;
    let sentences: BTreeMap<String, String> =
        [reference, fls].into_iter().flat_map(Text::sentences).collect();
    for how in ALL {
        let (name, says) = match how {
            How::Undefined => ("Undefined", UNDEFINED),
            How::Undecided => ("Undecided", UNDECIDED),
            How::Unspecified => ("Unspecified", UNSPECIFIED),
            How::ByTarget => ("ByTarget", BY_TARGET),
        };
        let _ = writeln!(out, "\n/-- {says} -/\ninductive {name} where");
        let mut rules = String::new();
        for own in names.order.get(&how).into_iter().flatten() {
            let (mut lines, mut units) = (Vec::new(), Vec::new());
            for (text, place) in &names.places[own] {
                let key = format!("{text}:{place}");
                let words = sentences.get(&key).with_context(|| format!("no sentence {key}"))?;
                let words = words.trim_start_matches(['*', '-', ' ']);
                let (unit, _) = place.rsplit_once('/').unwrap_or((place, ""));
                lines.push(format!("\"{}\" ({unit})", in_a_comment(words)?));
                if !units.contains(&unit) {
                    units.push(unit);
                }
            }
            let _ = writeln!(out, "  /-- {} -/\n  | {own}", lines.join("\n      "));
            let units: Vec<String> = units.into_iter().map(string).collect();
            let _ = writeln!(rules, "  | .{own} => {}", list(&units));
        }
        out += "  deriving DecidableEq, Repr\n";
        let _ = write!(
            out,
            "\n/-- The rules of the Reference and the statements of the FLS that say it. -/\ndef {name}.rules : {name} → List String\n{rules}"
        );
    }
    out += "\nend Rust\n";
    Ok(out)
}

const OPEN: &str = "/-!
# What the texts of Rust leave open (spec 073 FR3, FR4, FR5)

Every sentence of the Reference and of the FLS that leaves something open, by how it does that and what it is about. Where both texts say the same, both stand under one name.
What a compiler has to refuse is no part of this: that leaves nothing open, and a program that breaks such a rule never runs.
-/

namespace Rust
";

const UNDEFINED: &str = "What the texts call undefined behavior. A run that comes to one of these has no value and goes no further. The Reference says that its list \"is not
exhaustive; it may grow or shrink\" (undefined.soundness), so a run that comes to none has none of these, and nothing more is said of it.";

const UNDECIDED: &str = "What nobody has decided yet. A run or a check that comes to one of these gives its name: it is neither allowed nor undefined, and nobody guesses.";

const UNSPECIFIED: &str = "What is one of several things, and no program can rely on which. A run is told from outside, and what holds of a program holds for every answer.";

const BY_TARGET: &str = "What the target or the implementation says. Each is in the profile of a run.";

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{fls, reference};

    fn of_reference(grammar: &str) -> Result<String> {
        let page = format!("r[a]\n```grammar,items\n{grammar}\n```\n");
        of_grammar(&reference::of(&[("src/a.md".to_string(), page)])?, Of::Reference)
    }

    fn of_fls(grammar: &str) -> Result<String> {
        let page = format!(
            ".. rubric:: Syntax\n\n.. syntax::\n\n   {}\n",
            grammar.replace('\n', "\n   ").replace("\n   \n", "\n\n")
        );
        of_grammar(&fls::of(&[("src/a.rst".to_string(), page)])?, Of::Fls)
    }

    /// The terms of the productions, without what stands around them, and without those of the library, which have none here.
    fn terms(module: &str) -> Vec<&str> {
        module
            .lines()
            .filter_map(|line| line.strip_prefix("    "))
            .filter(|term| *term != "choice []")
            .collect()
    }

    /// spec 073 FR7: what a production says has its term, and words behind a part have theirs in the phrasebook; without one the generator stops.
    #[test]
    fn productions_have_their_meaning() {
        let all = "A -> B? `\\\"` | ^ C+ !D\n\nB -> ~[`a`-`z` LF] `#`{n:1..=255} `#`{n} D{2..}\n\nC -> D _except `b`_ | D _immediately followed by LF_\n\nD -> <`XID_Start` defined by Unicode>\n\nLF -> U+000A // a line feed\n\nType -> [U+10000-U+10FFFF `'`]";
        assert_eq!(
            terms(&of_reference(all).unwrap()),
            [
                "choice [seq [optional (name .B), text \"\\\\\\\"\"], seq [cut, some (name .C), notNext (name .D)]]",
                "seq [except (choice [range 'a' 'z', name .LF]), counted \"n\" (text \"#\") 1 (some 255), again \"n\" (text \"#\"), times (name .D) 2 none]",
                "choice [such (name .D) .except [text \"b\"], seq [name .D, isNext (name .LF)]]",
                "property .xidStart",
                "range '\\n' '\\n'",
                "choice [range (Char.ofNat 0x10000) (Char.ofNat 0x10ffff), range '\\'' '\\'']",
            ]
        );
        assert!(of_reference(all).unwrap().contains("\n  | «Type»\n"));
        for (wrong, why) in [
            ("A -> A _except when it rains_", "no meaning for the words `except when it rains`"),
            ("A -> <anything>", "no meaning for the words `anything`"),
            ("A -> B", "no production is called `B`"),
        ] {
            let found = format!("{:#}", of_reference(wrong).unwrap_err());
            assert!(found.contains(why), "{found}");
        }
    }

    /// spec 073 FR7: in the FLS `\n` is a line feed in a set and two signs elsewhere, and a range can be of numbers.
    #[test]
    fn signs_of_the_fls_have_their_meaning() {
        let found =
            of_fls("A ::=\n    [$$\\n$$ $$*$$] $$\\n$$ B1-6\n\nB ::=\n    [$$0$$-$$31$$] | $$}$$").unwrap();
        assert_eq!(
            terms(&found),
            [
                "seq [choice [range '\\n' '\\n', range '*' '*'], text \"\\\\n\", times (name .B) 1 (some 6)]",
                "choice [number 0 31, text \"}\"]",
            ]
        );
    }

    /// spec 073 FR2: whatever changes in a production or in a sentence changes what is generated from it.
    #[test]
    fn changes_of_the_texts_are_noticed() {
        let own = "A -> B? `x`\n\nB -> `b`{1..=3}";
        let before = of_reference(own).unwrap();
        for (from, to) in
            [("B?", "B*"), ("`x`", "`y`"), ("..=3", "..3"), ("A ->", "@root A ->"), ("? `x`", " `x`")]
        {
            assert_ne!(of_reference(&own.replace(from, to)).unwrap(), before, "{from}");
        }
        let open = |words: &str| {
            let text = reference::of(&[("src/a.md".to_string(), format!("r[a]\n{words}\n"))]).unwrap();
            let mut names = Names::default();
            names.add(&text, "a/1 undefined race\n")?;
            of_open(&text, &Text::default(), &names)
        };
        let before = open("Races are undefined.").unwrap();
        assert!(before.contains("  /-- \"Races are undefined.\" (a) -/\n  | race\n"), "{before}");
        assert_ne!(open("Data races are undefined.").unwrap(), before);
        assert!(open("Races are undefined. So is UB.").is_err());
    }
}
