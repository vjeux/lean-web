//! The modules of ASN.1 that RFCs print, with the errata that belong to them: from the name in front of `DEFINITIONS` to `END`, as they stand there, without the
//! breaks between pages. Lean reads them by the grammar of X.680 (spec 063 FR8), so that nobody writes a type of theirs a second time.
//!
//! Most RFCs print the same types beside what they say of them, too. These pieces come out as well, by their sections, and a test holds each to the module.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use pdf_text::Document;
use rfc_text::corrections::Correction;
use rfc_text::errata::{self, Published};
use rfc_text::pages::{self, Paragraph};
use rfc_text::{Rfc, Section, corrections};
use units::scope::{self, Scope};

use crate::Pages;

/// The RFCs with modules, and whether these are in the notation of 1988, which some have beside newer ones.
pub const SOURCES: [(&str, Old); 38] = [
    ("rfc2630", Old::All),
    ("rfc2985", Old::None),
    ("rfc3161", Old::All),
    ("rfc3279", Old::All),
    ("rfc3281", Old::All),
    ("rfc3739", Old::Some(&["PKIXqualified88"])),
    ("rfc4055", Old::None),
    ("rfc5035", Old::All),
    ("rfc5208", Old::None),
    ("rfc5280", Old::All),
    ("rfc5480", Old::None),
    ("rfc5649", Old::Some(&["AESKeyWrapWithPad-88"])),
    ("rfc5652", Old::Some(&["CryptographicMessageSyntax2004"])),
    ("rfc5794", Old::None),
    ("rfc5911", Old::None),
    ("rfc5912", Old::None),
    ("rfc5915", Old::None),
    ("rfc5940", Old::None),
    ("rfc5958", Old::None),
    ("rfc6211", Old::None),
    ("rfc6960", Old::Some(&["OCSP-2013-88"])),
    ("rfc7292", Old::None),
    ("rfc7633", Old::None),
    ("rfc7914", Old::None),
    ("rfc8017", Old::None),
    ("rfc8018", Old::None),
    ("rfc8410", Old::None),
    ("rfc9345", Old::None),
    ("rfc9598", Old::None),
    ("rfc9608", Old::None),
    ("rfc9629", Old::None),
    ("rfc9654", Old::Some(&["OCSP-2024-88"])),
    ("rfc9814", Old::None),
    ("rfc9879", Old::None),
    ("rfc9881", Old::None),
    ("rfc9909", Old::None),
    ("rfc9925", Old::None),
    ("rfc9935", Old::None),
];

/// The RFCs that print assignments and have no module of their own.
const OTHERS: [&str; 18] = [
    "rfc1320", "rfc1321", "rfc2315", "rfc3217", "rfc3394", "rfc3713", "rfc4231", "rfc5639", "rfc5756",
    "rfc5758", "rfc6818", "rfc7468", "rfc7693", "rfc8813", "rfc9295", "rfc9549", "rfc9618", "rfc9919",
];

/// The texts on pages that print assignments beside what they say, each with its file, and with what stands before the names of its sections in the list of what counts.
pub const PAGES: [(&str, &str, &str); 7] = [
    ("etsi-en-319122-1", "etsi-en-319122-1", ""),
    ("pkcs3", "pkcs3", ""),
    ("sec1", "sec1", ""),
    ("sec2", "sec2", ""),
    ("sec2", "sec2-1.0", "Version 1.0, "),
    ("x501", "x501", ""),
    ("x509", "x509", ""),
];

/// The annexes of the ITU's texts about directories from whose modules those of RFCs import, and that of SEC 1.
pub const DIRECTORIES: [(&str, &str); 7] = [
    ("etsi-en-319122-1", "D"),
    ("sec1", "C.8"),
    ("x501", "A"),
    ("x501", "B"),
    ("x509", "A"),
    ("x520", "A"),
    ("x520", "C"),
];

/// The verified errata that a correction with a name has in other words, by the sections that they change: they give a module another identifier twice, say what each object
/// lacks without its words, or are of a text that lacks an assignment.
const IN_OTHER_WORDS: [(&str, &str, &[u32]); 9] = [
    ("rfc5911", "6", &[2648, 2665]),
    ("rfc5912", "4", &[3259]),
    ("rfc5912", "7", &[2649]),
    ("rfc5912", "10", &[3130]),
    ("rfc5912", "11", &[3130]),
    ("rfc5912", "12", &[3130]),
    ("rfc5912", "14", &[2839, 3692, 4244]),
    ("rfc6960", "4.2.1", &[6167]),
    ("rfc5208", "5", &[1890]),
];

/// Which sections of a text count, where not all do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sections {
    Only(&'static [&'static str]),
    Without(&'static [&'static str]),
}

/// The sections whose assignments beside a module are here, of the texts of which not all count. What decides that is `spec-data/scope.txt`, which changes with other decisions, too, so that no
/// generator may read it; the suite `crypto/modules` holds this to it (`sections_that_differ`).
pub const COUNTED: [(&str, Sections); 12] = [
    ("etsi-en-319122-1", Sections::Without(&["5.5", "6", "A", "B"])),
    ("rfc2315", Sections::Only(&["7", "8", "9.4", "13", "14"])),
    ("rfc2630", Sections::Only(&["12.6"])),
    ("rfc2985", Sections::Only(&["1", "2", "5.3", "5.5", "5.6", "6.1"])),
    ("rfc3281", Sections::Only(&[])),
    ("rfc3739", Sections::Only(&["3.2.6"])),
    ("rfc8018", Sections::Without(&["A.3", "B.2.4"])),
    ("rfc9629", Sections::Only(&["6"])),
    ("rfc9814", Sections::Without(&["3"])),
    ("sec1", Sections::Without(&["C.6"])),
    ("x501", Sections::Only(&["9", "13.3.3", "13.4.8", "13.5.2"])),
    ("x509", Sections::Only(&["6.2", "7.2", "7.3"])),
];

/// Whether a section of a text counts, by that list.
fn counts(text: &str, section: &str) -> bool {
    let is_in = |all: &[&str]| {
        all.iter()
            .any(|own| section == *own || section.strip_prefix(own).is_some_and(|rest| rest.starts_with('.')))
    };
    match COUNTED.iter().find(|(name, _)| *name == text) {
        Some((_, Sections::Only(all))) => is_in(all),
        Some((_, Sections::Without(all))) => !is_in(all),
        None => true,
    }
}

/// Where the texts and what is known to be wrong in them are.
pub struct Place<'a> {
    /// The root of the repository.
    pub root: &'a Path,
    /// The directory of an input.
    pub directory: &'a dyn Fn(&str) -> Result<PathBuf>,
}

/// Where the corrections of the texts are, `<text>/<version>/corrections.txt`, from the root of the repository.
const DATA: &str = "subprojects/crypto/spec-data";

/// Which modules of a text are in the notation of 1988 (X.208), in which `ANY DEFINED BY` stands for what classes do since.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Old {
    All,
    None,
    Some(&'static [&'static str]),
}

impl Old {
    fn has(self, module: &str) -> bool {
        match self {
            Old::All => true,
            Old::None => false,
            Old::Some(names) => names.contains(&module),
        }
    }
}

/// A module as a text prints it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Printed {
    pub text: String,
    pub section: String,
    pub name: String,
    pub is_old: bool,
    pub written: String,
    /// The errata that are in it.
    pub errata: Vec<u32>,
    /// Whether its section has other notation, too: `has_others`.
    pub is_beside_others: bool,
}

impl Printed {
    /// Its name in Lean.
    pub fn lean(&self) -> String {
        self.name.replace('-', "_")
    }
}

/// What a section prints of assignments outside of a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub text: String,
    pub section: String,
    pub written: String,
    pub errata: Vec<u32>,
    pub is_beside_others: bool,
}

impl Piece {
    /// Its name in Lean: `section_4_1`, and with a number behind it for another one of the same section.
    pub fn lean(&self, number: usize) -> String {
        let section: String =
            self.section.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
        if number == 0 { format!("section_{section}") } else { format!("section_{section}'{number}") }
    }
}

/// The number of each piece among those of its section.
pub fn numbered(pieces: &[Piece]) -> Vec<(usize, &Piece)> {
    let place = |i: usize| {
        pieces[..i]
            .iter()
            .filter(|own| own.text == pieces[i].text && own.section == pieces[i].section)
            .count()
    };
    pieces.iter().enumerate().map(|(i, own)| (place(i), own)).collect()
}

/// Say of the modules of a text whether they stand beside other notation.
fn say_others(modules: &mut [Printed], sections: &[Section]) {
    let all: Vec<(String, String)> =
        modules.iter().map(|own| (own.section.clone(), own.written.clone())).collect();
    for own in modules {
        let here: Vec<&str> = all
            .iter()
            .filter(|(section, _)| *section == own.section)
            .map(|(_, written)| written.as_str())
            .collect();
        let section = sections.iter().find(|section| section.name == own.section);
        own.is_beside_others = section.is_some_and(|section| has_others(section, &here));
    }
}

/// Whether a comment by itself asks for something without a word that binds, for which `units` looks: about what stands behind the identifier of an algorithm, or which other text something follows. The
/// reader of the notation passes over it. An example in a comment asks for nothing.
fn asks_in_a_comment(comment: &str) -> bool {
    let words = comment.split_whitespace().filter(|word| *word != "--").collect::<Vec<_>>();
    let own = words.join(" ").to_lowercase();
    let has = |all: &[&str]| all.iter().any(|one| own.contains(one));
    has(&["parameters are", "parameter is", "parameter field", "conforms to"])
        && !has(&["::=", " must ", " shall ", " should "])
}

/// Whether a section has notation that is in none of these modules or pieces of it: a table, a list, an example, or prose that goes on in the paragraph of an assignment. A comment
/// that cites a section stands for all of its notation (spec 004 FR25). So what is made of such a section only mentions it, and marks say which of its parts are here. A comment of the notation by
/// itself is none unless it asks for something that no assignment has: it has a mark of its own.
fn has_others(section: &Section, own: &[&str]) -> bool {
    let bare = |text: &str| text.split_whitespace().collect::<String>();
    let own: Vec<String> = own.iter().map(|text| bare(text)).collect();
    section.paragraphs.iter().filter(|one| !one.is_prose()).any(|one| {
        if tokens(&one.text()).is_empty() {
            return asks_in_a_comment(&one.text());
        }
        let text = bare(&one.text());
        // `where` stands between two assignments, as other words by themselves stand above them, and what stands behind the end of a module is a comment on that.
        let is_nothing = is_of_words(one) || is_a_note(one) || text.starts_with("END--");
        !is_nothing && !own.iter().any(|written| written.contains(&text))
    })
}

/// Whether a paragraph is words without a sign of the notation: one by itself, `where` or `Syntax` above what it is a heading of, or the end of a sentence from the page before, `round boxes.`
fn is_of_words(own: &Paragraph) -> bool {
    let text = own.text();
    let text = text.trim();
    let end = text.strip_suffix('.');
    let words = end.unwrap_or(text);
    !words.is_empty() && words.chars().all(|c| c.is_alphabetic() || end.is_some() && c == ' ')
}

/// Whether a paragraph is a note in words, which can have an assignment in the middle of a sentence: `NOTE: A lid is known by lid INTEGER ::= 1.`
fn is_a_note(own: &Paragraph) -> bool {
    own.text().trim_start().starts_with("NOTE")
}

/// The modules of all texts, in their order, and the pieces of the sections that count.
pub fn modules(place: &Place) -> Result<(Vec<Printed>, Vec<Piece>)> {
    let sources: Vec<(&str, Old)> =
        SOURCES.iter().copied().chain(OTHERS.map(|name| (name, Old::None))).collect();
    let names: Vec<&str> = sources.iter().map(|(name, _)| *name).collect();
    let errata = errata::published(&(place.directory)(errata::INPUT)?, None, &names)?;
    let (mut found, mut pieces) = (Vec::new(), Vec::new());
    for (name, old) in sources {
        let directory = (place.directory)(name)?;
        let bytes = std::fs::read(directory.join(format!("{name}.txt")))
            .with_context(|| format!("reading {}", directory.display()))?;
        let version = directory.file_name().and_then(|own| own.to_str()).context("a version has a name")?;
        let (text, all) = corrected(
            &corrections_of(place.root, name, version),
            name,
            &String::from_utf8_lossy(&bytes),
            &errata,
        )?;
        let errata = |section: &str| -> Vec<u32> {
            let own = all.iter().filter(|own| own.changes(section)).filter_map(|own| own.erratum);
            let others = IN_OTHER_WORDS.iter().filter(|(text, place, _)| (*text, *place) == (name, section));
            own.chain(others.flat_map(|(_, _, numbers)| numbers.iter().copied())).collect()
        };
        let mut own = of(name, &text, old).with_context(|| name.to_string())?;
        ensure!(own.is_empty() == OTHERS.contains(&name), "{name} has {} modules", own.len());
        own.iter_mut().for_each(|own| own.errata = errata(&own.section));
        say_others(&mut own, &Rfc::read(&text).sections);
        let mut beside = pieces_of(name, &text, &own);
        beside.iter_mut().for_each(|own| own.errata = errata(&own.section));
        pieces.extend(beside);
        found.extend(own);
    }
    Ok((found, pieces))
}

/// The paragraphs of a text with assignments, and those of notation between them: each run of them in a section that counts and that has no module. What stands
/// between braces that are open belongs to it, also where it looks like prose, as a comment can.
fn pieces_of(name: &str, text: &str, modules: &[Printed]) -> Vec<Piece> {
    pieces_in((name, name, ""), &Rfc::read(text).sections, modules)
}

/// A text on pages, whose blocks are its paragraphs, with what is known to be wrong in it corrected.
fn on_a_page(path: &Path, name: &str, document: &Document) -> Result<Rfc> {
    let paragraph = |block: &pdf_text::document::Block| {
        Paragraph::of(block.lines.iter().map(|own| own.line.text()).collect())
    };
    let section = |own: &pdf_text::document::Section| Section {
        name: own.name.clone(),
        number: own.number.clone(),
        title: own.title.clone(),
        line: 0,
        paragraphs: own.blocks.iter().map(paragraph).collect(),
        has_sections: false,
    };
    let text = Rfc {
        sections: document.sections.iter().map(section).collect(),
        missing: vec![],
        renamed: vec![],
        front: vec![],
    };
    if !path.is_file() {
        return Ok(text);
    }
    let all = corrections::parse(&std::fs::read_to_string(path)?, name, &BTreeMap::new())?;
    corrections::sections(&text, &all).with_context(|| format!("in {}", path.display()))
}

/// Whether a section has an assignment that is no prose.
fn has_assignments(section: &Section) -> bool {
    let has_one = |text: &str| tokens(text).iter().any(|token| token.text == "::=");
    section.paragraphs.iter().any(|own| !own.is_prose() && has_one(&own.text()))
}

/// The sections with assignments of which `COUNTED` says something else than a scope: those that count there and not here, or the other way round.
fn different((name, part): (&str, &str), sections: &[Section], scope: &Scope) -> Vec<String> {
    let is_other = |own: &&Section| {
        let is_left_out = scope.of(name, &format!("{part}{}", own.name), &[], &[]).is_some();
        has_assignments(own) && is_left_out == counts(name, &format!("{part}{}", own.name))
    };
    sections.iter().filter(is_other).map(|own| format!("{name}, {part}{}", own.name)).collect()
}

/// The same of these sections, for a file of the text whose sections have something before their names in the list of what counts.
fn pieces_in(
    (name, file, part): (&str, &str, &str),
    sections: &[Section],
    modules: &[Printed],
) -> Vec<Piece> {
    let is_left_out = |own: &Section| !counts(name, &format!("{part}{}", own.name));
    let has_module =
        |section: &Section| modules.iter().any(|own| own.text == name && own.section == section.name);
    let mut found = Vec::new();
    for section in sections.iter().filter(|own| !is_left_out(own) && !has_module(own)) {
        let mut runs: Vec<Vec<String>> = vec![vec![]];
        let mut depth = 0_i32;
        for paragraph in &section.paragraphs {
            // Words such as `where` stand between two assignments, a table can have `::=` in a row, and a note in the middle of a sentence.
            let is_other = || {
                paragraph.is_prose()
                    || is_of_words(paragraph)
                    || is_a_note(paragraph)
                    || paragraph.text().contains("--+--")
            };
            if depth <= 0 && is_other() {
                runs.push(vec![]);
                continue;
            }
            if let Some(rows) = assignments_of_a_table(&paragraph.lines) {
                runs.push(vec![rows]);
                runs.push(vec![]);
                continue;
            }
            let own = without_prose(&paragraph.lines, depth.max(0)).join("\n");
            let signs = tokens(&own)
                .into_iter()
                .map(|token| i32::from(token.text == "{") - i32::from(token.text == "}"));
            depth = depth.max(0) + signs.sum::<i32>();
            runs.last_mut().expect("there is a run").push(own);
        }
        let first_of_section = found.len();
        for run in runs {
            let has_one = |own: &String| tokens(own).iter().any(|token| token.text == "::=");
            let (Some(first), Some(last)) = (run.iter().position(has_one), run.iter().rposition(has_one))
            else {
                continue;
            };
            // The last assignment goes on to where its braces are closed.
            let is_closed = |to: usize| {
                let own = run[first..=to].join("\n");
                let count = |sign: &str| tokens(&own).iter().filter(|token| token.text == sign).count();
                count("{") <= count("}")
            };
            let end = (last..run.len()).find(|to| is_closed(*to)).unwrap_or(last);
            // A class goes on with the syntax of its objects.
            let goes_on = run.get(end + 1).is_some_and(|own| own.trim_start().starts_with("WITH SYNTAX"));
            let end = end + usize::from(goes_on);
            let written = run[first..=end].join("\n\n");
            found.push(Piece {
                text: file.to_string(),
                section: section.name.clone(),
                written,
                errata: vec![],
                is_beside_others: false,
            });
        }
        let own: Vec<Piece> = found.drain(first_of_section..).collect();
        let written: Vec<&str> = own.iter().map(|one| one.written.as_str()).collect();
        let is_beside_others = has_others(section, &written);
        found.extend(own.iter().cloned().map(|one| Piece { is_beside_others, ..one }));
    }
    found
}

/// The rows of a table that has `OID` above its last column, each `<what it is for> <name> ::= <value>`, as assignments: with the type that the heading says (RFC 8017, A.2.4).
fn assignments_of_a_table(lines: &[String]) -> Option<String> {
    let is_rule = |line: &String| line.trim().len() > 10 && line.trim().bytes().all(|own| own == b'-');
    let rule = lines.iter().position(is_rule)?;
    if !lines[..rule].last().is_some_and(|heading| heading.trim_end().ends_with(" OID")) {
        return None;
    }
    let row = |line: &String| {
        let (before, value) = line.split_once("::=")?;
        Some(format!("{} OBJECT IDENTIFIER ::= {}", before.split_whitespace().last()?, value.trim()))
    };
    lines[rule + 1..].iter().map(row).collect::<Option<Vec<_>>>().map(|rows| rows.join("\n"))
}

/// The lines of a paragraph of notation without the prose behind it, which a break between pages has put there: from where no brace is open and no assignment follows.
fn without_prose(lines: &[String], mut depth: i32) -> &[String] {
    let has =
        |line: &String, sign: &str| tokens(line).iter().filter(|token| token.text == sign).count() as i32;
    // The parentheses of a constraint that begins a line are braces, too.
    let mut constraint = 0;
    for (i, line) in lines.iter().enumerate() {
        depth += has(line, "{") - has(line, "}");
        if constraint > 0 || line.trim_start().starts_with('(') {
            constraint += has(line, "(") - has(line, ")");
        }
        let rest = &lines[i + 1..];
        let is_prose =
            || Paragraph::of(rest.to_vec()).is_prose() && rest.iter().all(|line| has(line, "::=") == 0);
        // `Name ::=` goes on in the next line.
        let goes_on = tokens(line).last().is_some_and(|token| token.text == "::=");
        // So does a type with its constraint.
        let is_constraint = rest.first().is_some_and(|line| line.trim_start().starts_with('('));
        if depth <= 0 && constraint <= 0 && !goes_on && !is_constraint && !rest.is_empty() && is_prose() {
            return &lines[..=i];
        }
    }
    lines
}

/// The file with what is known to be wrong in a text, if there is one.
fn corrections_of(root: &Path, name: &str, version: &str) -> PathBuf {
    root.join(DATA).join(name).join(version).join("corrections.txt")
}

/// The paragraphs of what a text prints, as whoever counts its units takes them apart: those of an RFC, or the blocks of a page.
pub fn paragraphs(text: &str, written: &str) -> Vec<String> {
    if text.starts_with("rfc") {
        let lines: Vec<String> = written.lines().map(str::to_string).collect();
        return pages::paragraphs(&lines).iter().map(Paragraph::text).collect();
    }
    // A comment between `/*` and `*/` can go on in the next block.
    let mut found: Vec<String> = Vec::new();
    let is_open = |own: &String| own.rfind("/*") > own.rfind("*/");
    for block in written.split("\n\n").filter(|own| !own.trim().is_empty()) {
        match found.last_mut().filter(|own| is_open(own)) {
            Some(own) => *own += &format!("\n{block}"),
            None => found.push(block.to_string()),
        }
    }
    found
}

/// A text without its pages and with what is known to be wrong in it corrected, and these corrections.
fn corrected(
    path: &Path,
    name: &str,
    text: &str,
    errata: &BTreeMap<u32, Published>,
) -> Result<(String, Vec<Correction>)> {
    let all = match path.is_file() {
        true => corrections::parse(&std::fs::read_to_string(path)?, name, errata)?,
        false => Vec::new(),
    };
    let text = corrections::text(text, &all).with_context(|| format!("in {}", path.display()))?;
    // The list of errata ends its lines as the web does.
    Ok((text.replace('\r', ""), all))
}

/// A word or a sign of the notation, with where it stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Token<'a> {
    text: &'a str,
    start: usize,
}

impl Token<'_> {
    fn end(&self) -> usize {
        self.start + self.text.len()
    }
}

/// The words and signs of a text, without what stands in comments and in strings. A comment ends with its line, or with `--` before (X.680, 12.6.3).
fn tokens(text: &str) -> Vec<Token<'_>> {
    let mut found = Vec::new();
    let mut at = 0;
    while let Some(first) = text[at..].chars().next() {
        let rest = &text[at..];
        let length = if rest.starts_with("--") {
            let line = rest.find('\n').unwrap_or(rest.len());
            rest[2..line].find("--").map_or(line, |end| end + 4)
        } else if rest.starts_with("/*") {
            rest.find("*/").map_or(rest.len(), |end| end + 2)
        } else if first == '"' {
            rest[1..].find('"').map_or(rest.len(), |end| end + 2)
        } else if first.is_whitespace() {
            first.len_utf8()
        } else {
            let is_of_word = |c: char| c.is_ascii_alphanumeric() || c == '-';
            let own = match rest {
                _ if rest.starts_with("::=") => 3,
                _ if is_of_word(first) => rest.find(|c| !is_of_word(c)).unwrap_or(rest.len()),
                _ => first.len_utf8(),
            };
            found.push(Token { text: &rest[..own], start: at });
            own
        };
        at += length;
    }
    found
}

/// The lines of a page as one text. What stands between the braces of `CONSTRAINED BY` is a comment, which goes on in the next line where the page is not wide enough,
/// and there its last two hyphens can stand in two lines. The number `8` of `X.509|Part 8`, which X.520 has behind the names that are defined there, is the only other word
/// of a comment that a line has for itself.
fn whole_comments(lines: &[String]) -> String {
    let mut out = String::new();
    let mut is_open = false;
    for line in lines {
        let from = if is_open { Some(0) } else { line.find("BY {").map(|at| at + 4) };
        let count = from.map_or(0, |from| line[from..].matches("--").count() + usize::from(is_open));
        let is_of_a_name = out.trim_end().ends_with("X.509|Part") && line.trim() == "8";
        let was_open = std::mem::replace(&mut is_open, count % 2 == 1) || is_of_a_name;
        // `name. -` and `- })`
        if was_open && out.trim_end().ends_with(" -") && line.starts_with("- ") {
            out.truncate(out.trim_end().len());
            out += line;
            is_open = false;
        } else {
            out += if was_open { " " } else { "\n" };
            out += line;
        }
    }
    out
}

/// The modules of the annexes of the texts on pages, whose lines are those of the pages, and what these texts print of assignments beside them.
pub fn on_pages(place: &Place, pages: &Pages) -> Result<(Vec<Printed>, Vec<Piece>)> {
    let read = |name: &'static str, file: &'static str| -> Result<Rfc> {
        let directory = (place.directory)(name)?;
        let version = directory.file_name().and_then(|own| own.to_str()).context("a version has a name")?;
        on_a_page(&corrections_of(place.root, name, version), name, &pages[&(name, file)])
    };
    let mut found: Vec<Printed> = Vec::new();
    let names: BTreeSet<&'static str> = DIRECTORIES.iter().map(|(name, _)| *name).collect();
    for name in names {
        let document = read(name, name)?;
        for (_, annex) in DIRECTORIES.iter().filter(|(text, _)| *text == name) {
            let section = document.sections.iter().find(|own| own.name == *annex);
            let section = section.with_context(|| format!("{name} has no annex {annex}"))?;
            // Each block with an empty line behind it, so that what is made of it can be told apart.
            let lines =
                section.paragraphs.iter().flat_map(|own| own.lines.iter().cloned().chain([String::new()]));
            let mut own = within(name, &whole_comments(&lines.collect::<Vec<_>>()), Old::None, |_| {
                Some(annex.to_string())
            })?;
            say_others(&mut own, std::slice::from_ref(section));
            ensure!(!own.is_empty(), "annex {annex} of {name} has no module");
            found.extend(own);
        }
    }
    let mut pieces = Vec::new();
    for of in PAGES {
        pieces.extend(pieces_in(of, &read(of.0, of.1)?.sections, &found));
    }
    Ok((found, pieces))
}

/// The sections of all these texts of which `COUNTED` says something else than `spec-data/scope.txt` (spec 006 FR11). The generator doesn't ask this, for it may not read that file.
pub fn sections_that_differ(place: &Place, pages: &Pages) -> Result<Vec<String>> {
    let scope = scope::of_a_tree(place.root)?;
    let mut found = Vec::new();
    for name in SOURCES.iter().map(|(name, _)| *name).chain(OTHERS) {
        let bytes = std::fs::read((place.directory)(name)?.join(format!("{name}.txt")))?;
        let sections = Rfc::read(&String::from_utf8_lossy(&bytes)).sections;
        let has_module = |own: &Section| own.paragraphs.iter().any(|one| one.text().contains("DEFINITIONS"));
        let sections: Vec<Section> = sections.into_iter().filter(|own| !has_module(own)).collect();
        found.extend(different((name, ""), &sections, &scope));
    }
    for (name, file, part) in PAGES {
        let text = on_a_page(Path::new(""), name, &pages[&(name, file)])?;
        let is_module = |own: &Section| DIRECTORIES.contains(&(name, own.name.as_str()));
        let sections: Vec<Section> = text.sections.into_iter().filter(|own| !is_module(own)).collect();
        found.extend(different((name, part), &sections, &scope));
    }
    Ok(found)
}

/// The modules of one text: a name, an identifier that can be there, `DEFINITIONS`, at most two pairs of words about tags and extensions, `::= BEGIN`, and all up to the
/// first `END`, since none of these texts has a macro in a module.
fn of(name: &str, text: &str, old: Old) -> Result<Vec<Printed>> {
    let sections = Rfc::read(text).sections;
    within(name, text, old, |line| sections.iter().rfind(|own| own.line <= line).map(|own| own.name.clone()))
}

/// The same for a text whose sections `section` gives by the numbers of lines.
fn within(
    name: &str,
    text: &str,
    old: Old,
    section: impl Fn(usize) -> Option<String>,
) -> Result<Vec<Printed>> {
    let tokens = tokens(text);
    let mut found: Vec<Printed> = Vec::new();
    for (i, _) in tokens.iter().enumerate().filter(|(_, token)| token.text == "DEFINITIONS") {
        let begin = tokens[i + 1..].iter().take(6).position(|token| token.text == "BEGIN");
        let Some(begin) = begin.map(|place| i + 1 + place) else { continue };
        ensure!(tokens[begin - 1].text == "::=", "`BEGIN` without `::=` before it");
        let head = match tokens[i - 1].text {
            "}" => tokens[..i].iter().rposition(|token| token.text == "{").context("no `{`")? - 1,
            _ => i - 1,
        };
        let end =
            tokens[begin..].iter().find(|token| token.text == "END").context("a module has no `END`")?;
        let own = tokens[head].text.to_string();
        let start = text[..tokens[head].start].rfind('\n').map_or(0, |line| line + 1);
        let line = text[..start].matches('\n').count();
        let section = section(line).context("a module has a section")?;
        let is_new = found.iter().all(|other| other.name != own);
        ensure!(is_new, "two modules are called `{own}`");
        found.push(Printed {
            text: name.to_string(),
            section,
            is_old: old.has(&own),
            name: own,
            written: text[start..end.end()].to_string(),
            errata: vec![],
            is_beside_others: false,
        });
    }
    let names: BTreeSet<&str> = found.iter().map(|own| own.name.as_str()).collect();
    if let Old::Some(own) = old {
        ensure!(own.iter().all(|one| names.contains(one)), "one of {own:?} is not here: {names:?}");
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
1.  Boxes

   A module begins with DEFINITIONS and ends with END.

A.  Module

   Box-1 { iso(1) 2 }

   DEFINITIONS IMPLICIT TAGS ::=

   BEGIN

   -- This END is in a comment -- Lid ::= INTEGER
   a UTF8String ::= \"END\" /* END */

   END

B.  Another

   Lid DEFINITIONS ::= BEGIN Own ::= NULL END
";

    /// spec 063 FR8: a module goes from its name to its `END`, and none in a comment or a string is one.
    #[test]
    fn modules_go_from_their_names_to_their_ends() -> Result<()> {
        let found = of("rfc1", TEXT, Old::Some(&["Lid"]))?;
        let names: Vec<_> =
            found.iter().map(|own| (own.name.as_str(), own.section.as_str(), own.is_old)).collect();
        assert_eq!(names, [("Box-1", "A", false), ("Lid", "B", true)]);
        assert!(found[0].written.starts_with("   Box-1 { iso(1) 2 }"));
        assert!(found[0].written.ends_with("/* END */\n\n   END"));
        assert_eq!(found[1].written, "   Lid DEFINITIONS ::= BEGIN Own ::= NULL END");
        assert_eq!(found[0].lean(), "Box_1");
        Ok(())
    }

    /// spec 063 FR8: a comment between the braces of a constraint goes on in the next line of a page, and no other one does.
    #[test]
    fn comments_of_constraints_go_on() {
        let lines = [
            "A ::= B (CONSTRAINED BY { -- one",
            "two -- })",
            "C ::= D (CONSTRAINED BY { -- one -",
            "- })",
            "E ::= F -- one",
            "-- id-j {id-at 59} X.509|Part",
            "8",
            "G ::= H",
        ]
        .map(str::to_string);
        let whole = "\nA ::= B (CONSTRAINED BY { -- one two -- })\nC ::= D (CONSTRAINED BY { -- one -- })\nE ::= F -- one\n-- id-j {id-at 59} X.509|Part 8\nG ::= H";
        assert_eq!(whole_comments(&lines), whole);
    }

    /// spec 004 FR25, spec 063 FR8: whether a section has notation that no assignment of it has: a table, or a comment that asks for something without a word that binds, and no comment that only explains.
    #[test]
    fn sections_with_other_notation_are_told() {
        let has = |more: &str| {
            let text = format!("1.  Boxes\n\n   A box has a lid.\n\n   Lid ::= INTEGER\n\n{more}\n");
            let section = Rfc::read(&text).sections.remove(0);
            has_others(&section, &["Lid ::= INTEGER"])
        };
        assert!(!has("   where"));
        assert!(!has("   Semantics"));
        assert!(!has("   round boxes."));
        assert!(has("   round boxes"));
        assert!(!has("   NOTE: A lid is known by lid INTEGER ::= 1."));
        assert!(!has("   -- a lid is a number"));
        assert!(has("   -- Lids of boxes\n   -- Parameters\n   -- are ABSENT"));
        assert!(!has("   -- Example: parameters are Lid ::= INTEGER"));
        assert!(has("   +-----+-----+\n   | Lid | Box |\n   +-----+-----+"));
    }

    /// spec 063 FR8: what stands above an assignment as one word, or in a note around one, is none of its piece.
    #[test]
    fn words_and_notes_are_no_assignments() {
        let text = "1.  Boxes\n\n   Syntax\n\n   Lid ::= INTEGER\n\n   NOTE: A lid is known by lid INTEGER ::= 1.\n\n   Box ::= NULL\n";
        let pieces = pieces_in(("rfc1", "rfc1", ""), &Rfc::read(text).sections, &[]);
        let written: Vec<&str> = pieces.iter().map(|own| own.written.trim()).collect();
        assert_eq!(written, ["Lid ::= INTEGER", "Box ::= NULL"]);
        assert!(pieces.iter().all(|own| !own.is_beside_others));
    }

    /// spec 063 FR8: a table of object identifiers is assignments, and another table, or a line of hyphens in a comment, is none.
    #[test]
    fn tables_of_identifiers_are_assignments() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let rows = "  Lid of   OID\n  ----------------\n  a box    lid-1 ::= {lids 1}\n  a jar    lid-2  ::= {lids 2}";
        let own = "lid-1 OBJECT IDENTIFIER ::= {lids 1}\nlid-2 OBJECT IDENTIFIER ::= {lids 2}";
        assert_eq!(assignments_of_a_table(&lines(rows)).as_deref(), Some(own));
        assert_eq!(assignments_of_a_table(&lines(&rows.replace("OID", "Use"))), None);
        assert_eq!(assignments_of_a_table(&lines(&format!("{rows}\n  and more"))), None);
        assert_eq!(assignments_of_a_table(&lines("-----------------\nLid ::= NULL")), None);
    }

    /// spec 063 FR8: prose behind an assignment is not of it, and a constraint in the next lines is, though it reads like prose.
    #[test]
    fn a_constraint_goes_on_in_the_next_line() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let constraint = "Lid ::= INTEGER { flat(0), round(1) }\n  (CONSTRAINED BY\n  {-- a round one must fit the box, as the maker says --})\n  The numbers of a lid have the following meanings, as the maker says:";
        assert_eq!(without_prose(&lines(constraint), 0).len(), 3);
        let prose = "Lid ::= INTEGER { flat(0), round(1) }\n  The numbers of a lid have the following meanings, as the maker says:";
        assert_eq!(without_prose(&lines(prose), 0).len(), 1);
    }

    /// spec 063 FR8: a module that does not end stops the generator, and so does one that is said to be old and is not there.
    #[test]
    fn half_a_module_is_none() {
        assert!(of("rfc1", &TEXT.replace(" END\n", "\n"), Old::None).is_err());
        assert!(of("rfc1", TEXT, Old::Some(&["Box"])).is_err());
        assert!(of("rfc1", &TEXT.replace("Lid DEF", "Box-1 DEF"), Old::None).is_err());
    }
}
