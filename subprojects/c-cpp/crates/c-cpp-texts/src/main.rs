//! The texts of C and C++ (spec 072 FR2, FR3): the final editions from their pages, with what the drafts next to them show. `cargo run -p c-cpp-texts -- <command>`, at the root of the
//! repository, where `<text>` is `iso9899` or `iso14882`:
//!
//! - `show <text> <clause> …`: these clauses as they are read, each block behind its place;
//! - `count <text>`: how many units there are of each form;
//! - `check <text>`: whether what was read is every word of its pages, in their order and each once;
//! - `differences <text>`: the file that lists where the edition has other words than the draft;
//! - `show-differences <text> [<clause> …]`: these words, of some clauses, or how often each change is there;
//! - `entries <share> [<list> …]`: the entries of Annex J whose paragraphs have less than that share of their words, with both;
//! - `gen [--check]`: both grammars and the lists of what the texts leave open, as Lean;
//! - `lines <text> <from> <to>`: the lines of some pages, for who looks at how one is laid out;
//! - `coverage`, `rules`, `sentences`, `list`, `marks`, `readings`, `sign`, `show-marks`: what every reader of texts is asked (`units::run`).
#![forbid(unsafe_code)]

mod both;
mod c;
mod check;
mod cites;
mod compare;
mod coverage;
mod differences;
mod draft;
mod edition;
mod entries;
mod headers;
#[cfg(test)]
mod joined;
mod lean;
mod page;
mod paired;
mod show;
mod tex;
mod text;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::{Names, names};
use versions::{DEFAULT_SET, Versions};

use crate::both::Joined;
use crate::edition::Edition;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("c-cpp-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// The names of both texts in `external.toml`.
const C: &str = "iso9899";
const CPP: &str = "iso14882";

/// Which paragraphs some entries of Annex J are about.
const ANNEX_J: &str = "subprojects/c-cpp/spec-data/iso9899/2024/annex-j.txt";

/// What makes the sentences of C true.
const MARKS_OF_C: &str = "subprojects/c-cpp/spec-data/iso9899/2024/marks.txt";

/// Where the generated Lean goes, from the root of the repository.
const LEAN_OF_C: &str = "subprojects/c-cpp/lean/IsoC/Gen";
const LEAN_OF_CPP: &str = "subprojects/c-cpp/lean/IsoCpp/Gen";

const OF_C: page::Layout = page::Layout {
    first: 15,
    last: 704,
    top: 60.0,
    bottom: 788.0,
    margins: [76.9, 86.4],
    has_numbers: false,
};
const OF_C_DRAFT: page::Layout =
    page::Layout { first: 14, last: 692, top: 60.0, bottom: 788.0, margins: [86.4, 76.9], has_numbers: true };
const OF_CPP: page::Layout =
    page::Layout { first: 15, last: 1955, top: 50.0, bottom: 805.0, margins: [64.0; 2], has_numbers: false };

/// Where the inputs are, by their names.
struct Inputs<F: Fn(&str) -> Result<PathBuf>> {
    of: F,
    names: Names,
}

/// A text with the clauses of its pages, as they were before anything was made of them.
struct Read {
    edition: Edition,
    joined: Joined,
    /// Where C++ calls something implementation-defined that its index has.
    defined: Vec<(String, u32)>,
}

impl<F: Fn(&str) -> Result<PathBuf>> Inputs<F> {
    fn new(of: F) -> Result<Inputs<F>> {
        let names = Names::read(&of(names::GLYPHS)?, &of(names::METRICS)?, &of(names::ENCODINGS)?)?;
        Ok(Inputs { of, names })
    }

    fn pages(&self, text: &str, layout: page::Layout) -> Result<Vec<page::Page>> {
        page::read(&(self.of)(text)?.join(format!("{text}.pdf")), &self.names, layout)
    }

    fn read(&self, text: &str) -> Result<Read> {
        match text {
            C => {
                let (of_draft, of_edition) = (self.pages("n3220", OF_C_DRAFT)?, self.pages(C, OF_C)?);
                let (draft, edition) = (c::read(&of_draft)?, c::read(&of_edition)?);
                let words = both::words_of_lines(draft.sections.iter().chain(&edition.sections));
                let knows = |word: &str| words.contains(&word.to_lowercase());
                let draft = c::structure(&draft, &of_draft, &knows).context("in n3220")?;
                let own = c::structure(&edition, &of_edition, &knows).context("in iso9899")?;
                Ok(Read { edition, joined: paired::join(draft, own)?, defined: vec![] })
            }
            CPP => {
                let draft = draft::read(&(self.of)("n4950")?.join("source"))?;
                let edition = edition::read(&self.pages(CPP, OF_CPP)?)?;
                let joined = both::join(&draft.text, &edition, &both::known(&draft.text))?;
                let label = |clause: usize| draft.text.clauses[clause].label.clone();
                let defined = draft.defined.iter().map(|own| (label(own.clause), own.paragraph)).collect();
                Ok(Read { edition, joined, defined })
            }
            _ => bail!("the texts are {C} and {CPP}"),
        }
    }
}

fn run(arguments: &[String]) -> Result<bool> {
    let all: Vec<&str> = arguments.iter().map(String::as_str).collect();
    let pinned = || -> Result<_> {
        let versions = Versions::load(Path::new("."))?;
        Inputs::new(move |name: &str| versions.set(DEFAULT_SET)?.directory(name))
    };
    match &all[..] {
        ["show", text, rest @ ..] if !all.contains(&"--input") => {
            for clause in &pinned()?.read(text)?.joined.text.clauses {
                if rest.contains(&clause.label.as_str()) {
                    println!("== {} [{}] {}", clause.number, clause.label, text::marked(&clause.title));
                    clause.blocks.iter().for_each(|block| print!("{}", show::block(block)));
                }
            }
        }
        ["count", text] => {
            let read = pinned()?.read(text)?;
            let text = &read.joined.text;
            for (name, is_informative) in [("what asks", false), ("annexes that only inform", true)] {
                println!("{name}:");
                for (form, count) in coverage::forms(text, |clause| clause.is_informative == is_informative) {
                    println!("{count:8} {form}");
                }
            }
        }
        ["check", text] => {
            let read = pinned()?.read(text)?;
            let wrong = check::read_back(&read.edition, &read.joined);
            wrong.iter().for_each(|line| println!("{line}"));
            println!("{} places are not read back", wrong.len());
            return Ok(wrong.is_empty());
        }
        ["differences", text] => print!("{}", differences::file(text, &pinned()?.read(text)?.joined)),
        ["show-differences", text, rest @ ..] => {
            let joined = pinned()?.read(text)?.joined;
            if rest.is_empty() {
                for ((old, new), count) in differences::by_words(&joined) {
                    println!("{count:6} {old:?} -> {new:?}");
                }
            }
            for own in joined.differences.iter().filter(|own| rest.contains(&own.label.as_str())) {
                println!("[{}] {} page {}: {:?} -> {:?}", own.label, own.place, own.page, own.old, own.new);
            }
        }
        ["cites", C, rest @ ..] => {
            // Without clauses, a mark for each sentence that our Lean cites by itself; with some, what of them has no mark, and what cites only the clause or the paragraph.
            let text = pinned()?.read(C)?.joined.text;
            let counted = coverage::counted(&text, C, "iso9899.pdf");
            let mut found = cites::read(
                &counted,
                &[Path::new("subprojects/c-cpp/lean/IsoC"), Path::new("subprojects/c-cpp/lean/Atomics")],
                "C23 ",
            )?;
            found.has(headers::places(&text), "IsoC.Headers.prototypes");
            found.has(coverage::productions(&text, "6."), "IsoC.Grammar.Rule.ways");
            found.unknown.iter().for_each(|line| eprintln!("{line}"));
            let names =
                |all: &std::collections::BTreeSet<String>| all.iter().cloned().collect::<Vec<_>>().join(", ");
            if rest.is_empty() {
                found.exact.iter().for_each(|(unit, all)| println!("{unit} {}", names(all)));
            }
            let marks = std::fs::read_to_string(MARKS_OF_C).unwrap_or_default();
            let by_hand: std::collections::BTreeSet<&str> =
                marks.lines().filter_map(|line| line.split_once(' ')).map(|(unit, _)| unit).collect();
            let (mut open, mut all) = (0, 0);
            for said in &counted.units {
                let name = &said.unit.unit;
                let is_asked = |clause: &&str| {
                    name.starts_with(clause)
                        && !name[clause.len()..].starts_with(|c: char| c.is_ascii_digit())
                };
                for (number, (_, words)) in said.passage.parts().into_iter().enumerate() {
                    let unit = format!("{name}/{}", number + 1);
                    all += 1;
                    if !found.exact.contains_key(&unit) && !by_hand.contains(unit.as_str()) {
                        open += 1;
                        if rest.iter().any(is_asked) {
                            let near = found.near.get(&unit).map(names).unwrap_or_default();
                            println!("{unit}\t{words}\t{near}");
                        }
                    }
                }
            }
            eprintln!(
                "{} of {all} sentences are cited by themselves, and {open} wait, for {} of which a comment names the clause or the paragraph",
                found.exact.len(),
                found.near.len()
            );
        }
        ["headers", C] => {
            for (place, words) in headers::others(&pinned()?.read(C)?.joined.text) {
                println!("{place}\t{words}");
            }
        }
        ["gen", rest @ ..] => {
            let is_check = rest == ["--check"];
            ensure!(is_check || rest.is_empty(), "`gen` has only the option `--check`");
            let inputs = pinned()?;
            let c = inputs.read(C)?.joined.text;
            let of_c = lean::of_c(&c, &entries::read(&c, &std::fs::read_to_string(ANNEX_J)?)?)?;
            let cpp = inputs.read(CPP)?;
            let of_cpp = lean::of_cpp(&cpp.joined.text, &cpp.defined)?;
            let mut is_right = true;
            for (directory, files) in [(LEAN_OF_C, of_c), (LEAN_OF_CPP, of_cpp)] {
                if is_check {
                    is_right &= generated::is_right(Path::new(directory), &files)?;
                } else {
                    println!("{directory}: {}", generated::write(Path::new(directory), &files)?);
                }
            }
            return Ok(is_right);
        }
        ["entries", most, rest @ ..] => {
            // Those of Annex J whose paragraph has less than so much of their words, with both.
            let most: f64 = most.parse()?;
            let text = pinned()?.read(C)?.joined.text;
            let given = std::fs::read_to_string(ANNEX_J)?;
            for entry in entries::read(&text, &given)? {
                let is_asked = rest.is_empty() || rest.contains(&entry.list.as_str());
                if is_asked && entry.places.iter().any(|(.., score)| *score < most) {
                    print!("{}", entries::show(&entry, &text));
                }
            }
        }
        ["lines", text, from, to] => {
            let layout = match *text {
                C => OF_C,
                CPP => OF_CPP,
                _ => OF_C_DRAFT,
            };
            let layout = page::Layout { first: from.parse()?, last: to.parse()?, ..layout };
            for page in &pinned()?.pages(text, layout)? {
                page.boxes.iter().for_each(|area| println!("{area:?}"));
                for line in &page.lines {
                    let (number, kind) = (line.number.unwrap_or(0), if line.is_footnote { 'f' } else { ' ' });
                    let words = text::marked(&line.pieces());
                    println!(
                        "{} {:6.1} {:6.1} {:4.1} {number:3}{kind} {words}",
                        line.page, line.base, line.indent, line.size
                    );
                }
            }
        }
        _ => {
            units::run("c-cpp-texts", arguments, |given, _| {
                let of = |name: &str| {
                    let found =
                        given.iter().find(|(own, _)| own == name).map(|(_, directory)| directory.clone());
                    found.with_context(|| format!("no `--input {name}=…`"))
                };
                let inputs = Inputs::new(of)?;
                let asked = [C, CPP].into_iter().filter(|text| given.iter().any(|(own, _)| own == text));
                asked
                    .map(|text| {
                        Ok(coverage::counted(&inputs.read(text)?.joined.text, text, &format!("{text}.pdf")))
                    })
                    .collect()
            })?;
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A text from the pinned inputs; none on a machine that has not got ISO's copy, where `gen` and `coverage` say so.
    fn read(text: &str) -> Option<Read> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let versions = Versions::load(&root).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        let needs = [text, "n3220", "n4950", names::GLYPHS, names::METRICS, names::ENCODINGS];
        if needs.iter().any(|name| set.if_there(name).unwrap().is_none()) {
            return None;
        }
        Some(Inputs::new(|name: &str| set.directory(name)).unwrap().read(text).unwrap())
    }

    /// spec 072 FR2: what was read of both editions is every word of their pages, in their order and each once.
    #[test]
    fn words_are_read_back() {
        for text in [C, CPP] {
            let Some(read) = read(text) else { continue };
            assert_eq!(check::read_back(&read.edition, &read.joined), Vec::<String>::new());
        }
    }

    /// spec 072 FR2: where an edition has other words than its draft is exactly what the file in the repository says.
    #[test]
    fn drafts_and_editions_agree() {
        for (text, file) in [
            (C, include_str!("../../../spec-data/iso9899/2024/differences.txt")),
            (CPP, include_str!("../../../spec-data/iso14882/2024/differences.txt")),
        ] {
            let Some(read) = read(text) else { continue };
            assert!(
                differences::file(text, &read.joined) == file,
                "`differences {text}` writes another file"
            );
        }
    }

    /// spec 072 FR5: each entry of C's Annex J leads to at least one paragraph, which is there and no part of an annex that only informs.
    #[test]
    fn every_entry_has_its_paragraph() {
        let Some(read) = read(C) else { return };
        let given = include_str!("../../../spec-data/iso9899/2024/annex-j.txt");
        let entries = entries::read(&read.joined.text, given).unwrap();
        let of = |list: &str| entries.iter().filter(|own| own.list.starts_with(list)).count();
        assert_eq!([of("J.1"), of("J.2"), of("J.3"), of("J.4")], [63, 221, 139, 15]);
        for entry in &entries {
            assert!(!entry.places.is_empty(), "{}/{} is about nothing", entry.list, entry.number);
            for (clause, paragraph, _) in &entry.places {
                let own = read.joined.text.clauses.iter().find(|own| own.number == *clause).unwrap();
                let is_there = own.blocks.iter().any(|block| block.paragraph == *paragraph);
                assert!(is_there && !own.is_informative, "{clause}p{paragraph}");
            }
        }
    }

    /// spec 072 FR3: how many units there are of each form in what asks for something.
    #[test]
    fn units_by_their_forms() {
        let expected: [(&str, [(&str, usize); 7]); 2] = [
            (
                C,
                [
                    ("paragraphs", 3698),
                    ("sentences", 7736),
                    ("a production", 189),
                    ("a declaration", 2094),
                    ("a row of a table", 411),
                    ("a formula", 15),
                    ("code", 331),
                ],
            ),
            (
                CPP,
                [
                    ("paragraphs", 14420),
                    ("sentences", 23184),
                    ("a production", 412),
                    ("a declaration", 6262),
                    ("a row of a table", 1501),
                    ("a formula", 51),
                    ("code", 1659),
                ],
            ),
        ];
        for (text, forms) in expected {
            let Some(read) = read(text) else { continue };
            let found = coverage::forms(&read.joined.text, |clause| !clause.is_informative);
            for (form, count) in forms {
                assert_eq!(found.get(form), Some(&count), "{form} in {text}");
            }
        }
    }
}
