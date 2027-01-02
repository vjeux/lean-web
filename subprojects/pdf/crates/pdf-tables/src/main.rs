#![forbid(unsafe_code)]
//! `pdf-tables`: the tables of ISO 32000-2 that say which entries a dictionary has, as Lean (spec 070 FR3; spec 003 FR8).
//!
//! - `gen` writes the modules from the text, `gen --check` compares them. Both print the numbers of what was read and of what was not.
//! - `read table 29` and `read 7.3.2` show a table with all that is read of it, and a clause with the numbers of its sentences, for whoever
//!   writes what they say; `read` lists the clauses, `read open 7.5` has the sentences of a clause, of those below it and of their tables that nobody
//!   accounts for, each with its place, and `read phrases` prints `phrases.txt` with the words that stand at its places. They print the text,
//!   which is for the eyes of whoever has it.
//! - `mark <file>` puts marks into `marks.txt`, those of a file with lines such as `7.5.4/3-9 Pdf.Foo`.
//! - `read waiting` says how many things of each clause wait for a second reader, `show iso32000-2 7.5` prints a clause and all below it with its Lean
//!   (`shown.rs`), and `sign iso32000-2 <lane> 7.5 --but <name> …` prints the file of the readings when a lane has read them (`marks.rs`). `cargo xtask
//!   coverage --show` and `--sign` ask for these two, as of any other text.
//! - `places <file>` takes such a list with words, changed by whoever has the text, and prints it with places, as `phrases.txt` has to be.
//! - `try <file> [<errata>]` shows every table of entries of another tagged PDF whose tables have this form, with what is said of its corrections
//!   in a file like `errata.txt`; one that has none needs none.
//! - `coverage --input iso32000-2=<directory> …` counts the units of the text (spec 004 FR25).
//! - `arlington <dir>` compares the tables of entries with the Arlington PDF Model (spec 070 FR21, DEC-4). Arlington is no source.

mod arlington;
mod constants;
mod coverage;
mod entries;
mod errata;
mod formulas;
mod grammars;
mod lean;
#[cfg(test)]
mod made;
mod marks;
mod phrases;
mod rows;
mod shown;
mod text;
mod words;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::{Names, Tagged};
use versions::{DEFAULT_SET, Versions};

use crate::entries::{Entry, Reference, below, entries, of_a_cell, said, sentences};
use crate::errata::Remarks;
use crate::grammars::Rule;
use crate::phrases::{Paragraphs, Phrases};
use crate::rows::{Form, Row};
use crate::text::{Cell, Section, Table, Whole};
use crate::words::{Word, number, print, words};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/pdf/lean/Pdf/Gen";

const PHRASES: &str = include_str!("phrases.txt");

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("pdf-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    match arguments {
        ["gen"] => write(&Text::read()?),
        ["gen", "--check"] => check(&Text::read()?),
        ["read"] => {
            for section in Text::read()?.whole.sections {
                println!("{} ({} paragraphs)", print(&words(&section.title)), section.paragraphs.len());
            }
            Ok(true)
        }
        ["read", "phrases"] => {
            print!("{}", phrases::plain(PHRASES, &paragraphs(&Text::read()?.whole))?);
            Ok(true)
        }
        ["read", "waiting"] => {
            marks::show_waiting(&Text::read()?)?;
            Ok(true)
        }
        [command @ ("show" | "sign"), coverage::TEXT, ..] => {
            let (text, others) = coverage::text_of(&arguments[2..])?;
            let others: Vec<&str> = others.iter().map(String::as_str).collect();
            match (*command, &others[..]) {
                ("sign", [lane, names @ ..]) => print!("{}", marks::sign(&text, lane, names)?),
                ("show", names) => print!("{}", shown::show(&text, names)?),
                _ => bail!("`sign iso32000-2 <lane> [<unit> …] [--but <unit> …]` says who has read them"),
            }
            Ok(true)
        }
        ["mark", file] => {
            let given = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
            println!("{} marks", marks::mark(&Text::read()?, &given)?);
            Ok(true)
        }
        ["read", clause] => {
            let text = Text::read()?;
            let mut sections = text.whole.sections.iter().filter(|section| section.clause == *clause);
            show_section(sections.next().with_context(|| format!("there is no clause {clause}"))?);
            sections.for_each(show_section);
            Ok(true)
        }
        ["read", "open", clause] => {
            coverage::show_open(&Text::read()?, clause)?;
            Ok(true)
        }
        ["read", "table", number] => {
            let text = Text::read()?;
            let table = text.whole.tables.iter().find(|table| table.number == *number);
            show(table.with_context(|| format!("there is no table {number}"))?, &text)?;
            Ok(true)
        }
        ["try", file, errata @ ..] => {
            let errata = match errata {
                [] => "[no structure]\n[other heads]\n[torn rows]\n[torn cells]\n[new paragraphs]\n[goes on]\n[corrections]\n[remarks]\n"
                    .to_string(),
                [errata] => std::fs::read_to_string(errata)?,
                _ => bail!("`try` takes a PDF and a file about its corrections"),
            };
            let own = Text::read()?;
            let versions = Versions::load(Path::new("."))?;
            let names = names(|input| versions.set(DEFAULT_SET)?.directory(input))?;
            let text = Text::of(std::fs::read(file)?, &names, &errata, |_| Ok(own.phrases))?;
            text.whole
                .tables
                .iter()
                .filter(|table| is_of_entries(table))
                .try_for_each(|table| show(table, &text))?;
            Ok(true)
        }
        ["coverage", rest @ ..] => {
            coverage::print_units(rest)?;
            Ok(true)
        }
        ["arlington", dir] => arlington::run(dir),
        ["places", list] => {
            let list = std::fs::read_to_string(list).with_context(|| format!("reading {list}"))?;
            // The places of the list in the repository can be of another text by now.
            let versions = Versions::load(Path::new("."))?;
            let text =
                Text::with(|input| versions.set(DEFAULT_SET)?.directory(input), |_| Phrases::read(&list))?;
            print!("{}", phrases::by_places(&list, &paragraphs(&text.whole))?);
            Ok(true)
        }
        _ => bail!(
            "the commands are `gen [--check]`, `read [<clause>]`, `read table <number>`, `read open <clause>`, `read phrases`, `places <file>`, \
             `try <file>`, `coverage` and `arlington <dir>`"
        ),
    }
}

/// The names of characters, with the directory of each input that has them.
fn names(directory: impl Fn(&str) -> Result<PathBuf>) -> Result<Names> {
    let [glyphs, metrics, encodings] =
        ["adobe-glyph-list", "adobe-core14-metrics", "encoding"].map(directory);
    Names::read(&glyphs?, &metrics?, &encodings?)
}

/// Whether a table looks like one of entries.
fn is_of_entries(table: &Table) -> bool {
    table.head.iter().take(2).map(Cell::text).eq(["Key", "Type"])
}

/// The paragraphs of all cells by their places: the table, the row, the cell and the paragraph, counted from 1. A cell with several is there as a
/// whole too, for what goes on from one to the next.
fn paragraphs(whole: &Whole) -> Paragraphs {
    let mut found = Paragraphs::new();
    for table in whole.tables.iter().filter(|table| !table.number.is_empty()) {
        for (row, cells) in (1..).zip(&table.rows) {
            for (cell, own) in (1..).zip(cells) {
                let all = of_a_cell(own);
                let place = format!("{}:{row}.{cell}", table.number);
                let whole = (all.len() > 1).then(|| (place.clone(), all.concat()));
                found.extend((1..).zip(all).map(|(at, words)| (format!("{place}.{at}"), words)));
                found.extend(whole);
            }
        }
    }
    found
}

/// The phrases of `phrases.txt`, whose words stand in this text.
fn listed(whole: &Whole) -> Result<Phrases> {
    Phrases::read(&phrases::plain(PHRASES, &paragraphs(whole))?)
}

/// What is read of the text.
struct Text {
    whole: Whole,
    remarks: Remarks,
    phrases: Phrases,
}

impl Text {
    /// The text as the version set pins it.
    fn read() -> Result<Text> {
        let versions = Versions::load(Path::new("."))?;
        let set = versions.set(DEFAULT_SET)?;
        Text::with(|input| set.directory(input), listed)
    }

    /// The text, with the directory of each input that it is read with, and with what gives the phrases for it.
    fn with(
        directory: impl Fn(&str) -> Result<PathBuf>,
        phrases: impl FnOnce(&Whole) -> Result<Phrases>,
    ) -> Result<Text> {
        let names = names(&directory)?;
        let path = directory(coverage::TEXT)?.join(coverage::FILE);
        let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        Text::of(bytes, &names, errata::ALL, phrases)
    }

    /// A text of this form, with what is said of its corrections.
    fn of(
        bytes: Vec<u8>,
        names: &Names,
        errata: &str,
        phrases: impl FnOnce(&Whole) -> Result<Phrases>,
    ) -> Result<Text> {
        let mut tagged = Tagged::read(bytes, names)?;
        ensure!(tagged.unknown.is_empty(), "nobody knows these characters: {:?}", tagged.unknown);
        let remarks = errata::apply(&mut tagged, errata)?;
        let whole = text::read(&tagged, &remarks)?;
        Ok(Text { phrases: phrases(&whole)?, whole, remarks })
    }

    /// The tables of entries: all that have a name, and these are all that look like one.
    fn of_entries(&self) -> Result<Vec<(&Table, Vec<Entry>)>> {
        if self.is_made_without_tables() {
            return Ok(Vec::new());
        }
        let names = lean::names()?;
        let mut found = Vec::new();
        for table in self.whole.tables.iter().filter(|table| !table.number.is_empty()) {
            let is_one = names.contains_key(table.number.as_str());
            ensure!(is_one || !is_of_entries(table), "names.txt has no name for the table {}", table.number);
            if is_one {
                found.push((table, entries(table, &self.phrases)?));
            }
        }
        ensure!(found.len() == names.len(), "names.txt has a table that the text has not");
        for (table, entries) in &found {
            let refers = entries.iter().flat_map(|entry| &entry.refers);
            let lost: Vec<_> = refers.filter(|reference| !self.has(reference)).collect();
            ensure!(lost.is_empty(), "table {} refers to what is not there: {lost:?}", table.number);
        }
        Ok(found)
    }

    /// Whether it is a small text of a test that has no tables, where the whole one has each of a list.
    fn is_made_without_tables(&self) -> bool {
        cfg!(test) && self.whole.tables.is_empty()
    }

    fn has(&self, reference: &Reference) -> bool {
        match reference {
            Reference::Table(number) => self.whole.tables.iter().any(|table| table.number == *number),
            Reference::Clause(number) => self.whole.sections.iter().any(|section| section.clause == *number),
        }
    }

    /// The other tables, by the lines of `rows.txt`, which has one for each: those that are read, with their rows.
    fn of_rows(&self) -> Result<Vec<(Form, Vec<Row>)>> {
        if self.is_made_without_tables() {
            return Ok(Vec::new());
        }
        let forms = rows::forms()?;
        let entries = lean::names()?;
        let named = |table: &&Table| !table.number.is_empty() && !entries.contains_key(table.number.as_str());
        for table in self.whole.tables.iter().filter(named) {
            let has_one = forms.iter().any(|form| form.number == table.number);
            ensure!(has_one, "rows.txt has no line for the table {}", table.number);
        }
        let mut found = Vec::new();
        for form in forms {
            let table = self.whole.tables.iter().filter(named).find(|table| table.number == form.number);
            let table =
                table.with_context(|| format!("rows.txt: there is no table {} for it", form.number))?;
            if form.row.is_some() {
                let rows = rows::rows(table, &form, &self.phrases)?;
                let refers = rows.iter().flat_map(|row| &row.refers);
                let lost: Vec<_> = refers.filter(|reference| !self.has(reference)).collect();
                ensure!(lost.is_empty(), "table {} refers to what is not there: {lost:?}", table.number);
                found.push((form, rows));
            }
        }
        Ok(found)
    }

    /// The modules, without the numbers of what is in them.
    fn made(&self) -> Result<generated::Files> {
        let rules: Vec<&Rule> = self.remarks.grammars.iter().map(|(_, rule)| rule).collect();
        let grammars = ("Grammars.lean".to_string(), grammars::lean(&rules)?);
        let constants = ("Constants.lean".to_string(), constants::lean(&self.whole)?);
        let lists = lean::lists(&self.of_rows()?);
        generated::files(
            lean::modules(&self.of_entries()?)?.into_iter().chain(lists).chain([grammars, constants]),
        )
    }

    /// The modules, and the numbers of what is in them.
    fn modules(&self) -> Result<generated::Files> {
        let found = self.of_entries()?;
        let lists = self.of_rows()?;
        let unused = self.phrases.unused();
        ensure!(unused.is_empty(), "phrases.txt has lines for what the text does not say: {unused:?}");
        let entries = || found.iter().flat_map(|(_, entries)| entries);
        let rows = || lists.iter().flat_map(|(_, rows)| rows);
        let below = found.iter().flat_map(|(table, _)| below(table));
        let of_entries: Vec<Vec<Word>> =
            entries().flat_map(|entry| entry.prose.clone()).chain(below).collect();
        let of_rows: Vec<Vec<Word>> = rows().flat_map(|row| row.prose.clone()).collect();
        let paragraphs = self.whole.sections.iter().flat_map(|section| &section.paragraphs);
        let prose: Vec<Vec<Word>> = paragraphs.map(|paragraph| words(&paragraph.letters)).collect();
        let of_clauses = prose.iter().flat_map(|words| sentences(words));
        have_own_numbers(of_entries.iter().chain(&of_rows).map(Vec::as_slice).chain(of_clauses))?;
        let asking = |all: &[Vec<Word>]| all.iter().filter(|one| coverage::binds(one).is_some()).count();
        println!(
            "pdf-tables: {} tables with {} entries, of which {} say what values there are and {} what holds without them; {} sentences \
             of theirs are to be read, {} of which ask for something, and there are {} notes",
            found.len(),
            entries().count(),
            entries().filter(|entry| !entry.values.is_empty()).count(),
            entries().filter(|entry| entry.default.is_some()).count(),
            of_entries.len(),
            asking(&of_entries),
            entries().map(|entry| entry.notes.len()).sum::<usize>(),
        );
        println!(
            "pdf-tables: {} other tables with {} rows; {} sentences are to be read, {} of which ask for something, and there are {} notes",
            lists.len(),
            rows().count(),
            of_rows.len(),
            asking(&of_rows),
            rows().map(|row| row.notes).sum::<usize>(),
        );
        self.made()
    }
}

/// Two sentences with one number would be one for whoever cites it.
fn have_own_numbers<'a>(all: impl Iterator<Item = &'a [Word]>) -> Result<()> {
    let mut known: BTreeMap<u32, String> = BTreeMap::new();
    for sentence in all {
        let own: Vec<&str> = sentence.iter().map(|word| word.text.as_str()).collect();
        let own = own.join(" ");
        let first = known.entry(number(sentence)).or_insert_with(|| own.clone());
        ensure!(*first == own, "two sentences have the number {}", said(sentence));
    }
    Ok(())
}

fn write(text: &Text) -> Result<bool> {
    println!("{OUT}: {}", generated::write(Path::new(OUT), &text.modules()?)?);
    Ok(true)
}

fn check(text: &Text) -> Result<bool> {
    generated::is_right(Path::new(OUT), &text.modules()?)
}

/// The sentences of a clause, each with its number.
fn show_section(section: &Section) {
    println!("{}", print(&words(&section.title)));
    for paragraph in &section.paragraphs {
        println!();
        for sentence in sentences(&words(&paragraph.letters)) {
            println!("{} {}", said(sentence), print(sentence));
        }
    }
}

/// A table, and beside each row what is read of it.
fn show(table: &Table, text: &Text) -> Result<()> {
    println!("Table {} ({}, page {}): {}", table.number, table.clause, table.page, table.caption);
    if !is_of_entries(table) && !lean::names()?.contains_key(table.number.as_str()) {
        for row in std::iter::once(&table.head).chain(&table.rows) {
            println!(
                "{}",
                row.iter().map(|cell| cell.text().replace('\n', " ¶ ")).collect::<Vec<_>>().join(" | ")
            );
        }
        return Ok(());
    }
    for entry in entries(table, &text.phrases)? {
        println!("\n{}: {}; {}", entry.key, entry.kinds, entry.needs.join(", "));
        if !entry.values.is_empty() {
            println!(
                "  {} {}",
                if entry.is_closed { "only" } else { "among others" },
                entry.values.join(", ")
            );
        }
        for (what, term) in [("elements", &entry.items), ("without it", &entry.default)] {
            if let Some(term) = term {
                println!("  {what}: {term}");
            }
        }
        for sentence in &entry.prose {
            println!("  {} {}", said(sentence), print(sentence));
        }
        for note in &entry.notes {
            println!("  · {}", print(note));
        }
    }
    for sentence in below(table) {
        println!("\n{} {}", said(&sentence), print(&sentence));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR3: two sentences with one number stop the reader. Of some 300,000 words there are two with one.
    #[test]
    fn two_sentences_with_one_number_are_refused() {
        let word = |i: u32| vec![Word { text: format!("a{i}"), ..Word::default() }];
        let mut known = BTreeMap::new();
        let twins = (0..1_000_000).find_map(|i| Some([known.insert(number(&word(i)), i)?, i]));
        let [one, other] = twins.expect("no two words have the same number").map(word);
        have_own_numbers([&one[..], &one[..]].into_iter()).unwrap();
        assert!(have_own_numbers([&one[..], &other[..]].into_iter()).is_err());
    }
}
