#![forbid(unsafe_code)]
//! `asn1-gen`: ASN.1 as Lean, from the texts that define it (spec 063 FR8; spec 003 FR8). The words of these texts may not be in the repository
//! (spec 003 FR14), so what is written has what they define and not how they say it: productions, items, names and numbers. The modules that RFCs
//! print come with them, as they are printed.
//!
//! - `gen` writes the modules, and `gen --check` compares them and holds the texts to themselves: each production has to print its lines back, and to be
//!   the same in the clause that defines it and in the annex that lists all of them.
//! - `read <text>` prints the productions as they are read, and `modules` names the modules of the RFCs.

pub mod lean;
pub mod modules;
pub mod productions;
pub mod tables;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use pdf_text::{Document, Names};
use versions::{DEFAULT_SET, Versions};

use crate::modules::{Piece, Place, Printed};
use crate::productions::{Grammar, grammar};

/// Where the modules go, from the root of the repository.
pub const OUT: &str = "subprojects/crypto/lean/Crypto/Gen";

/// The texts that define the notation, each with the annex that lists its productions.
pub const TEXTS: [(&str, &str); 4] = [("x680", "L"), ("x681", "F"), ("x682", "B"), ("x683", "B")];

/// How the annexes list some productions otherwise than the clauses that define them, as they are printed here. Another one is a mistake in what was read.
pub const OTHER: [&str; 3] = [
    "EmptyElementInteger: the annex begins with `|`",
    "EncodingControlSections: the annex does not have it",
    "EncodingControlSection: the annex does not have it",
];

/// The texts that have tables or pieces of ASN.1.
const SOURCES: [&str; 5] = ["x680", "x681", "x682", "x683", "x690"];

/// The modules: the productions of each text, the tables, and what the texts write in ASN.1.
pub fn files(grammars: &[(&'static str, Grammar)]) -> Result<generated::Files> {
    let documents: BTreeMap<&str, Document> =
        SOURCES.iter().map(|name| Ok((*name, document(name)?))).collect::<Result<_>>()?;
    let mut tables = Vec::new();
    for (name, document) in &documents {
        tables.extend(tables::tables(name, document)?);
    }
    let read = |piece: &'static tables::Piece| Ok((piece, piece.read(&documents[piece.text])?));
    let pieces = tables::PIECES.iter().map(read).collect::<Result<Vec<_>>>()?;
    let words = tables::words_that_begin(&documents["x681"])?;
    let rules = tables::encoding_rules(&documents["x690"])?;
    let (modules, printed) = printed()?;
    generated::files(lean::files(grammars, &tables, &pieces, &words, &rules, &modules, &printed)?)
}

/// The modules that the texts print, and the pieces beside them, of the versions that the set has, at the root of the repository.
pub fn printed() -> Result<(Vec<Printed>, Vec<Piece>)> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let directory = |name: &str| set.directory(name);
    let place = Place { root: Path::new("."), directory: &directory };
    read_printed(&place, &pages(&place)?)
}

/// The texts on pages that have modules, or pieces beside them, by their names and the names of their files. Reading them takes the most time of all, so that they are read once, side by side.
pub type Pages = BTreeMap<(&'static str, &'static str), Document>;

pub fn pages(place: &Place) -> Result<Pages> {
    let names = names_of(place)?;
    let of_modules = modules::DIRECTORIES.iter().map(|(name, _)| (*name, *name));
    let of_pieces = modules::PAGES.iter().map(|(name, file, _)| (*name, *file));
    let all: BTreeSet<(&str, &str)> = of_modules.chain(of_pieces).collect();
    let all =
        all.into_iter().map(|own| Ok((own, path_of(place, own.0, own.1)?))).collect::<Result<Vec<_>>>()?;
    let read = processors::in_parallel(&all, |(own, path)| Ok((*own, read_file(path, &names)?)));
    read.into_iter().collect()
}

/// The same of texts that are somewhere else, whose pages are read.
pub fn read_printed(place: &Place, pages: &Pages) -> Result<(Vec<Printed>, Vec<Piece>)> {
    let (mut modules, mut pieces) = modules::modules(place)?;
    let (on_pages, beside) = modules::on_pages(place, pages)?;
    modules.extend(on_pages);
    pieces.extend(beside);
    Ok((modules, pieces))
}

/// The sections of which the generator's own list of what counts says something else than `spec-data/scope.txt`.
pub fn sections_that_differ(place: &Place, pages: &Pages) -> Result<Vec<String>> {
    modules::sections_that_differ(place, pages)
}

/// The names of characters that the reader of pages needs.
fn names_of(place: &Place) -> Result<Names> {
    let of = |name: &str| (place.directory)(name);
    Names::read(&of("adobe-glyph-list")?, &of("adobe-core14-metrics")?, &of("encoding")?)
}

fn path_of(place: &Place, name: &str, file: &str) -> Result<PathBuf> {
    Ok((place.directory)(name)?.join(format!("{file}.pdf")))
}

fn read_file(path: &Path, names: &Names) -> Result<Document> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    Document::read(bytes, names).with_context(|| format!("in {}", path.display()))
}

/// A text by its name.
pub fn document(name: &str) -> Result<Document> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let directory = |name: &str| set.directory(name);
    let place = Place { root: Path::new("."), directory: &directory };
    read_file(&path_of(&place, name, name)?, &names_of(&place)?)
}

/// The productions of a text.
pub fn one(name: &str) -> Result<Grammar> {
    let (text, annex) = TEXTS
        .iter()
        .find(|(text, _)| *text == name)
        .with_context(|| format!("`{name}` is none of the texts"))?;
    grammar(&document(text)?, annex).with_context(|| format!("in {text}"))
}

/// The productions of all of them.
pub fn grammars() -> Result<Vec<(&'static str, Grammar)>> {
    let own: Vec<Result<(&str, Grammar)>> = std::thread::scope(|scope| {
        let all: Vec<_> =
            TEXTS.iter().map(|(text, _)| scope.spawn(move || Ok((*text, one(text)?)))).collect();
        all.into_iter().map(|own| own.join().expect("no thread panicked")).collect()
    });
    let own = own.into_iter().collect::<Result<Vec<_>>>()?;
    let mut names = std::collections::BTreeSet::new();
    for production in own.iter().flat_map(|(_, own)| &own.productions) {
        ensure!(names.insert(&production.name), "two productions are called `{}`", production.name);
    }
    drop(names);
    Ok(own)
}
