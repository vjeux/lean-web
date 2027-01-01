#![forbid(unsafe_code)]
//! `itu-tables`: the tables of the ITU's texts that only PDF needs, as Lean, from their pinned PDFs (spec 070 FR5; spec 003 FR8).
//!
//! - `gen` writes the modules, and `gen --check` compares them with the texts.
//! - `show <text>` prints the tables of a text as they are read, by their cells and lines, and `show <text> <section>` the lines of a section, for
//!   whoever has the text beside it.

mod examples;
mod fax;
mod jbig2;
mod jpeg2000;
mod jpeg2000_examples;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::document::Block;
use pdf_text::tables::{Cell, Table};
use pdf_text::{Document, Names, tables};
use versions::{DEFAULT_SET, Versions};

use crate::fax::{Fax, number};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/pdf/lean/Pdf/Itu/Gen";

/// Pages with a table that is no rows and columns. Those of T.800 are table B.3, an example of how packets are made with a frame around some of its cells, and flow charts
/// of annex J about how films are sent, which are none of a picture's.
const UNREAD: [(&str, usize, usize); 2] = [("t800", 78, 78), ("t800", 204, 220)];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("itu-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    match arguments {
        ["gen"] => {
            println!("{OUT}: {}", generated::write(Path::new(OUT), &made()?)?);
            Ok(true)
        }
        ["gen", "--check"] => generated::is_right(Path::new(OUT), &made()?),
        ["show", text] => {
            let text = Text::read(text)?;
            for (page, table) in &text.tables {
                println!("page {page}: {} rows, {} columns", table.rows, table.columns);
                // By these a reader finds it, for the words may stand in no source.
                let head: Vec<String> = table.row(0).map(Cell::text).collect();
                println!(
                    "  its first row {:#018x}, the first cell {:#018x}",
                    number(&head),
                    number(&head[..1.min(head.len())])
                );
                for cell in &table.cells {
                    let lines: Vec<String> =
                        cell.lines.iter().map(|line| line.text().trim().to_string()).collect();
                    println!(
                        "  {}.{} ({} by {}) {:#018x}",
                        cell.row,
                        cell.column,
                        cell.rows,
                        cell.columns,
                        number(&lines)
                    );
                    cell.lines.iter().for_each(|line| println!("    {}", line.text()));
                }
            }
            Ok(true)
        }
        ["show", text, section] => {
            Text::read(text)?.lines(section)?.iter().for_each(|line| println!("{line}"));
            Ok(true)
        }
        _ => bail!("the commands are `gen [--check]` and `show <text> [<section>]`"),
    }
}

/// The modules of all texts.
fn made() -> Result<generated::Files> {
    let (t4, t6) = (Text::read("t4")?, Text::read("t6")?);
    let read = |text: &Text| {
        Fax::read(&text.tables.iter().map(|(_, table)| table.clone()).collect::<Vec<_>>(), &fax::TITLES)
    };
    let of = |text: &Text, name: &str| read(text).with_context(|| format!("the tables of {name}"));
    let times = t4.behind("4.2.4", "i.e., ")?;
    let times = times.strip_suffix(" × (EOL + 1).").context("4.2.4 of T.4 says otherwise how a page ends")?;
    let lean = fax::module(
        &of(&t4, "T.4")?,
        &of(&t6, "T.6")?,
        &t4.behind("4.1.2", "Format: ")?,
        &t6.behind("2.4", "Format: ")?,
        times.parse()?,
    )?;
    let t88 = Text::read("t88")?;
    let tables: Vec<Table> = t88.tables.iter().map(|(_, table)| table.clone()).collect();
    let jbig2 = jbig2::module(&tables).context("the tables of T.88")?;
    let examples = examples::module(&tables, |section| t88.lines(section)).context("the examples of T.88")?;
    let t800 = Text::read("t800")?;
    let own: Vec<Table> = t800.tables.iter().map(|(_, table)| table.clone()).collect();
    let more: Vec<Table> = Text::read("t801")?.tables.into_iter().map(|(_, table)| table).collect();
    let jpeg2000 = jpeg2000::module(&own, &tables, &more, |section| t800.lines(section))
        .context("the tables of T.800 and T.801")?;
    let examples_of_t800 = jpeg2000_examples::module(&t800.tables, |section| t800.lines(section))
        .context("the examples of T.800")?;
    generated::files([
        ("Fax.lean".to_string(), lean),
        ("Jbig2.lean".to_string(), jbig2),
        ("Jbig2Examples.lean".to_string(), examples),
        ("Jpeg2000.lean".to_string(), jpeg2000),
        ("Jpeg2000Examples.lean".to_string(), examples_of_t800),
    ])
}

/// A text with its tables, each with its page, which are in none of its paragraphs.
struct Text {
    document: Document,
    tables: Vec<(usize, Table)>,
}

impl Text {
    /// The text by its name in `external.toml`, as the version set pins it.
    fn read(name: &str) -> Result<Text> {
        let versions = Versions::load(Path::new("."))?;
        let set = versions.set(DEFAULT_SET)?;
        let names = Names::read(
            &set.directory(pdf_text::names::GLYPHS)?,
            &set.directory(pdf_text::names::METRICS)?,
            &set.directory(pdf_text::names::ENCODINGS)?,
        )?;
        let directory = set.directory(name)?;
        let path = directory.join(format!("{name}.pdf"));
        let path = if path.is_file() { path } else { pdf_text::in_archives(name, &directory)? };
        let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        let mut tables = Vec::new();
        let is_unread = |page: usize| {
            UNREAD.iter().any(|(text, first, last)| *text == name && (*first..=*last).contains(&page))
        };
        let document = Document::read_without(bytes, &names, |page, shown| {
            match tables::take(shown) {
                Ok(found) => tables.extend(found.into_iter().map(|table| (page, table))),
                Err(_) if is_unread(page) => {}
                Err(why) => return Err(why),
            }
            Ok(())
        })?;
        Ok(Text { document, tables })
    }

    /// The lines of a section, one by one.
    pub fn lines(&self, section: &str) -> Result<Vec<String>> {
        let own = self.document.section(section).with_context(|| format!("no section {section}"))?;
        let text = own.blocks.iter().map(Block::text).collect::<Vec<_>>().join("\n");
        Ok(text.lines().map(|line| line.trim().to_string()).collect())
    }

    /// What stands behind some words in a section, up to the end of the line. Where they are there several times, it is the first one.
    fn behind(&self, section: &str, words: &str) -> Result<String> {
        let own = self.document.section(section).with_context(|| format!("no section {section}"))?;
        let text = own.blocks.iter().map(Block::text).collect::<Vec<_>>().join("\n");
        let found = text.lines().find_map(|line| line.split_once(words));
        let (_, rest) = found.with_context(|| format!("no `{words}` in {section}"))?;
        ensure!(!rest.trim().is_empty(), "nothing is behind `{words}` in {section}");
        Ok(rest.trim().to_string())
    }
}
