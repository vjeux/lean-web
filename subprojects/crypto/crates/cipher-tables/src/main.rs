#![forbid(unsafe_code)]
//! `cipher-tables`: the tables of block ciphers and hash functions as Lean, from the texts that print them (spec 063 FR1, FR19; spec 003 FR8). They are some 3,000 numbers, and not all of these texts may be in the
//! repository (spec 003 FR14).
//!
//! - `gen` writes the modules, and `gen --check` compares them.
//! - `list` names the tables with their sections.
//!
//! What a text defines a second time, by a formula or by another table, tests of Lean hold to what stands here (`Crypto.Test.Tables`).

mod tables;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use pdf_text::{Document, Names};
use versions::{DEFAULT_SET, VersionSet, Versions};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/crypto/lean/Crypto/Cipher/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("cipher-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let modules = tables::read(&versions.set(DEFAULT_SET)?)?;
    let files = generated::files(modules.iter().map(|own| (format!("{}.lean", own.name), own.lean())))?;
    match arguments {
        ["gen"] => {
            println!("{OUT}: {}", generated::write(Path::new(OUT), &files)?);
            Ok(true)
        }
        ["gen", "--check"] => generated::is_right(Path::new(OUT), &files),
        ["list"] => {
            for (own, table) in
                modules.iter().flat_map(|own| own.tables.iter().map(move |table| (own, table)))
            {
                println!("{}, {}: {}, {} numbers", own.cited, table.section, table.name, table.numbers.len());
            }
            Ok(true)
        }
        _ => bail!("the commands are `cipher-tables gen [--check]` and `cipher-tables list`"),
    }
}

/// The one file of a text in PDF.
pub fn document(set: &VersionSet, name: &str) -> Result<Document> {
    let names = Names::read(
        &set.directory("adobe-glyph-list")?,
        &set.directory("adobe-core14-metrics")?,
        &set.directory("encoding")?,
    )?;
    let path = set.directory(name)?.join(format!("{name}.pdf"));
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    Document::read(bytes, &names).with_context(|| format!("in {}", path.display()))
}
