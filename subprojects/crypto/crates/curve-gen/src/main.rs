#![forbid(unsafe_code)]
//! `curve-gen`: the parameters of elliptic curves, and of groups modulo a prime, as Lean, from the texts that print them (spec 063 FR19; spec 003 FR8). Hundreds of numbers of up to 175 digits are nothing
//! to copy by hand, and some of these texts may not be in the repository (spec 003 FR14).
//!
//! - `gen` writes the modules, and `gen --check` compares them.
//! - `list` names the curves with their sections.
//!
//! Many numbers stand twice in a text, in decimal digits and in hexadecimal ones or as a sum of powers of 2. Both go to Lean, where a test holds them to each other.

mod groups;
mod lean;
mod openssl;
mod texts;
mod values;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use pdf_text::{Document, Names};
use versions::{DEFAULT_SET, VersionSet, Versions};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/crypto/lean/Crypto/Curve/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("curve-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    match arguments {
        ["gen"] => {
            let files = files(&set)?;
            println!("{OUT}: {}", generated::write(Path::new(OUT), &files)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let files = files(&set)?;
            generated::is_right(Path::new(OUT), &files)
        }
        ["list"] => {
            for text in texts::read(&set)? {
                for own in &text.curves {
                    println!("{}, {}: {}", text.cited, own.section, own.name);
                }
            }
            for own in openssl::curves(&set)? {
                println!("OpenSSL: {}", own.name);
            }
            for own in groups::read(&set)? {
                println!("{}, {}: {}", own.cited, own.section, own.name);
            }
            Ok(true)
        }
        _ => bail!("the commands are `curve-gen gen [--check]` and `curve-gen list`"),
    }
}

/// Every module.
fn files(set: &VersionSet) -> Result<generated::Files> {
    let mut files = lean::files(&texts::read(set)?, &openssl::curves(set)?)?;
    files.push(("Groups.lean".to_string(), groups::lean(&groups::read(set)?)));
    generated::files(files)
}

/// A file of a text.
pub fn document(set: &VersionSet, name: &str, file: &str) -> Result<Document> {
    let names = Names::read(
        &set.directory("adobe-glyph-list")?,
        &set.directory("adobe-core14-metrics")?,
        &set.directory("encoding")?,
    )?;
    let path = set.directory(name)?.join(format!("{file}.pdf"));
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    Document::read(bytes, &names).with_context(|| format!("in {}", path.display()))
}
