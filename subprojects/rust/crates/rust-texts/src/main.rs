#![forbid(unsafe_code)]
//! `rust-texts`: what the two texts of Rust say, the Reference and the FLS (spec 073 FR2).
//!
//! ```text
//! rust-texts gen [--check]
//! rust-texts counts
//! rust-texts propose [<directory of the Lean> …]
//! rust-texts coverage --input rust-reference=<directory> --input fls=<directory>
//! ```
//!
//! Every command reads the pinned texts whole, page by page, and prints each page back: what isn't the same again, byte by byte, or has a form that
//! nobody knows, stops it. `propose` says which definition of the Lean says which part of them that has no mark yet. `gen` writes what the texts give formally as Lean: both grammars and what they leave open. `counts` says how much
//! there is of each form. All else is what every reader of texts is asked (`units::run`): `coverage`, `sentences`, `list`, `marks`, `sign`, `show`.
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod counts;
mod fls;
mod grammar;
mod inline;
mod lean;
mod markdown;
mod notation;
mod open;
mod pairs;
mod phrases;
mod propose;
mod reference;
mod rst;
mod syntax;
mod text;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use units::{Counted, Inputs};
use versions::{DEFAULT_SET, Versions};

use open::Names;
use text::Text;

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/rust/lean/Rust/Gen";

/// What we say of each text, by its name and version.
const DATA: &str = "subprojects/rust/spec-data";

/// Where what nobody has decided has its rows.
const POINTS: &str = "docs/open-points.md";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("rust-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words[..] {
        ["gen"] => return write(false),
        ["gen", "--check"] => return write(true),
        ["pairs", ref pages @ ..] => {
            let versions = Versions::load(Path::new("."))?;
            let set = versions.set(DEFAULT_SET)?;
            let of = |name: &str| read(name, &set.directory(name)?);
            let left_out = ["background.", "changelog.", "dev-guide.", "licenses.", "undefined-behavior."];
            let is_asked = |name: &str| match pages {
                [] => !left_out.iter().any(|page| name.starts_with(page)),
                _ => pages.iter().any(|page| name.starts_with(&format!("{page}."))),
            };
            let all = pairs::pairs(&of(reference::NAME)?, &of(fls::NAME)?, is_asked);
            if !pages.is_empty() {
                all.iter().for_each(|pair| {
                    println!(
                        "{:.2} {}: {}\n     {}: {}",
                        pair.share, pair.own.0, pair.own.1, pair.other.0, pair.other.1
                    )
                });
            }
            for least in [1.0, 0.8, 0.6, 0.5, 0.4, 0.3] {
                println!(
                    "{:>6} of {} sentences share {least} of their words with one of the Reference",
                    all.iter().filter(|pair| pair.share >= least).count(),
                    all.len()
                );
            }
        }
        ["propose", ref directories @ ..] => {
            let versions = Versions::load(Path::new("."))?;
            let set = versions.set(DEFAULT_SET)?;
            let (mut texts, mut files) = (Vec::new(), Vec::new());
            for name in [reference::NAME, fls::NAME] {
                texts.push(read(name, &set.directory(name)?)?);
                files.push(Path::new(DATA).join(name).join(set.version(name)?).join("marks.txt"));
            }
            let parts = propose::Parts::of(&texts.iter().collect::<Vec<_>>());
            let marked = propose::marked(&files.iter().map(|file| file.as_path()).collect::<Vec<_>>())?;
            let lean = Path::new(OUT).with_file_name("");
            let (proposed, others) =
                propose::propose(&parts, &propose::modules(&lean, directories)?, &marked);
            print!("{proposed}# the other parts of these rules\n{others}");
        }
        ["counts"] => {
            let versions = Versions::load(Path::new("."))?;
            let set = versions.set(DEFAULT_SET)?;
            for name in [reference::NAME, fls::NAME] {
                println!("{}", counts::show(&read(name, &set.directory(name)?)?));
            }
        }
        _ => units::run(env!("CARGO_PKG_NAME"), arguments, |inputs, _| counted(inputs))?,
    }
    Ok(true)
}

fn read(name: &str, directory: &Path) -> Result<Text> {
    match name {
        reference::NAME => reference::read(directory),
        fls::NAME => fls::read(directory),
        _ => bail!("no text is called {name}"),
    }
    .with_context(|| format!("reading {name}"))
}

/// The units of the texts that somebody asks for.
fn counted(inputs: &Inputs) -> Result<Vec<Counted>> {
    let all =
        processors::in_parallel(inputs, |(name, directory)| read(name, directory).map(|text| text.counted()));
    Ok(all.into_iter().collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
}

/// Write the modules, or hold those that are there to what would be written.
fn write(is_check: bool) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let mut names = Names::default();
    let mut texts = Vec::new();
    for name in [reference::NAME, fls::NAME] {
        let text = read(name, &set.directory(name)?)?;
        let file = Path::new(DATA).join(name).join(set.version(name)?).join(open::FILE);
        let said = std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
        names.add(&text, &said)?;
        println!(
            "{name}: {} units and {} productions, each page printed back as it is",
            text.units.len(),
            text.productions.len()
        );
        texts.push(text);
    }
    names.check()?;
    let files = lean::modules(&texts[0], &texts[1], &names)?;
    if is_check {
        names.have_rows(&std::fs::read_to_string(POINTS).with_context(|| format!("reading {POINTS}"))?)?;
        return generated::is_right(Path::new(OUT), &files);
    }
    println!("{}", generated::write(Path::new(OUT), &files)?);
    Ok(true)
}
