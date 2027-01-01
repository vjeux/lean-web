#![forbid(unsafe_code)]
//! Unicode's locale data, for Intl (spec 017 FR3): `cldr gen [--check]` writes the grammars of UTS #35, ISO 4217's list of currencies and the locales that ICU takes as Lean, `cldr data <version> <file>` the locale data of a version as
//! a file that a run of Lean reads, and `cldr coverage --input zic=<directory> --input iso-4217=<directory>` counts the sentences of two manuals of the time zone database's code and that list (`units::run`). The
//! crate `tzdb` writes the lines of that database.

mod ebnf;
mod grammar;
mod html;
mod manual;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use cldr::{currencies, data, icu};
use versions::Versions;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("cldr: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Where the Lean files go, from the root of the repository.
const DIRECTORY: &str = "lean/Intl/Data/Gen";

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        ["data", version, to] => return write_data(version, Path::new(to)),
        ["coverage" | "rules" | "sentences" | "left-out" | "list" | "marks" | "sign" | "show", ..] => {
            units::run("cldr", arguments, |inputs, tree| {
                let (lists, manuals): (Vec<_>, Vec<_>) =
                    inputs.iter().cloned().partition(|(name, _)| name == currencies::INPUT);
                let mut counted = manual::coverage(&manuals, tree)?;
                for (_, directory) in lists {
                    counted.extend(currencies::coverage(&directory)?);
                }
                Ok(counted)
            })?;
            return Ok(true);
        }
        _ => bail!(
            "the commands are `cldr gen [--check]`, `cldr data <version> <file>` and those of every reader of a text"
        ),
    };
    let known = Versions::load(Path::new("."))?;
    let latest = known.set(versions::DEFAULT_SET)?;
    let properties = grammar::Properties::of(&latest.directory("unicode")?, latest.version("unicode")?)?;
    let mut modules: Vec<(String, String)> = Vec::new();
    // What is made of both is committed: who goes on without one would take that away.
    for text in [latest.version("uts35")?, latest.version_of_profiles("uts35")?] {
        let directory = known.fetched("uts35", text)?;
        let corrections = Path::new("spec-data/uts35").join(text).join("grammars.txt");
        let parts =
            grammar::read(&directory, &corrections).with_context(|| format!("UTS #35 for version {text}"))?;
        let name = format!("Syntax/{}.lean", grammar::namespace(text));
        modules.push((name, grammar::module(text, &parts, &properties)?));
    }
    let published = latest.version(currencies::INPUT)?;
    let digits = currencies::read(&latest.directory(currencies::INPUT)?, published)?;
    modules.push(("Currencies.lean".to_string(), currencies::module(published, &digits)));
    // The engines have an older release than the newest one, which goes with the newest data.
    let releases = [latest.version_of_profiles(icu::INPUT)?, latest.version(icu::INPUT)?];
    let taken = releases.map(|version| Ok((version, icu::read(&known.fetched(icu::INPUT, version)?)?)));
    let taken = taken.into_iter().collect::<Result<Vec<_>>>()?;
    modules.push(("Icu.lean".to_string(), icu::module(&taken)));
    let (files, directory) = (generated::files(modules)?, Path::new(DIRECTORY));
    if is_check {
        return generated::is_right(directory, &files);
    }
    println!("Intl's grammars, currencies and locales: {}", generated::write(directory, &files)?);
    Ok(true)
}

/// The locale data of a version as one file.
fn write_data(version: &str, to: &Path) -> Result<bool> {
    let known = Versions::load(Path::new("."))?;
    let versions = known.every("cldr")?;
    let (_, directory) = versions
        .iter()
        .find(|(known, _)| *known == version)
        .with_context(|| format!("no version {version}"))?;
    let files = data::read(directory).with_context(|| format!("version {version}"))?;
    let text = data::write(version, &files)?;
    std::fs::write(to, &text).with_context(|| format!("writing {}", to.display()))?;
    println!("{}: {} files, {} bytes", to.display(), files.len(), text.len());
    Ok(true)
}
