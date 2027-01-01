#![forbid(unsafe_code)]
//! The IANA time zone database, as its files are published (spec 017 FR3): `tzdb gen [--check]` writes the lines of its source files as Lean, and
//! `tzdb coverage --input tzdb=<directory>` prints what these files and the page about them say, as units (`units::run`, spec 004 FR25).

mod icu;
mod text;
mod zones;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use versions::{DEFAULT_SET, Versions};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("tzdb: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Where the Lean files go, from the root of the repository.
const DIRECTORY: &str = "lean/Intl/Zones/Gen";

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        [_, ..] if arguments[0] != "gen" => {
            units::run("tzdb", arguments, |inputs, _| text::read(inputs))?;
            return Ok(true);
        }
        _ => bail!("the commands are `tzdb gen [--check]` and those of every reader of a text"),
    };
    let mut modules = Vec::new();
    // The newest one, and what each engine brings: `cargo xtask fetch` has them all.
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let mut all = vec![(set.version("tzdb")?, set.directory("tzdb")?)];
    for version in set.versions_of_profiles("tzdb")? {
        if all.iter().all(|(other, _)| *other != version) {
            all.push((version, versions.fetched("tzdb", version)?));
        }
    }
    for (version, directory) in all {
        let lean =
            zones::module(version, &directory).with_context(|| format!("the time zones of {version}"))?;
        modules.push((format!("V{version}.lean"), lean));
    }
    // What the two engines have that go by it.
    let icu = set.version_of_profiles("icu")?;
    modules.push(("Icu.lean".to_string(), zones::icu(icu, &versions.fetched("icu", icu)?)?));
    for version in set.versions_of_profiles("tzdb")? {
        let lean = icu::module(version, &set.directory("icu-data")?)
            .with_context(|| format!("what ICU says of the time zones of {version}"))?;
        modules.push((format!("Icu{version}.lean"), lean));
    }
    let (files, directory) = (generated::files(modules)?, Path::new(DIRECTORY));
    if is_check {
        return generated::is_right(directory, &files);
    }
    println!("the time zone database: {}", generated::write(directory, &files)?);
    Ok(true)
}
