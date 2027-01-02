#![forbid(unsafe_code)]
//! `unicode-tables gen [--check]`: the Unicode Character Database as Lean tables, every version that `external.toml` keeps
//! (spec 061 FR1, FR7; spec 003 FR8).

mod clusters;
mod data;
mod derive;
mod files;
mod lean;
mod names;
mod normalize;
mod root;
mod rules;
mod sequences;
mod terms;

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
            eprintln!("unicode-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Where the files go, from the root of the repository.
const DIRECTORY: &str = "subprojects/unicode/lean/Unicode/Gen";

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `unicode-tables gen [--check]`"),
    };
    let known = Versions::load(Path::new("."))?;
    // The annexes have the number of the standard's version.
    let annex = |name: &str, version: &str| {
        let path = known.fetched(name, version)?.join("spec.html");
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let mut versions = Vec::new();
    for (version, directory) in known.every("unicode")? {
        let files = files::Files::read(version, &directory)?;
        let read = || -> Result<data::Data> {
            let mut data = data::read(&files)?;
            data.conjuncts_begin_with_a_consonant =
                clusters::conjuncts_begin_with_a_consonant(&annex("uax29", version)?)?;
            data.lines = Some(rules::read(&annex("uax14", version)?).context("UAX #14")?);
            // What is derived has to be what the others make of it. That takes longer than all the rest.
            if is_check {
                derive::check(&data)?;
            }
            Ok(data)
        };
        versions.push(read().with_context(|| format!("Unicode {version}"))?);
    }
    let set = known.set(DEFAULT_SET)?;
    let roles = [
        ("reference", set.version("unicode")?, "The version that the default set has."),
        (
            "ofProfiles",
            set.version_of_profiles("unicode")?,
            "The version that the engines of the default set have.",
        ),
    ];
    let mut modules = lean::modules(&versions, &roles)?;
    // A root collation needs the default table of the version that it is made of, and the names of all scripts that the library has.
    let scripts = versions.iter().flat_map(|data| data.values.get("sc").into_iter().flatten());
    let scripts = scripts.map(|value| value.short.to_lowercase()).collect();
    let keys = versions.into_iter().map(|data| (data.version, data.keys)).collect();
    let mut roots = Vec::new();
    for (release, directory) in known.every("cldr")? {
        roots.push(
            root::Root::read(release, &directory, &keys, &scripts)
                .with_context(|| format!("the root collation of CLDR {release}"))?,
        );
    }
    let about = "Where each ideograph stands in the order by radical and stroke, from 1 on (UTS #35 Part 5, `FractionalUCA.txt`).";
    let lists: Vec<(String, &[u32])> =
        roots.iter().map(|root| (root::table_name(&root.release), &root.ideographs[..])).collect();
    modules.push(lean::places("Ideographs", about, &lists)?);
    let about = "What the root collations of Unicode's locale data have otherwise than the default table.";
    modules.push(lean::module(
        "Unicode.Collation",
        "Roots",
        &["Unicode.Collation.RootData", "Unicode.Gen.Ideographs"],
        about,
        &root::body(&roots)?,
    ));
    let modules = generated::files(modules)?;
    if is_check {
        return generated::is_right(Path::new(DIRECTORY), &modules);
    }
    println!("{DIRECTORY}: {}", generated::write(Path::new(DIRECTORY), &modules)?);
    Ok(true)
}
