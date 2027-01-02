#![forbid(unsafe_code)]
//! The suites of fonts (spec 064 FR9, FR23): `cargo xtask conformance fonts/<suite>`. And `coverage`, which counts the
//! units of the OpenType specification for `cargo xtask coverage` (spec 004 FR25), with `show` and `sign` for a second agent.
//!
//! ```text
//! fonts-check coverage --input opentype=<directory> [--sentences]
//! fonts-check units [<page or unit> …]
//! fonts-check mark <file>
//! fonts-check shape [--all] [--harfbuzz] [--standard] [--lines] [<beginning of a test's name> …]
//! fonts-check compare <comparison> …
//! ```
//!
//! `units` prints what units say for people, with what ties them to the library, and `mark` puts marks into `marks.txt` (`marks.rs`). `shape` prints tests of `fonts/shaping` with what the library makes of them,
//! with `--harfbuzz` what HarfBuzz itself does and with `--standard` what the texts say; with `--lines` its tests come from the input.

mod bitmaps;
mod charstrings;
mod colors;
mod corpus;
mod coverage;
mod engines;
mod examples;
mod hinting;
mod ift;
mod layouts;
mod made;
mod marks;
mod mathematics;
mod outlines;
mod programs;
mod rows;
mod sentences;
mod shaping;
mod structures;
mod tables;
mod texts;
mod woff;
mod written;

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let ran = match arguments.split_first().map(|(first, rest)| (first.as_str(), rest)) {
        Some(("coverage", rest)) => coverage::print(rest),
        Some(("show" | "sign", _)) => coverage::print(&arguments),
        Some(("units", names)) => coverage::show(names),
        Some(("mark", [file])) => coverage::mark(file),
        Some(("written", rest)) => return written::main(rest),
        Some(("shape", rest)) => shaping::show(rest),
        Some(("compare", rest)) => return compare(rest),
        _ => return suites(),
    };
    match ran {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("fonts-check: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// A comparison, as `cargo xtask differential fonts/<name>` calls it.
fn compare(arguments: &[String]) -> ExitCode {
    match arguments.split_first().map(|(name, rest)| (name.as_str(), rest)) {
        Some(("ift", rest)) => ift::main(rest.iter().cloned()),
        Some(("bitmaps", rest)) => bitmaps::main(rest),
        Some(("mathematics", rest)) => mathematics::main(rest),
        Some(("colors", rest)) => colors::main(rest),
        Some(("outlines", rest)) => outlines::main(rest),
        Some(("hinting", rest)) => hinting::main(rest),
        Some(("rows", rest)) => rows::main(rest),
        Some(("sentences", rest)) => sentences::main(rest),
        Some(("texts", rest)) => texts::main(rest),
        other => {
            eprintln!(
                "no comparison `{}`: there are `ift`, `bitmaps`, `mathematics`, `colors`, `outlines`, `hinting`, `rows`, `sentences` and `texts`",
                other.map_or("", |(name, _)| name)
            );
            ExitCode::from(2)
        }
    }
}

fn suites() -> ExitCode {
    conformance::main(&[
        &examples::Examples,
        &structures::Structures,
        &structures::Values,
        &tables::Tables,
        &shaping::Shaping,
        &woff::ONE,
        &woff::TWO,
        &ift::Ift,
        &rows::Rows,
        &sentences::Sentences,
    ])
}
