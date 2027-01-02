#![forbid(unsafe_code)]
//! The cases of `tests/operations/`, which go through the operations of the texts about colors, drawings, filters, masks and geometry, held against what three browsers show for them (spec 023 FR14).
//!
//! `answers` reads and writes what the browsers show, `same` says when two answers are the same, and `suite` asks the Lean program `lean-web-operations`. `operations-tests answers <folder>` takes what the
//! page `tests/operations/page.html` has posted in each browser, `chromium.txt`, `firefox.txt` and `webkit.txt`, and writes the files of `tests/operations/answers/` anew.

mod answers;
mod examples;
mod layout;
mod pages;
mod same;
mod suite;

use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["answers", folder] => {
            match answers::write(Path::new(folder), &Path::new("tests").join(suite::ANSWERS)) {
                Ok(()) => ExitCode::SUCCESS,
                Err(why) => {
                    eprintln!("operations-tests: {why:#}");
                    ExitCode::FAILURE
                }
            }
        }
        ["ask-pages", ref directories @ ..] => match pages::ask(Path::new("tests"), directories) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("operations-tests: {why:#}");
                ExitCode::FAILURE
            }
        },
        ["ask-layout", input, ref directories @ ..] => {
            match layout::ask(Path::new("tests"), Path::new(input), directories) {
                Ok(()) => ExitCode::SUCCESS,
                Err(why) => {
                    eprintln!("operations-tests: {why:#}");
                    ExitCode::FAILURE
                }
            }
        }
        _ => conformance::examples::main(
            &[&suite::Operations, &pages::Pages, &layout::Layout, &examples::Examples],
            &|input| Ok(Box::new(examples::Asked::of(input)?)),
        ),
    }
}
