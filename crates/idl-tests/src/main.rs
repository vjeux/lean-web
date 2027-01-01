#![forbid(unsafe_code)]
//! What Web IDL makes for the interfaces that the web's texts declare, held against what three browsers have (spec 020 FR2).
//!
//! `answers` reads and writes what the browsers say, and `suite` asks the Lean program `lean-web-idl` the same. `idl-tests answers <folder>` takes what the page `tests/idl/index.html` has posted in each
//! browser, `chromium.json`, `firefox.json` and `webkit.json`, and writes the files of `tests/idl/` anew.
//!
//! `trees` asks the same program for the trees that HTML's parser makes of WPT's files (spec 020 FR4).

mod answers;
mod suite;
mod trees;

use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["answers", folder] => match answers::write(Path::new(folder), Path::new("tests/idl")) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("idl-tests: {why:#}");
                ExitCode::FAILURE
            }
        },
        _ => conformance::main(&[&suite::Idl, &trees::Trees]),
    }
}
