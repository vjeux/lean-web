#![forbid(unsafe_code)]
//! The suites of C and C++ (spec 072 FR20).
//!
//! `c-cpp-tests <suite> …` runs a suite, as `cargo xtask conformance c-cpp/<suite>` calls it: `programs` has the programs of `tests/programs/`, and `examples` those that stand beside the sentences of a text. `c-cpp-tests write <folder>` writes each of them
//! into files of its own, for who wants to give them to a compiler.

mod examples;
mod programs;

use std::path::Path;
use std::process::ExitCode;

/// Every suite of this crate.
const SUITES: [&dyn conformance::Suite; 2] = [&programs::Programs, &examples::Examples];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let [first, folder] = &arguments[..] else { return conformance::main(&SUITES) };
    if first != "write" {
        return conformance::main(&SUITES);
    }
    match programs::write(Path::new("subprojects/c-cpp/tests/programs"), Path::new(folder)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}
