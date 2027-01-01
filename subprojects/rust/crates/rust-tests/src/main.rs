#![forbid(unsafe_code)]
//! The suites of Rust (spec 073 FR22).
//!
//! `rust-tests <suite> …` runs a suite, as `cargo xtask conformance rust/<suite>` calls it: `programs` has the programs of `tests/programs/`, and `source` has the library itself. `rust-tests rustc [<folder>]` asks the
//! compiler that `rust-toolchain.toml` pins about the same programs, and says where a line has something else for it.

mod programs;
mod rustc;
mod source;

use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "rustc").is_none() {
        return conformance::main(&[&programs::Programs, &source::Source]);
    }
    let folder = arguments.next().unwrap_or_else(|| "subprojects/rust/tests/programs".to_string());
    match rustc::check(Path::new(&folder)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}
