#![forbid(unsafe_code)]
//! The suites of Rust (spec 073 FR22).
//!
//! `rust-tests <suite> …` runs a suite, as `cargo xtask conformance rust/<suite>` calls it: `programs` has the programs of `tests/programs/`, `examples`
//! those that stand for the sentences of the Reference, and `source` has the library itself. `rust-tests add <text> <file>` puts programs in a shorter form behind those (`short`). `rust-tests rustc [<folder>]` asks the
//! compiler that `rust-toolchain.toml` pins about the same programs, and says where a line has something else for it.

mod examples;
mod programs;
mod rustc;
mod short;
mod source;

use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "add").is_some() {
        let words: Vec<String> = arguments.collect();
        let added = match &words[..] {
            [text, file] => short::add(Path::new("subprojects/rust/spec-data"), text, Path::new(file)),
            _ => Err(anyhow::anyhow!("rust-tests add <text> <file>")),
        };
        return added.map_or_else(
            |why| {
                eprintln!("{why:#}");
                ExitCode::from(2)
            },
            |()| ExitCode::SUCCESS,
        );
    }
    if arguments.next_if(|first| first == "rustc").is_none() {
        return conformance::examples::main(
            &[&examples::Examples, &programs::Programs, &source::Source],
            &|_| Ok(Box::new(examples::Rustc::new(Path::new("subprojects/rust/tests/macros"))?)),
        );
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
