#![forbid(unsafe_code)]
//! `compression-source`: which functions in the sources of the browsers' encoders do what no standard says (spec 062 FR17, spec 006 DEC-22), counted for `cargo xtask coverage` (spec 004 FR25).
//!
//! What a compressor chooses is in no RFC: how it looks for strings to copy, where a block ends and which codes it has. There the source of the encoder that a browser has is the text. What of it a browser comes to
//! the pinned compilers say, which give every function with its file, its line and what it calls (`compile`, `graph`), from the calls that the browser makes (`texts`); the text of each is that of the source
//! without its comments (`scan`). Of a decoder only the functions count that do something which its standard doesn't say.
//!
//! The commands are those of every reader (`units::run`), with `--input <text>=<directory>` for each source and `--input zig=<directory>` for clang.

mod compile;
mod graph;
mod macros;
mod scan;
mod texts;
mod units_of;

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match units::run(env!("CARGO_PKG_NAME"), &arguments, |inputs, _| units_of::read(inputs)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("compression-source: {why:#}");
            ExitCode::from(2)
        }
    }
}
