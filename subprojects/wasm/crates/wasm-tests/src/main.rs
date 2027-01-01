#![forbid(unsafe_code)]
//! The suites of WebAssembly, and its comparisons with engines (spec 016 FR8): `wasm-tests <suite> …`, as `cargo xtask conformance wasm/<suite>` calls
//! it, and `wasm-tests compare <comparison> …`, as `cargo xtask differential wasm/<comparison>` does.

mod binary;
mod compare;
mod engines;
mod generate;
mod harness;
mod operators;
mod pattern;
mod script;
mod scripts;
mod words;

use std::process::ExitCode;

use harness::{Graphs, JS_API, PROMISES};
use scripts::{CORE, CUSTOM, LEGACY, PROPOSALS, THREADS};

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return compare::main(arguments);
    }
    conformance::main(&[&CORE, &CUSTOM, &JS_API, &PROMISES, &Graphs, &LEGACY, &PROPOSALS, &THREADS])
}
