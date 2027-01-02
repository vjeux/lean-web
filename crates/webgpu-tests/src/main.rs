#![forbid(unsafe_code)]
//! WebGPU's conformance suite (github.com/gpuweb/cts), for everything that is not about shaders alone: `cargo xtask conformance webgpu-cts` (spec 026 FR17). `shaders/cts` runs its tests of shaders.
//!
//! `webgpu-tests show <case>` runs one case and prints what the suite says of it in its own words.
//!
//! Beside it, `cargo xtask differential webgpu` runs programs that nobody wrote in two browsers and on our page (`compare`).

mod calls;
mod compare;
mod known;
mod profiles;
mod suite;

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["show", ref cases @ ..] => match suite::show(cases) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("webgpu-tests: {why:#}");
                ExitCode::FAILURE
            }
        },
        ["compare", ..] => compare::main(arguments.into_iter().skip(1)),
        _ => conformance::main(&[&suite::Cts::default(), &profiles::Calls]),
    }
}
