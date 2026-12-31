#![forbid(unsafe_code)]
//! The published test vectors of cryptography, as cases for the Lean runner (spec 063 FR6).
//!
//! `cavp` has NIST's response files, `acvp` its newer files, and `wycheproof` Project Wycheproof's. `examples` has those of the texts themselves, whose answers OpenSSL gives (spec 006 FR17), and `held` what the
//! library's own tests say that take too long for Lean's interpreter.

mod acvp;
mod cavp;
mod examples;
mod files;
mod held;
mod json;
mod judge;
mod modules;
mod response;
mod wycheproof;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::examples::main(
        &[
            &acvp::Acvp,
            &cavp::Cavp,
            &examples::Examples,
            &held::Held,
            &modules::Modules,
            &wycheproof::Wycheproof,
        ],
        &|node| Ok(Box::new(examples::OpenSsl::of(node)?)),
    )
}
