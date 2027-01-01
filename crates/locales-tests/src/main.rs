#![forbid(unsafe_code)]
//! The data of every locale, held to what ECMA-402 asks of them (spec 017 FR4).
//!
//! `locales-tests locales …` runs the suite, as `cargo xtask conformance locales` calls it; `tailorings` is ICU's own one of collations (spec 061 FR17).

mod locales;
mod tailorings;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&locales::Locales, &tailorings::Tailorings])
}
