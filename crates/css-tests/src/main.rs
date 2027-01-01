#![forbid(unsafe_code)]
//! The suite `css`: what three browsers answered to the pages of `tests/profiles/css/`, asked of the steps of CSS's texts (spec 022 FR5). `suite` asks the Lean program `lean-web-css`.

mod suite;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&suite::Css])
}
