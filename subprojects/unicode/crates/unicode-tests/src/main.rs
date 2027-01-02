#![forbid(unsafe_code)]
//! The library `Unicode` on what Unicode publishes with its standard (spec 061 FR17).
//!
//! `unicode-tests <suite> …` runs a suite, as `cargo xtask conformance unicode/<suite>` calls it.

mod bidi;
mod breaks;
mod casing;
mod clusters;
mod collation;
mod database;
mod emoji;
mod emoji_codes;
mod examples;
mod files;
mod forms;
mod idna;
mod kinds;
mod normalization;
mod xml;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[
        &database::Database,
        &normalization::Normalization,
        &casing::Casing,
        &bidi::Bidi,
        &breaks::Breaks,
        &clusters::Clusters,
        &examples::Examples,
        &collation::Collation,
        &idna::Idna,
        &emoji::Emoji,
        &emoji_codes::EmojiCodes,
        &forms::Forms,
    ])
}
