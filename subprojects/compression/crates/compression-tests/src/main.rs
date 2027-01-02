#![forbid(unsafe_code)]
//! The decoders of spec 062 on what others publish, and against the decoders that browsers have.
//!
//! `compression-tests <suite> …` runs a suite, as `cargo xtask conformance compression/<suite>` calls it, and
//! `compression-tests compare <comparison> …` a comparison, as `cargo xtask differential compression/<comparison>`
//! does. `compression-tests profiles --runner <program> --input node=<directory> <file>…` says what the library and its references
//! give for cases of `tests/profiles/`.

mod autobahn;
mod bits;
mod brotli;
mod case;
mod compare;
mod containers;
mod decoders;
mod deflate;
mod driver;
mod edges;
mod encoders;
mod errata;
mod golden;
mod messages;
mod node;
mod page;
mod pages;
mod profiles;
mod published;
mod random;
mod rfc7692;
mod shared;
mod vectors;
mod words;
mod written;
mod wuffs;
mod xxhash;
mod zstd;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return compare::main(arguments);
    }
    if arguments.next_if(|first| first == "profiles").is_some() {
        return profiles::main(arguments);
    }
    let made = encoders::Encoders::of("encoders", encoders::made);
    let corpora = encoders::Encoders::of("corpora", encoders::published);
    let messages = autobahn::Autobahn::default();
    conformance::main(&[
        &vectors::Vectors,
        &made,
        &corpora,
        &words::Words,
        &written::Written,
        &xxhash::Digests,
        &messages,
        &published::Shared,
        &published::Codings,
    ])
}
