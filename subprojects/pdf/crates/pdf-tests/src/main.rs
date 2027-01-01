#![forbid(unsafe_code)]
//! The suites of PDF (spec 070 FR21): `cargo xtask conformance pdf/<suite>`, and `pdf-tests compare <name> …`, as `cargo xtask differential pdf/<name>`
//! calls it.

mod collections;
mod compare;
mod encryption;
mod files;
mod itu;
mod jbig2;
mod jpx;
mod objects;
mod openjpeg;
mod pages;
mod profiles;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return match arguments.next().as_deref() {
            Some("jbig2") => compare::main(&jbig2::Jbig2, "jbig2", arguments),
            Some("jpx") => compare::main(&openjpeg::OpenJpeg, "jpx", arguments),
            other => {
                eprintln!("no comparison `{}`: there are `jbig2` and `jpx`", other.unwrap_or_default());
                ExitCode::from(2)
            }
        };
    }
    conformance::main(&[
        &collections::Collections,
        &encryption::Encryption,
        &files::Files,
        &itu::Itu,
        &jpx::Jpx,
        &pages::Pages,
    ])
}
