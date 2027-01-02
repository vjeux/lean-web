#![forbid(unsafe_code)]
//! The suites of PDF (spec 070 FR21): `cargo xtask conformance pdf/<suite>`, and `pdf-tests compare <name> …`, as `cargo xtask differential pdf/<name>`
//! calls it. `pdf-tests file <case> <file>` writes the file that a case of `pdf/viewers` is about. `cargo xtask examples iso32000-2 --ask` has both viewers
//! asked for the pages of examples.

mod asked;
mod collections;
mod compare;
mod encryption;
mod examples;
mod files;
mod itu;
mod jbig2;
mod jpx;
mod made;
mod objects;
mod openjpeg;
mod pages;
mod profiles;
mod shown;
mod signatures;
mod viewers;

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
    if arguments.next_if(|first| first == "file").is_some() {
        let written = match (arguments.next(), arguments.next()) {
            (Some(case), Some(file)) => viewers::write(case.as_ref(), file.as_ref()),
            _ => Err(anyhow::anyhow!("`file` takes a case and the file to write")),
        };
        return match written {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("{why:#}");
                ExitCode::from(2)
            }
        };
    }
    if arguments.next_if(|first| first == "shown").is_some() {
        return shown::main(&arguments.collect::<Vec<_>>());
    }
    conformance::examples::main(
        &[
            &collections::Collections,
            &encryption::Encryption,
            &examples::Examples,
            &files::Files,
            &itu::Itu,
            &jpx::Jpx,
            &pages::Pages,
            &signatures::Signatures,
            &viewers::Viewers,
        ],
        &|input| Ok(Box::new(asked::Viewer::of(input)?)),
    )
}
