#![forbid(unsafe_code)]
//! The commands of `asn1-gen`: `gen`, `gen --check`, `read <text>` and `modules`, at the root of the repository (spec 063 FR8).

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Result, bail, ensure};
use asn1_gen::{OTHER, OUT, files, grammars, one, printed};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("asn1-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    match arguments {
        ["gen"] => {
            let files = files(&grammars()?)?;
            println!("{OUT}: {}", generated::write(Path::new(OUT), &files)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let grammars = grammars()?;
            for (text, own) in &grammars {
                let count = own.productions.len();
                println!(
                    "{text}: {count} productions, each as its lines and as the annex have it, but for {}",
                    own.other.len()
                );
                own.other.iter().for_each(|what| println!("  {what}"));
            }
            let other: Vec<&str> =
                grammars.iter().flat_map(|(_, own)| &own.other).map(String::as_str).collect();
            ensure!(other == OTHER, "other productions than these differ from their annexes: {OTHER:?}");
            generated::is_right(Path::new(OUT), &files(&grammars)?)
        }
        ["read", text] => {
            for production in &one(text)?.productions {
                println!("{} ({})", production.show(), production.section);
            }
            Ok(true)
        }
        ["modules"] => {
            let (modules, pieces) = printed()?;
            for own in pieces {
                println!("{}, {}: {} lines", own.text, own.section, own.written.lines().count());
            }
            for own in modules {
                let count = own.written.lines().count();
                println!(
                    "{}, {}: {}, {count} lines{}",
                    own.text,
                    own.section,
                    own.name,
                    if own.is_old { ", of 1988" } else { "" }
                );
            }
            Ok(true)
        }
        _ => {
            bail!("the commands are `asn1-gen gen [--check]`, `asn1-gen read <text>` and `asn1-gen modules`")
        }
    }
}
