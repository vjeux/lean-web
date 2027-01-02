#![forbid(unsafe_code)]
//! `node-host`: what V8 does for Node's C++, as Lean (spec 021 FR26). `gen` writes V8's algorithms from the notation, and between them and each function of V8's API that the program in C++ calls a function of
//! Lean that gives the algorithm what C++ gives, and C++ what the algorithm gives.

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail};

mod lean;
mod openssl;
mod operations;
mod pieces;
mod stops;
mod traced;

/// Where V8's algorithms are, in the notation, and ada's.
const OPERATIONS: &str = "spec-data/node-source/26.15.1";

/// Where the Lean goes.
const DIRECTORY: &str = "lean/NodeHost/Gen";

/// What Node's C++ calls of others.
const OUTSIDE: &str = "lean/NodeProgram/Gen/outside.txt";

/// What is written by hand between C++ and V8: the functions in the namespace `NodeHost.Hand`, by their names.
const HAND: &str = "lean/NodeHost/Hand/V8.lean";

/// What is written by hand between C++ and everybody else, a value `Gen.<owner> { … }` for each.
const OTHERS: [&str; 3] = ["lean/NodeHost/Others.lean", "lean/NodeHost/Ada.lean", "lean/NodeHost/Json.lean"];

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("node-host: {e:#}");
            ExitCode::from(2)
        }
    }
}

fn run(args: &[String]) -> Result<bool> {
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let all = operations::read(Path::new(OPERATIONS))?;
    let mut files = lean::modules(&all)?;
    let read = |path: &str| std::fs::read_to_string(path).with_context(|| format!("reading {path}"));
    let list = read(OUTSIDE)?;
    files.insert("Pieces.lean".to_string(), pieces::module(&list, &all, &read(HAND)?)?);
    let others = stops::others(&list)?;
    let by_hand = OTHERS.iter().map(|path| read(path)).collect::<Result<Vec<_>>>()?.concat();
    files.insert("Stops.lean".to_string(), stops::module(&others, &by_hand)?);
    files.insert("Traced.lean".to_string(), traced::module(&list)?);
    files.extend(openssl::modules(&read(openssl::SAID)?)?);
    match args[..] {
        ["gen"] => {
            println!("node-host: {}", generated::write(Path::new(DIRECTORY), &files)?);
            Ok(true)
        }
        ["gen", "--check"] => generated::is_right(Path::new(DIRECTORY), &files),
        _ => bail!("the commands: gen, gen --check"),
    }
}
