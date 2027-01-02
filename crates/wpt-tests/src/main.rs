#![forbid(unsafe_code)]
//! The suite `wpt` (spec 004 FR2; `tests/wpt/README.md`): `files` says which files of web-platform-tests are tests, `server` is a model of the suite's own server, and `suite` opens each page in the Lean program `lean-web-wpt`.
//!
//! - `wpt-tests manifest <file> <root>…` holds `files` against the manifest that WPT's tools write, as lines of a kind, a path, an address and whether its timeout is long.
//! - `wpt-tests page <program> <test> <root>…` opens one page, and prints what it asks for, what it says, what stopped and how many steps it took.
//! - `wpt-tests server <host>:<port> <checkout> [<directory>]` holds `server` against `./wpt serve`, which runs there from this checkout of the suite, in what both answer for each file of it.

mod files;
mod hosts;
mod markup;
mod pipes;
mod real;
mod server;
mod suite;

use std::collections::BTreeSet;
use std::path::Path;
use std::process::ExitCode;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};

/// The server that answers all pages of a run.
static SERVER: OnceLock<server::Server> = OnceLock::new();

/// How many lines there are that only one of the two has, and the first of them.
fn manifest(file: &str, roots: &[&str]) -> Result<usize> {
    let roots: Vec<&Path> = roots.iter().map(Path::new).collect();
    let here: BTreeSet<String> = roots
        .iter()
        .map(|root| server::walk(root))
        .collect::<std::io::Result<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect();
    let text = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
    let theirs: BTreeSet<&str> =
        text.lines().filter(|line| line.split('\t').nth(1).is_some_and(|path| here.contains(path))).collect();
    let all = suite::all(&roots)?;
    let lines = all.iter().flat_map(|(path, tests)| {
        let is_long = u8::from(tests.is_long);
        tests
            .addresses
            .iter()
            .map(move |address| format!("{}\t{path}\t{address}\t{is_long}", tests.kind.name()))
    });
    let ours: BTreeSet<String> = lines.collect();
    let ours: BTreeSet<&str> = ours.iter().map(String::as_str).collect();
    let (more, less): (Vec<_>, Vec<_>) =
        (ours.difference(&theirs).collect(), theirs.difference(&ours).collect());
    for kind in files::Kind::ALL.map(files::Kind::name) {
        let count = |lines: &BTreeSet<&str>| {
            lines.iter().filter(|line| line.split('\t').next() == Some(kind)).count()
        };
        println!("{kind}: {} here, {} in the manifest", count(&ours), count(&theirs));
    }
    more.iter().take(20).for_each(|line| println!("only here: {line}"));
    less.iter().take(20).for_each(|line| println!("only there: {line}"));
    Ok(more.len() + less.len())
}

/// Open one page and print all that the program says of it.
fn page(program: &str, test: &str, roots: &[&str]) -> Result<usize> {
    let server = suite::server(roots.iter().map(Into::into).collect(), &Path::new("tests").join(suite::OWN));
    let limits = conformance::Limits { steps: 0, time: Duration::from_secs(3600), memory: 16_000 };
    let mut worker =
        conformance::Worker::new(conformance::Program { path: program.into(), args: Vec::new() }, limits);
    let begun = Instant::now();
    let since = || format!("{:>7.2} s", begun.elapsed().as_secs_f64());
    let Some(mut ask) = suite::first(&server, test, false)?.ok() else { anyhow::bail!("no page for {test}") };
    let mut made = 0;
    loop {
        let answer = match worker.ask::<serde_json::Value>(&ask)? {
            conformance::Outcome::Answer(answer) => answer,
            _ => anyhow::bail!("{}: no answer", since()),
        };
        let Some(wants) = answer["wants"].as_array() else {
            let list = |key: &str| answer[key].as_array().cloned().unwrap_or_default();
            for (key, what) in [("said", "says"), ("stops", "stops"), ("errors", "error")] {
                list(key).iter().for_each(|one| {
                    println!("{what}: {}", one.as_str().map_or(one.to_string(), str::to_string))
                });
            }
            println!("{}: over: {}, after {} steps", since(), answer["over"], answer["steps"]);
            return Ok(0);
        };
        wants.iter().for_each(|want| println!("{}: wants {want}", since()));
        ask = suite::bring(&server, wants, &mut made);
    }
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
    let ended = match arguments[..] {
        ["manifest", file, ref roots @ ..] => manifest(file, roots),
        ["page", program, test, ref roots @ ..] => page(program, test, roots),
        ["server", at, root] => real::compare(at, Path::new(root), ""),
        ["server", at, root, within] => real::compare(at, Path::new(root), within),
        _ => return conformance::main(&[&suite::Wpt]),
    };
    match ended {
        Ok(0) => ExitCode::SUCCESS,
        Ok(different) => {
            println!("{different} are different");
            ExitCode::FAILURE
        }
        Err(why) => {
            eprintln!("wpt-tests: {why:#}");
            ExitCode::from(2)
        }
    }
}
