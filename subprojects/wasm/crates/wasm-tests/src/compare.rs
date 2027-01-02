//! Modules that nobody wrote, on the machine of spec 016 and on an engine (FR8): programs that are valid by construction, the same with bytes changed, and
//! each operator on numbers at the edges of its types. Both have to refuse the same modules, and to end each call in the same way, with the same values,
//! memories, tables and globals. Where the text leaves something open, what the engine does has to be one of what is allowed.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Limits, Program};
use serde_json::{Value, json};

use crate::binary::Random;
use crate::engines::{ENGINES, Engine};
use crate::generate::{self, Generated};
use crate::operators;
use search::{Search, again};
use sides::{Sides, ask};

mod api;
mod programs;
mod promises;
mod search;
mod sides;

/// The names of the comparisons for the JavaScript API.
const API: &str = "js-api";
const PROMISES: &str = "js-promise-integration";

/// What one answer may take, of an engine and of the Lean program. Hundreds of both run at the same time.
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 1_024 };

struct Options {
    name: String,
    /// The engine that it is about, or none for programs of JavaScript, which all of them are asked at once.
    engine: Option<&'static Engine>,
    runner: PathBuf,
    inputs: BTreeMap<String, PathBuf>,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(arguments: impl Iterator<Item = String>) -> Result<Options> {
    let mut arguments = arguments;
    let name = arguments.next().context("which comparison?")?;
    let engine = ENGINES.into_iter().find(|engine| engine.name == name);
    ensure!(engine.is_some() || [API, PROMISES].contains(&name.as_str()), "no comparison `{name}`");
    let mut options = Options {
        name,
        engine,
        runner: PathBuf::new(),
        inputs: BTreeMap::new(),
        found: PathBuf::new(),
        seed: 0,
        seconds: 30,
        cases: Vec::new(),
    };
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => options.runner = value.into(),
            "--input" => {
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                options.inputs.insert(name.to_string(), directory.into());
            }
            "--found" => options.found = value.into(),
            "--seed" => options.seed = number()?,
            "--seconds" => options.seconds = number()?,
            "--case" => options.cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    Ok(options)
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(options: &Options) -> Result<bool> {
    let Some(engine) = options.engine else {
        let runner = Program { path: options.runner.clone(), args: Vec::new() };
        let times = (options.seed, options.seconds);
        let (inputs, found, cases) = (&options.inputs, &options.found, &options.cases);
        return match options.name.as_str() {
            API => programs::run(api::Api, &runner, inputs, found, times, cases),
            _ => programs::run(promises::Promises, &runner, inputs, found, times, cases),
        };
    };
    let directory = options.inputs.get(engine.name);
    let theirs =
        engine.program(directory.with_context(|| format!("no --input {}=<directory>", engine.name))?)?;
    let runner = Program { path: options.runner.clone(), args: Vec::new() };
    let mut sides = Sides::new(engine, &runner, &theirs);
    let versions = ask(&mut sides.theirs, &json!({ "version": true }))?.map_err(anyhow::Error::msg)?;
    ensure!(versions.is_object(), "{} says {versions}", engine.says);
    // A shell does not say its version, and the directory of an input is called by it.
    let pinned = directory.and_then(|own| own.file_name()).and_then(|name| name.to_str()).unwrap_or_default();
    println!("comparing with {}: {}", engine.says, versions["v8"].as_str().unwrap_or(pinned));
    if !options.cases.is_empty() {
        return again(&mut sides, &options.cases);
    }
    let search =
        Search { seed: options.seed, seconds: options.seconds, found: &options.found, field: "modules" };
    search.run(|| Sides::new(engine, &runner, &theirs), &[])
}

/// A case, from the choices of a generator: what both sides are asked, with what it is about. A module with a changed byte is only validated.
fn case(random: &mut Random, engine: &Engine) -> Value {
    let digits = |bytes: &Vec<u8>| bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
    let request = |kind: &str, Generated { modules, calls }: Generated| {
        let calls: Vec<Value> =
            calls.iter().map(|call| json!({ "name": call.name, "args": call.arguments() })).collect();
        let modules: Vec<String> = modules.iter().map(digits).collect();
        json!({ "kind": kind, "features": engine.features.words(), "modules": modules, "calls": calls })
    };
    match random.below(20) {
        0..=9 => request("program", generate::modules(random, engine.features)),
        10..=16 => {
            let Generated { mut modules, .. } = generate::modules(random, engine.features);
            let bytes = changed(random, modules.pop().unwrap_or_default());
            json!({ "kind": "changed", "features": engine.features.words(), "modules": [digits(&bytes)] })
        }
        17 | 18 => request("operators", operators::exact(random)),
        _ => request("relaxed", operators::relaxed(random)),
    }
}

/// A module with a byte changed, or a few.
fn changed(random: &mut Random, mut bytes: Vec<u8>) -> Vec<u8> {
    for _ in 0..1 + random.below(8) / 6 {
        let at = random.below(bytes.len());
        let byte = random.next() as u8;
        match random.below(8) {
            1 => bytes.insert(at, byte),
            2 => drop(bytes.remove(at)),
            3 => bytes[at] ^= 1 << (byte & 7),
            4 => bytes.truncate(at.max(8)),
            // The codes of instructions and types stand close together.
            5 | 6 => bytes[at] = bytes[at].wrapping_add(byte % 9).wrapping_sub(4),
            _ => bytes[at] = byte,
        }
    }
    bytes
}
