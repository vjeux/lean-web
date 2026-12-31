//! Modules that nobody wrote, on the machine of spec 016 and on an engine (FR8): programs that are valid by construction, the same with bytes changed, and
//! each operator on numbers at the edges of its types. Both have to refuse the same modules, and to end each call in the same way, with the same values,
//! memories, tables and globals. Where the text leaves something open, what the engine does has to be one of what is allowed.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Limits, Program};
use serde_json::{Value, json};

use crate::binary::Random;
use crate::engines::{ENGINES, Engine};
use crate::generate::{self, Generated};
use crate::operators;
use sides::{Compared, Sides, ask};

mod sides;

/// The most differences that a search looks for.
const FINDS: usize = 20;

/// What one answer may take, of an engine and of the Lean program. Hundreds of both run at the same time.
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 1_024 };

/// How long a difference may be made smaller.
const SMALLER: Duration = Duration::from_secs(60);

struct Options {
    engine: &'static Engine,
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
    let mut options = Options {
        engine: engine.with_context(|| format!("no comparison `{name}`"))?,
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
    let engine = options.engine;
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
    if options.cases.is_empty() {
        return search(options, &runner, &theirs);
    }
    let mut good = true;
    for path in &options.cases {
        let shown = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
        let case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
        match sides.compare(&case)? {
            Compared::Alike(what) => println!("{shown}: alike, {what}"),
            Compared::Known(row) => println!("{shown}: known, {row}"),
            Compared::NoAnswer(why) => println!("{shown}: no answer, {why}"),
            Compared::Different(difference) => {
                println!("{shown}: {difference}");
                good = false;
            }
        }
    }
    Ok(good)
}

/// What one thread of a search has seen: how each case ended, since a comparison is worth what it reaches, and a number for each module, since a count of
/// modules says nothing when they are the same.
#[derive(Default)]
struct Seen {
    ends: BTreeMap<String, usize>,
    modules: HashSet<u64>,
    /// How many both sides have answered.
    answered: usize,
    /// How many each row of the disagreements explains.
    known: BTreeMap<&'static str, usize>,
}

/// Look for differences on every processor until the time is over.
fn search(options: &Options, runner: &Program, theirs: &Program) -> Result<bool> {
    println!("seed {}, {} seconds", options.seed, options.seconds);
    std::fs::create_dir_all(&options.found).with_context(|| format!("making {}", options.found.display()))?;
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let all: Mutex<Seen> = Mutex::default();
    let finds = AtomicUsize::new(0);
    // Two processes for each: one of them waits for the other.
    let threads = processors::share().div_ceil(2);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|thread| {
                let (all, finds) = (&all, &finds);
                scope.spawn(move || -> Result<()> {
                    let mut sides = Sides::new(options.engine, runner, theirs);
                    let own = look(options, thread, end, finds, &mut sides)?;
                    let mut all = all.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                    own.ends
                        .into_iter()
                        .for_each(|(what, count)| *all.ends.entry(what).or_default() += count);
                    own.known
                        .into_iter()
                        .for_each(|(row, count)| *all.known.entry(row).or_default() += count);
                    all.modules.extend(own.modules);
                    all.answered += own.answered;
                    Ok(())
                })
            })
            .collect();
        for worker in workers {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the search ended"))??;
        }
        Ok::<_, anyhow::Error>(())
    })?;
    let Seen { ends, modules, answered, known } =
        all.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    println!("{} cases, {} of them with other modules:", ends.values().sum::<usize>(), modules.len());
    ends.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let finds = finds.into_inner();
    let compared = conformance::Compared::of(Path::new("."), (answered, finds), known)?;
    println!("{answered} answered by both: {}", compared.shown());
    compared.say()?;
    if finds > 0 {
        println!("{finds} differences, in {}", options.found.display());
    }
    Ok(finds == 0)
}

fn look(
    options: &Options,
    thread: usize,
    end: Instant,
    finds: &AtomicUsize,
    sides: &mut Sides,
) -> Result<Seen> {
    let mut own = Seen::default();
    let first = options.seed.wrapping_mul(1 << 40).wrapping_add((thread as u64) << 28);
    let write = |name: String, case: &Value| {
        let path = options.found.join(name);
        std::fs::write(&path, serde_json::to_string(case)?)
            .with_context(|| format!("writing {}", path.display()))?;
        Ok::<_, anyhow::Error>(path)
    };
    for number in 0.. {
        if Instant::now() >= end || finds.load(Ordering::Relaxed) >= FINDS {
            break;
        }
        let mut random = Random::new(first.wrapping_add(number));
        let case = case(&mut random, options.engine);
        let mut hasher = DefaultHasher::new();
        case["modules"].to_string().hash(&mut hasher);
        own.modules.insert(hasher.finish());
        own.answered += 1;
        let kind = case["kind"].as_str().unwrap_or_default().to_string();
        let ended = match sides.compare(&case)? {
            Compared::Alike(what) => what,
            Compared::Known(row) => {
                *own.known.entry(row).or_default() += 1;
                row.to_string()
            }
            Compared::NoAnswer(why) => {
                own.answered -= 1;
                // One that is too much for a side is worth a look, too.
                write(format!("no-answer-{thread}-{number}.json"), &case)?;
                format!("no answer, {why}")
            }
            Compared::Different(difference) => {
                let number = finds.fetch_add(1, Ordering::Relaxed);
                let (case, difference) = sides.smaller(random.tape, case, difference)?;
                let path = write(format!("{number:02}.json"), &case)?;
                println!("{}: {difference}", path.display());
                "different".to_string()
            }
        };
        *own.ends.entry(format!("{kind}: {ended}")).or_default() += 1;
    }
    Ok(own)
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
