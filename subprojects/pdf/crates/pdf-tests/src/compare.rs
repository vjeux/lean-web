//! `cargo xtask differential pdf/<name>`: streams that nobody wrote, for a filter of `Pdf` and for the decoder that browsers have (spec 070 FR21).
//!
//! That decoder is a module of WebAssembly in Firefox's archive, beside pdf.js, and a script runs it in Node. A stream is made by the Lean program from a
//! number, with whatever our encoder can write, and the picture has to be the same. What differs is kept with its stream. What the other side is known to do
//! otherwise than the text says, which `docs/disagreements.md` has, is in none.

use std::collections::BTreeMap;
use std::io::{Cursor, Read as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Compared, Limits, Outcome, Program, Worker};
use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

/// The most differences that are kept.
const FINDS: usize = 20;
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };

/// Two decoders of one kind of stream.
pub trait Comparison: Sync {
    /// A stream with what our side gives of it, as the Lean program answers it and as it is kept.
    type Case: Serialize + DeserializeOwned + Send;
    type Theirs: DeserializeOwned;
    /// Where the module is in Firefox's archive, and the script that runs it.
    const MODULE: &'static str;
    const SCRIPT: &'static str;

    /// The digits of the stream.
    fn data<'a>(&self, case: &'a Self::Case) -> &'a str;

    /// What the other side is asked, or nothing where it can't be.
    fn question(&self, case: &Self::Case) -> Option<Value>;

    /// How the pictures are different, or nothing where they are alike.
    fn difference(&self, case: &Self::Case, theirs: &Self::Theirs) -> Result<Option<String>>;

    /// What is in the stream, for the counts.
    fn kinds(&self, case: &Self::Case) -> Vec<String>;

    /// What the other side is known to do, which it has to do still: a case by its name.
    fn known(&self) -> Result<Vec<(String, Self::Case)>> {
        Ok(Vec::new())
    }
}

struct Options {
    runner: PathBuf,
    node: PathBuf,
    firefox: PathBuf,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(arguments: impl Iterator<Item = String>) -> Result<Options> {
    let mut arguments = arguments;
    let mut paths: BTreeMap<String, PathBuf> = BTreeMap::new();
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--input" => {
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                paths.insert(name.to_string(), directory.into());
            }
            "--runner" | "--found" => {
                paths.insert(argument, value.into());
            }
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    let mut path = |name: &str| paths.remove(name).with_context(|| format!("no {name}"));
    let (runner, found) = (path("--runner")?, path("--found")?);
    Ok(Options { runner, node: path("node")?, firefox: path("firefox")?, found, seed, seconds, cases })
}

/// The only file with this end below a directory whose own directories are not known by name.
fn only(directory: &Path, end: &str) -> Result<PathBuf> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let found: Vec<PathBuf> =
        entries.flatten().map(|entry| entry.path().join(end)).filter(|path| path.is_file()).collect();
    let [path] = &found[..] else { bail!("{} files {end} in {}", found.len(), directory.display()) };
    Ok(path.clone())
}

/// The decoder of the browsers: Node with the module from Firefox's archive, which is written beside what is found. The archive stands behind a few bytes of
/// its own.
fn theirs<C: Comparison>(options: &Options) -> Result<Program> {
    let archive = options.firefox.join("firefox/firefox/omni.ja");
    let bytes = std::fs::read(&archive).with_context(|| format!("reading {}", archive.display()))?;
    let mut archive = zip::ZipArchive::new(Cursor::new(bytes)).context("Firefox's archive")?;
    let mut module = Vec::new();
    archive.by_name(C::MODULE).context(C::MODULE)?.read_to_end(&mut module)?;
    let name = Path::new(C::MODULE).file_name().context(C::MODULE)?;
    let path = options.found.with_file_name(name);
    std::fs::create_dir_all(&options.found)?;
    std::fs::write(&path, module).with_context(|| format!("writing {}", path.display()))?;
    let args = vec!["-e".into(), C::SCRIPT.into(), path.to_string_lossy().into_owned()];
    Ok(Program { path: only(&options.node.join("release"), "bin/node")?, args })
}

fn answer<A>(outcome: Outcome<A>) -> Result<A> {
    match outcome {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
        Outcome::Broken(why) => bail!("no answer: {why}"),
    }
}

/// How a stream ended: alike, different by something, or without a question for the other side.
enum Ended {
    Alike,
    Different(String),
    Unasked,
}

fn compared<C: Comparison>(own: &C, theirs: &mut Worker, case: &C::Case) -> Result<Ended> {
    let Some(question) = own.question(case) else { return Ok(Ended::Unasked) };
    let given = answer(theirs.ask(&question)?)?;
    Ok(own.difference(case, &given)?.map_or(Ended::Alike, Ended::Different))
}

fn run<C: Comparison>(own: &C, name: &str, options: &Options) -> Result<bool> {
    let program = theirs::<C>(options)?;
    let ours = Program { path: options.runner.clone(), args: Vec::new() };
    let sides = || (Worker::new(ours.clone(), LIMITS), Worker::new(program.clone(), LIMITS));
    if !options.cases.is_empty() {
        let (mut ours, mut theirs) = sides();
        let mut is_good = true;
        for path in &options.cases {
            let text =
                std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            let kept: C::Case = serde_json::from_str(&text)?;
            let case: C::Case = answer(ours.ask(&json!({ name: { "data": own.data(&kept) } }))?)?;
            let ended = match compared(own, &mut theirs, &case)? {
                Ended::Alike => "alike".to_string(),
                Ended::Different(what) => what,
                Ended::Unasked => "nothing to compare".to_string(),
            };
            is_good &= ended == "alike";
            println!("{}: {ended}", path.display());
        }
        return Ok(is_good);
    }
    // What the other side does otherwise than the text is in the cases, and it has to do that still.
    let mut is_good = true;
    let mut theirs = Worker::new(program.clone(), LIMITS);
    for (case_name, case) in own.known()? {
        if let Ended::Different(what) = compared(own, &mut theirs, &case)? {
            println!("{case_name}: the decoder of the browsers does something else now: {what}");
            is_good = false;
        }
    }
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let (next, finds) =
        (AtomicU64::new(options.seed.wrapping_mul(1_000_000) % (1 << 40)), AtomicUsize::new(0));
    // What was in the streams, and how each ended: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    std::thread::scope(|scope| -> Result<()> {
        let work = || -> Result<()> {
            let (mut ours, mut theirs) = sides();
            while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                let case: C::Case = answer(ours.ask(&json!({ name: { "seed": seed } }))?)?;
                let mut kinds = own.kinds(&case);
                kinds.sort();
                kinds.dedup();
                let ended = match compared(own, &mut theirs, &case)? {
                    Ended::Alike => "alike",
                    Ended::Unasked => "not compared",
                    Ended::Different(what) => {
                        let path = options.found.join(format!("{seed}.json"));
                        std::fs::write(&path, serde_json::to_string(&case)?)?;
                        println!("{}: {what} ({})", path.display(), kinds.join(", "));
                        finds.fetch_add(1, Ordering::Relaxed);
                        "different"
                    }
                };
                let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                *counts.entry(format!("{}, {ended}", kinds.join(" and "))).or_default() += 1;
            }
            Ok(())
        };
        let workers: Vec<_> = (0..processors::share()).map(|_| scope.spawn(work)).collect();
        workers.into_iter().try_for_each(|worker| {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the comparison ended"))?
        })
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let finds = finds.into_inner();
    let cases =
        counts.iter().filter(|(what, _)| !what.ends_with("not compared")).map(|(_, count)| count).sum();
    ensure!(cases > 0, "nothing was compared");
    Compared::of(Path::new("."), (cases, finds), [])?.say()?;
    Ok(is_good && finds == 0)
}

/// 0 when all are alike, 1 when something is not, 2 when it could not run.
pub fn main<C: Comparison>(own: &C, name: &str, arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(own, name, &options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}
