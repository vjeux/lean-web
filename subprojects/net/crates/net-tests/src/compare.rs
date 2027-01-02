//! What all comparisons have in common: cases that nobody wrote, on every processor until the time is over; and each that differs as small as it can be made.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher as _};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use conformance::Compared;
use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::random::Random;

/// The most differences that a search looks for, and the most of one kind that it makes small.
const FINDS: usize = 200;
const ALIKE: usize = 2;

/// How often a case that differs is tried in a smaller form.
const TRIES: usize = 400;

pub struct Options {
    /// What is compared: `openssl`, or a browser.
    pub name: String,
    pub runner: PathBuf,
    pub node: PathBuf,
    /// The source of Node, for a comparison that compiles against its headers.
    pub source: Option<PathBuf>,
    /// And what a browser needs.
    others: BTreeMap<String, PathBuf>,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    pub cases: Vec<PathBuf>,
}

impl Options {
    /// The directory of an input.
    pub fn input(&self, name: &str) -> Result<&Path> {
        Ok(self.others.get(name).with_context(|| format!("no --input {name}=<directory>"))?)
    }
}

pub fn options(name: &str, mut arguments: impl Iterator<Item = String>) -> Result<Options> {
    let (mut runner, mut node, mut source, mut found) = (None, None, None, None);
    let mut others = BTreeMap::new();
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => runner = Some(value.into()),
            "--input" => match value.split_once('=') {
                Some(("node", own)) => node = Some(PathBuf::from(own)),
                Some(("node-source", own)) => source = Some(PathBuf::from(own)),
                Some((other, own)) => {
                    others.insert(other.to_string(), PathBuf::from(own));
                }
                None => bail!("no input `{value}`"),
            },
            "--found" => found = Some(value.into()),
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    Ok(Options {
        name: name.to_string(),
        others,
        runner: runner.context("no --runner <executable>")?,
        node: node.context("no --input node=<directory>")?,
        source,
        found: found.unwrap_or_else(std::env::temp_dir),
        seed,
        seconds,
        cases,
    })
}

/// How a case went.
pub trait Ran {
    /// What is not as it has to be.
    fn wrong(&self) -> Option<String>;
    /// The case of `tests/profiles/` that says why it is not, where that is known: such a one is counted, and is no agreement.
    fn known(&self) -> Option<&'static str> {
        None
    }
    /// How it ended, in a few words: a comparison is worth what it reaches.
    fn ended(&self) -> String;
    /// What each side came to, for a reader.
    fn shown(&self) -> String;
}

pub trait Comparison {
    type Case: Clone + PartialEq + Hash + Serialize + DeserializeOwned;
    type Ran: Ran;
    /// How many processors one of them keeps busy.
    const PROCESSORS: usize = 1;

    fn new(options: &Options) -> Result<Self>
    where
        Self: Sized;
    /// What it compares with.
    fn versions(&mut self) -> Result<String>;
    fn random(random: &mut Random) -> Self::Case;
    /// The same with less of something, the largest steps first.
    fn smaller(case: &Self::Case) -> Vec<Self::Case>;
    /// `None` for a case that the other program cannot do.
    fn run(&mut self, case: &Self::Case) -> Result<Option<Self::Ran>>;
}

/// The comparison, as `cargo xtask differential` calls it: `true` when all are alike.
pub fn run<C: Comparison>(options: &Options) -> Result<bool> {
    let mut own = C::new(options)?;
    println!("comparing with {}", own.versions()?);
    if options.cases.is_empty() {
        return search::<C>(options);
    }
    let mut good = true;
    for path in &options.cases {
        let shown = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
        let case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
        match own.run(&case)? {
            None => println!("{shown}: the other program cannot do this"),
            Some(ran) => {
                let wrong = ran.known().map(|name| format!("known, {name}"));
                let is_known = wrong.is_some();
                let wrong = wrong.or_else(|| ran.wrong());
                good &= wrong.is_none() || is_known;
                println!("{shown}: {}\n{}", wrong.as_deref().unwrap_or("alike"), ran.shown());
            }
        }
    }
    Ok(good)
}

/// Look for differences on every processor until the time is over.
fn search<C: Comparison>(options: &Options) -> Result<bool> {
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    // And how many were not the same as another one: a count says nothing when they are.
    let seen: Mutex<HashSet<u64>> = Mutex::default();
    let finds = AtomicUsize::new(0);
    let left_out = AtomicUsize::new(0);
    let kinds: Mutex<BTreeMap<String, usize>> = Mutex::default();
    let known: Mutex<BTreeMap<&str, usize>> = Mutex::default();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..processors::share().div_ceil(C::PROCESSORS))
            .map(|thread| {
                let (counts, seen, finds, kinds, left_out, known) =
                    (&counts, &seen, &finds, &kinds, &left_out, &known);
                scope.spawn(move || -> Result<()> {
                    let mut own = C::new(options)?;
                    let mut random = Random(options.seed.wrapping_mul(1_000).wrapping_add(thread as u64));
                    while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                        let case = C::random(&mut random);
                        let mut hasher = DefaultHasher::new();
                        case.hash(&mut hasher);
                        let Some(ran) = own.run(&case)? else {
                            left_out.fetch_add(1, Ordering::Relaxed);
                            continue;
                        };
                        if let Some(name) = ran.known() {
                            let mut known = known.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                            *known.entry(name).or_default() += 1;
                        } else if let Some(what) = ran.wrong() {
                            let number = finds.fetch_add(1, Ordering::Relaxed);
                            let mut kinds = kinds.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                            let count = kinds.entry(what.clone()).or_default();
                            *count += 1;
                            if *count <= ALIKE {
                                drop(kinds);
                                keep(options, number, &mut own, case, &what)?;
                            }
                        }
                        let lock = |poisoned: std::sync::PoisonError<_>| poisoned.into_inner();
                        *counts.lock().unwrap_or_else(lock).entry(ran.ended()).or_default() += 1;
                        seen.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).insert(hasher.finish());
                    }
                    Ok(())
                })
            })
            .collect();
        for worker in workers {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the search ended"))??;
        }
        Ok::<_, anyhow::Error>(())
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let seen = seen.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let cases = counts.values().sum();
    println!("{cases} cases, {} of them distinct:", seen.len());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    println!("{:>9}  that the other program cannot do, beside these", left_out.into_inner());
    let kinds = kinds.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    kinds.iter().for_each(|(what, count)| println!("{count:>9}  differ: {what}"));
    let differ = finds.into_inner();
    let known = known.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    known.iter().for_each(|(name, count)| println!("{count:>9}  known: {name}"));
    Compared::of(std::path::Path::new("."), (cases, differ), known)?.say()?;
    if differ > 0 {
        println!("{differ} differences, in {}", options.found.display());
    }
    Ok(differ == 0)
}

/// Write a case that differs as small as it can be made, and say what it is.
fn keep<C: Comparison>(
    options: &Options,
    number: usize,
    own: &mut C,
    mut case: C::Case,
    what: &str,
) -> Result<()> {
    let mut tries = 0;
    while let Some(smaller) = C::smaller(&case).into_iter().find(|smaller| {
        tries += 1;
        tries <= TRIES
            && own.run(smaller).is_ok_and(|ran| ran.is_some_and(|ran| ran.wrong().as_deref() == Some(what)))
    }) {
        case = smaller;
    }
    let path = options.found.join(format!("{number:02}.json"));
    std::fs::write(&path, serde_json::to_string(&case)?)
        .with_context(|| format!("writing {}", path.display()))?;
    if let Some(ran) = own.run(&case)? {
        println!("{}: {what}\n{}", path.display(), ran.shown());
    }
    Ok(())
}
