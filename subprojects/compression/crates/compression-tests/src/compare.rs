//! Comparisons with decoders of others (spec 062 FR5): cases that nobody wrote, given to the decoders here and to those, until the
//! time is over. What differs is made as small as it can be, and kept.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use conformance::Program;
use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::random::Random;
use crate::{containers, decoders, messages, pages, shared, xxhash};

/// The most differences that a search looks for.
const FINDS: usize = 20;

/// The two that are compared: the Lean program, and somebody else.
pub trait Sides: Sized {
    /// Something to give both.
    type Case: Clone + Hash + Serialize + DeserializeOwned;

    /// How many processors one pair of them keeps busy.
    const PROCESSORS: usize = 1;

    /// A case that nobody wrote, and what comes of it.
    fn fresh(&mut self, random: &mut Random) -> Result<(Self::Case, Compared)>;

    fn compare(&mut self, case: &Self::Case) -> Result<Compared>;

    /// What a case is, for the counts of a search.
    fn kind(case: &Self::Case) -> String;

    /// The bytes of a case, of which a smaller one has fewer.
    fn bytes(case: &mut Self::Case) -> &mut Vec<u8>;
}

/// What came of a case.
pub enum Compared {
    /// Both ended like this.
    Alike(String),
    /// The other one does something else, as this case of `tests/profiles/` says, by its name: `rfc8878/literals-left-over`.
    Known(&'static str),
    Different(Difference),
}

pub struct Difference {
    /// What differs: while a case is made smaller, this stays.
    pub what: String,
    /// What each side says.
    pub ours: String,
    pub theirs: String,
}

impl std::fmt::Display for Difference {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "another {}\n  here  {}\n  there {}", self.what, self.ours, self.theirs)
    }
}

pub struct Options {
    /// What it is compared with: `node`, or a browser.
    pub name: String,
    runner: PathBuf,
    pub inputs: BTreeMap<String, PathBuf>,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    pub cases: Vec<PathBuf>,
}

impl Options {
    /// The directory of an input.
    pub fn input(&self, name: &str) -> Result<&Path> {
        Ok(self.inputs.get(name).with_context(|| format!("no --input {name}=<directory>"))?)
    }

    /// The Lean program.
    pub fn runner(&self) -> Program {
        Program { path: self.runner.clone(), args: Vec::new() }
    }
}

fn options(arguments: impl Iterator<Item = String>) -> Result<Options> {
    let mut arguments = arguments;
    let mut options = Options {
        name: arguments.next().context("which comparison?")?,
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

/// What an input is that a comparison reads: each of them is a program that is compared with, or one that only writes for it.
const PROGRAMS: [(&str, &str); 9] = [
    ("chromium", "Chromium"),
    ("firefox", "Firefox"),
    ("webkit", "WebKit"),
    ("node", "Node"),
    ("zlib-source", "zlib"),
    ("ubuntu-zlib", "the zlib that WebKit has"),
    ("xxhash-source", "xxHash"),
    ("brotli-source", "Brotli"),
    ("mbrotli", "mbrotli"),
];

/// What a comparison says at its beginning: the programs of others that it runs, each with its version, which is what the directory of its input is called.
fn programs(inputs: &BTreeMap<String, PathBuf>) -> Result<String> {
    let program = |(input, directory): (&String, &PathBuf)| -> Result<String> {
        let (_, name) = PROGRAMS
            .iter()
            .find(|(own, _)| own == input)
            .with_context(|| format!("nobody says what `{input}` is"))?;
        let version = directory.file_name().and_then(|version| version.to_str()).context("no version")?;
        Ok(format!("{name} {version}"))
    };
    Ok(format!("with {}", inputs.iter().map(program).collect::<Result<Vec<_>>>()?.join(" and ")))
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it
/// could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    let compare = |options: Options| {
        println!("{}", programs(&options.inputs)?);
        match options.name.as_str() {
            "node" => decoders::run(&options),
            "xxhash" => xxhash::run(&options),
            "messages" => messages::run(&options),
            "brotli" => shared::run(&options),
            "mbrotli" => containers::run(&options),
            "chromium" | "firefox" | "webkit" => pages::run(&options),
            name => bail!("no comparison `{name}`"),
        }
    };
    match options(arguments).and_then(compare) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

/// Compare the cases that are given, or look for others. `sides` starts the two.
pub fn run<S: Sides>(options: &Options, sides: impl Fn() -> Result<S> + Sync) -> Result<bool> {
    if options.cases.is_empty() {
        return search(options, sides);
    }
    let mut sides = sides()?;
    let mut good = true;
    for path in &options.cases {
        let shown = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
        let case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
        match sides.compare(&case)? {
            Compared::Alike(ended) => println!("{shown}: alike, {ended}"),
            Compared::Known(name) => println!("{shown}: known, {name}"),
            Compared::Different(difference) => {
                println!("{shown}: {difference}");
                good = false;
            }
        }
    }
    Ok(good)
}

/// Look for differences on every processor until the time is over.
fn search<S: Sides>(options: &Options, sides: impl Fn() -> Result<S> + Sync) -> Result<bool> {
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    // What each case was, and how it ended: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    // And how many are known, by the case that says so.
    let known: Mutex<BTreeMap<&str, usize>> = Mutex::default();
    // And how many were not the same as another one: a count of cases says nothing when they are.
    let seen: Mutex<HashSet<u64>> = Mutex::default();
    let finds = AtomicUsize::new(0);
    let threads = processors::share().div_ceil(S::PROCESSORS);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|thread| {
                let (counts, known, seen, finds, sides) = (&counts, &known, &seen, &finds, &sides);
                scope.spawn(move || -> Result<()> {
                    let mut sides = sides()?;
                    let mut random = Random(options.seed.wrapping_mul(1_000).wrapping_add(thread as u64));
                    let mut own: BTreeMap<String, usize> = BTreeMap::new();
                    let mut own_known: BTreeMap<&str, usize> = BTreeMap::new();
                    let mut own_seen = HashSet::new();
                    while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                        let (case, compared) = sides.fresh(&mut random)?;
                        let mut hasher = DefaultHasher::new();
                        case.hash(&mut hasher);
                        own_seen.insert(hasher.finish());
                        let ended = match compared {
                            Compared::Alike(ended) => ended,
                            Compared::Known(name) => {
                                *own_known.entry(name).or_default() += 1;
                                format!("known, {name}")
                            }
                            Compared::Different(difference) => {
                                let (case, difference) = smaller(&mut sides, case.clone(), difference)?;
                                let number = finds.fetch_add(1, Ordering::Relaxed);
                                keep(&options.found, number, &case, &difference)?;
                                "different".to_string()
                            }
                        };
                        *own.entry(format!("{}, {ended}", S::kind(&case))).or_default() += 1;
                    }
                    let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                    own.into_iter().for_each(|(what, count)| *counts.entry(what).or_default() += count);
                    let mut known = known.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                    own_known.into_iter().for_each(|(name, count)| *known.entry(name).or_default() += count);
                    seen.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).extend(own_seen);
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
    let finds = finds.into_inner();
    let known = known.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let compared = conformance::Compared::of(Path::new("."), (cases, finds), known)?;
    compared.say()?;
    println!("{}", compared.shown());
    if finds > 0 {
        println!("{finds} differences, in {}", options.found.display());
    }
    Ok(finds == 0)
}

/// The case with as little as shows the same difference, as far as that is found soon.
fn smaller<S: Sides>(sides: &mut S, case: S::Case, difference: Difference) -> Result<(S::Case, Difference)> {
    let end = Instant::now() + Duration::from_secs(10);
    let (mut case, mut difference) = (case, difference);
    let mut size = S::bytes(&mut case).len().div_ceil(2);
    while size > 0 {
        let mut place = 0;
        while place < S::bytes(&mut case).len() && Instant::now() < end {
            let mut without = case.clone();
            let bytes = S::bytes(&mut without);
            let to = (place + size).min(bytes.len());
            bytes.drain(place..to);
            match sides.compare(&without)? {
                Compared::Different(other) if other.what == difference.what => {
                    (case, difference) = (without, other);
                }
                _ => place += size,
            }
        }
        size /= 2;
    }
    Ok((case, difference))
}

/// Write a case that differs, and say what it is.
fn keep(directory: &Path, number: usize, case: &impl Serialize, difference: &Difference) -> Result<()> {
    let path = directory.join(format!("{number:02}.json"));
    std::fs::write(&path, serde_json::to_string(case)?)
        .with_context(|| format!("writing {}", path.display()))?;
    println!("{}: {difference}", path.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR14: every comparison of this crate says with which version of which programs it compares.
    #[test]
    fn comparisons_name_their_decoders() {
        let manifest: toml::Table = include_str!("../Cargo.toml").parse().unwrap();
        let comparisons = manifest["package"]["metadata"]["comparisons"].as_table().unwrap();
        assert!(comparisons.len() >= 5);
        for (name, comparison) in comparisons {
            let inputs = comparison["inputs"].as_array().unwrap().iter().map(|input| input.as_str().unwrap());
            let inputs =
                inputs.map(|input| (input.to_string(), format!("external/{input}/1.2").into())).collect();
            let said = programs(&inputs).unwrap();
            assert_eq!(said.matches(" 1.2").count(), inputs.len(), "{name}: {said}");
        }
        assert!(programs(&BTreeMap::from([("nobody".to_string(), "external/nobody/1".into())])).is_err());
    }
}
