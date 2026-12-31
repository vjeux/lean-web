//! Incremental Font Transfer (spec 064 FR25, FR9): the suite `fonts/ift`, the cases of `tests/profiles/ift/`, which are fonts with which Chromium does something
//! else than the text says; and `cargo xtask differential fonts/ift`, fonts in patches that nobody made, in Chromium's client and here.
//!
//! The Lean program makes such a font from a number (`Fonts.Run.Incremental`) and extends it as Chromium does. The other side is fontations' `incremental-font-transfer` with the loop
//! of Chromium around it (`ift_driver.rs`), compiled from its pinned crates. Both have to ask for the same patches in the same order, and to end with the same font, byte by byte, or to fail
//! both. Why one fails is in the counts.

use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Compared, GIVEN, Given, Inputs, Limits, Outcome, Program, Suite, Verdict, Worker};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

/// Where the cases are, from the root of the checkout, in which a comparison runs.
const PROFILES: &str = "tests/profiles/ift";
const DRIVER: &str = include_str!("ift_driver.rs");
/// The crate that the driver calls, and the one whose types it takes.
const CLIENT: &str = "incremental-font-transfer";
const TYPES: &str = "read-fonts";
/// The most differences that are kept.
const FINDS: usize = 20;
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };

/// What becomes of a font.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
struct End {
    /// The addresses that are asked for, in their order.
    asked: Vec<String>,
    /// The font in the end, by its CRC-32 or its digits, or nothing for one that can't be extended.
    font: Option<String>,
}

/// What the Lean program answers.
#[derive(Debug, Deserialize)]
struct Ours {
    asked: Vec<String>,
    ended: String,
    result: String,
    crc: u32,
}

/// What the driver answers.
#[derive(Debug, Deserialize)]
struct Theirs {
    applied: Vec<String>,
    font: String,
    #[serde(default)]
    failed: String,
}

impl Ours {
    fn end(&self, font: String) -> End {
        End { asked: self.asked.clone(), font: (self.ended == "complete").then_some(font) }
    }
}

/// The profiles that a case has: the text, and Chromium.
fn client_of(profile: &str) -> Result<&'static str> {
    match profile {
        "standard" => Ok("standard"),
        "chromium" => Ok("chromium"),
        _ => bail!("nobody is called {profile}"),
    }
}

/// A case of our own says for each profile in one line which patches are asked for, `asks <address> …`, and in another one what comes of it: `font <CRC-32>` or `fails`.
fn end_of(lines: &[String]) -> Result<End> {
    let [asks, font] = lines else { bail!("{lines:?} are not two lines") };
    let asked =
        asks.strip_prefix("asks").with_context(|| format!("`{asks}` does not say what is asked for"))?;
    let font = match font.strip_prefix("font ") {
        Some(sum) => Some(sum.to_string()),
        None if font == "fails" => None,
        None => bail!("`{font}` is no end"),
    };
    Ok(End { asked: asked.split_whitespace().map(str::to_string).collect(), font })
}

pub struct Ift;

impl Suite for Ift {
    fn name(&self) -> &str {
        "ift"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = Vec::new();
        for (name, given) in given(&inputs.own().join("../../..").join(PROFILES))? {
            let made: Value = serde_json::from_str(&given.input).with_context(|| name.clone())?;
            for (profile, lines) in &given.gives {
                let end = end_of(lines).with_context(|| name.clone())?;
                all.push(Case {
                    id: format!("profiles/{name}/{profile}"),
                    request: json!({ "incremental": made, "client": client_of(profile)? }),
                    expected: serde_json::to_value(end)?,
                });
            }
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let read = Ours::deserialize(answer).context("no answer about a font");
        match read.and_then(|ours| Ok((ours.end(ours.crc.to_string()), End::deserialize(&case.expected)?))) {
            Ok((ours, wanted)) if ours == wanted => Verdict::pass(),
            Ok((ours, _)) => Verdict::fail(format!("{ours:?}")),
            Err(why) => Verdict::fail(format!("{why:#}")),
        }
    }
}

/// The cases of a directory by their names.
fn given(directory: &Path) -> Result<Vec<(String, Given)>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut paths = entries.map(|entry| Ok(entry?.path())).collect::<Result<Vec<PathBuf>>>()?;
    paths.retain(|path| path.extension().is_some_and(|end| end == GIVEN));
    paths.sort();
    paths
        .into_iter()
        .map(|path| {
            let name = path.file_stem().unwrap_or_default().to_string_lossy().to_string();
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
            Ok((name, given))
        })
        .collect()
}

/// How the two sides are different, or nothing where they are alike. Two that fail are alike, though they can stop at another address: one looks at a patch before it asks for the next.
fn difference(ours: &Ours, theirs: &Theirs) -> Option<String> {
    let own = ours.end(ours.result.to_lowercase());
    let other =
        End { asked: theirs.applied.clone(), font: theirs.failed.is_empty().then(|| theirs.font.clone()) };
    match (&own.font, &other.font) {
        (None, None) => None,
        (Some(_), None) => Some(format!("it fails there: {}", theirs.failed)),
        (None, Some(_)) => Some(format!("it fails here: {}", ours.ended)),
        (Some(_), Some(_)) if own.asked != other.asked => {
            Some(format!("{:?} are asked for here, and {:?} there", own.asked, other.asked))
        }
        (Some(own), Some(other)) => (own != other).then(|| "another font".to_string()),
    }
}

/// How a case ended, for the counts: a comparison is worth what it reaches.
fn kind(ours: &Ours) -> String {
    match (ours.ended.as_str(), ours.asked.len()) {
        ("complete", 0) => "nothing to ask for".to_string(),
        ("complete", 1) => "one patch".to_string(),
        ("complete", 2..=4) => "2 to 4 patches".to_string(),
        ("complete", _) => "5 patches or more".to_string(),
        (why, _) => why.to_string(),
    }
}

struct Options {
    runner: PathBuf,
    client: PathBuf,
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
    let (runner, found, client) = (path("--runner")?, path("--found")?, path("fontations-ift")?);
    Ok(Options { runner, client, found, seed, seconds, cases })
}

fn directories(of: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(of).with_context(|| format!("reading {}", of.display()))?;
    let mut found: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    found.sort();
    Ok(found)
}

/// The driver, compiled once beside this program. The directory of its input has every crate that it needs, each in one of its name with what its archive has, so nothing is fetched. Chromium has
/// Brotli's decoder in C, which this crate would fetch, and so its own one in Rust is taken: which of them reads a stream makes no difference to the font.
fn client(source: &Path) -> Result<Program> {
    let source = source.canonicalize().with_context(|| format!("no sources in {}", source.display()))?;
    let (mut own, mut others) = (String::new(), String::new());
    for archive in directories(&source)? {
        let name = archive.file_name().and_then(|name| name.to_str()).context("a name is not UTF-8")?;
        let [path] = &directories(&archive)?[..] else { bail!("{} has not one crate", archive.display()) };
        let path = format!("{:?}", path.to_str().context("a path is not UTF-8")?);
        match name {
            CLIENT => {
                own += &format!(
                    "{name} = {{ path = {path}, default-features = false, features = [\"rust-brotli\"] }}\n"
                );
            }
            _ => {
                if name == TYPES {
                    own += &format!("{name} = {{ path = {path}, features = [\"std\"] }}\n");
                }
                others += &format!("{name} = {{ path = {path} }}\n");
            }
        }
    }
    ensure!(own.contains(CLIENT) && own.contains(TYPES), "{} has not both crates", source.display());
    let manifest = format!(
        "[package]\nname = \"driver\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[workspace]\n\n[dependencies]\n{own}\n[patch.crates-io]\n{others}"
    );
    let mut key = DefaultHasher::new();
    (&manifest, DRIVER).hash(&mut key);
    let here = std::env::current_exe().context("where this program is")?;
    let directory =
        here.parent().context("a program is in a directory")?.join(format!("ift-{:016x}", key.finish()));
    let program = directory.join("driver");
    if !program.is_file() {
        eprintln!("compiling {CLIENT} in {}", directory.display());
        // Several of these programs may be started at once, and each compiles for itself then.
        let own = directory.with_extension(std::process::id().to_string());
        std::fs::create_dir_all(own.join("src")).with_context(|| format!("creating {}", own.display()))?;
        std::fs::write(own.join("Cargo.toml"), &manifest)?;
        std::fs::write(own.join("src/main.rs"), DRIVER)?;
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
        let mut command = Command::new(cargo);
        command.args(["build", "--release", "--offline", "--quiet"]).current_dir(&own);
        command.env("CARGO_TARGET_DIR", own.join("target")).env("RUSTFLAGS", "--cap-lints allow");
        let output = command.output().context("starting cargo")?;
        ensure!(output.status.success(), "{CLIENT}: {}", String::from_utf8_lossy(&output.stderr));
        std::fs::create_dir_all(&directory)?;
        std::fs::rename(own.join("target/release/driver"), &program)
            .with_context(|| format!("creating {}", program.display()))?;
        std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    }
    Ok(Program { path: program, args: Vec::new() })
}

fn answer<A>(outcome: Outcome<A>) -> Result<A> {
    match outcome {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
        Outcome::Broken(why) => bail!("no answer: {why}"),
    }
}

/// Both programs.
struct Sides {
    ours: Worker,
    theirs: Worker,
}

impl Sides {
    /// What one of them has otherwise than the other, for a font that is given or made from a number, with how it ended and the font.
    fn compare(&mut self, made: &Value) -> Result<(Option<String>, String, Value)> {
        let own: Value = answer(self.ours.ask(&json!({ "incremental": made, "client": "chromium" }))?)?;
        let own = own.as_object().context("no answer about a font")?;
        let font: serde_json::Map<String, Value> = ["font", "patches", "characters", "features", "space"]
            .into_iter()
            .map(|key| Ok((key.to_string(), own.get(key).with_context(|| format!("no {key}"))?.clone())))
            .collect::<Result<_>>()?;
        let font = Value::Object(font);
        let theirs: Theirs = answer(self.theirs.ask(&font)?)?;
        let ours: Ours = serde_json::from_value(Value::Object(own.clone()))?;
        Ok((difference(&ours, &theirs), kind(&ours), font))
    }
}

fn run(options: &Options) -> Result<bool> {
    let version = options.client.file_name().and_then(|version| version.to_str()).context("no version")?;
    println!("with fontations' {CLIENT} {version}, as Chromium calls it");
    let theirs = client(&options.client)?;
    let ours = Program { path: options.runner.clone(), args: Vec::new() };
    let sides =
        || Sides { ours: Worker::new(ours.clone(), LIMITS), theirs: Worker::new(theirs.clone(), LIMITS) };
    let mut is_good = true;
    if !options.cases.is_empty() {
        let mut sides = sides();
        for path in &options.cases {
            let text =
                std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            let (difference, _, _) = sides.compare(&serde_json::from_str(&text)?)?;
            println!("{}: {}", path.display(), difference.as_deref().unwrap_or("alike"));
            is_good &= difference.is_none();
        }
        return Ok(is_good);
    }
    // What Chromium does otherwise than the text is in the cases, and it has to do that still.
    let mut first = sides();
    for (name, given) in given(Path::new(PROFILES))? {
        if let (Some(what), _, _) = first.compare(&serde_json::from_str(&given.input)?)? {
            println!("{name}: Chromium does something else now: {what}");
            is_good = false;
        }
    }
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let next = AtomicU64::new(options.seed.wrapping_mul(1_000_000) % (1 << 40));
    let finds = AtomicUsize::new(0);
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    std::thread::scope(|scope| -> Result<()> {
        let work = || -> Result<()> {
            let mut sides = sides();
            let mut own: BTreeMap<String, usize> = BTreeMap::new();
            while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                let (difference, kind, font) = sides.compare(&json!(seed))?;
                *own.entry(kind).or_default() += 1;
                if let Some(what) = difference {
                    std::fs::create_dir_all(&options.found)?;
                    let path = options.found.join(format!("{seed}.json"));
                    std::fs::write(&path, serde_json::to_string(&font)?)?;
                    println!("{}: {what}", path.display());
                    finds.fetch_add(1, Ordering::Relaxed);
                }
            }
            let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            own.into_iter().for_each(|(what, count)| *counts.entry(what).or_default() += count);
            Ok(())
        };
        // Each has two programs that work one after the other.
        let workers: Vec<_> = (0..processors::share()).map(|_| scope.spawn(work)).collect();
        workers.into_iter().try_for_each(|worker| {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the comparison ended"))?
        })
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let (cases, finds) = (counts.values().sum(), finds.into_inner());
    ensure!(cases > 0, "nothing was compared");
    let compared = Compared::of(Path::new("."), (cases, finds), [])?;
    compared.say()?;
    println!("{cases} fonts: {}", compared.shown());
    Ok(is_good && finds == 0)
}

/// 0 when all are alike, 1 when something is not, 2 when it could not run.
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

#[cfg(test)]
mod tests {
    use super::*;

    fn ours(asked: &[&str], ended: &str, result: &str) -> Ours {
        Ours {
            asked: asked.iter().map(|url| url.to_string()).collect(),
            ended: ended.to_string(),
            result: result.to_string(),
            crc: 7,
        }
    }

    fn theirs(asked: &[&str], failed: &str, font: &str) -> Theirs {
        Theirs {
            applied: asked.iter().map(|url| url.to_string()).collect(),
            font: font.to_string(),
            failed: failed.to_string(),
        }
    }

    /// spec 004 FR6: another font, another order of patches, and an end on one side only are differences; two that fail are none.
    #[test]
    fn wrong_answers_about_fonts_are_refused() {
        let right = ours(&["a", "b"], "complete", "0A");
        assert_eq!(difference(&right, &theirs(&["a", "b"], "", "0a")), None);
        for wrong in [
            theirs(&["a", "b"], "", "0b"),
            theirs(&["b", "a"], "", "0a"),
            theirs(&["a"], "", "0a"),
            theirs(&["a", "b"], "why", "0a"),
        ] {
            assert!(difference(&right, &wrong).is_some(), "{wrong:?}");
        }
        let failed = ours(&["a"], "a patch for another font", "0a");
        assert_eq!(difference(&failed, &theirs(&["a", "b"], "why", "00")), None);
        assert!(difference(&failed, &theirs(&["a"], "", "0a")).is_some());
    }

    /// spec 064 FR25: what a case says of a profile, and that nothing else is an end.
    #[test]
    fn ends_of_cases() {
        let lines = |lines: &[&str]| end_of(&lines.iter().map(|line| line.to_string()).collect::<Vec<_>>());
        let end = |asked: &[&str], font: Option<&str>| End {
            asked: asked.iter().map(|url| url.to_string()).collect(),
            font: font.map(str::to_string),
        };
        assert_eq!(lines(&["asks a b", "font 7"]).unwrap(), end(&["a", "b"], Some("7")));
        assert_eq!(lines(&["asks", "fails"]).unwrap(), end(&[], None));
        assert!(
            lines(&["asks a"]).is_err() && lines(&["a", "fails"]).is_err() && lines(&["asks", "7"]).is_err()
        );
        assert_eq!(ours(&["a"], "complete", "0a").end("7".to_string()), end(&["a"], Some("7")));
        assert_eq!(ours(&["a"], "why", "0a").end("7".to_string()), end(&["a"], None));
        assert!(client_of("firefox").is_err());
    }
}
