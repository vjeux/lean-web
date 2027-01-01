#![forbid(unsafe_code)]
//! `differential <engine> --lean <program> --node <program> [--spidermonkey <directory>]
//! [--javascriptcore <directory>] --directory <directory> [--seed <n>] [--seconds <n>] [--jobs <n>]
//! [--case <file>]...`: programs that nobody wrote, on an engine and on the semantics with that engine's profile (spec
//! 004 FR6, FR7). Where they differ, the other engines that are given say what they do. With `--parse <test262>
//! --skips <file> --edition <directory>` all only say whether they take a text for a program (spec 015 FR7): the texts are
//! test262's files that are not on the skip list, those with a few tokens changed, and what the transcription of an edition
//! of ECMA-262 lets one write. With `--known <directory>`, a difference that a program there shows is counted, and nothing new.
//!
//! It writes a program for each seed from the first one on, as long as `--seconds`, and compares what the two do
//! with it. One that shows a difference is made as small as it gets and stays in the directory, as `<seed>.js`.
//! With `--case` it runs only those files.
//!
//! `differential profiles … [--update] --case <file>...` holds programs that somebody wrote to what they say each
//! profile prints (`profiles.rs`).

mod builtin_rows;
mod builtins;
mod compare;
mod garbage;
mod grammar;
mod json;
mod known;
mod lines;
mod locale_rows;
mod locales;
mod parse;
mod productions;
mod profiles;
mod rows;
mod tokens;
mod tree;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use conformance::{Limits, Program};

use compare::{Difference, Engine, Found, Ours, Sides, Way};
use grammar::{Grammar, Writer};
use tree::{Kind, Node};

/// The engines' side of the protocol, and what runs before each program.
const ENGINE: &str = include_str!("engine.js");
const PRELUDE: &str = include_str!("prelude.js");
/// What the grammar puts around what an engine is known to do otherwise: only the programs that it writes have that.
const WRITTEN: &str = include_str!("written.js");

/// What stops a program that nobody wrote. Most of them take less than a million steps, of which the prelude is the
/// larger part.
const LIMITS: Limits = Limits { steps: 3_000_000, time: Duration::from_secs(30), memory: 2048 };
/// What stops one that somebody chose.
const CHOSEN: Limits = Limits { steps: 30_000_000, time: Duration::from_secs(120), memory: 4096 };

/// How many programs that show a difference are made small, and in how many tries each. A text that is only parsed always
/// is: a try takes no time, and its shape says whether the difference is known.
const REDUCED: usize = 400;
/// How many of them are shown, the smallest first.
const SHOWN: usize = 10;
const TRIES: usize = 600;
const PARSED_TRIES: usize = 2000;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("differential: {e:#}");
            ExitCode::from(2)
        }
    }
}

#[derive(Default)]
struct Settings {
    /// The engine that new programs are compared with, by its profile, or `profiles`.
    engine: String,
    lean: PathBuf,
    /// Unicode's locale data for the semantics' runner: one file for all, or one for each engine in their order.
    locales: Vec<PathBuf>,
    node: PathBuf,
    spidermonkey: Option<PathBuf>,
    javascriptcore: Option<PathBuf>,
    update: bool,
    /// The test262 to take programs from that are only parsed, and the transcription whose grammar writes others.
    parse: Option<PathBuf>,
    skips: PathBuf,
    edition: PathBuf,
    /// Programs that show differences which are known.
    known: Option<PathBuf>,
    /// The files of the time zone database, whose names the lines about time zones have.
    zones: Option<PathBuf>,
    /// The file of the zones that only ICU has.
    icu_zones: Option<PathBuf>,
    /// The source of ECMA-404, whose grammar writes the lines about JSON, and texts of others for them.
    json: Option<PathBuf>,
    texts: PathBuf,
    directory: PathBuf,
    seed: u64,
    seconds: u64,
    jobs: usize,
    cases: Vec<PathBuf>,
}

fn settings(args: &[String]) -> Result<Settings> {
    let mut args = args.iter();
    let engine = args.next().context("no engine to compare with")?.clone();
    let mut settings = Settings { engine, jobs: 1, ..Settings::default() };
    while let Some(arg) = args.next() {
        if arg == "--update" {
            settings.update = true;
            continue;
        }
        let value = args.next().with_context(|| format!("{arg} needs a value"))?;
        match arg.as_str() {
            "--node" => settings.node = value.into(),
            "--lean" => settings.lean = value.into(),
            "--locales" => settings.locales.push(value.into()),
            "--spidermonkey" => settings.spidermonkey = Some(value.into()),
            "--javascriptcore" => settings.javascriptcore = Some(value.into()),
            "--directory" => settings.directory = value.into(),
            "--seed" => settings.seed = value.parse()?,
            "--seconds" => settings.seconds = value.parse()?,
            "--jobs" => settings.jobs = value.parse()?,
            "--case" => settings.cases.push(value.into()),
            "--parse" => settings.parse = Some(value.into()),
            "--skips" => settings.skips = value.into(),
            "--edition" => settings.edition = value.into(),
            "--known" => settings.known = Some(value.into()),
            "--zones" => settings.zones = Some(value.into()),
            "--icu-zones" => settings.icu_zones = Some(value.into()),
            "--json" => settings.json = Some(value.into()),
            "--texts" => settings.texts = value.into(),
            _ => bail!("no option {arg}"),
        }
    }
    let needed = [&settings.node, &settings.lean, &settings.directory];
    if settings.locales.is_empty() || needed.into_iter().any(|path| path.as_os_str().is_empty()) {
        bail!("--node, --lean, --locales and --directory have to be there");
    }
    Ok(settings)
}

fn run(args: &[String]) -> Result<bool> {
    let settings = settings(args)?;
    let work = settings.directory.join("work");
    std::fs::create_dir_all(&work).with_context(|| format!("creating {}", work.display()))?;
    let write = |name: &str, text: &str| -> Result<String> {
        let path = work.join(name);
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
        Ok(path.to_str().context("a path is not UTF-8")?.to_string())
    };
    let adapter = write("engine.js", ENGINE)?;
    let prelude = write(
        "prelude.js",
        &if settings.engine == PROFILES { PRELUDE.to_string() } else { format!("{PRELUDE}\n{WRITTEN}") },
    )?;
    let engines = engines(&settings, &adapter)?;
    let locales = |(engine, file): (&Engine, &PathBuf)| -> Result<(&'static str, String)> {
        Ok((engine.profile, file.to_str().context("a path is not UTF-8")?.to_string()))
    };
    let ours = Ours {
        runner: Program {
            path: settings.lean.clone(),
            args: ["--host", "test262"].map(str::to_string).to_vec(),
        },
        // One file is there for all.
        locales: ENGINES.iter().zip(settings.locales.iter().cycle()).map(locales).collect::<Result<_>>()?,
    };
    let sides = |thread: usize, limits: Limits| {
        let file = work.join(format!("{thread}.js"));
        Sides::new(&ours, &engines, limits, prelude.clone(), file)
    };
    if settings.engine == PROFILES {
        let (cases, jobs) = (&settings.cases, settings.jobs);
        return profiles::check(cases, &ours, &engines, CHOSEN, &prelude, jobs, settings.update);
    }
    if !settings.cases.is_empty() {
        return cases(&settings.cases, sides(0, CHOSEN));
    }
    let engine = ENGINES.iter().find(|engine| engine.profile == settings.engine);
    if let Some((_, about)) = lines::ABOUT.iter().find(|(name, _)| *name == settings.engine) {
        remove_programs(&settings.directory)?;
        let search = (settings.seed, settings.seconds, settings.jobs);
        let zones = match (&settings.zones, &settings.icu_zones) {
            (Some(files), Some(icu)) => lines::names_of_zones(files, icu)?,
            _ => Vec::new(),
        };
        let texts =
            settings.json.as_ref().map(|source| json::Texts::load(source, &settings.texts)).transpose()?;
        // The names of the first one are those that every engine is asked for.
        let locales = (*about == lines::About::Locales)
            .then(|| locales::Locales::load(settings.locales.first().context("there is no locale data")?));
        let from = lines::From { zones, texts, locales: locales.transpose()? };
        return lines::search(*about, (&ours, &engines), (&settings.directory, from), search);
    }
    let programs_of = match &settings.parse {
        Some(suite) => Programs::Parsed(parse::Programs::load(suite, &settings.skips, &settings.edition)?),
        None => Programs::Written(Grammar::load()?, engine.context("no engine to compare with")?.profile),
    };
    remove_programs(&settings.directory)?;
    let search = Search {
        settings: &settings,
        programs: programs_of,
        known: settings.known.as_deref().map(profiles::Known::load).transpose()?.unwrap_or_default(),
        started: Instant::now(),
        next: AtomicU64::new(settings.seed),
        tally: Mutex::default(),
    };
    std::thread::scope(|scope| {
        let (search, sides) = (&search, &sides);
        let threads: Vec<_> =
            (0..settings.jobs.max(1)).map(|i| scope.spawn(move || search.run(sides(i, LIMITS)))).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("no thread panicked"))
    })?;
    search.report()
}

/// What to do instead of comparing new programs with an engine.
const PROFILES: &str = "profiles";

/// The engines.
const ENGINES: [Engine; 3] = [
    Engine { name: "V8", profile: "v8" },
    Engine { name: "SpiderMonkey", profile: "spidermonkey" },
    Engine { name: "JavaScriptCore", profile: "javascriptcore" },
];

/// The engines that are there, each with the adapter that makes it a runner. The one to compare with comes first.
fn engines(settings: &Settings, adapter: &str) -> Result<Vec<(Engine, Program)>> {
    let args = |words: &[String]| words.iter().cloned().chain([adapter.to_string()]).collect();
    let [v8, spidermonkey, javascriptcore] = ENGINES;
    let modules = ["--experimental-vm-modules", "--no-warnings"].map(str::to_string);
    let mut engines = vec![(v8, Program { path: settings.node.clone(), args: args(&modules) })];
    if let Some(shell) = &settings.spidermonkey {
        // Its libraries are beside it.
        let words = [format!("LD_LIBRARY_PATH={}", shell.display()), shell.join("js").display().to_string()];
        engines.push((spidermonkey, Program { path: "env".into(), args: args(&words) }));
    }
    if let Some(shell) = &settings.javascriptcore {
        engines.push((javascriptcore, Program { path: shell.join("jsc"), args: args(&[]) }));
    }
    if ENGINES.iter().any(|engine| engine.profile == settings.engine) {
        let first = engines.iter().position(|(engine, _)| engine.profile == settings.engine);
        let first = first.with_context(|| format!("no engine `{}`, or it is not there", settings.engine))?;
        engines[..=first].rotate_right(1);
    }
    Ok(engines)
}

/// The programs in a directory.
fn programs(directory: &Path) -> Result<Vec<PathBuf>> {
    files(directory, &["js"])
}

/// Take away what an earlier run left there, which would pass for this one's.
fn remove_programs(directory: &Path) -> Result<()> {
    for path in programs(directory)? {
        std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
    }
    Ok(())
}

/// The files of a directory with one of these endings, by their names.
fn files(directory: &Path, endings: &[&str]) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut paths: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    paths.retain(|path| {
        path.extension().and_then(|own| own.to_str()).is_some_and(|own| endings.contains(&own))
    });
    paths.sort();
    Ok(paths)
}

/// What came of the programs.
#[derive(Default)]
struct Tally {
    same: usize,
    refused: usize,
    /// The seeds of those.
    too_long: Vec<u64>,
    unsupported: BTreeMap<String, usize>,
    /// How often a difference came up that a kept program shows, by the name of that.
    known: BTreeMap<String, usize>,
    different: Vec<Different>,
}

/// A program that shows a difference, as small as it got.
struct Different {
    seed: u64,
    text: String,
    difference: Difference,
}

/// Where new programs come from.
enum Programs {
    /// From the grammar, for the engine with this profile, and those about garbage collection.
    Written(Grammar, &'static str),
    /// Texts that are only parsed.
    Parsed(parse::Programs),
}

impl Programs {
    /// The program of a seed, and how it is run.
    fn program(&self, seed: u64) -> Result<(Node, Way)> {
        Ok(match self {
            Programs::Written(..) if garbage::is_for(seed) => {
                (garbage::program(seed), Way { mode: "non-strict", parse: false })
            }
            Programs::Written(grammar, profile) => {
                let (program, mode) = Writer::program(grammar, profile, seed);
                (program, Way { mode, parse: false })
            }
            Programs::Parsed(programs) => {
                let (text, mode) = programs.program(seed)?;
                (Node::text(Kind::Other, &text), Way { mode, parse: true })
            }
        })
    }
}

struct Search<'a> {
    settings: &'a Settings,
    programs: Programs,
    known: profiles::Known,
    started: Instant,
    next: AtomicU64,
    tally: Mutex<Tally>,
}

impl Search<'_> {
    /// Go on with the next seeds until the time is over.
    fn run(&self, mut sides: Sides) -> Result<()> {
        while self.started.elapsed() < Duration::from_secs(self.settings.seconds) {
            let seed = self.next.fetch_add(1, Ordering::Relaxed);
            let (program, way) = self.programs.program(seed)?;
            let found = sides.compare(&program.to_string(), way)?;
            let mut tally = self.tally.lock().expect("no thread panicked");
            let difference = match found {
                Found::Different(difference) => difference,
                other => {
                    match other {
                        Found::Refused => tally.refused += 1,
                        Found::TooLong => tally.too_long.push(seed),
                        Found::Unsupported(what) => *tally.unsupported.entry(what).or_default() += 1,
                        _ => tally.same += 1,
                    }
                    continue;
                }
            };
            let is_made_small = way.parse || tally.different.len() < REDUCED;
            drop(tally);
            // Each engine that does something else has its own reason, and is asked about the text that is left for that. One that is known makes no other known, and the text counts once.
            let (mut known, mut new) = (None, None);
            for difference in difference.each() {
                let (program, way, difference) = match is_made_small {
                    true => reduce(&mut sides, program.clone(), way, difference),
                    false => (program.clone(), way, difference),
                };
                let program = program.to_string();
                match self.known.name(&program, way.mode, &difference, &ENGINES) {
                    Some(name) => known = known.or(Some(name.to_string())),
                    None => new = new.or(Some((program, way, difference))),
                }
            }
            let Some((program, way, mut difference)) = new else {
                let name = known.context("a difference is known or new")?;
                let mut tally = self.tally.lock().expect("no thread panicked");
                *tally.known.entry(name).or_default() += 1;
                continue;
            };
            sides.ask_others(&program, way, &mut difference)?;
            let text = format!("{}{program}\n", head(way));
            let path = self.file(seed);
            std::fs::write(&path, &text).with_context(|| format!("writing {}", path.display()))?;
            let mut tally = self.tally.lock().expect("no thread panicked");
            tally.different.push(Different { seed, text, difference });
        }
        Ok(())
    }

    fn file(&self, seed: u64) -> PathBuf {
        self.settings.directory.join(format!("{seed}.js"))
    }

    /// Say what came of it; whether nothing differs.
    fn report(self) -> Result<bool> {
        let last = self.next.load(Ordering::Relaxed).saturating_sub(1);
        let mut tally = std::mem::take(&mut *self.tally.lock().expect("no thread panicked"));
        let not_there: usize = tally.unsupported.values().sum();
        let known: usize = tally.known.values().sum();
        let differ = tally.different.len();
        let named = tally.known.iter().map(|(name, count)| (name.as_str(), *count));
        let compared =
            conformance::Compared::of(Path::new("."), (tally.same + known + differ, differ), named)?;
        let left_out = match self.programs {
            Programs::Written(_, profile) => known::left_out(profile),
            Programs::Parsed(_) => Default::default(),
        };
        compared.without(Path::new("."), left_out)?.say()?;
        println!("seeds {} to {last}, in {} s", self.settings.seed, self.settings.seconds);
        println!(
            "{} programs did the same, {not_there} the same until something is not there yet, {} took too long, {} are \
             no programs for anybody; {} did something else",
            tally.same,
            tally.too_long.len(),
            tally.refused,
            tally.different.len()
        );
        if !tally.too_long.is_empty() {
            let seeds: Vec<String> = tally.too_long.iter().take(12).map(u64::to_string).collect();
            println!("  the seeds of those that took too long: {}", seeds.join(" "));
        }
        for (name, count) in &tally.known {
            println!("  {count} more differ as `{name}` says");
        }
        let mut unsupported: Vec<(String, usize)> = tally.unsupported.into_iter().collect();
        unsupported.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
        for (what, count) in unsupported.iter().take(12) {
            println!("  {count} need {what}");
        }
        tally.different.sort_by_key(|different| different.text.len());
        for Different { seed, text, difference } in tally.different.iter().take(SHOWN) {
            show(&self.file(*seed), text, difference);
        }
        if tally.different.len() > SHOWN {
            let more = tally.different.len() - SHOWN;
            println!("\n… and {more} more, in {}", self.settings.directory.display());
        }
        Ok(tally.different.is_empty())
    }
}

/// The smallest program that shows the same kind of difference, how it is run, and that difference.
fn reduce(sides: &mut Sides, program: Node, mut way: Way, first: Difference) -> (Node, Way, Difference) {
    let mut last = first.clone();
    let mut is_wanted = |text: &str, way: Way| {
        let Ok(Found::Different(found)) = sides.compare(text, way) else { return false };
        // What this engine does counts, and not what another does with it.
        match found.each().into_iter().find(|found| found.is_like(&first)) {
            Some(found) => {
                last = found;
                true
            }
            None => false,
        }
    };
    if !way.parse {
        let program = tree::reduce(program, TRIES, |node| is_wanted(&node.to_string(), way));
        return (program, way, last);
    }
    // What shows in strict code does not need the class, the function or the module that makes it strict. It may show there
    // only when it is small.
    let strict = Way { mode: "strict", ..way };
    let mut text = program.to_string();
    for _ in 0..2 {
        if way.mode != strict.mode && is_wanted(&text, strict) {
            way = strict;
        }
        text = tokens::reduce(&text, PARSED_TRIES, |text| is_wanted(text, way));
    }
    (Node::text(Kind::Other, &text), way, last)
}

fn show(file: &Path, text: &str, difference: &Difference) {
    let Difference { engine, what, line, ours, theirs, others, .. } = difference;
    let line = line.map_or(String::new(), |line| format!(", in line {line} of the output"));
    println!("\n{what}{line}; {}: {}", difference.verdict(), file.display());
    text.lines().for_each(|line| println!("    {line}"));
    let engines = others.iter().map(|(name, said)| (name.as_str(), said.as_str()));
    for (name, said) in [("the semantics", ours.as_str()), (engine, theirs)].into_iter().chain(engines) {
        println!("  {:<16}{said}", format!("{name}:"));
    }
}

/// What stands above a program in its file.
fn head(Way { mode, parse }: Way) -> String {
    format!("// mode: {mode}\n{}", if parse { "// parse\n" } else { "" })
}

/// How the program in a file is run, and the program. Without a word about it, it is a script that is not strict.
fn read(text: &str) -> (Way, &str) {
    let ways = ["strict", "non-strict", "module"].into_iter();
    let mut ways = ways.flat_map(|mode| [true, false].map(|parse| Way { mode, parse }));
    let found = ways.find_map(|way| Some((way, text.strip_prefix(&head(way))?)));
    found.unwrap_or((Way { mode: "non-strict", parse: false }, text))
}

/// Run these files, and say what each does.
fn cases(files: &[PathBuf], mut sides: Sides) -> Result<bool> {
    let mut is_same = true;
    for file in files {
        let text = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
        let (way, program) = read(&text);
        match sides.compare(program, way)? {
            Found::Different(mut difference) => {
                sides.ask_others(program, way, &mut difference)?;
                show(file, &text, &difference);
                is_same = false;
            }
            found => println!("{}: {found:?}", file.display()),
        }
    }
    Ok(is_same)
}
