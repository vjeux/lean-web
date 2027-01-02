//! `cargo xtask differential <engine>`: the semantics against a real engine (spec 004 FR6): programs that nobody
//! wrote, which `crates/differential` makes and compares, and Numbers one operation at a time (spec 012 FR10), which
//! `crates/numbers` does. `differential <sub-project>/<name>` is a comparison of a sub-project (`own_comparisons`).

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::{clock, examples, lake, own_comparisons, processes, programs, suites};

/// The engines there are, and the profile that has to do as each does.
const PROFILES: [(&str, &str); 3] =
    [("node", "v8"), ("spidermonkey", "spidermonkey"), ("javascriptcore", "javascriptcore")];
pub const ENGINES: &[&str] = &[PROFILES[0].0, PROFILES[1].0, PROFILES[2].0];
/// What the main project compares, as `xtask/measures.toml` names it, each with what it reads of `external.toml`.
pub const OWN: &[(&str, &[&str])] = &[
    ("node", &["node"]),
    ("spidermonkey", &["node", "spidermonkey"]),
    ("javascriptcore", &["node", "javascriptcore"]),
    (PARSE, &["node", "test262", "spidermonkey", "javascriptcore"]),
    (NUMERIC, &["node"]),
    (LINES[0], &["node", "spidermonkey", "javascriptcore"]),
    (LINES[1], &["node", "spidermonkey", "javascriptcore"]),
    (LINES[2], &["node", "spidermonkey", "javascriptcore", "tzdb", "icu"]),
    (LINES[3], &["node", "spidermonkey", "javascriptcore", "ecma404", "json-checker"]),
    (LINES[4], &["node", "spidermonkey", "javascriptcore"]),
    (LINES[5], &["node", "spidermonkey", "javascriptcore"]),
];
/// The tests in which these are given wrong answers and refuse them, each with the crate that has it; none where a test is owed (`own_comparisons`).
pub const REFUSES: [(&str, &str, &str); 11] = [
    (PROFILES[0].0, PROGRAM, "answers_are_compared"),
    (PROFILES[1].0, PROGRAM, "answers_are_compared"),
    (PROFILES[2].0, PROGRAM, "answers_are_compared"),
    (PARSE, PROGRAM, "a_wrong_answer_about_a_text_is_found"),
    (NUMERIC, "crates/numbers/", "a_wrong_result_is_found"),
    (LINES[0], PROGRAM, "a_row_needs_an_engine_that_agrees"),
    (LINES[1], PROGRAM, "a_row_needs_an_engine_that_agrees"),
    (LINES[2], PROGRAM, "a_row_needs_an_engine_that_agrees"),
    (LINES[3], PROGRAM, "a_row_needs_an_engine_that_agrees"),
    (LINES[4], PROGRAM, "rows_about_locales_look_at_both_texts"),
    (LINES[5], PROGRAM, "a_rule_needs_all_else_to_be_the_same"),
];
const PROGRAM: &str = "crates/differential/";

/// Whether texts are programs, for all engines, and one operation on numbers at a time.
const PARSE: &str = "parse";
const NUMERIC: &str = "numbers";
/// Calls of Temporal, every year of its calendars, its time zones, texts of JSON, what is written in every locale, and calls of every built-in function, in all engines: a line each.
const LINES: [&str; 6] = ["temporal", "calendars", "zones", "json", "locales", "builtins"];
/// What the command line can name.
pub const NAMED: &[&str] =
    &[ENGINES[0], ENGINES[1], ENGINES[2], LINES[0], LINES[1], LINES[2], LINES[3], LINES[4], LINES[5]];

/// The Lean program that calculates: a Lake executable, and where Lake puts it.
pub const NUMBERS: (&str, &str) = ("lean-web-numbers", ".lake/build/bin/lean-web-numbers");

/// The calculations of the last run whose results differ, one on each line, as `--case` takes them.
const DIFFERENT: &str = "target/differential/numbers.txt";

/// The programs with what each profile prints.
const PROGRAMS: &str = "tests/profiles";

/// What the program `differential` is asked: its first argument, and the directory below `target/differential/` that has
/// what it finds, as small as it got (spec 003 Annex C).
#[derive(Clone, Copy)]
enum What {
    /// Whether an engine does the same.
    Engine(usize),
    /// Whether every engine takes a text for a program.
    Parse,
    /// Whether each engine and profile does what the kept programs say.
    Profiles,
    /// What all engines say of a line.
    Lines(usize),
}

impl What {
    /// An engine, or what is compared line by line in all of them.
    fn named(name: &str) -> Result<What> {
        let at = |names: &[&str]| names.iter().position(|own| *own == name);
        let found = at(ENGINES).map(What::Engine).or_else(|| at(&LINES).map(What::Lines));
        found.with_context(|| format!("no comparison `{name}`"))
    }

    fn argument(self) -> &'static str {
        match self {
            What::Engine(at) => PROFILES[at].1,
            What::Parse => PROFILES[0].1,
            What::Profiles => "profiles",
            What::Lines(at) => LINES[at],
        }
    }

    fn found(self) -> String {
        let name = match self {
            What::Engine(at) => PROFILES[at].0,
            What::Parse => "parse",
            What::Profiles => "profiles",
            What::Lines(at) => LINES[at],
        };
        format!("target/differential/{name}")
    }

    /// How many go at once: one for each processor, as long as they have room.
    fn jobs(self) -> u64 {
        match self {
            What::Lines(4) => processes::jobs(OF_LOCALES),
            _ => suites::default_jobs(),
        }
    }
}

/// What a job of `locales` takes, in MiB: one runner of ours at a time, which keeps every locale that it has read and is ended after eight lines, and the three engines. In a run of 45 minutes with 100 jobs all of them together had 50 GB after 3 minutes and
/// 65 GB at the end; a runner had 329 MB at most, and JavaScriptCore, V8 and SpiderMonkey 152, 142 and 101 (Dec 31 2026). `profiles` and other commands beside it ask for the memory that is left, as this does.
const OF_LOCALES: u64 = 750;

/// How long a search goes on, unless the command line says otherwise.
const SECONDS: &str = "30";

pub fn differential(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    let now = now()?;
    let seed = args.value("seed").unwrap_or(&now);
    let seconds = args.value("seconds");
    if let Some(name) = args.positional.first().filter(|name| own_comparisons::is_name(name)) {
        ensure!(!args.flag("numbers"), "--numbers is for engines of JavaScript");
        let cases = args.values("case").iter().flat_map(|case| ["--case", case]);
        let options = ["--seed", seed, "--seconds", seconds.unwrap_or(SECONDS)].into_iter().chain(cases);
        return own_comparisons::find(repo, name)?.run(repo, set, &options.collect::<Vec<_>>());
    }
    let cases = args.values("case").iter().flat_map(|case| ["--case", case]);
    if args.flag("numbers") {
        let options = ["--seed", seed, "--seconds", seconds.unwrap_or("0")];
        return numbers(repo, set, options.into_iter().chain(cases).collect());
    }
    let name = args.positional.first().map_or(ENGINES[0], String::as_str);
    let what = if args.flag("parse") { What::Parse } else { What::named(name)? };
    let options = ["--seed", seed, "--seconds", seconds.unwrap_or(SECONDS)];
    Ok(Verdict::pass_if(programs(repo, set, what, options.into_iter().chain(cases).collect())?))
}

/// `cargo xtask profiles [--update] [<file>...]`: hold programs to what they say each profile prints (spec 002 FR1,
/// spec 012 FR8).
pub fn profiles(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    hold_profiles(repo, set, args.positional.clone(), args.flag("update"))
}

/// Hold these programs to what they say, or all there are, or make them say it.
pub fn hold_profiles(repo: &Repo, set: &str, named: Vec<String>, update: bool) -> Result<Verdict> {
    examples::cases_are_in_a_commit(repo, &[format!("{PROGRAMS}/")])?;
    let mut paths = whole_paths(&named)?;
    if paths.is_empty() {
        // Those of another text than ECMA-262 have a folder of their own.
        let mut directories = vec![repo.path(PROGRAMS)];
        while let Some(directory) = directories.pop() {
            let entries =
                std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
            for entry in entries {
                let path = entry?.path();
                if path.is_dir() {
                    directories.push(path);
                } else if path.extension().is_some_and(|extension| extension == "js") {
                    paths.push(path.to_str().context("a path is not UTF-8")?.to_string());
                }
            }
        }
        paths.sort();
    }
    let update = update.then_some("--update");
    let cases = paths.iter().flat_map(|path| ["--case", path]);
    let options = update.into_iter().chain(cases).collect();
    Ok(Verdict::pass_if(programs(repo, set, What::Profiles, options)?))
}

/// Programs as an engine finds them from whatever directory it runs in.
fn whole_paths(named: &[String]) -> Result<Vec<String>> {
    let whole = |path: &String| {
        let found = Path::new(path).canonicalize().with_context(|| format!("no program {path}"))?;
        Ok(found.to_str().context("a path is not UTF-8")?.to_string())
    };
    named.iter().map(whole).collect()
}

/// A seed that was not there before, so that every run looks at something new. It is printed.
pub fn now() -> Result<String> {
    Ok(clock::milliseconds()?.to_string())
}

/// Compare for so many seconds, by a name of `OWN`; whether nothing differs.
pub fn compare(repo: &Repo, set: &str, name: &str, seed: &str, seconds: &str) -> Result<Verdict> {
    let options = vec!["--seed", seed, "--seconds", seconds];
    match name {
        NUMERIC => numbers(repo, set, options),
        PARSE => Ok(Verdict::pass_if(programs(repo, set, What::Parse, options)?)),
        _ => Ok(Verdict::pass_if(programs(repo, set, What::named(name)?, options)?)),
    }
}

/// Run the program `differential` with these options; whether all did as they should.
fn programs(repo: &Repo, set: &str, what: What, options: Vec<&str>) -> Result<bool> {
    let runner = suites::built_runner(repo)?;
    let versions = Versions::load(&repo.root)?;
    let picked = versions.set(set)?;
    let mut command = programs::not_for_speed(repo, "differential");
    command.arg(what.argument());
    command.arg("--lean").arg(runner).arg("--node").arg(node(repo, set)?);
    // The engines bring their own locale data: one version for all, or one for each of them in their order.
    let data = picked.versions_of_profiles("cldr")?;
    if let What::Lines(4) = what {
        println!(
            "the locale data of V8, SpiderMonkey and JavaScriptCore: {}; {} jobs",
            data.join(", "),
            what.jobs()
        );
    }
    for version in data {
        command.arg("--locales").arg(suites::locale_data(repo, version)?);
    }
    // They say what they do where Node differs. One that is not there is not asked.
    for engine in ["spidermonkey", "javascriptcore"] {
        match picked.if_there(engine)? {
            Some(directory) => drop(command.arg(format!("--{engine}")).arg(directory.join("shell"))),
            None => println!("without {engine}, which is not fetched"),
        }
    }
    command.arg("--directory").arg(repo.path(what.found()));
    if let What::Parse = what {
        let edition = repo.path("spec-data/ecma262").join(picked.version("ecma262")?);
        command.arg("--parse").arg(picked.directory("test262")?).arg("--edition").arg(edition);
        command.arg("--skips").arg(repo.path("tests/expectations/test262/skip.toml"));
        command.arg("--known").arg(repo.path(PROGRAMS));
    }
    if let What::Lines(2) = what {
        command.arg("--zones").arg(picked.directory("tzdb")?.join("tzdata"));
        let icu = picked.directory_of_profiles("icu")?.join("icu4c/source/tools/tzcode/icuzones");
        command.arg("--icu-zones").arg(icu);
    }
    if let What::Lines(3) = what {
        command.arg("--json").arg(picked.directory("ecma404")?.join("spec.html"));
        command
            .arg("--texts")
            .arg(picked.directory("json-checker")?.join("jsonchecker/adversarial/issue150"));
    }
    command.args(["--jobs", &what.jobs().to_string()]).args(options);
    // The time zone is the host's (§21.4.1.19), and the semantics' runner has UTC.
    command.env("TZ", "UTC");
    match command.status().context("running differential")?.code() {
        Some(0) => Ok(true),
        Some(1) => Ok(false),
        _ => bail!("the comparison could not run"),
    }
}

/// Where a search leaves the programs that do something else in Node, and where the texts that are a program for one of the two alone.
pub fn found_of_node() -> [String; 2] {
    [What::Engine(0), What::Parse].map(What::found)
}

/// The cases that the last search has left in a directory, by their names. What a comparison needs while it runs is in a directory there.
pub fn cases(repo: &Repo, found: &str) -> Result<Vec<PathBuf>> {
    let directory = repo.path(found);
    let entries =
        std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut paths: Vec<PathBuf> =
        entries.flatten().map(|entry| entry.path()).filter(|path| path.is_file()).collect();
    paths.sort();
    Ok(paths)
}

/// Compare Numbers, with these options of the program `numbers`.
fn numbers(repo: &Repo, set: &str, options: Vec<&str>) -> Result<Verdict> {
    let (name, path) = NUMBERS;
    ensure!(lake::lake(repo, &["--quiet"], &[name])? == Verdict::Pass, "{name} does not build");
    let different = repo.path(DIFFERENT);
    std::fs::create_dir_all(different.parent().context("the file has a directory")?)?;
    let mut command = repo::cargo(repo);
    command.args(programs::run_of("numbers"));
    command.arg("--node").arg(node(repo, set)?).arg("--lean").arg(repo.path(path));
    command.arg("--different").arg(different).args(options);
    Ok(Verdict::pass_if(repo::run(&mut command)?))
}

/// The calculations of the last run whose results differ.
pub fn differing(repo: &Repo) -> Result<Vec<String>> {
    let text =
        std::fs::read_to_string(repo.path(DIFFERENT)).with_context(|| format!("reading {DIFFERENT}"))?;
    Ok(text.lines().map(str::to_string).collect())
}

/// The Node of a version set.
fn node(repo: &Repo, set: &str) -> Result<PathBuf> {
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    let program = format!("release/node-v{}-linux-x64/bin/node", set.version("node")?);
    Ok(set.directory("node")?.join(program))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    /// spec 003 FR16, spec 004 FR6: what one comparison finds, another does not take for its own or clear away.
    #[test]
    fn each_comparison_has_a_place_for_its_finds() {
        let lines = [What::Lines(0), What::Lines(1), What::Lines(2)];
        let engines = [What::Engine(0), What::Engine(1), What::Engine(2)];
        let all: Vec<What> = engines.into_iter().chain([What::Parse, What::Profiles]).chain(lines).collect();
        let places: BTreeSet<String> = all.iter().copied().map(What::found).collect();
        assert_eq!(places.len(), all.len());
        assert!(places.contains("target/differential/node") && places.contains("target/differential/parse"));
        assert!(!places.contains(DIFFERENT));
    }

    /// spec 012 FR8, spec 004 FR20: a program that is named by hand is found by an engine that runs in another directory.
    #[test]
    fn named_programs_are_found_from_anywhere() {
        let paths = whole_paths(&["Cargo.toml".to_string()]).unwrap();
        assert!(Path::new(&paths[0]).is_absolute() && paths[0].ends_with("/xtask/Cargo.toml"), "{paths:?}");
        assert!(whole_paths(&["no.js".to_string()]).is_err());
    }
}
