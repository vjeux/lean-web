//! `cargo xtask conformance <suite> [<slice>...]`: the upstream suites on the semantics (spec 004).
//! The suites are in `crates/conformance`; this file gives them the version set's inputs, the built
//! runner and the limits.

use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::long_runs::{self, LongRuns};
use conformance::{Budgets, Expectations, Limits, Long, Occasion, Options, Program, Summary, Test262, Whole};
use versions::{VersionSet, Versions};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::{clock, lake, own_suites, processes};

/// The suites there are.
pub const SUITES: &[&str] = &["test262"];

/// The Lean runner: a Lake executable, and where Lake puts it.
pub const RUNNER: (&str, &str) = ("lean-web-run", ".lake/build/bin/lean-web-run");

/// How far a run goes, unless the command line says otherwise.
const BUDGETS: &str = "tests/expectations/test262/budgets.toml";

pub fn conformance(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    if args.flag("report") {
        return report(repo, set);
    }
    if args.flag("landing") {
        let [suite, slices @ ..] = &args.positional[..] else { bail!("which suite: {}", SUITES.join(", ")) };
        return landing(repo, set, suite, slices);
    }
    let [suite, slices @ ..] = &args.positional[..] else { bail!("which suite: {}", SUITES.join(", ")) };
    let own = own_suites::is_name(suite).then(|| own_suites::find(repo, suite)).transpose()?;
    ensure!(suite == "test262" || own.is_some(), "the suite `{suite}` has no runner");
    let program = match args.value("runner") {
        _ if own.is_some() => {
            ensure!(args.value("runner").is_none(), "{suite} has its own runner");
            None
        }
        Some(other) => {
            ensure!(!args.flag("update"), "the expectations are written from the Lean runner only");
            println!("the results below are of the program {other}, not of the semantics");
            Some(Program { path: other.into(), args: Vec::new() })
        }
        None => Some(lean_runner(repo)?),
    };
    let number = |name: &str| -> Result<Option<u64>> {
        let read = |v: &str| v.parse().with_context(|| format!("--{name} is a number, not `{v}`"));
        args.value(name).map(read).transpose()
    };
    let update = args.flag("update");
    let occasion = match args.value("budget") {
        // A suite of a sub-project has one budget, and a landing has only some of its cases: whoever runs it by hand wants all of them.
        None if update || args.flag("last") || own.is_some() => Occasion::Cycle,
        None => Occasion::Landing,
        Some(name) => {
            let names = Occasion::ALL.map(Occasion::name).join(", ");
            let named = Occasion::ALL.into_iter().find(|occasion| occasion.name() == name);
            named.with_context(|| format!("--budget is one of {names}, not `{name}`"))?
        }
    };
    let is_changed = ["steps", "seconds"].iter().any(|n| args.value(n).is_some());
    ensure!(
        !update || occasion != Occasion::Landing && !is_changed,
        "the expectations are written with the cycle's budget, or the release's for what is cut short there"
    );
    let is_measuring = update && occasion == Occasion::Release;
    ensure!(is_measuring || args.value("why").is_none(), "--why is for `--budget release --update`");
    ensure!(
        occasion != Occasion::Release || own.as_ref().is_none_or(own_suites::OwnSuite::has_long_cases),
        "{suite} has one time for all cases: its crate names no `release`, the most seconds of those that the cycle does not wait for"
    );
    let resume = args.flag("resume");
    ensure!(
        !resume || is_committed(repo),
        "--resume goes on with the same code, and here it is in no commit"
    );
    let settings = Settings {
        log: log(repo, suite, set, args.value("runner").is_none(), occasion),
        program,
        why: args.value("why").map(str::to_string),
        slices: slices.to_vec(),
        if_present: args.flag("if-present"),
        last: args.flag("last"),
        resume,
        jobs: number("jobs")?
            .unwrap_or_else(|| if own.is_some() { jobs_of_a_crate() } else { default_jobs() }),
        occasion,
        steps: number("steps")?,
        seconds: number("seconds")?,
        update,
    };
    let is_ours = settings.program.is_none() || args.value("runner").is_none();
    let summary = match own {
        Some(own) => own.run(repo, set, settings)?,
        None => test262(repo, set, settings)?,
    };
    if is_ours && suite == "test262" {
        write_summary(repo, suite, set, occasion, &summary)?;
    }
    Ok(Verdict::pass_if(summary.unexpected == 0))
}

/// How the last run of a suite went, which the program of its crate writes, and this one for test262: whoever has started it as a process of its own reads it there. What ran with the release's budget is not the whole suite, and has a file of its own, as its log has.
pub fn summary_file(repo: &Repo, suite: &str, set: &str, occasion: Occasion) -> PathBuf {
    let before = if occasion == Occasion::Release { ".release" } else { "" };
    repo.path(format!("target/conformance/{}-{set}{before}.summary.json", suite.replace('/', "-")))
}

fn write_summary(repo: &Repo, suite: &str, set: &str, occasion: Occasion, summary: &Summary) -> Result<()> {
    let file = summary_file(repo, suite, set, occasion);
    std::fs::write(&file, serde_json::to_string(summary)?)
        .with_context(|| format!("writing {}", file.display()))
}

/// That of the last run.
pub fn last_summary(repo: &Repo, suite: &str, set: &str, occasion: Occasion) -> Result<Summary> {
    read_summary(&summary_file(repo, suite, set, occasion))
}

pub fn read_summary(file: &Path) -> Result<Summary> {
    let text = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
    serde_json::from_str(&text).with_context(|| format!("reading {}", file.display()))
}

/// What a landing runs of a suite: nothing unexpected, and no line left in the expectations that is not true any more (spec 004 FR5).
fn landing(repo: &Repo, set: &str, suite: &str, slices: &[String]) -> Result<Verdict> {
    if own_suites::is_name(suite) {
        ensure!(slices.is_empty(), "the crate of {suite} names what a landing runs of it");
        return own_suites::find(repo, suite)?.landing(repo, set);
    }
    ensure!(suite == "test262", "the suite `{suite}` has no runner");
    let whole = Settings::whole(repo, suite, set)?;
    let settings = Settings { slices: slices.to_vec(), occasion: Occasion::Landing, ..whole };
    let summary = test262(repo, set, settings)?;
    Ok(Verdict::pass_if(summary.unexpected == 0 && summary.stale == 0))
}

pub struct Settings {
    /// What answers; a suite of a sub-project has its own.
    pub program: Option<Program>,
    /// Where the results go: see `log`.
    pub log: PathBuf,
    pub slices: Vec<String>,
    pub if_present: bool,
    /// Take the results from the log, and run nothing.
    pub last: bool,
    /// Go on with a run that was cut off.
    pub resume: bool,
    pub jobs: u64,
    pub occasion: Occasion,
    /// Other limits than the occasion's budget has.
    pub steps: Option<u64>,
    pub seconds: Option<u64>,
    pub update: bool,
    /// Why some runs need more than the release's budget, for an update that finds new ones.
    pub why: Option<String>,
}

impl Settings {
    /// Everything that the expectations of a suite say runs, on the semantics, as in the cycle.
    pub fn whole(repo: &Repo, suite: &str, set: &str) -> Result<Settings> {
        let program = Some(lean_runner(repo)?);
        Ok(Settings { program, jobs: default_jobs(), ..Settings::own(repo, suite, set) })
    }

    /// The same for a suite of a sub-project.
    pub fn own(repo: &Repo, suite: &str, set: &str) -> Settings {
        Settings {
            program: None,
            log: log(repo, suite, set, true, Occasion::Cycle),
            slices: Vec::new(),
            if_present: false,
            last: false,
            resume: false,
            jobs: jobs_of_a_crate(),
            occasion: Occasion::Cycle,
            steps: None,
            seconds: None,
            update: false,
            why: None,
        }
    }
}

/// Run slices of test262, after making sure that the runner answers small programs as it should.
pub fn test262(repo: &Repo, set: &str, settings: Settings) -> Result<Summary> {
    let program = settings.program.context("nothing to ask")?;
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    let budgets = budgets(repo)?;
    let landing = budgets.of(Occasion::Landing).limits();
    let budget = match settings.occasion {
        // How long each takes is what such a run is to say, so each has as much as any may have.
        Occasion::Release if settings.update => long_runs::LONGEST,
        occasion => budgets.of(occasion).limits(),
    };
    let (limits, long) = if settings.steps.is_some() || settings.seconds.is_some() {
        // What the command line says holds for every run.
        let steps = settings.steps.unwrap_or(budget.steps);
        let time = settings.seconds.map_or(budget.time, Duration::from_secs);
        (Limits { steps, time, ..budget }, None)
    } else {
        // The runs that are not long have the rest of the memory, and before a release there are none.
        let free = processes::free_memory();
        let room = if settings.occasion == Occasion::Release { free / 10 * 9 } else { free / 2 };
        let long = Long { limits: budget, room, at_the_end: free / 10 * 9, expected: OF_A_LONG_RUN };
        (landing, (settings.occasion != Occasion::Landing).then_some(long))
    };
    if !settings.last {
        let cases = repo.path("target/conformance/protocol");
        let wrong = conformance::check_protocol(&program, limits, &cases)?;
        wrong.iter().for_each(|problem| println!("the runner's protocol: {problem}"));
        ensure!(wrong.is_empty(), "the runner does not answer as spec 004 FR18 says; nothing else was run");
    }
    let (suite, expectations) = of_test262(repo, set)?;
    let named = LongRuns::open(&repo.path(long_runs::FILE), "test262", settings.why.as_deref(), &today()?)?;
    let options = Options {
        expectations,
        set: set.name.to_string(),
        runner: program,
        slices: settings.slices,
        if_present: settings.if_present,
        last: settings.last,
        resume: settings.resume,
        jobs: usize::try_from(settings.jobs)?,
        occasion: settings.occasion,
        landing_steps: landing.steps,
        limits,
        long,
        shared: None,
        named: Some(named),
        update: settings.update,
        log: settings.log,
        origin: origin(repo),
    };
    conformance::drive(&suite, &options)
}

/// How the runs of test262 end by what is expected of them: nothing is run.
pub fn expected(repo: &Repo, set: VersionSet<'_>) -> Result<Summary> {
    let (suite, expectations) = of_test262(repo, set)?;
    conformance::expected(&suite, &expectations, set.name)
}

/// Every run of test262, with what its expectations say of it: nothing is run.
pub fn whole(repo: &Repo, set: VersionSet<'_>) -> Result<Whole> {
    let (suite, expectations) = of_test262(repo, set)?;
    conformance::whole(&suite, &expectations, set.name)
}

/// The suite, and where its expectations are.
fn of_test262(repo: &Repo, set: VersionSet<'_>) -> Result<(Test262, PathBuf)> {
    let expectations = repo.path("tests/expectations/test262");
    let suite = Test262 {
        suite: set.directory("test262")?,
        skips: expectations.join("skip.toml"),
        edition: set.version("ecma262")?.to_string(),
    };
    Ok((suite, expectations))
}

fn budgets(repo: &Repo) -> Result<Budgets> {
    let text = std::fs::read_to_string(repo.path(BUDGETS)).with_context(|| format!("reading {BUDGETS}"))?;
    Budgets::read(&text).with_context(|| format!("reading {BUDGETS}"))
}

/// Where the log of each suite is, with what it says at its end.
pub const RESULTS: &str = "target/conformance";

/// Where the results of a suite's last run are. Another runner than ours has a log of its own, so that
/// its results are never taken for the semantics'; and so has what runs with the release's budget, which is not the whole suite.
pub fn log(repo: &Repo, suite: &str, set: &str, ours: bool, occasion: Occasion) -> PathBuf {
    let suite = suite.replace('/', "-");
    let of = if ours { "" } else { ".other-runner" };
    let before = if occasion == Occasion::Release { ".release" } else { "" };
    repo.path(format!("target/conformance/{suite}-{set}{of}{before}.jsonl"))
}

/// The day, as `tests/long-runs.toml` writes it: `Dec 31 2026`.
fn today() -> Result<String> {
    Ok(day_of(clock::seconds()?))
}

/// The day of a time in seconds since 1970, in UTC.
fn day_of(seconds: u64) -> String {
    const MONTHS: [&str; 12] =
        ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
    let mut days = seconds / 86_400;
    let mut year = 1970;
    let is_leap = |year: u64| year.is_multiple_of(4) && !year.is_multiple_of(100) || year.is_multiple_of(400);
    while days >= 365 + u64::from(is_leap(year)) {
        days -= 365 + u64::from(is_leap(year));
        year += 1;
    }
    let lengths = [31, 28 + u64::from(is_leap(year)), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    let mut month = 0;
    while days >= lengths[month] {
        days -= lengths[month];
        month += 1;
    }
    format!("{} {} {year}", MONTHS[month], days + 1)
}

/// What is run: the commit, and whether something was changed since.
pub fn origin(repo: &Repo) -> String {
    match repo::output(repo.command("git").args(["rev-parse", "--short", "HEAD"])) {
        Ok(commit) if is_committed(repo) => format!("commit {}", commit.trim()),
        Ok(commit) => format!("commit {} with uncommitted changes", commit.trim()),
        Err(_) => "an unknown commit".to_string(),
    }
}

/// Whether all of what is run is in a commit, whose hash then says what it is.
fn is_committed(repo: &Repo) -> bool {
    repo::output(repo.command("git").args(["status", "--porcelain"])).is_ok_and(|changes| changes.is_empty())
}

/// The scoreboard of every suite, from its last run (spec 004 FR14).
fn report(repo: &Repo, set: &str) -> Result<Verdict> {
    let tags = repo::output(repo.command("git").args(["tag", "--list", "v*", "--sort=-version:refname"]))?;
    let release = tags.lines().next();
    let landing = budgets(repo)?.of(Occasion::Landing).steps;
    for suite in SUITES {
        let file = format!("tests/expectations/{suite}/{set}.txt");
        let expected =
            std::fs::read_to_string(repo.path(&file)).with_context(|| format!("reading {file}"))?;
        let expected = Expectations::read(&expected).with_context(|| format!("reading {file}"))?;
        let log = log(repo, suite, set, true, Occasion::Cycle);
        ensure!(log.exists(), "{suite} has not run here: `cargo xtask conformance {suite}`");
        let log = conformance::Log::of_last_run(&log)?;
        let released = match release {
            // A suite that came after the release has nothing to compare with.
            Some(tag) => match repo::output(repo.command("git").args(["show", &format!("{tag}:{file}")])) {
                Ok(text) => {
                    Some((tag, Expectations::read(&text).with_context(|| format!("{file} at {tag}"))?))
                }
                Err(_) => None,
            },
            None => None,
        };
        let title = format!("{suite} with the version set `{set}`");
        let released = released.as_ref().map(|(tag, expected)| (*tag, expected));
        println!("{}", conformance::report(&title, &log, &expected, released, landing)?);
    }
    Ok(Verdict::Pass)
}

/// Build the Lean runner; the program that answers batches of requests.
pub fn lean_runner(repo: &Repo) -> Result<Program> {
    let known = Versions::load(&repo.root)?;
    let version = known.set(versions::DEFAULT_SET)?.version("cldr")?.to_string();
    let path = built_runner(repo)?;
    let locales = locale_data(repo, &version)?;
    let locales = locales.to_str().context("the path of the locale data is not UTF-8")?;
    let args = ["--host", "test262", "--locales", locales, "--batch"].map(str::to_string).to_vec();
    Ok(Program { path, args })
}

/// Build the Lean runner, and say where it is.
pub fn built_runner(repo: &Repo) -> Result<PathBuf> {
    let (name, path) = RUNNER;
    let lakefile = std::fs::read_to_string(repo.path("lakefile.toml")).context("reading lakefile.toml")?;
    ensure!(lakefile.contains(&format!("name = \"{name}\"")), "lakefile.toml has no executable `{name}` yet");
    ensure!(lake::lake(repo, &["--quiet"], &[name])? == Verdict::Pass, "{name} does not build");
    Ok(repo.path(path))
}

/// Unicode's locale data as the Lean runner reads it (spec 017 FR3): one file with all that a version of CLDR has.
pub fn locale_data(repo: &Repo, version: &str) -> Result<PathBuf> {
    let file = repo.path(format!("target/cldr/{version}.txt"));
    std::fs::create_dir_all(repo.path("target/cldr")).context("creating target/cldr")?;
    let mut write = repo::cargo(repo);
    write.args(["run", "--quiet", "--release", "--bin", "cldr", "--", "data", version]).arg(&file);
    repo::output(&mut write)?;
    Ok(file)
}

/// What is expected of the memory of a long run, in MiB: test262's property escapes have 100 to 700 for a quarter of an hour, and 1,800 to 3,100 in their last two minutes (Dec 31 2026). When too many are at
/// their end together, one gives way, and goes again with a place for what it had.
const OF_A_LONG_RUN: u64 = 2_000;

/// One runner per processor, as long as they have room in the half of the memory that the long runs leave.
pub fn default_jobs() -> u64 {
    processes::jobs(2 * OF_A_RUNNER)
}

/// A runner of a crate's suite for each processor: how many go at once is for the program of the crate to say, by what each run had the last time (`--together`).
fn jobs_of_a_crate() -> u64 {
    processors::share() as u64
}

/// What a runner takes for a run that is not long, in MiB: all of test262 takes 26 GB with 160 of them, which is 164 for each, and the largest 575 (Dec 30 2026).
const OF_A_RUNNER: u64 = 200;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 004 FR10: the committed budgets can be read, and a landing's runs fit in its five minutes (spec
    /// 002 FR10) even when one of them hangs.
    #[test]
    fn the_committed_budgets_are_read() {
        let budgets = budgets(&Repo::find().unwrap()).unwrap();
        assert!(budgets.of(Occasion::Landing).seconds <= 150);
    }

    /// spec 001 FR10: the committed list of long runs can be read, and a measurement says its day.
    #[test]
    fn the_committed_long_runs_are_read() {
        let file = Repo::find().unwrap().path(long_runs::FILE);
        LongRuns::open(&file, "test262", None, "").unwrap();
        for (seconds, day) in [
            (0, "Jan 1 1970"),
            (951_782_400, "Feb 29 2000"),
            (1_798_706_623, "Dec 31 2026"),
            (1_798_761_600, "Jan 1 2027"),
            (4_107_542_400, "Mar 1 2100"),
        ] {
            assert_eq!(day_of(seconds), day);
        }
    }

    /// spec 003 FR16, spec 002 FR13: a run that was cut off is gone on with by the same code only, and of code that is in no
    /// commit nobody knows whether it is the same.
    #[test]
    fn only_a_commit_goes_on() {
        let scratch = Scratch::new("origin");
        assert!(!is_committed(&Repo { root: scratch.0.path("nowhere") }));
        let commit = scratch.commit(&[("a", Some("1"))], "a");
        assert!(is_committed(&scratch.0));
        assert_eq!(origin(&scratch.0), format!("commit {commit}"));
        std::fs::write(scratch.0.path("a"), "2").unwrap();
        assert!(!is_committed(&scratch.0));
        assert_eq!(origin(&scratch.0), format!("commit {commit} with uncommitted changes"));
    }

    /// spec 004 FR14, spec 003 FR16: the scoreboard reads the results of the Lean runner on the whole suite. Those of any other program,
    /// which `--runner` runs to test the suite runner itself, are kept apart, and so are those with the release's budget.
    #[test]
    fn another_runner_has_its_own_log() {
        let repo = Repo { root: "/checkout".into() };
        for (ours, occasion, name) in [
            (true, Occasion::Cycle, "crypto-cavp-latest.jsonl"),
            (true, Occasion::Landing, "crypto-cavp-latest.jsonl"),
            (true, Occasion::Release, "crypto-cavp-latest.release.jsonl"),
            (false, Occasion::Cycle, "crypto-cavp-latest.other-runner.jsonl"),
            (false, Occasion::Release, "crypto-cavp-latest.other-runner.release.jsonl"),
        ] {
            let log = log(&repo, "crypto/cavp", "latest", ours, occasion);
            assert_eq!(log, PathBuf::from("/checkout/target/conformance").join(name));
        }
    }
}
