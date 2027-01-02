//! The runs that need more than a release gives every run: `tests/long-runs.toml` has each by the name of its test with what it was measured to take
//! and a limit of its own (spec 001 FR10, DEC-14). `cargo xtask conformance --budget release --update` measures them and writes the file.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::{Context as _, Result, ensure};
use serde::Deserialize;

use crate::budget::MOST;
use crate::expectations::{Cause, With};
use crate::log::Logged;
use crate::runner::Limits;

/// Where they are.
pub const FILE: &str = "tests/long-runs.toml";

/// The most that a listed run may take, and as much as each has while it is measured. The memory is that of every run.
pub const LONGEST: Limits =
    Limits { steps: 15_000_000_000, time: Duration::from_secs(4 * 60 * 60), memory: MOST.memory };

/// A listed test. Both of its runs have the limit.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LongRun {
    /// What its longest run took, and the most memory that one had, in MiB.
    pub steps: u64,
    pub seconds: u64,
    pub megabytes: u64,
    pub measured: String,
    /// Where a run of it is stopped.
    pub limit_steps: u64,
    pub limit_seconds: u64,
    pub why: String,
}

/// The listed tests by their suite and their path in it: `test262/built-ins/A/b.js`.
pub fn read(text: &str) -> Result<BTreeMap<String, LongRun>> {
    let all: BTreeMap<String, LongRun> = toml::from_str(text)?;
    for (test, run) in &all {
        run.check().with_context(|| format!("`{test}`"))?;
    }
    Ok(all)
}

/// About one and a half times what was measured, between what every run has and the most that any may have.
fn limit(measured: u64, every: u64, most: u64, step: u64) -> u64 {
    (measured + measured / 2).next_multiple_of(step).clamp(every, most)
}

impl LongRun {
    /// The line of a test whose runs took so much; none when no run of it that came to an end needs more than every run has. One that takes as many steps as its line says keeps that line, for the time is another
    /// one on each machine.
    fn of(runs: &[&Logged], before: Option<&LongRun>, why: &str, day: &str) -> Option<LongRun> {
        let has_ended = |run: &&&Logged| !Cause::seen(&run.verdict(), With::Release).is_cut_short();
        let ended: Vec<&&Logged> = runs.iter().filter(has_ended).collect();
        let steps = ended.iter().filter_map(|run| run.steps).max()?;
        let seconds = ended.iter().map(|run| run.seconds.ceil() as u64).max()?;
        let megabytes = ended.iter().filter_map(|run| run.megabytes).max().unwrap_or_default();
        if steps <= MOST.steps && seconds <= MOST.time.as_secs() {
            return None;
        }
        if let Some(before) = before.filter(|line| line.steps == steps && seconds <= line.limit_seconds) {
            return Some(before.clone());
        }
        Some(LongRun {
            steps,
            seconds,
            megabytes,
            measured: day.to_string(),
            limit_steps: limit(steps, MOST.steps, LONGEST.steps, 10_000_000),
            limit_seconds: limit(seconds, MOST.time.as_secs(), LONGEST.time.as_secs(), 60),
            why: before.map_or(why, |line| &line.why).to_string(),
        })
    }

    /// Where a run of it is stopped, with the memory that every run has.
    pub fn limits(&self) -> Limits {
        let time = Duration::from_secs(self.limit_seconds);
        Limits { steps: self.limit_steps, time, memory: MOST.memory }
    }

    fn check(&self) -> Result<()> {
        ensure!(!self.measured.trim().is_empty(), "does not say when it was measured");
        ensure!(!self.why.trim().is_empty(), "has no reason");
        let (steps, seconds) = (MOST.steps, MOST.time.as_secs());
        ensure!(
            self.steps > steps || self.seconds > seconds,
            "takes {} steps and {} seconds, and every run may take {steps} and {seconds} in a release",
            self.steps,
            self.seconds
        );
        let is_about = |limit: u64, measured: u64, every: u64, most: u64| {
            let half_more = measured + measured / 2;
            let is_so = limit >= measured / 10 * 14 && limit <= measured.div_ceil(10) * 16;
            limit <= most
                && (is_so || limit == every && half_more <= every || limit == most && half_more >= most)
        };
        ensure!(
            is_about(self.limit_steps, self.steps, steps, LONGEST.steps),
            "a limit of {} steps is not about 1.5 times {}, with at least {steps} and at most {}",
            self.limit_steps,
            self.steps,
            LONGEST.steps
        );
        let most = LONGEST.time.as_secs();
        ensure!(
            is_about(self.limit_seconds, self.seconds, seconds, most),
            "a limit of {} seconds is not about 1.5 times {}, with at least {seconds} and at most {most}",
            self.limit_seconds,
            self.seconds
        );
        Ok(())
    }
}

/// The listed tests of a suite, in the file that has those of all suites.
#[derive(Clone, Debug)]
pub struct LongRuns {
    file: PathBuf,
    suite: String,
    /// By their paths in the suite.
    pub tests: BTreeMap<String, LongRun>,
    others: BTreeMap<String, LongRun>,
    /// What an update says of those that had no line: why they take so long, and when they were measured.
    why: String,
    day: String,
}

impl LongRuns {
    pub fn open(file: &Path, suite: &str, why: Option<&str>, day: &str) -> Result<LongRuns> {
        let text = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
        let all = read(&text).with_context(|| format!("reading {}", file.display()))?;
        let (mut tests, mut others) = (BTreeMap::new(), BTreeMap::new());
        for (name, line) in all {
            match name.strip_prefix(suite).and_then(|rest| rest.strip_prefix('/')) {
                Some(test) => tests.insert(test.to_string(), line),
                None => others.insert(name, line),
            };
        }
        let why = why.unwrap_or_default().trim().to_string();
        Ok(LongRuns { file: file.into(), suite: suite.into(), tests, others, why, day: day.into() })
    }

    /// The lines after these runs. A test that did not run keeps its own.
    pub fn measured(&self, runs: &[Logged]) -> BTreeMap<String, LongRun> {
        let mut of: BTreeMap<&str, Vec<&Logged>> = BTreeMap::new();
        for run in runs {
            of.entry(&run.test).or_default().push(run);
        }
        let mut lines = self.tests.clone();
        for (test, runs) in of {
            let before = lines.remove(test);
            if let Some(line) = LongRun::of(&runs, before.as_ref(), &self.why, &self.day) {
                lines.insert(test.to_string(), line);
            }
        }
        lines
    }

    /// Whether each of these lines can be written: a run has more than others only with a reason, which a person says.
    pub fn check(&self, lines: &BTreeMap<String, LongRun>) -> Result<()> {
        let without: Vec<&str> =
            lines.iter().filter(|(_, line)| line.why.is_empty()).map(|(test, _)| test.as_str()).collect();
        if let [first, others @ ..] = &without[..] {
            anyhow::bail!(
                "{first} and {} other tests need more than the release's budget, and nothing says why: `--why <text>` does, and with `--last` nothing runs again",
                others.len()
            );
        }
        lines.iter().try_for_each(|(test, line)| line.check().with_context(|| format!("`{test}`")))
    }

    pub fn write(&self, lines: &BTreeMap<String, LongRun>) -> Result<()> {
        let own = lines.iter().map(|(test, line)| (format!("{}/{test}", self.suite), line));
        let all = self.others.iter().map(|(name, line)| (name.clone(), line)).chain(own);
        std::fs::write(&self.file, print(&all.collect()))
            .with_context(|| format!("writing {}", self.file.display()))?;
        println!("wrote {}", self.file.display());
        Ok(())
    }
}

/// The text of the file.
fn print(all: &BTreeMap<String, &LongRun>) -> String {
    let mut text = "\
# The tests whose runs need more than a release gives every run, a billion steps and 30 minutes, each with what its longest run was measured to take and with where\n\
# its runs are stopped: at about one and a half times that, and at most 15 billion steps and 4 hours. The memory, in MiB, is at most 16,384 for each (spec 001 FR10,\n\
# DEC-14). `cargo xtask conformance <suite> --budget release --update --why <text>` measures them and writes this file; the release check runs them.\n"
        .to_string();
    for (name, line) in all {
        let LongRun { steps, seconds, megabytes, measured, limit_steps, limit_seconds, why } = line;
        let [name, measured, why] = [name, measured, why].map(|text| toml::Value::String(text.clone()));
        let [steps, seconds, megabytes, limit_steps, limit_seconds] =
            [steps, seconds, megabytes, limit_steps, limit_seconds].map(|number| grouped(*number));
        text += &format!(
            "{name} = {{ steps = {steps}, seconds = {seconds}, megabytes = {megabytes}, measured = {measured}, limit_steps = {limit_steps}, \
             limit_seconds = {limit_seconds}, why = {why} }}\n"
        );
    }
    text
}

/// A number with its thousands apart.
fn grouped(number: u64) -> String {
    let digits = number.to_string();
    let mut out = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            out.push('_');
        }
        out.push(digit);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::judge::Status;
    use crate::runs::Mode;

    const TEXT: &str = "[\"test262/a/b.js\"]\nsteps = 2_000_000_000\nseconds = 2_000\nmegabytes = 900\nmeasured = \"Dec 29 2026\"\n\
        limit_steps = 3_000_000_000\nlimit_seconds = 3_000\nwhy = \"a loop\"\n";

    /// spec 001 FR10: a run has a limit of its own only by name, with its measurement, a limit of about 1.5 times that, and a reason; and none may
    /// take more than 15 billion steps and 4 hours.
    #[test]
    fn long_runs_have_measurements() {
        assert_eq!(read(TEXT).unwrap()["test262/a/b.js"].limit_steps, 3_000_000_000);
        for (from, to, why) in [
            (
                "steps = 2_000_000_000\nseconds = 2_000",
                "steps = 900_000_000\nseconds = 1_800",
                "every run may take",
            ),
            ("limit_steps = 3_000_000_000", "limit_steps = 2_000_000_000", "is not about 1.5 times"),
            ("limit_steps = 3_000_000_000", "limit_steps = 6_000_000_000", "is not about 1.5 times"),
            ("limit_seconds = 3_000", "limit_seconds = 1_999", "a limit of 1999 seconds"),
            ("limit_seconds = 3_000", "limit_seconds = 14_401", "at most 14400"),
            ("why = \"a loop\"", "why = \" \"", "has no reason"),
            ("measured = \"Dec 29 2026\"", "measured = \"\"", "when it was measured"),
            ("why = \"a loop\"", "", "missing field `why`"),
            ("megabytes = 900\n", "", "missing field `megabytes`"),
            ("why = \"a loop\"", "why = \"a loop\"\nminutes = 1", "unknown field"),
        ] {
            assert!(TEXT.contains(from), "{from}");
            let error = format!("{:#}", read(&TEXT.replacen(from, to, 1)).unwrap_err());
            assert!(error.contains(why), "`{to}`: {error}");
        }
        // One and a half times twelve billion is more than any run may have, and then the most is its limit.
        let most = |limit: &str| {
            read(&TEXT.replace("= 2_000_000_000", "= 12_000_000_000").replace("3_000_000_000", limit))
        };
        assert!(format!("{:#}", most("18_000_000_000").unwrap_err()).contains("at most 15000000000"));
        assert!(most("15_000_000_000").is_ok() && most("14_000_000_000").is_err());
        // One that only takes long has the steps of every run.
        let slow = TEXT.replace("= 2_000_000_000", "= 500_000_000").replace("3_000_000_000", "1_000_000_000");
        assert!(read(&slow).is_ok());
    }

    /// spec 001 FR10, spec 004 FR10: an update writes the line of each test from its longest run that has come to an end, takes away one that is not needed any more, leaves what did not run alone, and asks for a
    /// reason. A line whose test takes as many steps as before stays as it is.
    #[test]
    fn long_runs_are_measured() {
        let file = std::env::temp_dir().join(format!("lean-web-long-runs-{}.toml", std::process::id()));
        let other = TEXT.replace("test262/a/b.js", "other/x");
        let old = TEXT.replace("b.js", "old.js");
        std::fs::write(&file, format!("# old\n{TEXT}{old}{other}")).unwrap();
        let run = |test: &str, mode, status, steps, seconds| Logged {
            test: test.into(),
            mode,
            status,
            why: if status == Status::Timeout { "out of steps".into() } else { String::new() },
            steps: Some(steps),
            seconds,
            megabytes: Some(700),
            parts: Vec::new(),
        };
        let runs = [
            run("a/b.js", Mode::Strict, Status::Pass, 2_000_000_000, 2_500.0),
            run("a/new.js", Mode::Strict, Status::Pass, 1_200_000_000, 800.5),
            run("a/new.js", Mode::NonStrict, Status::Pass, 1_100_000_000, 700.0),
            run("a/cut.js", Mode::Strict, Status::Timeout, 15_000_000_000, 9_000.0),
            run("a/half.js", Mode::Strict, Status::Timeout, 15_000_000_000, 9_000.0),
            run("a/half.js", Mode::NonStrict, Status::Fail, 14_000_000_000, 9_000.0),
            run("a/short.js", Mode::Strict, Status::Pass, 900_000_000, 700.0),
        ];
        let without = LongRuns::open(&file, "test262", None, "Dec 31 2026").unwrap();
        let lines = without.measured(&runs);
        assert_eq!(lines.keys().collect::<Vec<_>>(), ["a/b.js", "a/half.js", "a/new.js", "a/old.js"]);
        let error = without.check(&lines).unwrap_err().to_string();
        assert!(error.starts_with("a/half.js and 1 other tests need more"), "{error}");
        let with = LongRuns::open(&file, "test262", Some("goes \"far\""), "Dec 31 2026").unwrap();
        let lines = with.measured(&runs);
        with.check(&lines).unwrap();
        assert_eq!((lines["a/b.js"].seconds, lines["a/b.js"].why.as_str()), (2_000, "a loop"));
        let new = &lines["a/new.js"];
        assert_eq!((new.steps, new.seconds, new.megabytes), (1_200_000_000, 801, 700));
        assert_eq!((new.limit_steps, new.limit_seconds), (1_800_000_000, 1_800));
        assert_eq!(lines["a/half.js"].limits(), Limits { time: Duration::from_secs(13_500), ..LONGEST });
        with.write(&lines).unwrap();
        let written = std::fs::read_to_string(&file).unwrap();
        assert_eq!(written.lines().filter(|line| !line.starts_with('#')).count(), 5);
        assert!(
            written.contains("\"test262/a/new.js\" = { steps = 1_200_000_000, seconds = 801, "),
            "{written}"
        );
        let again = LongRuns::open(&file, "test262", None, "").unwrap();
        assert_eq!(again.tests, lines);
        assert!(read(&written).unwrap().contains_key("other/x"));
        // With fewer steps than every run has, a test needs no line.
        assert!(!again.measured(&[run("a/b.js", Mode::Strict, Status::Pass, 5, 1.0)]).contains_key("a/b.js"));
        std::fs::remove_file(&file).unwrap();
    }
}
