//! The committed list of runs that do not pass, or not while a landing waits (spec 004 FR4, FR5, FR10): one
//! file per suite and version set, `tests/expectations/<suite>/<set>.txt`. The runs that say the same are
//! together in it, so the reasons can be counted and each can be dealt with as a whole.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::judge::{OUT_OF_MEMORY, Status, Verdict};
use crate::runs::Mode;

/// A run: a test and how it executes.
pub type Key = (String, Mode);

/// What stands between a run and a part of it that has an end of its own: a subtest of a page (spec 004 FR2).
const PART: &str = " | ";

/// A part of a run, as its key has it.
pub fn part_of(test: &str, name: &str) -> String {
    format!("{test}{PART}{name}")
}

/// The run that a part is of; nothing for a run itself.
fn whole_of(path: &str) -> Option<&str> {
    path.split_once(PART).map(|(test, _)| test)
}

/// A run as the output names it.
pub fn show_key((test, mode): &Key) -> String {
    format!("{test}{}", show_modes(&[*mode]))
}

fn show_modes(modes: &[Mode]) -> String {
    if modes == [Mode::Only] {
        return String::new();
    }
    let names: Vec<&str> = modes.iter().map(|mode| mode.name()).collect();
    format!(" [{}]", names.join(", "))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Expectations {
    /// The slices that are run: directories or files, from `test/`.
    pub slices: BTreeSet<String>,
    runs: BTreeMap<Key, Cause>,
    /// Directories in which every run is skipped for one reason, each with how many runs it has: until
    /// something is implemented, thousands of tests need it. Whatever else runs do is listed test by test.
    /// A run of which every part is skipped for one reason is such a directory of its parts.
    directories: BTreeMap<String, (usize, Cause)>,
}

/// Why a run is listed.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Cause {
    /// How the run ends. One that is listed and passes takes more steps than a landing waits for.
    pub status: Status,
    /// What the run says, on one line.
    pub why: String,
    /// What explains it: a page of this repository, a requirement or a decision, or a version. An explanation is
    /// about one way to go wrong, so the run has to go on saying the same.
    pub explained: Option<String>,
    /// With how much somebody saw it end so.
    #[serde(default)]
    pub with: With,
}

/// What explains that a file is not run which is there beside the tests: their license, or what they are.
pub const NO_TEST: &str = "no test";

/// What explains that a test is not run whose subject no edition of its standard has.
pub const NO_EDITION: &str = "spec 004 FR16";

/// With how much somebody has seen a run end, which the word says that the file has for it. Each has more than the one before.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum With {
    /// The cycle's budget.
    #[default]
    Cycle,
    /// What a release gives every run.
    Release,
    /// A limit of its own in `tests/long-runs.toml`.
    Named,
}

impl With {
    const ALL: [With; 3] = [With::Cycle, With::Release, With::Named];

    /// The word for a run that ends like this. One that passes, and not while a landing waits, has one for itself.
    fn word(self, status: Status) -> String {
        match (status, self) {
            (Status::Pass, With::Cycle) => "long".to_string(),
            (Status::Pass, With::Release) => "release".to_string(),
            (Status::Pass, With::Named) => "named".to_string(),
            (_, With::Cycle) => status.name().to_string(),
            (_, With::Release) => format!("{}-release", status.name()),
            (_, With::Named) => format!("{}-named", status.name()),
        }
    }

    /// What is said of a run that passes.
    fn passes(self) -> &'static str {
        match self {
            With::Cycle => "passes, with more steps than a landing waits for",
            With::Release => "passes with the release's budget, and not with the cycle's",
            With::Named => "passes with its limit in tests/long-runs.toml, and not with the release's budget",
        }
    }
}

impl Cause {
    /// What the file has to say about a run that ended like this; nothing about one that passes in at most
    /// `landing` steps.
    pub fn of(verdict: &Verdict, steps: Option<u64>, landing: u64) -> Option<Cause> {
        let is_short = steps.is_none_or(|steps| steps <= landing);
        (verdict.status != Status::Pass || !is_short).then(|| Cause::seen(verdict, With::Cycle))
    }

    /// What it has to say about one that somebody saw end like this with so much. Whatever needs more than the cycle's budget is listed, also when it passes.
    pub fn seen(verdict: &Verdict, with: With) -> Cause {
        let why = match verdict.status {
            Status::Pass => with.passes().to_string(),
            _ => verdict.why.replace('\n', " ").trim().to_string(),
        };
        Cause { status: verdict.status, why, explained: None, with }
    }

    /// Why a suite does not run something that is in its files. What it needs is not there yet, unless something is
    /// named that leaves it out for good: a decision, a requirement, `NO_TEST` or `NO_EDITION`.
    pub fn left_out(why: impl Into<String>, by: Option<&str>) -> Cause {
        let explained = by.map(str::to_string);
        Cause { status: Status::Skip, why: why.into(), explained, with: With::Cycle }
    }

    /// The word the file has for it.
    pub fn word(&self) -> String {
        self.with.word(self.status)
    }

    /// Whether the run goes on for longer than a landing lets it, as far as is known. One that is out of memory with the
    /// cycle's budget is that in a landing too, or stops before at another of its limits.
    pub fn is_slow(&self) -> bool {
        self.status == Status::Pass || self.is_for_a_release()
    }

    /// Whether the cycle does not see how the run ends: it is known to need more, or a limit cuts it short.
    pub fn is_for_a_release(&self) -> bool {
        self.with != With::Cycle || self.is_cut_short()
    }

    /// Whether a limit of time, steps or memory ended it.
    pub fn is_cut_short(&self) -> bool {
        self.status == Status::Timeout || self.why == OUT_OF_MEMORY
    }

    /// Whether a run that ends like `now` is one that this line is about. One that the cycle cuts short is such a one when somebody has seen how it ends with more.
    pub fn covers(&self, now: &Cause) -> bool {
        let is_so = self.status == now.status && (self.with == now.with || now.is_cut_short());
        self.is_beyond(now) || is_so && (self.explained.is_none() || self.why == now.why)
    }

    /// Whether this line says how a run ends with more than it had now, when the cycle's budget cut it short.
    fn is_beyond(&self, now: &Cause) -> bool {
        self.with != With::Cycle && now.with == With::Cycle && now.is_cut_short()
    }
}

impl std::fmt::Display for Cause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let explained = self.explained.as_ref().map_or(String::new(), |by| format!(" ({by})"));
        write!(f, "{}{explained}: {}", self.word(), self.why)
    }
}

/// How results differ from what is expected.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Comparison {
    /// Runs that should be listed and are not, or are listed as something else. They fail the suite.
    pub unexpected: Vec<Key>,
    /// Listed runs that pass now: their lines have to go.
    pub passing: Vec<Key>,
    /// Places in the file that name no run (any more), and directories with another number of runs than the
    /// file says.
    pub gone: Vec<String>,
}

/// Whether `test` is in `slice`.
pub fn is_in(test: &str, slice: &str) -> bool {
    let is_behind = |rest: &str| rest.is_empty() || rest.starts_with('/') || rest.starts_with(PART);
    test.strip_prefix(slice).is_some_and(is_behind)
}

/// What a test is in, the innermost first: a part in its run, and that in its directories.
fn around(path: &str) -> impl Iterator<Item = &str> {
    let whole = whole_of(path);
    let test = whole.unwrap_or(path);
    let directories = std::iter::successors(test.rsplit_once('/'), |(place, _)| place.rsplit_once('/'));
    whole.into_iter().chain(directories.map(|(directory, _)| directory))
}

impl Expectations {
    pub fn read(text: &str) -> Result<Expectations> {
        let mut read = Expectations::default();
        let mut cause = None;
        for (i, line) in text.lines().enumerate() {
            if !line.trim().is_empty() && !line.starts_with('#') {
                read.line(line, &mut cause).with_context(|| format!("line {}: `{line}`", i + 1))?;
            }
        }
        for name in read.directories.keys() {
            let is_covered = |path: &str| around(path).any(|directory| directory == name);
            let mut others = read.runs.keys().map(|(test, _)| test).chain(read.directories.keys());
            if let Some(other) = others.find(|path| is_covered(path)) {
                bail!("{other} is there twice: {name}/ is as well");
            }
        }
        Ok(read)
    }

    /// `run <slice>`; or `<status>: <why>`, with ` (<what explains it>)` before the colon where something does;
    /// or, after such a line and indented, a run that ends like that, or a directory in which every run does.
    fn line(&mut self, line: &str, cause: &mut Option<Cause>) -> Result<()> {
        if let Some(place) = line.strip_prefix("  ") {
            let cause = cause.as_ref().context("no reason before it")?;
            return self.place(place, cause);
        }
        if let Some(slice) = line.strip_prefix("run ") {
            ensure!(self.slices.insert(slice.trim().to_string()), "the slice is there twice");
            return Ok(());
        }
        let (word, rest) = line.split_at(line.find([' ', ':']).context("no reason")?);
        let mut words = Status::ALL.into_iter().flat_map(|status| With::ALL.map(|with| (status, with)));
        let (status, with) = words
            .find(|(status, with)| with.word(*status) == word)
            .with_context(|| format!("`{word}` is nothing that is listed"))?;
        let (explained, why) = match rest.strip_prefix(" (") {
            Some(rest) => {
                let (by, why) = rest.split_once("): ").context("no reason")?;
                ensure!(!by.trim().is_empty(), "nothing between the parentheses");
                (Some(by.to_string()), why)
            }
            None => (None, rest.strip_prefix(": ").context("no reason")?),
        };
        ensure!(!why.trim().is_empty(), "no reason");
        *cause = Some(Cause { status, why: why.trim().to_string(), explained, with });
        Ok(())
    }

    fn place(&mut self, place: &str, cause: &Cause) -> Result<()> {
        // Anything can stand in the name of a part, so this is the first question.
        if let Some(test) = whole_of(place) {
            ensure!(!test.contains(char::is_whitespace), "a run with parts has no modes, and no spaces");
            ensure!(!place[test.len() + PART.len()..].trim().is_empty(), "a part without a name");
            let key = (place.to_string(), Mode::Only);
            ensure!(self.runs.insert(key, cause.clone()).is_none(), "the run is there twice");
            return Ok(());
        }
        if let Some((directory, runs)) = place.split_once("/ (") {
            ensure!(cause.status == Status::Skip, "a run that is not skipped is listed by its test");
            let runs = runs.strip_suffix(" runs)").and_then(|runs| runs.parse().ok());
            let entry = (runs.context("how many runs does the directory have?")?, cause.clone());
            ensure!(self.directories.insert(directory.to_string(), entry).is_none(), "it is there twice");
            return Ok(());
        }
        // A suite of cases has no modes.
        let (test, modes) = match place.split_once(" [") {
            None => {
                ensure!(!place.contains(char::is_whitespace), "no modes");
                (place, vec![Mode::Only])
            }
            Some((test, modes)) => {
                let names = modes.strip_suffix(']').context("no modes")?.split(", ");
                let find = |name: &str| {
                    let mode = Mode::ALL.into_iter().find(|mode| mode.name() == name);
                    mode.with_context(|| format!("`{name}` is no mode"))
                };
                (test, names.map(find).collect::<Result<_>>()?)
            }
        };
        for mode in modes {
            let key = (test.to_string(), mode);
            ensure!(self.runs.insert(key, cause.clone()).is_none(), "the run is there twice");
        }
        Ok(())
    }

    /// The text of the file.
    pub fn print(&self, suite: &str, set: &str) -> String {
        // Only a suite with such runs has more than one budget.
        let of_a_release = match self.runs.values().any(|cause| cause.with != With::Cycle) {
            true => {
                "# What the cycle cuts short is listed as release or <status>-release when somebody has seen how it ends\n\
                 # with the release's budget, and as named or <status>-named with its limit in tests/long-runs.toml:\n\
                 # `--budget release --update` writes these lines (spec 001 FR10).\n#\n"
            }
            false => "",
        };
        let of_parts = match self.runs.keys().any(|(test, _)| whole_of(test).is_some()) {
            true => {
                "#   <page> | <subtest>, or <page>/ (<all its subtests> runs) when every one of them is skipped for one reason\n"
            }
            false => "",
        };
        let mut text = format!(
            "# {suite} with the version set `{set}`: the slices that run, and every run in them that does not\n\
             # pass, or not while a landing waits (spec 004 FR4, FR5, FR10), under what it says.\n\
             # `cargo xtask conformance {suite} --update` writes this file from a run with the cycle's budget;\n\
             # a commit that adds runs says why in its message.\n#\n\
             # <status>: <why>\n\
             # <status> (<what explains it>): <why>\n\
             #   <test> [<modes>], or only the name of a case that has none\n\
             #   <directory>/ (<all its runs> runs)\n\
             {of_parts}#\n\
             {of_a_release}\
             # What explains a run is a page of this repository, a requirement, or `after <version>` for a test\n\
             # of what came after that version (spec 004 FR16). It is written by hand, and stays as long as the\n\
             # run says the same.\n\n"
        );
        self.slices.iter().for_each(|slice| text.push_str(&format!("run {slice}\n")));
        let mut places: BTreeMap<&Cause, BTreeSet<(&str, String)>> = BTreeMap::new();
        for (directory, (runs, cause)) in &self.directories {
            places.entry(cause).or_default().insert((directory, format!("/ ({runs} runs)")));
        }
        let mut runs = self.runs.iter().peekable();
        while let Some(((test, mode), cause)) = runs.next() {
            let mut modes = vec![*mode];
            while let Some(((_, other), _)) = runs.next_if(|((t, _), c)| t == test && *c == cause) {
                modes.push(*other);
            }
            places.entry(cause).or_default().insert((test, show_modes(&modes)));
        }
        for (cause, places) in places {
            text.push_str(&format!("\n{cause}\n"));
            places.iter().for_each(|(name, runs)| text.push_str(&format!("  {name}{runs}\n")));
        }
        text
    }

    /// Whether every test of `slice` is run.
    pub fn runs(&self, slice: &str) -> bool {
        self.slices.iter().any(|known| is_in(slice, known))
    }

    /// What is expected of a run, if it is listed.
    pub fn of(&self, (test, mode): &Key) -> Option<&Cause> {
        let directory = || around(test).find_map(|directory| self.directories.get(directory));
        self.runs.get(&(test.clone(), *mode)).or_else(|| directory().map(|(_, cause)| cause))
    }

    /// The runs that are listed by their tests.
    pub fn listed(&self) -> impl Iterator<Item = (&Key, &Cause)> {
        self.runs.iter()
    }

    /// What is expected of a run with all its parts: of itself if that is listed, or else of one that is.
    pub fn of_all(&self, key: &Key) -> Option<&Cause> {
        let parts = || {
            let first = (part_of(&key.0, ""), key.1);
            let mut after =
                self.runs.range(first..).take_while(|((test, _), _)| whole_of(test) == Some(&key.0));
            after.next().map(|(_, cause)| cause)
        };
        self.of(key).or_else(|| self.directories.get(&key.0).map(|(_, cause)| cause)).or_else(parts)
    }

    /// How many runs are listed with a status.
    pub fn count(&self, status: Status) -> usize {
        let runs = self.runs.values().filter(|cause| cause.status == status).count();
        let directories = self.directories.values().filter(|(_, cause)| cause.status == status);
        runs + directories.map(|(runs, _)| runs).sum::<usize>()
    }

    /// How many more runs are listed here than in an earlier file, or as something worse: as something else that does not pass, or as one that passes with more than before.
    pub fn added(&self, before: &Expectations) -> usize {
        let is_no_worse = |before: &Cause, now: &Cause| match (before.status, now.status) {
            (Status::Pass, Status::Pass) => now.with <= before.with,
            (_, Status::Pass) => true,
            (before, now) => before == now,
        };
        let was = |key: &Key, cause: &Cause| before.of(key).is_some_and(|line| is_no_worse(line, cause));
        let runs = self.runs.iter().filter(|(key, cause)| !was(key, cause)).count();
        let directories = self.directories.iter().map(|(name, (runs, cause))| {
            // Any path in the directory says whether an outer one had it.
            if before.of(&(format!("{name}/x"), Mode::Strict)).is_some() {
                return 0;
            }
            let listed = before.runs.iter().filter(|((t, _), c)| is_in(t, name) && c.status == cause.status);
            let inner = before.directories.iter().filter(|(inner, _)| is_in(inner, name));
            runs.saturating_sub(listed.count() + inner.map(|(_, (runs, _))| runs).sum::<usize>())
        });
        runs + directories.sum::<usize>()
    }

    /// Everything that explains a run, once each.
    pub fn explanations(&self) -> BTreeSet<&str> {
        let causes = self.runs.values().chain(self.directories.values().map(|(_, cause)| cause));
        causes.filter_map(|cause| cause.explained.as_deref()).collect()
    }

    /// Compare what runs did, by what the file has to say about each, with what it says. `planned` is every
    /// run of `slices`; the ones without a result were not asked for. What parts a run has is known when it has a result: `results` has them then.
    pub fn compare(
        &self,
        slices: &[String],
        planned: &BTreeSet<Key>,
        results: &BTreeMap<Key, Option<Cause>>,
    ) -> Comparison {
        let mut comparison = Comparison::default();
        for (key, now) in results {
            match (self.of(key), now) {
                (None, None) => {}
                (Some(_), None) => comparison.passing.push(key.clone()),
                (Some(listed), Some(now)) if listed.covers(now) => {}
                // It passes, and is long.
                (Some(_), Some(now)) if now.status == Status::Pass => comparison.passing.push(key.clone()),
                (_, Some(_)) => comparison.unexpected.push(key.clone()),
            }
        }
        // A line outside of what runs at all is one that nobody looks at, and one about the parts of a run that had not its turn says nothing now.
        let is_left = |run: &str| {
            let key = (run.to_string(), Mode::Only);
            planned.contains(&key) && !results.contains_key(&key)
        };
        let was_run = |path: &str| {
            (slices.iter().any(|slice| is_in(path, slice)) || !self.runs(path))
                && !is_left(whole_of(path).unwrap_or(path))
        };
        let is_there = |key: &Key| planned.contains(key) || results.contains_key(key);
        let gone = self.runs.keys().filter(|key| !is_there(key) && was_run(&key.0));
        comparison.gone.extend(gone.map(show_key));
        let mut has: BTreeMap<&str, usize> = BTreeMap::new();
        for directory in planned.iter().flat_map(|(test, _)| around(test)) {
            *has.entry(directory).or_default() += 1;
        }
        for run in results.keys().filter_map(|(test, _)| whole_of(test)) {
            *has.entry(run).or_default() += 1;
        }
        for (name, (runs, _)) in self.directories.iter().filter(|(name, _)| was_run(name)) {
            let has = has.get(name.as_str()).copied().unwrap_or(0);
            if has != *runs {
                comparison.gone.push(format!("{name}/ with {runs} runs, for it has {has}"));
            }
        }
        comparison
    }

    /// Make the file say what running `slices` gave; `all` is every run of the suite. An explanation stays
    /// with a run that still goes wrong as it did; the result is the runs that lost theirs, because they go
    /// wrong in another way.
    pub fn update(
        &mut self,
        slices: &[String],
        all: &BTreeSet<Key>,
        results: &BTreeMap<Key, Option<Cause>>,
    ) -> Vec<Key> {
        let mut lost = Vec::new();
        let mut listed: Vec<(&Key, Cause)> = Vec::new();
        // The parts of a run that had its turn, and what is known of those of the others.
        let is_part = |key: &&Key| whole_of(&key.0).is_some();
        let has_ended = |run: &str| results.contains_key(&(run.to_string(), Mode::Only));
        let parts: BTreeSet<&Key> = results.keys().filter(is_part).collect();
        let is_known = |run: &str| !has_ended(run) && all.contains(&(run.to_string(), Mode::Only));
        let others = self.runs.iter().filter(|((test, _), _)| whole_of(test).is_some_and(is_known));
        let others: Vec<(Key, Cause)> = others.map(|(key, cause)| (key.clone(), cause.clone())).collect();
        let whole = self.directories.iter().filter(|(name, _)| is_known(name));
        let whole: Vec<(String, (usize, Cause))> =
            whole.map(|(name, entry)| (name.clone(), entry.clone())).collect();
        for key in all.iter().chain(parts.iter().copied()) {
            let before = self.of(key);
            let now = match results.get(key) {
                None => before.cloned(),
                Some(Some(now)) if before.is_some_and(|line| line.is_beyond(now)) => before.cloned(),
                Some(now) => now.clone().map(|mut now| {
                    if let Some(old) = before.filter(|old| old.explained.is_some()) {
                        match old.covers(&now) {
                            true => now.explained.clone_from(&old.explained),
                            false => lost.push(key.clone()),
                        }
                    }
                    now
                }),
            };
            listed.extend(now.map(|cause| (key, cause)));
        }
        (self.runs, self.directories) = compress(all, &parts, listed);
        self.runs.extend(others);
        self.directories.extend(whole);
        for slice in slices {
            if !self.runs(slice) {
                self.slices.retain(|known| !is_in(known, slice));
                self.slices.insert(slice.clone());
            }
        }
        lost
    }
}

/// List runs by their test, or, where every run of a directory is skipped for one reason, by the outermost
/// such directory.
#[allow(clippy::type_complexity)]
fn compress(
    all: &BTreeSet<Key>,
    parts: &BTreeSet<&Key>,
    listed: Vec<(&Key, Cause)>,
) -> (BTreeMap<Key, Cause>, BTreeMap<String, (usize, Cause)>) {
    let mut has: BTreeMap<&str, usize> = BTreeMap::new();
    for directory in all.iter().chain(parts.iter().copied()).flat_map(|(test, _)| around(test)) {
        *has.entry(directory).or_default() += 1;
    }
    // Parts are in their run only: how many there are is known where that has run, and a landing has some runs of a directory.
    let mut skipped: BTreeMap<(&str, &Cause), usize> = BTreeMap::new();
    for ((test, _), cause) in listed.iter().filter(|(_, cause)| cause.status == Status::Skip) {
        let most = if whole_of(test).is_some() { 1 } else { usize::MAX };
        around(test).take(most).for_each(|place| *skipped.entry((place, cause)).or_default() += 1);
    }
    // One test has at most two runs, and is not worth a directory.
    let whole = |directory: &str, cause: &Cause| {
        let runs = skipped.get(&(directory, cause)).copied().unwrap_or(0);
        (runs > 2 && runs == has[directory]).then_some(runs)
    };
    let (mut runs, mut directories) = (BTreeMap::new(), BTreeMap::new());
    for (key, cause) in &listed {
        let outermost = around(&key.0).filter_map(|d| Some((d, whole(d, cause)?))).last();
        match outermost {
            Some((directory, count)) => {
                drop(directories.insert(directory.to_string(), (count, cause.clone())))
            }
            None => drop(runs.insert((*key).clone(), cause.clone())),
        }
    }
    (runs, directories)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR2, FR5: a subtest is listed behind its run, whatever stands in its name, and a run whose subtests are all skipped for one reason once. What a file says of the subtests of a run
    /// that had not its turn stays as it is, and is nothing that is gone.
    #[test]
    fn parts_are_listed_behind_their_run() {
        let text = "run a\n\nfail: 1 is not 2\n  a/x.html?b=/c | f(a, \"b/ (3 runs)\") [strict] | 2\n\n\
            skip: unsupported: Blob\n  a/x.html?b=/c | the other\n  a/y.html/ (3 runs)\n";
        let read = Expectations::read(text).unwrap();
        assert!(read.print("wpt", "latest").ends_with(text), "{}", read.print("wpt", "latest"));
        assert!(read.print("wpt", "latest").contains("<page> | <subtest>"));
        for line in ["  a/z.html | ", "  a z | b", "  a/y.html | one", "  a/x.html?b=/c | the other"] {
            assert!(Expectations::read(&format!("{text}{line}\n")).is_err(), "`{line}` was accepted");
        }
        let run = |name: &str| key(name, Mode::Only);
        let (x, y, z) = (run("a/x.html?b=/c"), run("a/y.html"), run("a/z.html"));
        let word = |key: &Key| read.of_all(key).map(Cause::word);
        assert_eq!([&x, &y, &z].map(word), [Some("fail".to_string()), Some("skip".to_string()), None]);
        assert!(read.of(&x).is_none() && read.of(&y).is_none());
        assert_eq!(read.of(&run("a/y.html | any")).map(Cause::word), Some("skip".to_string()));
        assert!(
            is_in("a/y.html | any", "a/y.html")
                && is_in("a/y.html | any", "a")
                && !is_in("a/y.html | any", "a/y")
        );

        let all = BTreeSet::from([x.clone(), y.clone(), z.clone()]);
        let skipped = || cause(Status::Skip, "unsupported: Blob");
        let of_x = [
            (x.clone(), None),
            (run("a/x.html?b=/c | f(a, \"b/ (3 runs)\") [strict] | 2"), cause(Status::Fail, "1 is not 2")),
            (run("a/x.html?b=/c | the other"), skipped()),
            (run("a/x.html?b=/c | good"), None),
        ];
        let of_y = ["1", "2", "3"].map(|name| (run(&format!("a/y.html | {name}")), skipped()));
        let some: BTreeMap<Key, Option<Cause>> = of_x.iter().cloned().collect();
        let whole: BTreeMap<Key, Option<Cause>> =
            some.clone().into_iter().chain(of_y).chain([(y.clone(), None), (z.clone(), None)]).collect();
        let slices = slices(&["a"]);
        for now in [&some, &whole] {
            assert_eq!(read.compare(&slices, &all, now), Comparison::default());
            let mut updated = read.clone();
            assert!(updated.update(&slices, &all, now).is_empty());
            assert_eq!(updated, read);
        }
        let mut first = Expectations::default();
        first.update(&slices, &all, &whole);
        assert_eq!(first, read);

        // One that passes, one more, one less, and one that is not there any more.
        let mut now = whole.clone();
        now.insert(run("a/y.html | 1"), None);
        assert_eq!(read.compare(&slices, &all, &now).passing, [run("a/y.html | 1")]);
        now = whole.clone();
        now.insert(run("a/y.html | 4"), skipped());
        assert_eq!(read.compare(&slices, &all, &now).gone, ["a/y.html/ with 3 runs, for it has 4"]);
        now.insert(run("a/z.html | 4"), skipped());
        assert_eq!(read.compare(&slices, &all, &now).unexpected, [run("a/z.html | 4")]);
        now = whole;
        now.remove(&run("a/x.html?b=/c | the other"));
        assert_eq!(read.compare(&slices, &all, &now).gone, ["a/x.html?b=/c | the other"]);
        first.update(&slices, &all, &now);
        assert!(first.of(&run("a/x.html?b=/c | the other")).is_none());
        // A directory is listed as one only when none of its runs has parts.
        let mut pages = Expectations::default();
        let of = |name: &str| (run(name), skipped());
        let three: BTreeMap<_, _> = ["b/1.html", "b/2.html", "b/3.html"].map(of).into();
        let in_b = three.keys().cloned().collect();
        pages.update(&["b".to_string()], &in_b, &three);
        assert_eq!(pages.directories.len(), 1);
        let more = three.into_iter().chain([of("b/1.html | a")]).collect();
        pages.update(&["b".to_string()], &in_b, &more);
        assert_eq!((pages.directories.len(), pages.runs.len()), (0, 4));
    }

    const TEXT: &str = "\
run a
run c

long: passes, with more steps than a landing waits for
  c/long.js [module]

fail (docs/x.md): 1 is not 2
  a/b/z.js [strict]

fail: wrong
  a/b/x.js [non-strict, strict]

skip: unsupported: BigInt
  a/b/y.js [strict]
  a/big/ (6 runs)
";

    fn slices(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    fn key(test: &str, mode: Mode) -> Key {
        (test.to_string(), mode)
    }

    fn cause(status: Status, why: &str) -> Option<Cause> {
        let verdict = Verdict { status, why: why.into() };
        // A pass with a reason is a long one.
        Cause::of(&verdict, Some(if why.is_empty() { 1 } else { 9 }), 5)
    }

    /// Every run of the suite that `TEXT` is about, and what each does now.
    fn now() -> BTreeMap<Key, Option<Cause>> {
        let skipped = || cause(Status::Skip, "unsupported: BigInt");
        let mut runs = BTreeMap::from([
            (key("a/b/x.js", Mode::NonStrict), cause(Status::Fail, "wrong")),
            (key("a/b/x.js", Mode::Strict), cause(Status::Fail, "wrong")),
            (key("a/b/y.js", Mode::NonStrict), None),
            (key("a/b/y.js", Mode::Strict), skipped()),
            (key("a/b/z.js", Mode::Strict), cause(Status::Fail, "1 is not 2")),
            (key("a/good.js", Mode::Strict), None),
            (key("c/long.js", Mode::Module), cause(Status::Pass, "long")),
        ]);
        for test in ["a/big/1.js", "a/big/2.js", "a/big/in/3.js"] {
            runs.extend([Mode::NonStrict, Mode::Strict].map(|mode| (key(test, mode), skipped())));
        }
        runs
    }

    fn compare(text: &str, now: &BTreeMap<Key, Option<Cause>>) -> Comparison {
        let planned = now.keys().cloned().collect();
        Expectations::read(text).unwrap().compare(&slices(&["a", "c"]), &planned, now)
    }

    /// spec 004 FR5, spec 003 FR16: the file reads back as what was written. A run without a reason, twice, or in a
    /// directory that is listed too, is refused, and so is a directory of runs that are not all skipped.
    #[test]
    fn expectations_round_trip() {
        let read = Expectations::read(TEXT).unwrap();
        assert_eq!((read.runs.len(), read.directories.len()), (5, 1));
        let printed = read.print("test262", "latest");
        assert_eq!(Expectations::read(&printed).unwrap(), read);
        assert!(printed.ends_with(TEXT), "{printed}");
        let first = Expectations::read("  a.js [strict]\n");
        assert!(first.unwrap_err().root_cause().to_string().contains("no reason before it"));
        for line in [
            "fail",
            "fail: ",
            "pass: x",
            "fail x: y",
            "fail (x: y",
            "fail (): x",
            "run c",
            "  a.js strict",
            "  a.js [lax]",
            "  a/b/x.js [strict]",
            "  a/big/1.js [strict]",
            "  a/big/in/ (2 runs)",
            "  a/ (13 runs)",
            "  a/big/ (6 runs)",
            "  d/ (many runs)",
        ] {
            assert!(Expectations::read(&format!("{TEXT}{line}\n")).is_err(), "`{line}` was accepted");
        }
        assert!(Expectations::read(&format!("{TEXT}  d/ (2 runs)\n")).is_ok());
        let failing = Expectations::read(&format!("{TEXT}fail: x\n  d/ (2 runs)\n"));
        assert!(failing.unwrap_err().root_cause().to_string().contains("by its test"));
    }

    /// spec 004 FR5, spec 060 FR3: the cases of a sub-project have no modes, and are listed by their names alone.
    #[test]
    fn cases_have_no_modes() {
        let text = "run sha2\n\nfail: another digest\n  sha2/long/1\n  sha2/long/2\n";
        let read = Expectations::read(text).unwrap();
        assert_eq!(read.of(&key("sha2/long/2", Mode::Only)).unwrap().why, "another digest");
        assert!(read.print("crypto/cavp", "latest").ends_with(text));
        assert_eq!(show_key(&key("sha2/long/1", Mode::Only)), "sha2/long/1");
        assert_eq!(show_key(&key("a.js", Mode::Strict)), "a.js [strict]");
    }

    /// spec 004 FR4: a fail or a crash that is not listed is unexpected, and so is any other change of status
    /// except to a pass, in a directory that is listed as well.
    #[test]
    fn runner_fails_on_unexpected_fail() {
        assert_eq!(compare(TEXT, &now()), Comparison::default());
        for (test, mode, status) in [
            ("a/good.js", Mode::Strict, Status::Fail),
            ("a/good.js", Mode::Strict, Status::Crash),
            ("a/good.js", Mode::Strict, Status::Timeout),
            ("a/good.js", Mode::Strict, Status::Skip),
            ("a/b/y.js", Mode::Strict, Status::Fail),
            ("a/b/x.js", Mode::Strict, Status::Crash),
            ("a/big/in/3.js", Mode::Strict, Status::Fail),
        ] {
            let mut now = now();
            now.insert(key(test, mode), cause(status, "new"));
            assert_eq!(compare(TEXT, &now).unexpected, [key(test, mode)], "{test} {status:?}");
        }
        // Another reason for the same status is no change, without an explanation.
        let mut other = now();
        other.insert(key("a/b/x.js", Mode::Strict), cause(Status::Fail, "wrong in another way"));
        other.insert(key("a/big/1.js", Mode::Strict), cause(Status::Skip, "unsupported: Date"));
        assert_eq!(compare(TEXT, &other), Comparison::default());
    }

    /// spec 004 FR10, FR4: a run that passes with more steps than a landing waits for is listed as `long`, and
    /// nothing else is expected of it; when it needs fewer, or was not known to be long, the file has to say so.
    #[test]
    fn long_runs_have_to_pass() {
        let long = key("c/long.js", Mode::Module);
        let of = |result: Option<Cause>| {
            let mut now = now();
            now.insert(long.clone(), result);
            let found = compare(TEXT, &now);
            (found.unexpected.len(), found.passing.len())
        };
        assert_eq!(of(cause(Status::Pass, "long")), (0, 0));
        assert_eq!(of(None), (0, 1));
        assert_eq!(of(cause(Status::Timeout, "out of steps")), (1, 0));
        assert_eq!(of(cause(Status::Fail, "1 is not 2")), (1, 0));
        let mut now = now();
        now.insert(key("a/good.js", Mode::Strict), cause(Status::Pass, "long"));
        now.insert(key("a/b/x.js", Mode::Strict), cause(Status::Pass, "long"));
        let found = compare(TEXT, &now);
        assert_eq!(found.unexpected, [key("a/good.js", Mode::Strict)]);
        assert_eq!(found.passing, [key("a/b/x.js", Mode::Strict)]);
        let took = |steps| Cause::of(&Verdict { status: Status::Pass, why: String::new() }, steps, 5);
        assert!(took(Some(5)).is_none() && took(None).is_none());
        assert_eq!(took(Some(6)).unwrap().word(), "long");
    }

    /// spec 001 FR10, spec 004 FR10: a run that the cycle cuts short is listed with a word that says with how much somebody has seen it end, whether it passes or not. One that passes counts as such, and
    /// only a release has it.
    #[test]
    fn runs_of_a_release_have_their_words() {
        let of = |status, why: &str, with| Cause::seen(&Verdict { status, why: why.into() }, with);
        let release = of(Status::Pass, "", With::Release);
        let named = of(Status::Pass, "", With::Named);
        let wrong = of(Status::Fail, "1 is not 2", With::Release);
        let memory = of(Status::Crash, OUT_OF_MEMORY, With::Named);
        let own = [&release, &named, &wrong, &memory];
        assert_eq!(own.map(Cause::word), ["release", "named", "fail-release", "crash-named"]);
        assert!(own.into_iter().all(|own| own.is_for_a_release() && own.is_slow()));
        let long = cause(Status::Pass, "long").unwrap();
        assert!(long.is_slow() && !long.is_for_a_release());
        assert!(cause(Status::Timeout, "out of steps").unwrap().is_for_a_release());
        assert!(!cause(Status::Crash, "it ended").unwrap().is_for_a_release());
        // The file reads back as it was written.
        let text = format!(
            "run a\n\n{long}\n  a/x.js [strict]\n\n{release}\n  a/z.js [strict]\n\n{named}\n  a/y.js [strict]\n\n{wrong}\n  a/w.js [strict]\n\n{memory}\n  \
             a/v.js [strict]\n"
        );
        let read = Expectations::read(&text).unwrap();
        let printed = read.print("test262", "latest");
        assert_eq!(Expectations::read(&printed).unwrap(), read);
        assert!(text.split("\n\n").skip(1).all(|part| printed.contains(part.trim_end())), "{printed}");
        assert_eq!([Status::Pass, Status::Fail, Status::Crash].map(|status| read.count(status)), [3, 1, 1]);
        for line in ["pass-release: x", "fail-cycle: x", "release", "long-named: x"] {
            assert!(Expectations::read(&format!("{line}\n")).is_err(), "`{line}` was accepted");
        }
    }

    /// spec 004 FR10, FR5: a run that the cycle cuts short is as expected when its line says how it ends with more, and an update from such a run keeps the line. One that ends with less than that is told, and
    /// so is one that ends otherwise in a release, or is cut short there; and what a release sees of one that was only known to be cut short is new.
    #[test]
    fn a_line_says_with_how_much() {
        let x = key("a/x.js", Mode::Strict);
        let all = BTreeSet::from([x.clone()]);
        let of = |status, why: &str, with| Some(Cause::seen(&Verdict { status, why: why.into() }, with));
        let cut = |with| of(Status::Timeout, "out of steps", with);
        let pass = |with| of(Status::Pass, "", with);
        // How many are unexpected, how many pass, and the word that an update writes.
        let after = |line: &str, now: Option<Cause>| {
            let mut expected = Expectations::read(&format!("run a\n{line}: y\n  a/x.js [strict]\n")).unwrap();
            let now = BTreeMap::from([(x.clone(), now)]);
            let found = expected.compare(&slices(&["a"]), &all, &now);
            expected.update(&slices(&["a"]), &all, &now);
            (
                found.unexpected.len(),
                found.passing.len(),
                expected.of(&x).map(Cause::word).unwrap_or_default(),
            )
        };
        let is = |unexpected, passing, word: &str| (unexpected, passing, word.to_string());
        assert_eq!(after("release", cut(With::Cycle)), is(0, 0, "release"));
        assert_eq!(after("fail-named", cut(With::Cycle)), is(0, 0, "fail-named"));
        assert_eq!(after("named", cut(With::Release)), is(1, 0, "timeout-release"));
        assert_eq!(after("release", None), is(0, 1, ""));
        assert_eq!(after("release", pass(With::Release)), is(0, 0, "release"));
        assert_eq!(after("release", cut(With::Release)), is(1, 0, "timeout-release"));
        assert_eq!(after("named", pass(With::Release)), is(0, 1, "release"));
        assert_eq!(after("timeout", pass(With::Release)), is(0, 1, "release"));
        assert_eq!(after("timeout", cut(With::Release)), is(0, 0, "timeout-release"));
        assert_eq!(after("timeout", of(Status::Fail, "x", With::Release)), is(1, 0, "fail-release"));
        assert_eq!(after("fail", of(Status::Fail, "x", With::Release)), is(1, 0, "fail-release"));
    }

    /// spec 004 FR5: a listed run that passes is found, a line for a run that is not there, and a directory with
    /// another number of runs; lines of slices that did not run are left alone.
    #[test]
    fn stale_expectations_are_found() {
        let mut now = now();
        now.insert(key("a/b/x.js", Mode::NonStrict), None);
        now.insert(key("a/big/1.js", Mode::Strict), None);
        let found = compare(TEXT, &now);
        assert_eq!(found.unexpected, []);
        assert_eq!(found.passing, [key("a/b/x.js", Mode::NonStrict), key("a/big/1.js", Mode::Strict)]);
        assert_eq!(found.gone, [""; 0]);
        now.remove(&key("a/b/y.js", Mode::Strict));
        now.remove(&key("a/big/2.js", Mode::Strict));
        assert_eq!(compare(TEXT, &now).gone, ["a/b/y.js [strict]", "a/big/ with 6 runs, for it has 5"]);
        let some = BTreeMap::from([(key("c/long.js", Mode::Module), cause(Status::Pass, "long"))]);
        let planned = some.keys().cloned().collect();
        let found = Expectations::read(TEXT).unwrap().compare(&slices(&["c"]), &planned, &some);
        assert_eq!(found, Comparison::default());
    }

    /// spec 004 FR5: an explanation is about one way to go wrong. The run is expected as long as it says the
    /// same, and an update keeps the explanation exactly as long.
    #[test]
    fn explanations_are_of_one_way_to_go_wrong() {
        let expected = Expectations::read(TEXT).unwrap();
        assert_eq!(expected.explanations(), BTreeSet::from(["docs/x.md"]));
        let z = key("a/b/z.js", Mode::Strict);
        for (status, why, same) in [
            (Status::Fail, "1 is not 2", true),
            (Status::Fail, "1 is\nnot 2 ", true),
            (Status::Fail, "1 is not 3", false),
            (Status::Crash, "1 is not 2", false),
        ] {
            let mut now = now();
            now.insert(z.clone(), cause(status, why));
            let all = now.keys().cloned().collect();
            let mut updated = expected.clone();
            let lost = updated.update(&slices(&["a"]), &all, &now);
            let changed = if same { vec![] } else { vec![z.clone()] };
            assert_eq!((compare(TEXT, &now).unexpected, lost), (changed.clone(), changed), "{why}");
            assert_eq!(updated.explanations().is_empty(), !same, "{why}");
        }
        let directory = Expectations::read("skip (docs/y.md): x\n  a/ (3 runs)\n").unwrap();
        assert_eq!(directory.explanations(), BTreeSet::from(["docs/y.md"]));
        // What a run says itself is no explanation, whatever it looks like.
        let said = Expectations::read("fail: got (docs/x.md): 3\n  a/x.js [strict]\n").unwrap();
        assert!(said.explanations().is_empty());
        let said = Expectations::read("fail: (docs/x.md): 3\n  a/x.js [strict]\n").unwrap();
        assert!(said.explanations().is_empty());
    }

    /// spec 004 FR5: an update takes out what passes and puts in what does not, and leaves the other slices
    /// alone. A directory is listed when every run in it is skipped for one reason, and else its tests.
    #[test]
    fn updates_replace_the_slices_that_ran() {
        let all: BTreeSet<Key> = now().into_keys().collect();
        let mut expected = Expectations::default();
        expected.update(&slices(&["a", "c"]), &all, &now());
        let unexplained = TEXT.replace(" (docs/x.md)", "");
        assert_eq!(expected, Expectations::read(&unexplained).unwrap());

        // One run of the directory passes: its tests are listed, and the directory inside it is still whole.
        let mut expected = Expectations::read(TEXT).unwrap();
        let some = BTreeMap::from([
            (key("a/big/1.js", Mode::NonStrict), None),
            (key("a/big/1.js", Mode::Strict), cause(Status::Skip, "unsupported: BigInt")),
        ]);
        assert!(expected.update(&slices(&["a/big/1.js"]), &all, &some).is_empty());
        let printed = expected.print("", "");
        let places = "  a/b/y.js [strict]\n  a/big/1.js [strict]\n  a/big/2.js [non-strict, strict]\n  \
            a/big/in/3.js [non-strict, strict]\n";
        assert!(printed.ends_with(places), "{printed}");
        assert!(printed.contains("fail (docs/x.md): 1 is not 2\n  a/b/z.js [strict]\n"), "{printed}");
        assert_eq!(expected.slices, BTreeSet::from(["a".to_string(), "c".to_string()]));
        // And with it skipped again, the directory.
        let again = some.into_keys().map(|key| (key, cause(Status::Skip, "unsupported: BigInt"))).collect();
        expected.update(&slices(&["a/big"]), &all, &again);
        assert_eq!(expected, Expectations::read(TEXT).unwrap());

        // A wider slice takes the place of the ones inside it.
        let mut expected = Expectations::read("run a/b\nrun c\n").unwrap();
        expected.update(&slices(&["a"]), &all, &now());
        assert_eq!(expected.slices, BTreeSet::from(["a".to_string(), "c".to_string()]));
    }

    /// spec 004 FR5: what a commit adds is counted in runs, however the file writes them: a directory whose
    /// tests were listed one by one adds nothing, and one that skips a run more adds one.
    #[test]
    fn added_runs_are_counted() {
        let before = Expectations::read(TEXT).unwrap();
        let counts = [Status::Fail, Status::Skip, Status::Pass, Status::Crash].map(|s| before.count(s));
        assert_eq!(counts, [3, 7, 1, 0]);
        let after = |from: &str, to: &str| {
            assert!(TEXT.contains(from));
            Expectations::read(&TEXT.replace(from, to)).unwrap().added(&before)
        };
        let one_by_one =
            "  a/big/1.js [non-strict, strict]\n  a/big/2.js [strict]\n  a/big/in/ (2 runs)\n".to_string();
        assert_eq!(after("  a/big/ (6 runs)\n", &one_by_one), 0);
        assert_eq!(after("  a/b/x.js [non-strict, strict]\n", "  a/b/x.js [strict]\n"), 0);
        assert_eq!(after("  a/b/x.js [non-strict, strict]\n", "  a/b/new.js [strict]\n"), 1);
        assert_eq!(after("fail: wrong", "crash: wrong"), 2);
        // One that passes now is none, also when it takes long; and one that passes, and takes longer than it did, is one.
        assert_eq!(after("fail: wrong", "release: passes"), 0);
        assert_eq!(after("long: passes, with more steps than a landing waits for", "release: passes"), 1);
        assert_eq!(
            after("long: passes, with more steps than a landing waits for", "timeout: out of steps"),
            1
        );
        assert_eq!(after("  a/big/ (6 runs)\n", "  a/big/ (7 runs)\n"), 0);
        let split = Expectations::read(&TEXT.replace("  a/big/ (6 runs)\n", &one_by_one)).unwrap();
        // The seventh was not listed: `a/big/2.js` in the other mode.
        assert_eq!(before.added(&split), 1);
    }
}
