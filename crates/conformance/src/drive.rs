//! Running a suite: its runs, each judged, compared with what is expected, and how it all went (spec 004 FR1,
//! FR4, FR5). What a suite is made of is its own: `test262` is one, and `cases` has those of the sub-projects.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};

use crate::budget::Occasion;
use crate::expectations::{Cause, Expectations, Key, With, is_in, show_key};
use crate::judge::{Status, Verdict};
use crate::log::{Going, Log, Logged, Part, Ran};
use crate::long_runs::{LongRun, LongRuns};
use crate::runner::{Limits, Program, Room, Seated, Worker};
use crate::runs::Mode;

/// What makes a suite.
pub trait Runs: Sync {
    /// What a run is besides its key.
    type Run: Sync;

    /// Its name on the command line.
    fn name(&self) -> &str;

    /// What it is about, for whoever reads the output.
    fn about(&self) -> String;

    /// The runs of these slices, and the tests in them that are not run, each with why.
    fn plan(&self, slices: &[String]) -> Result<Plan<Self::Run>>;

    /// Whether it has something in this slice.
    fn has(&self, slice: &str) -> bool;

    /// The slices that are all of it.
    fn whole(&self) -> Vec<String>;

    /// Those that run first, when nobody has said yet which ones do.
    fn first(&self) -> Vec<String> {
        self.whole()
    }

    /// The tests that are neither in one of these slices nor left out for a reason.
    fn outside(&self, slices: &[String]) -> Result<Vec<String>>;

    /// Those of a plan that a landing runs. It leaves the others to the cycle, for some that are like them say as much.
    fn of_a_landing(&self, planned: &[(Key, Self::Run)]) -> BTreeSet<Key> {
        planned.iter().map(|(key, _)| key.clone()).collect()
    }

    fn run(&self, worker: &mut Worker, run: &Self::Run, limits: &Limits) -> Result<Ended>;

    /// The clause that a run is about, by its id, when it says one.
    fn clause<'a>(&self, _: &'a Self::Run) -> Option<&'a str> {
        None
    }

    /// What a runner makes for the first of some runs and keeps for the others of them, when that takes long: the realm behind a script with which all of them begin.
    fn begins_with(&self, _: &Self::Run) -> Option<String> {
        None
    }
}

/// What to run, in the order in which it is best run.
pub struct Plan<R> {
    pub runs: Vec<(Key, R)>,
    pub skipped: BTreeMap<String, Cause>,
}

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ended {
    pub verdict: Verdict,
    /// What came of its parts, when it has some: the subtests of a page (spec 004 FR2).
    pub parts: Vec<Part>,
    /// The steps it took, when it answered.
    pub steps: Option<u64>,
    /// A limit ended it: with more of everything, it might say something else.
    pub is_cut_short: bool,
}

impl Ended {
    /// What is said of the run with all its parts: what it says itself when it did not end well, and else what the first part says that did not.
    pub fn whole(self) -> Verdict {
        let part = self.parts.iter().find(|part| part.status != Status::Pass);
        match part {
            Some(part) if self.verdict.status == Status::Pass => {
                Verdict { status: part.status, why: format!("{}: {}", part.name, part.why) }
            }
            _ => self.verdict,
        }
    }
}

pub struct Options {
    /// The directory with the expectations of each version set: `tests/expectations/<suite>`.
    pub expectations: PathBuf,
    pub set: String,
    pub runner: Program,
    /// What to run; without any, what the expectations say runs.
    pub slices: Vec<String>,
    /// Leave out the slices that the suite does not have or the expectations do not say run, instead of
    /// refusing them: another commit may not have them yet.
    pub if_present: bool,
    /// Take the results of the last run from the log, and run nothing.
    pub last: bool,
    /// Go on with a run that was cut off: what it has left is not run again.
    pub resume: bool,
    pub jobs: usize,
    /// What the runs are for. A landing leaves the runs that are known to be too long to the cycle.
    pub occasion: Occasion,
    /// The most steps of a run that a landing waits for.
    pub landing_steps: u64,
    /// What stops a run.
    pub limits: Limits,
    /// How the runs go on that these limits cut short. Without it, they are timeouts.
    pub long: Option<Long>,
    /// The memory that all runs share, in MiB, for a suite without long ones: as many go at once as it is enough for, by what each had the last time. Without it, `jobs` go whatever they take.
    pub shared: Option<u64>,
    /// The tests that have limits of their own in a release. A suite without steps has none.
    pub named: Option<LongRuns>,
    /// Write the expectations from this run.
    pub update: bool,
    /// Where every run's result goes.
    pub log: PathBuf,
    /// What is being run, for the log: the commit.
    pub origin: String,
}

/// The runs that need more than the others.
#[derive(Clone, Copy, Debug)]
pub struct Long {
    pub limits: Limits,
    /// The memory that they share, in MiB, while the others go on, and when these are over.
    pub room: u64,
    pub at_the_end: u64,
    /// What is expected of each, in MiB: many times less than its limits allow. One that had less the last time has that.
    pub expected: u64,
}

/// When no more runs than this were asked for, the result of each is printed.
const FEW: usize = 10;

/// How a suite went.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Summary {
    /// Runs that do not pass, or not in time, and are not expected not to: they fail the suite (spec 004 FR4).
    pub unexpected: usize,
    /// Lines of the expectations that are not true any more: a landing refuses them (FR5).
    pub stale: usize,
    pub counts: BTreeMap<Status, usize>,
    /// What the runs of `unexpected` say, the most frequent first.
    pub reasons: Vec<Reason>,
}

impl Summary {
    /// How its runs ended, `3 runs: 2 pass, 1 skip`.
    pub fn says(&self) -> String {
        show_counts(&self.counts)
    }
}

impl Options {
    /// What stops a long run: in a release the limit of its test if that has one, and otherwise what is so for all of them.
    fn limits_of(&self, test: &str) -> Limits {
        let limits = self.long.map_or(self.limits, |long| long.limits);
        // An update sees how each ends, with as much as any may have.
        if self.occasion != Occasion::Release || self.update {
            return limits;
        }
        let own = self.named.as_ref().and_then(|named| named.tests.get(test));
        own.map_or(limits, LongRun::limits)
    }

    /// The tests that need limits of their own in a release, by what these runs took.
    fn named(&self, log: &Log) -> BTreeMap<String, LongRun> {
        let named = self.named.as_ref().filter(|_| self.occasion == Occasion::Release);
        named.map_or(BTreeMap::new(), |named| named.measured(&log.runs))
    }

    /// What the expectations say about a run.
    fn cause(&self, run: &Logged, named: &BTreeMap<String, LongRun>) -> Option<Cause> {
        let verdict = run.verdict();
        if self.occasion != Occasion::Release {
            return Cause::of(&verdict, run.steps, self.landing_steps);
        }
        let with = if named.contains_key(&run.test) { With::Named } else { With::Release };
        Some(Cause::seen(&verdict, with))
    }
}

/// How the runs of a suite end by what is expected of them, without running any, with what those that do not pass say. A test on the skip list
/// counts as one run, with the reason that is there.
pub fn expected<S: Runs>(suite: &S, expectations: &Path, set: &str) -> Result<Summary> {
    let file = expectations.join(format!("{set}.txt"));
    let text = std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
    let expected = Expectations::read(&text).with_context(|| format!("reading {}", file.display()))?;
    let Plan { runs, skipped } = suite.plan(&expected.slices.iter().cloned().collect::<Vec<_>>())?;
    let skipped: Vec<(Key, Cause)> =
        skipped.into_iter().map(|(test, cause)| ((test, Mode::Only), cause)).collect();
    // One with parts that do not all pass is none that passes: how many parts it has nobody knows who does not run it.
    let listed = runs.iter().filter_map(|(key, _)| Some((key, expected.of_all(key)?)));
    let listed = listed.filter(|(_, cause)| cause.status != Status::Pass);
    let all = listed.chain(skipped.iter().map(|(key, cause)| (key, cause)));
    let all: Vec<(&Key, &Cause)> = all.collect();
    let mut counts = count(all.iter().map(|(_, cause)| cause.status));
    let passing = runs.len() + skipped.len() - all.len();
    if passing > 0 {
        counts.insert(Status::Pass, passing);
    }
    Ok(Summary { counts, reasons: reasons(all), ..Summary::default() })
}

/// The runs that a suite's expectations say pass with the cycle's budget, of the slices that are asked for or of all that they have.
pub(crate) fn expected_to_pass<S: Runs>(suite: &S, options: &Options) -> Result<Vec<(Key, S::Run)>> {
    let file = options.expectations.join(format!("{}.txt", options.set));
    let text = std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
    let expected = Expectations::read(&text).with_context(|| format!("reading {}", file.display()))?;
    let Plan { mut runs, .. } = suite.plan(&slices(suite, options, &expected)?)?;
    let is_passing = |cause: &Cause| cause.status == Status::Pass && cause.with == With::Cycle;
    runs.retain(|(key, _)| expected.of_all(key).is_none_or(is_passing));
    Ok(runs)
}

/// Every run that a suite has, whatever its expectations say of it, for who asks whether all of it passes (spec 006 FR16).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Whole {
    /// How many runs there are. A test that is left out counts as one.
    pub runs: usize,
    /// How many are expected to pass, by the first parts of their names, at most `DEPTH` of them.
    pub passing: BTreeMap<String, usize>,
    /// All others, with what they say, by the same.
    pub others: Vec<(String, Cause, usize)>,
}

/// How many parts of a name are told apart: `built-ins/Temporal` is a slice that a text has for itself, and `html/semantics/embedded-content/the-canvas-element`.
pub const DEPTH: usize = 4;

/// What a run says that nobody has asked for: no slice of the expectations has it, or there are none.
pub const NOT_ASKED: &str = "it is in no slice that runs";

/// The same as `expected` for all that the suite has: what its expectations name, what they leave out, and what no slice of theirs has. Without a file of
/// expectations nothing has been asked.
pub fn whole<S: Runs>(suite: &S, expectations: &Path, set: &str) -> Result<Whole> {
    let file = expectations.join(format!("{set}.txt"));
    let expected = match std::fs::read_to_string(&file) {
        Ok(text) => Expectations::read(&text).with_context(|| format!("reading {}", file.display()))?,
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => Expectations::default(),
        Err(why) => return Err(why).with_context(|| format!("reading {}", file.display())),
    };
    let Plan { runs, skipped } = suite.plan(&suite.whole())?;
    let mut found = Whole { runs: runs.len() + skipped.len(), ..Whole::default() };
    let mut others: BTreeMap<(String, Cause), usize> = BTreeMap::new();
    let place = |test: &str| test.split('/').take(DEPTH).collect::<Vec<_>>().join("/");
    for (key, _) in &runs {
        let cause = match expected.of_all(key) {
            _ if !expected.runs(&key.0) => Some(Cause::left_out(NOT_ASKED, None)),
            Some(cause) if cause.status != Status::Pass => Some(cause.clone()),
            _ => None,
        };
        match cause {
            None => *found.passing.entry(place(&key.0)).or_default() += 1,
            Some(cause) => *others.entry((place(&key.0), cause)).or_default() += 1,
        }
    }
    for (test, cause) in skipped {
        *others.entry((place(&test), cause)).or_default() += 1;
    }
    found.others = others.into_iter().map(|((place, cause), runs)| (place, cause, runs)).collect();
    Ok(found)
}

/// Runs that say the same.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reason {
    pub cause: Cause,
    pub runs: usize,
    /// One of their tests.
    pub test: String,
}

/// A run of the plan.
type Planned<S> = (Key, <S as Runs>::Run);

pub fn drive<S: Runs>(suite: &S, options: &Options) -> Result<Summary> {
    let is_landing = options.occasion == Occasion::Landing;
    let is_release = options.occasion == Occasion::Release;
    let steps = options.long.map_or(options.limits.steps, |long| long.limits.steps);
    ensure!(!is_landing || !options.update, "the expectations are written with the cycle's budget");
    let file = options.expectations.join(format!("{}.txt", options.set));
    let mut expected = match std::fs::read_to_string(&file) {
        Ok(text) => Expectations::read(&text).with_context(|| format!("reading {}", file.display()))?,
        Err(_) => Expectations::default(),
    };
    let last = options.last.then(|| last_log(options)).transpose()?;
    let slices = match &last {
        Some(last) => last.ran.slices.clone(),
        None => slices(suite, options, &expected)?,
    };
    if slices.is_empty() {
        println!("{}: nothing of what was asked for runs here", suite.name());
        return Ok(Summary::default());
    }
    let Plan { runs: mut planned, skipped } = suite.plan(&slices)?;
    let keys: BTreeSet<Key> = planned.iter().map(|(key, _)| key.clone()).collect();
    ensure!(keys.len() == planned.len(), "{} has two runs of one name", suite.name());
    let is_slow = |run: &Planned<S>| expected.of(&run.0).is_some_and(Cause::is_slow);
    // Of some runs the end is known already. A landing does not wait for the long ones, and an update of everything
    // does not either; the cycle has them, and leaves out those that do not end in its budget either. What is asked
    // for by name runs there. A release has what the cycle cuts short, and nothing else; an update of everything there only those whose end nobody has seen yet.
    let is_everything = options.slices.is_empty();
    planned.retain(|(key, _)| match expected.of(key) {
        cause if is_release && is_everything && options.update => cause.is_some_and(Cause::is_cut_short),
        cause if is_release => cause.is_some_and(Cause::is_for_a_release),
        Some(cause) if is_landing || (is_everything && options.update) => !cause.is_slow(),
        Some(cause) if is_everything => cause.status != Status::Timeout && cause.with == With::Cycle,
        _ => true,
    });
    if is_landing {
        let own = suite.of_a_landing(&planned);
        planned.retain(|(key, _)| own.contains(key));
    }
    let (slow, others): (Vec<&Planned<S>>, Vec<&Planned<S>>) = planned.iter().partition(|run| is_slow(run));
    let started = Instant::now();
    let log = match last {
        Some(last) => last,
        None => {
            let ran = Ran {
                slices: slices.clone(),
                origin: options.origin.clone(),
                steps,
                left: keys.len() - planned.len(),
            };
            let before = if options.resume { Going::left(&options.log, &ran)? } else { Vec::new() };
            if options.resume {
                println!("{} runs were done when the last run was cut off", before.len());
            }
            let known: BTreeSet<Key> = before.iter().map(Logged::key).collect();
            let is_left = |run: &&Planned<S>| !known.contains(&run.0);
            let slow: Vec<_> = slow.into_iter().filter(is_left).collect();
            let others: Vec<_> = others.into_iter().filter(is_left).collect();
            execute(suite, options, Log { ran, runs: before }, &slow, &others)?
        }
    };
    let results: BTreeMap<Key, &Logged> = log.runs.iter().map(|run| (run.key(), run)).collect();
    ensure!(
        results.keys().all(|key| keys.contains(key)) && results.len() + log.ran.left == keys.len(),
        "{} has other runs than the suite: it was changed since",
        options.log.display()
    );
    let named = options.named(&log);
    let mut now: BTreeMap<Key, Option<Cause>> =
        results.iter().map(|(key, run)| (key.clone(), options.cause(run, &named))).collect();
    for (key, part) in results.values().flat_map(|run| run.parts()) {
        ensure!(key.1 == Mode::Only, "{}: a run with modes has no parts", key.0);
        let cause = Cause::of(&part.verdict(), None, options.landing_steps);
        ensure!(now.insert(key.clone(), cause).is_none(), "`{}` is there twice", key.0);
    }

    println!(
        "{} with the version set `{}` ({}): {} runs {}",
        suite.name(),
        options.set,
        suite.about(),
        results.len(),
        match options.last {
            true => format!("of the last time, on {}", log.ran.origin),
            false => format!("in {:.1} s", started.elapsed().as_secs_f64()),
        }
    );
    for slice in &slices {
        let of_slice = results.iter().filter(|(key, _)| is_in(&key.0, slice));
        let of_slice = of_slice.flat_map(|(_, run)| run.statuses());
        let left_out = skipped.iter().filter(|(test, _)| is_in(test, slice)).count();
        println!(
            "  {slice}: {}{}",
            show_counts(&count(of_slice)),
            match left_out {
                0 => String::new(),
                n => format!("; {n} tests are on the skip list"),
            }
        );
    }
    let mut not_run: BTreeMap<&Cause, usize> = BTreeMap::new();
    skipped.values().for_each(|cause| *not_run.entry(cause).or_default() += 1);
    for (Cause { why, explained, .. }, tests) in not_run {
        let by = explained.as_ref().map_or(String::new(), |by| format!(" ({by})"));
        println!("  on the skip list: {tests} tests: {why}{by}");
    }
    if log.ran.left > 0 {
        println!(
            "  not run: {} runs that are {}",
            log.ran.left,
            match (options.occasion, options.update) {
                (Occasion::Landing, _) =>
                    "listed as too long for a landing, or like others that it runs (`--budget cycle`)",
                (Occasion::Cycle, true) =>
                    "listed as long or as cut short with the cycle's budget, and keep their lines",
                (Occasion::Cycle, false) => "cut short with the cycle's budget (`--budget release` has them)",
                (Occasion::Release, _) => "not cut short with the cycle's budget, which has them",
            }
        );
    }
    if is_release {
        tell_of_a_release(options, &results, &now);
    }

    let comparison = expected.compare(&slices, &keys, &now);
    let listed = |key: &Key| now.get(key).and_then(Option::as_ref);
    let summary = Summary {
        unexpected: comparison.unexpected.len(),
        stale: comparison.passing.len() + comparison.gone.len(),
        counts: count(results.values().flat_map(|run| run.statuses())),
        reasons: reasons(comparison.unexpected.iter().filter_map(|key| Some((key, listed(key)?)))),
    };
    if options.update {
        ensure!(log.ran.steps == steps, "the last run was not with the budget that an update has");
        // The lines of the runs with limits of their own come first: without a reason for each nothing is written.
        if let Some(lines) = options.named.as_ref().filter(|_| is_release) {
            lines.check(&named)?;
            lines.write(&named)?;
        }
        let every: Vec<String> = expected.slices.iter().chain(&slices).cloned().collect();
        let all = suite.plan(&every)?.runs.into_iter().map(|(key, _)| key).collect();
        let lost = expected.update(&slices, &all, &now);
        std::fs::create_dir_all(&options.expectations)
            .context("creating the directory of the expectations")?;
        std::fs::write(&file, expected.print(suite.name(), &options.set))
            .with_context(|| format!("writing {}", file.display()))?;
        println!("wrote {}", file.display());
        list("lost their explanation, because they go wrong in another way", lost.iter().map(show_key));
        return Ok(Summary { unexpected: 0, stale: 0, ..summary });
    }
    let result = |key: &Key| match listed(key) {
        Some(cause) => format!("{} {}: {}", cause.word(), show_key(key), cause.why),
        None => format!("pass {}", show_key(key)),
    };
    if now.len() <= FEW {
        list("results", now.keys().map(result));
    } else {
        let all = now.iter().filter_map(|(key, cause)| Some((key, cause.as_ref()?)));
        for Reason { cause, runs, .. } in reasons(all).iter().filter(|reason| reason.runs > 1).take(FEW) {
            println!("  {runs} {cause}");
        }
    }
    list("not expected", comparison.unexpected.iter().map(result));
    list(&format!("pass now, and are still in {}", file.display()), comparison.passing.iter().map(show_key));
    list(&format!("are in {} and not in the suite", file.display()), comparison.gone.into_iter());
    println!("every run: {}", options.log.display());
    Ok(summary)
}

/// How many of what the cycle cuts short come to their end with what a release gives them, and those that take most of a limit of their own, each beside what it was measured to take.
fn tell_of_a_release(
    options: &Options,
    results: &BTreeMap<Key, &Logged>,
    now: &BTreeMap<Key, Option<Cause>>,
) {
    let of = |key: &Key| now.get(key).and_then(Option::as_ref);
    let count = |is_so: &dyn Fn(&Cause) -> bool| now.values().flatten().filter(|cause| is_so(cause)).count();
    println!(
        "  of {} runs that are cut short with the cycle's budget {} pass with the release's and {} with a limit of their own; {} are cut short again",
        results.len(),
        count(&|cause| cause.status == Status::Pass && cause.with == With::Release),
        count(&|cause| cause.status == Status::Pass && cause.with == With::Named),
        count(&Cause::is_cut_short)
    );
    let mut own: Vec<(&Key, &Logged)> = results
        .iter()
        .filter(|(key, _)| of(key).is_some_and(|cause| cause.with == With::Named))
        .map(|(key, run)| (key, *run))
        .collect();
    own.sort_by_key(|(_, run)| std::cmp::Reverse(run.steps));
    let line = |key: &Key| options.named.as_ref().and_then(|named| named.tests.get(&key.0));
    let show = |(key, run): (&Key, &Logged)| {
        let steps = run.steps.map_or("no answer".to_string(), |steps| format!("{steps} steps"));
        let took = format!("{steps}, {:.0} s, {} MB", run.seconds, run.megabytes.unwrap_or_default());
        let before = line(key).map_or(String::new(), |line| {
            format!("; it was measured to take {} steps and {} s", line.steps, line.seconds)
        });
        format!("{}: {took}{before}", show_key(key))
    };
    list("runs that need a limit of their own", own.into_iter().map(show));
}

/// The log of the last run, for the slices of that run.
fn last_log(options: &Options) -> Result<Log> {
    ensure!(options.slices.is_empty() && !options.resume, "the last run says itself what it was of");
    Log::of_last_run(&options.log)
}

/// What to run.
fn slices<S: Runs>(suite: &S, options: &Options, expected: &Expectations) -> Result<Vec<String>> {
    if options.slices.is_empty() {
        let mut slices: Vec<String> = expected.slices.iter().cloned().collect();
        if slices.is_empty() && options.update {
            slices = suite.first();
        }
        ensure!(
            !slices.is_empty(),
            "the expectations of `{}` name no slice to run: `--update` writes them from a first run",
            options.set
        );
        // Every test is in a slice that runs, or left out for a reason (spec 004 FR1).
        if let [first, more @ ..] = &suite.outside(&slices)?[..] {
            anyhow::bail!(
                "{first} and {} other tests do not run, and are not on the skip list either",
                more.len()
            );
        }
        return Ok(slices);
    }
    let mut slices: Vec<String> =
        options.slices.iter().map(|slice| slice.trim_end_matches('/').to_string()).collect();
    if options.if_present {
        slices.retain(|slice| expected.runs(slice) && suite.has(slice));
    }
    Ok(slices)
}

/// How often a suite says how far it is.
const EVERY: Duration = Duration::from_secs(30);

/// What is left to run.
struct Queue<'a, R> {
    /// Those that need more than the others, each with the memory that is expected of it.
    slow: VecDeque<(&'a (Key, R), u64)>,
    /// The others, each with how long it took the last time.
    others: VecDeque<(&'a (Key, R), f64)>,
    /// And those of them that begin with something that a runner keeps, by what that is.
    alike: BTreeMap<String, Alike<'a, R>>,
    /// What is known of the memory of the others, where they share it too.
    shares: Option<Shares>,
    /// How many go now: each can turn out to need more.
    going: usize,
}

/// Runs that begin with the same. Each runner that gets one of them makes it once more, so that as few get some as it is worth: of 2,410 s that the suite `operations` took on Jan 1 2027, 1,300 were such
/// beginnings, one script of 42 s read by each of 14 runners and 28 others by nearly all of 160.
struct Alike<'a, R> {
    /// Each with how long it took the last time, where somebody knows that.
    left: VecDeque<(&'a (Key, R), Option<f64>)>,
    /// How long all of them took the last time, in seconds.
    took: f64,
    /// How many runners have begun with it and go on with it, and how many of these are at their first run.
    runners: usize,
    beginning: usize,
    /// How long the first run of a runner took here, in seconds, the shortest of these, and as long as none is over the longest run of the last time; and how many others there were, and how long all of those took.
    first: Option<f64>,
    others: (usize, f64),
}

impl<R> Default for Alike<'_, R> {
    fn default() -> Self {
        Alike { left: VecDeque::new(), took: 0.0, runners: 0, beginning: 0, first: None, others: (0, 0.0) }
    }
}

/// So much of a beginning has one more runner to save, which makes it again, when nothing else is to be done.
const WORTH: f64 = 0.1;

impl<R> Alike<'_, R> {
    /// How long the beginning took the last time, as far as somebody knows: the longest of several had it.
    fn beginning_before(&self) -> Option<f64> {
        let known: Vec<f64> = self.left.iter().filter_map(|(_, took)| *took).collect();
        known.iter().copied().max_by(f64::total_cmp).filter(|_| known.len() > 1)
    }

    /// How many seconds sooner all of them are over with one more runner, which begins with it now, as far as somebody knows; for ever when nobody has begun. Each of those that are left takes as long as the last time,
    /// but one that took nearly as long as a beginning was one then, and that and one that nobody knows take as long as the others here do on average.
    fn saves(&self) -> f64 {
        if self.runners == 0 {
            return f64::INFINITY;
        }
        let Some(first) = self.first else { return 0.0 };
        let (count, seconds) = self.others;
        let usual = if count > 0 { seconds / count as f64 } else { 0.0 };
        let left: f64 =
            self.left.iter().map(|(_, took)| took.filter(|took| *took < first / 2.0).unwrap_or(usual)).sum();
        // Those that are at their first run are taken to have all of it before them.
        let (ready, beginning) = ((self.runners - self.beginning) as f64, self.beginning as f64);
        let over = |beginning: f64| match ready > 0.0 && left <= ready * first {
            true => left / ready,
            false => (left + beginning * first) / (ready + beginning),
        };
        over(beginning) - over(beginning + 1.0)
    }

    /// Whether one more runner begins with it: when nobody has, or when that saves enough.
    fn is_worth(&self) -> bool {
        !self.left.is_empty()
            && (self.runners == 0
                || self.first.is_some_and(|first| self.saves() >= WORTH * first && self.saves() > 0.0))
    }
}

/// Where the next run is.
enum Place {
    Alike(String),
    Other,
}

/// What the runs of a suite that share the memory are expected to have of it, in MiB.
struct Shares {
    /// What each had the last time.
    known: BTreeMap<Key, u64>,
    /// One that nobody knows, as long as few are over.
    unseen: u64,
    /// What those had that are over now.
    had: Vec<u64>,
}

impl Shares {
    /// As much as it had the last time. One that nobody knows is expected to have what nine of ten had of those that are over.
    fn expected(&self, run: &Key) -> u64 {
        let of_others = || {
            let mut had = self.had.clone();
            had.sort_unstable();
            had.get(had.len() * 9 / 10).filter(|_| had.len() >= ENOUGH_TO_KNOW).copied()
        };
        self.known.get(run).copied().unwrap_or_else(|| of_others().unwrap_or(self.unseen))
    }
}

/// So many runs say what the others will have, about.
const ENOUGH_TO_KNOW: usize = 10;

/// What a thread does next.
enum Next<'a, R> {
    /// This run, as this. And whether its runner makes something for it that it keeps for those that begin with the same.
    Run(&'a (Key, R), As, bool),
    /// Nothing now, but others go on.
    Wait,
    Over,
}

/// The place of a run.
enum As {
    /// Among the long ones, with a runner and limits of its own.
    Long(Seated),
    /// Among all others that share the memory.
    One(Seated),
    /// Nobody counts what it takes.
    Free,
}

impl<'a, R> Queue<'a, R> {
    /// The next long run, if there is a place for it. The ones behind it wait as well then: they would take what is getting free, and it would never have its turn. `on` is what the runner of this thread has
    /// begun with and keeps. A thread that waits keeps no runner.
    fn next(&mut self, room: &Arc<Room>, on: &mut Option<String>) -> Next<'a, R> {
        let first = self.slow.front().and_then(|(run, expected)| Some((*run, room.enter(*expected)?)));
        let next = match (first, &self.shares) {
            (Some((run, seat)), shares) => {
                self.slow.pop_front();
                Next::Run(run, if shares.is_some() { As::One(seat) } else { As::Long(seat) }, false)
            }
            // One that had to give way waits for more room than it had, and so do all others.
            (None, Some(_)) if !self.slow.is_empty() => Next::Wait,
            (None, shares) => match self.place(on.as_deref()) {
                Some((place, run)) => {
                    let goes_on = matches!(&place, Place::Alike(what) if on.as_ref() == Some(what));
                    let seat = shares.as_ref().map(|shares| match shares.expected(&run.0) {
                        // Stopped here it would lose what it keeps, and make that again.
                        expected if goes_on => Some(room.stay(expected)),
                        expected => room.enter(expected),
                    });
                    match seat {
                        Some(None) => Next::Wait,
                        seat => {
                            let begins = self.take(place, on);
                            Next::Run(run, seat.flatten().map_or(As::Free, As::One), begins)
                        }
                    }
                }
                None if self.slow.is_empty() && self.is_empty() && self.going == 0 => Next::Over,
                None => Next::Wait,
            },
        };
        match next {
            Next::Run(..) => self.going += 1,
            Next::Wait | Next::Over => self.leaves(on),
        }
        next
    }

    fn is_empty(&self) -> bool {
        self.others.is_empty() && self.alike.values().all(|own| own.left.is_empty())
    }

    /// Where the next one is that is no long run: among those that begin with what the runner keeps; or else where most time went the last time, with one of those that nobody has begun with or one that begins
    /// with nothing; or where one more runner saves most.
    fn place(&self, on: Option<&str>) -> Option<(Place, &'a (Key, R))> {
        let of =
            |(what, own): (&String, &Alike<'a, R>)| Some((Place::Alike(what.clone()), own.left.front()?.0));
        if let Some(own) = on.and_then(|on| self.alike.get_key_value(on)).and_then(of) {
            return Some(own);
        }
        let new = self.alike.iter().filter(|(_, own)| own.runners == 0 && !own.left.is_empty());
        let new = new.max_by(|(_, a), (_, b)| {
            (a.took, a.left.len()).partial_cmp(&(b.took, b.left.len())).unwrap_or(std::cmp::Ordering::Equal)
        });
        match (new, self.others.front()) {
            (Some((what, own)), other) if other.is_none_or(|(_, took)| own.took >= *took) => of((what, own)),
            (_, Some((run, _))) => Some((Place::Other, *run)),
            (_, None) => {
                let worth = self.alike.iter().filter(|(_, own)| own.is_worth());
                worth.max_by(|(_, a), (_, b)| a.saves().total_cmp(&b.saves())).and_then(of)
            }
        }
    }

    /// Take the first one of a place. Whether its runner makes something for it.
    fn take(&mut self, place: Place, on: &mut Option<String>) -> bool {
        let Place::Alike(what) = place else {
            self.others.pop_front();
            return false;
        };
        let begins = on.as_ref() != Some(&what);
        if begins {
            self.leaves(on);
        }
        if let Some(own) = self.alike.get_mut(&what) {
            own.left.pop_front();
            own.runners += usize::from(begins);
            own.beginning += usize::from(begins);
        }
        *on = Some(what);
        begins
    }

    /// The first run of a runner is over, however it has ended.
    fn has_begun(&mut self, on: &Option<String>) {
        if let Some(own) = on.as_ref().and_then(|what| self.alike.get_mut(what)) {
            own.beginning = own.beginning.saturating_sub(1);
        }
    }

    /// The runner of a thread is gone, or begins with something else.
    fn leaves(&mut self, on: &mut Option<String>) {
        if let Some(own) = on.take().and_then(|what| self.alike.get_mut(&what)) {
            own.runners = own.runners.saturating_sub(1);
        }
    }

    /// One of those took so many seconds that begin with what its runner keeps.
    fn took(&mut self, on: &Option<String>, begins: bool, seconds: f64) {
        let Some(own) = on.as_ref().and_then(|what| self.alike.get_mut(what)) else { return };
        if begins {
            own.first = Some(own.first.map_or(seconds, |first| first.min(seconds)));
        } else {
            own.others = (own.others.0 + 1, own.others.1 + seconds);
        }
    }
}

/// What a run is expected to have of the memory that nobody has seen here, in MiB, where its limit allows that: of 50 suites nearly all have less at their most (Jan 1 2027). One that has more than it was expected to gives way when there is not enough for all.
const UNSEEN: u64 = 512;

/// A run that took longer the last time, in seconds, starts before the others, the longest first: nothing waits for one then that started last.
const LONG: f64 = 10.0;

/// What is known of the runs of a suite from its last one here, whatever it was of, and from one that was cut off.
fn last_runs(log: &Path) -> BTreeMap<Key, Logged> {
    let read = |path: PathBuf| {
        let text = std::fs::read_to_string(path).unwrap_or_default();
        // One that was cut off can end in the middle of a line.
        let whole = text.rfind('\n').map_or("", |end| &text[..end]);
        Log::read(whole).map(|log| log.runs).unwrap_or_default()
    };
    let both = [log.to_path_buf(), crate::log::unfinished(log)].into_iter().flat_map(read);
    both.map(|run| (run.key(), run)).collect()
}

/// How long a thread waits that has nothing to do.
const WAIT: Duration = Duration::from_millis(50);

/// A thread that runs something, until this is dropped: also when it panics or when nothing can be asked, for the others would wait for it.
struct Busy<'a, 'b, R>(&'a Mutex<Queue<'b, R>>);

impl<R> Drop for Busy<'_, '_, R> {
    fn drop(&mut self) {
        if let Ok(mut queue) = self.0.lock() {
            queue.going -= 1;
        }
    }
}

/// The results so far.
struct Done {
    runs: BTreeMap<Key, Logged>,
    log: Going,
    said: Instant,
}

/// Run everything, on several runners at once: `slow` is known to need more than `others`, and starts first,
/// so that nothing waits for one that started last, and so do those that took long the last time. What turns out to need more joins it, and starts again; and so does
/// one that had to give way, since all of them had more memory than there is.
/// The log is written on the way, and once more at the end, in the order of the runs, with those that it had before.
fn execute<S: Runs>(
    suite: &S,
    options: &Options,
    before: Log,
    slow: &[&Planned<S>],
    others: &[&Planned<S>],
) -> Result<Log> {
    let started = Instant::now();
    let last = last_runs(&options.log);
    let going = Going::start(&options.log, &before)?;
    let Log { ran, runs: before } = before;
    let before: BTreeMap<Key, Logged> = before.into_iter().map(|run| (run.key(), run)).collect();
    let total = before.len() + slow.len() + others.len();
    // Without limits of their own, the runs that are known to be slow are runs like others.
    let (room, expected) = match (options.long, options.shared) {
        (Some(long), _) => (long.room, long.expected),
        (None, shared) => (shared.unwrap_or(u64::MAX), 0),
    };
    let room = Room::new(room);
    let took = |run: &&Planned<S>| last.get(&run.0).map_or(0.0, |own| own.seconds);
    let (mut first, others): (Vec<&Planned<S>>, Vec<&Planned<S>>) =
        others.iter().partition(|run| took(run) > LONG);
    first.sort_by(|one, other| took(other).total_cmp(&took(one)));
    let shares = options.shared.filter(|_| options.long.is_none()).map(|_| {
        let had = last.iter().filter_map(|(key, run)| Some((key.clone(), run.megabytes?)));
        Shares { known: had.collect(), unseen: UNSEEN.min(options.limits.memory), had: Vec::new() }
    });
    let expected_of = |run: &Planned<S>| match last.get(&run.0).and_then(|own| own.megabytes) {
        Some(had) => had.min(expected),
        None => expected,
    };
    let mut alike: BTreeMap<String, Alike<S::Run>> = BTreeMap::new();
    let mut alone = VecDeque::new();
    for run in first.into_iter().chain(others) {
        match suite.begins_with(&run.1) {
            None => alone.push_back((run, took(&run))),
            Some(what) => {
                let own = alike.entry(what).or_default();
                own.left.push_back((run, last.get(&run.0).map(|last| last.seconds)));
                own.took += took(&run);
            }
        }
    }
    alike.values_mut().for_each(|own| own.first = own.beginning_before());
    let queue = Mutex::new(Queue {
        slow: slow.iter().map(|run| (*run, expected_of(run))).collect(),
        others: alone,
        alike,
        shares,
        going: 0,
    });
    let done = Mutex::new(Done { runs: before, log: going, said: started });
    // One run, with how long it took, and what is expected of it when it has to go again.
    let one = |worker: &mut Worker, (key, run): &Planned<S>, place: As| -> Result<Result<f64, u64>> {
        let mut own = None;
        let is_slow = matches!(place, As::Long(_));
        match place {
            As::Long(seat) => {
                let limits = options.limits_of(&key.0);
                own = Some((Worker::seated(options.runner.clone(), limits, seat), limits));
            }
            As::One(seat) => worker.sit(Some(seat)),
            As::Free => {}
        }
        let (worker, limits) =
            own.as_mut().map_or((worker, options.limits), |(worker, limits)| (worker, *limits));
        let started_run = Instant::now();
        let ended = suite.run(worker, run, &limits);
        worker.sit(None);
        let Ended { verdict, steps, is_cut_short, parts } = ended?;
        let took = worker.took();
        if took.gave_way {
            let had = took.megabytes.unwrap_or(expected);
            return Ok(Err((had + had / 2).min(limits.memory)));
        }
        if !is_slow && options.long.is_some() && is_cut_short {
            return Ok(Err(expected));
        }
        // What it waited for a processor is no part of what it took. Where nothing was asked, there is only the clock.
        let time = if took.time.is_zero() { started_run.elapsed() } else { took.time };
        let logged = Logged {
            test: key.0.clone(),
            mode: key.1,
            status: verdict.status,
            why: verdict.why,
            steps,
            seconds: (time.as_secs_f64() * 1000.0).round() / 1000.0,
            megabytes: took.megabytes,
            parts,
        };
        if let (Some(shares), Some(had)) =
            (&mut queue.lock().expect("no thread panicked").shares, logged.megabytes)
        {
            shares.had.push(had);
        }
        let mut done = done.lock().expect("no thread panicked");
        done.log.add(&logged)?;
        let seconds = logged.seconds;
        done.runs.insert(key.clone(), logged);
        if done.said.elapsed() >= EVERY {
            done.said = Instant::now();
            println!("  {} of {total} runs after {} s", done.runs.len(), started.elapsed().as_secs());
        }
        Ok(Ok(seconds))
    };
    let work = || -> Result<()> {
        let mut worker = Worker::new(options.runner.clone(), options.limits);
        let mut on = None;
        loop {
            // The lock is given back before anything runs.
            let next = queue.lock().expect("no thread panicked").next(&room, &mut on);
            let (planned, place, begins) = match next {
                Next::Run(planned, place, begins) => (planned, place, begins),
                Next::Wait => {
                    // What it keeps without having anything to do is for the others now: 174 such runners kept 66 GB, and the last long runs waited for memory (Jan 1 2027).
                    worker = Worker::new(options.runner.clone(), options.limits);
                    if let Some(long) = options.long
                        && queue.lock().expect("no thread panicked").others.is_empty()
                    {
                        room.grow(long.at_the_end);
                    }
                    std::thread::sleep(WAIT);
                    continue;
                }
                Next::Over => return Ok(()),
            };
            let _busy = Busy(&queue);
            let is_one_of_them = suite.begins_with(&planned.1) == on;
            let ended = one(&mut worker, planned, place)?;
            let mut queue = queue.lock().expect("no thread panicked");
            if begins {
                queue.has_begun(&on);
            }
            match ended {
                Ok(seconds) if is_one_of_them => queue.took(&on, begins, seconds),
                Ok(_) => {}
                Err(expected) => queue.slow.push_back((planned, expected)),
            }
            // One that was stopped has lost what it kept.
            if !worker.is_there() {
                queue.leaves(&mut on);
            }
        }
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..options.jobs.max(1)).map(|_| scope.spawn(work)).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("no thread panicked"))
    })?;
    let Done { runs, log: going, .. } = done.into_inner().expect("no thread panicked");
    ensure!(runs.len() == total, "{} of {total} runs have a result", runs.len());
    let log = Log { ran, runs: runs.into_values().collect() };
    log.write(&options.log)?;
    going.end()?;
    Ok(log)
}

fn count(statuses: impl Iterator<Item = Status>) -> BTreeMap<Status, usize> {
    let mut counts = BTreeMap::new();
    statuses.for_each(|status| *counts.entry(status).or_default() += 1);
    counts
}

/// Every status in its own count: a timeout is neither a pass nor a fail (spec 004 FR4).
pub fn show_counts(counts: &BTreeMap<Status, usize>) -> String {
    let total: usize = counts.values().sum();
    let shown: Vec<String> = counts.iter().map(|(status, n)| format!("{n} {}", status.name())).collect();
    match shown.is_empty() {
        true => "no runs".to_string(),
        false => format!("{total} run{}: {}", if total == 1 { "" } else { "s" }, shown.join(", ")),
    }
}

/// What the listed runs say, with how many say the same, the most frequent first: one mistake can be behind
/// hundreds of runs.
fn reasons<'a>(runs: impl IntoIterator<Item = (&'a Key, &'a Cause)>) -> Vec<Reason> {
    let mut found: BTreeMap<&Cause, Reason> = BTreeMap::new();
    for ((test, _), cause) in runs {
        let new = || Reason { cause: cause.clone(), runs: 0, test: test.clone() };
        found.entry(cause).or_insert_with(new).runs += 1;
    }
    let mut found: Vec<Reason> = found.into_values().collect();
    found.sort_by_key(|reason| std::cmp::Reverse(reason.runs));
    found
}

/// The start of a list that can be long.
fn list(title: &str, lines: impl ExactSizeIterator<Item = String>) {
    const SHOWN: usize = 40;
    let count = lines.len();
    if count > 0 {
        println!("{count} {title}:");
        lines.take(SHOWN).for_each(|line| println!("  {line}"));
        if count > SHOWN {
            println!("  … and {} more", count - SHOWN);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::judge::Verdict;
    use crate::long_runs;
    use crate::runner::{Answer, Completion, Outcome, Request, Thrown};
    use crate::runs::Mode;
    use crate::test262::{self, Test262};

    /// test262 with something else for the Lean runner.
    struct Fake<'a, F> {
        suite: &'a Test262,
        answer: F,
    }

    impl<F: Fn(&Limits, &Request) -> Outcome + Sync> Runs for Fake<'_, F> {
        type Run = test262::Run;

        fn name(&self) -> &str {
            self.suite.name()
        }

        fn about(&self) -> String {
            self.suite.about()
        }

        fn plan(&self, slices: &[String]) -> Result<Plan<test262::Run>> {
            self.suite.plan(slices)
        }

        fn has(&self, slice: &str) -> bool {
            self.suite.has(slice)
        }

        fn whole(&self) -> Vec<String> {
            self.suite.whole()
        }

        fn outside(&self, slices: &[String]) -> Result<Vec<String>> {
            self.suite.outside(slices)
        }

        fn run(&self, _: &mut Worker, run: &test262::Run, limits: &Limits) -> Result<Ended> {
            Ok(test262::ended(run, &(self.answer)(limits, &run.request)))
        }
    }

    /// A suite of a few tests in a directory of its own, removed at the end.
    struct Demo {
        root: Directory,
        suite: Test262,
        options: Options,
    }

    /// One that is removed at the end.
    struct Directory(PathBuf);

    impl std::ops::Deref for Directory {
        type Target = Path;

        fn deref(&self) -> &Path {
            &self.0
        }
    }

    impl Demo {
        fn new(name: &str) -> Demo {
            let name = format!("lean-web-suite-{name}-{}", std::process::id());
            let root = Directory(std::env::temp_dir().join(name));
            let write = |path: &str, text: &str| {
                let path = root.join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            };
            let features = "## Proposed language features\nnext\n## Standard language features\nlet\n";
            write("suite/features.txt", features);
            write("suite/harness/assert.js", "");
            write("suite/harness/sta.js", "");
            for test in ["good", "wrong", "slow", "long", "todo", "stuck"] {
                write(&format!("suite/test/a/{test}.js"), "/*---\nflags: [onlyStrict]\n---*/");
            }
            write("suite/test/a/next.js", "/*---\nfeatures: [next]\n---*/");
            write("suite/test/a/part_FIXTURE.js", "not a test");
            write("suite/test/other/x.js", "/*---\n---*/");
            write(
                "expectations/skip.toml",
                "[directories]\nother = \"of another standard\"\n[features]\n[editions]\n[proposals]\n",
            );
            let suite = Test262 {
                suite: root.join("suite"),
                skips: root.join("expectations/skip.toml"),
                edition: "es2026".into(),
            };
            let options = Options {
                expectations: root.join("expectations"),
                set: "latest".into(),
                runner: Program { path: "none".into(), args: vec![] },
                slices: vec!["a".into()],
                if_present: false,
                last: false,
                resume: false,
                jobs: 2,
                occasion: Occasion::Cycle,
                landing_steps: LANDING.steps,
                limits: LANDING,
                long: Some(long(CYCLE)),
                shared: None,
                named: None,
                update: false,
                log: root.join("log/latest.jsonl"),
                origin: "a commit".into(),
            };
            Demo { root, suite, options }
        }

        /// Run it with answers that the tests' names give, each after the steps it needs.
        fn run(&self) -> Summary {
            let answer = |limits: &Limits, request: &Request| {
                assert_eq!((request.mode, request.preludes.len()), ("strict", 2));
                let ended = |completion, message: &str, steps: u64| {
                    let is_enough = steps <= limits.steps;
                    let error = Thrown { name: "Test262Error".into(), message: message.into() };
                    Outcome::Answer(Answer {
                        completion: if is_enough { completion } else { Completion::OutOfSteps },
                        in_: None,
                        error: (is_enough && completion != Completion::Normal).then_some(error),
                        printed: vec![],
                        async_: None,
                        steps: steps.min(limits.steps),
                        recomputed: 0,
                    })
                };
                match request.test.rsplit('/').next().unwrap() {
                    "good.js" => ended(Completion::Normal, "", 5),
                    "long.js" => ended(Completion::Normal, "", 6),
                    "wrong.js" => ended(Completion::Throw, "1 is not 2", 3),
                    "slow.js" => ended(Completion::Normal, "", 99),
                    "todo.js" => ended(Completion::Unsupported, "classes", 3),
                    "stuck.js" => Outcome::Broken("it ended".into()),
                    other => panic!("{other} was run"),
                }
            };
            drive(&Fake { suite: &self.suite, answer }, &self.options).unwrap()
        }

        /// The same, with nothing to run.
        fn read(&self) -> Result<Summary> {
            let answer = |_: &Limits, request: &Request| panic!("{} was run", request.test);
            drive(&Fake { suite: &self.suite, answer }, &self.options)
        }

        fn refused(&self) -> String {
            format!("{:#}", self.read().unwrap_err())
        }

        fn expect(&self, text: &str) {
            std::fs::write(self.options.expectations.join("latest.txt"), text).unwrap();
        }
    }

    impl Drop for Directory {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    const EXPECTED: &str = "run a\nlong: known\n  a/long.js [strict]\nfail: known\n  a/wrong.js [strict]\n\
        crash: known\n  a/stuck.js [strict]\ntimeout: known\n  a/slow.js [strict]\n\
        skip: known\n  a/todo.js [strict]\n";

    const LANDING: Limits = Limits { steps: 5, time: Duration::from_secs(1), memory: 1 };
    const CYCLE: Limits = Limits { steps: 9, time: Duration::from_secs(9), memory: 9 };

    /// Long runs with these limits, one at a time.
    fn long(limits: Limits) -> Long {
        Long { limits, room: 1, at_the_end: 1, expected: 1 }
    }

    /// spec 004 FR10, spec 007 FR9, spec 001 FR10: before a release, what the cycle's budget cuts short runs again, with more, and nothing else does. What passes there, or with a limit of its own, passes; what is
    /// cut short again does not, and what goes wrong is not expected. The cycle leaves all of them out.
    #[test]
    fn a_release_runs_what_was_cut_short() {
        let mut demo = Demo::new("release");
        let file = demo.root.join("long-runs.toml");
        let lines = |why: Option<&str>| {
            std::fs::write(&file, "# none\n").unwrap();
            Some(LongRuns::open(&file, "test262", why, "Dec 31 2026").unwrap())
        };
        demo.expect(EXPECTED);
        demo.options.slices.clear();
        let cycle = demo.options.long;
        let word = |demo: &Demo, test: &str| {
            let text = std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap();
            let read = Expectations::read(&text).unwrap();
            read.of(&(format!("a/{test}.js"), Mode::Strict)).map(Cause::word).unwrap_or_default()
        };

        // An update writes how each ends that was cut short, and only that.
        demo.options.occasion = Occasion::Release;
        demo.options.update = true;
        demo.options.named = lines(None);
        // One that is cut short there as well needs a limit of its own, or is a faster way's to do.
        demo.options.long = Some(long(Limits { steps: 98, ..CYCLE }));
        assert_eq!(show_counts(&demo.run().counts), "1 run: 1 timeout");
        assert_eq!(word(&demo, "slow"), "timeout-release");
        demo.options.long = Some(long(Limits { steps: 99, ..CYCLE }));
        assert_eq!(show_counts(&demo.run().counts), "1 run: 1 pass");
        assert_eq!(
            [word(&demo, "slow"), word(&demo, "wrong"), word(&demo, "long")],
            ["release", "fail", "long"]
        );
        // Now somebody has seen its end, and an update of everything leaves it out; one of its directory does not.
        assert_eq!(show_counts(&demo.run().counts), "no runs");
        demo.options.slices = vec!["a".into()];
        assert_eq!(show_counts(&demo.run().counts), "1 run: 1 pass");
        demo.options.slices.clear();

        // Afterwards each is held to its line: one that is cut short, or goes wrong, is not expected.
        demo.options.update = false;
        let summary = demo.run();
        assert_eq!(
            (show_counts(&summary.counts).as_str(), summary.unexpected, summary.stale),
            ("1 run: 1 pass", 0, 0)
        );
        demo.options.long = Some(long(Limits { steps: 98, ..CYCLE }));
        assert_eq!(demo.run().unexpected, 1);
        let written = std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap();
        demo.expect(&written.replace("fail: known", "timeout: out of steps"));
        demo.options.long = Some(long(Limits { steps: 99, ..CYCLE }));
        let summary = demo.run();
        assert_eq!(
            (show_counts(&summary.counts).as_str(), summary.unexpected),
            ("2 runs: 1 pass, 1 fail", 1)
        );
        demo.expect(&written);

        // The cycle has the others, and says how many it leaves out. Asked for by name such a run is cut short there, which is as expected, and an update keeps its line.
        demo.options.occasion = Occasion::Cycle;
        demo.options.long = cycle;
        assert_eq!(show_counts(&demo.run().counts), "5 runs: 2 pass, 1 fail, 1 crash, 1 skip");
        let log = Log::read(&std::fs::read_to_string(&demo.options.log).unwrap()).unwrap();
        assert_eq!(log.ran.left, 1);
        demo.options.slices = vec!["a".into()];
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        demo.options.update = true;
        demo.run();
        assert_eq!([word(&demo, "slow"), word(&demo, "wrong")], ["release", "fail"]);
    }

    /// spec 001 FR10, DEC-14: a run that needs more than the release's budget is measured by an update, gets a line with its own limit and a reason, and is held to that limit afterwards.
    #[test]
    fn a_release_holds_long_runs_to_their_own_limits() {
        let demo = Demo::new("named");
        demo.expect(EXPECTED);
        let file = demo.root.join("long-runs.toml");
        std::fs::write(&file, "# none\n").unwrap();
        // This one takes more steps than every run may.
        let answer = |limits: &Limits, request: &Request| {
            assert!(request.test.ends_with("slow.js"), "{} was run", request.test);
            let steps = 2_000_000_000;
            let is_enough = steps <= limits.steps;
            Outcome::Answer(Answer {
                completion: if is_enough { Completion::Normal } else { Completion::OutOfSteps },
                in_: None,
                error: None,
                printed: vec![],
                async_: None,
                steps: steps.min(limits.steps),
                recomputed: 0,
            })
        };
        let mut options = demo.options;
        options.occasion = Occasion::Release;
        options.slices.clear();
        let run = |options: &Options| drive(&Fake { suite: &demo.suite, answer }, options);
        let named = |why: Option<&str>| Some(LongRuns::open(&file, "test262", why, "Dec 31 2026").unwrap());

        options.update = true;
        options.long = Some(long(long_runs::LONGEST));
        options.named = named(None);
        let refused = format!("{:#}", run(&options).unwrap_err());
        assert!(refused.contains("a/slow.js and 0 other tests need more"), "{refused}");
        options.named = named(Some("a loop over all code points"));
        // It need not run again for that.
        options.last = true;
        run(&options).unwrap();
        options.last = false;
        let lines = long_runs::read(&std::fs::read_to_string(&file).unwrap()).unwrap();
        assert_eq!(
            (lines["test262/a/slow.js"].steps, lines["test262/a/slow.js"].limit_steps),
            (2_000_000_000, 3_000_000_000)
        );

        // Every other run has the release's budget, and this one its own.
        options.update = false;
        options.long = Some(long(crate::budget::MOST));
        options.named = named(None);
        let summary = run(&options).unwrap();
        assert_eq!(
            (show_counts(&summary.counts).as_str(), summary.unexpected, summary.stale),
            ("1 run: 1 pass", 0, 0)
        );
        let written = std::fs::read_to_string(&file).unwrap();
        std::fs::write(&file, "# none\n").unwrap();
        options.named = named(None);
        assert_eq!(run(&options).unwrap().unexpected, 1);
        // One that takes less by now needs no line, and that is told.
        std::fs::write(&file, written).unwrap();
        options.named = named(None);
        let faster = |limits: &Limits, request: &Request| match answer(limits, request) {
            Outcome::Answer(answer) => Outcome::Answer(Answer { steps: 900_000_000, ..answer }),
            other => other,
        };
        let summary = drive(&Fake { suite: &demo.suite, answer: faster }, &options).unwrap();
        assert_eq!((summary.unexpected, summary.stale), (0, 1));
    }

    /// spec 004 FR10: no more long runs go at once than their memory allows, whether they are listed as long or
    /// turn out to be, and all of them end.
    #[test]
    fn long_runs_do_not_go_all_at_once() {
        let mut demo = Demo::new("memory");
        let suite = demo.suite.suite.join("test/a");
        std::fs::remove_dir_all(&suite).unwrap();
        std::fs::create_dir_all(&suite).unwrap();
        for i in 0..24 {
            let name = if i < 20 { "long" } else { "short" };
            std::fs::write(suite.join(format!("{name}{i}.js")), "/*---\nflags: [module]\n---*/").unwrap();
        }
        demo.options.jobs = 8;
        demo.options.long = Some(Long { limits: CYCLE, room: 3, at_the_end: 3, expected: 1 });
        for listed in [0..0, 0..20, 5..12] {
            let not_listed = 20 - listed.len();
            let lines: String = listed.map(|i| format!("  a/long{i}.js [module]\n")).collect();
            demo.expect(&format!("run a\nlong: known\n{lines}"));
            // How many long runs go, and the most that did.
            let going = Mutex::new((0, 0));
            let answer = |limits: &Limits, request: &Request| {
                let is_long = request.test.contains("long");
                let has_more = limits.steps == CYCLE.steps;
                assert!(is_long || !has_more, "{} got more than it needs", request.test);
                if has_more {
                    let mut going = going.lock().unwrap();
                    going.0 += 1;
                    going.1 = going.0.max(going.1);
                }
                std::thread::sleep(Duration::from_millis(2));
                if has_more {
                    going.lock().unwrap().0 -= 1;
                }
                let is_enough = has_more || !is_long;
                Outcome::Answer(Answer {
                    completion: if is_enough { Completion::Normal } else { Completion::OutOfSteps },
                    in_: None,
                    error: None,
                    printed: vec![],
                    async_: None,
                    steps: if is_long { 8 } else { 3 },
                    recomputed: 0,
                })
            };
            let summary = drive(&Fake { suite: &demo.suite, answer }, &demo.options).unwrap();
            assert_eq!(show_counts(&summary.counts), "24 runs: 24 pass");
            assert_eq!((summary.unexpected, summary.stale), (not_listed, 0));
            let most = going.into_inner().unwrap().1;
            assert!((1..=3).contains(&most), "{most} long runs at once");
        }
    }

    /// spec 004 FR10: of runs that begin with the same each runner that gets one makes the beginning again. So one gets all of them as long as it is not known what that costs, and another one begins with them
    /// when enough is left for each; whoever has begun goes on with them, and where nobody has, that begins first with which most time goes by.
    #[test]
    fn what_begins_alike_goes_to_few_runners() {
        let names: Vec<(Key, ())> = (0..40).map(|i| ((format!("r{i:02}"), Mode::Only), ())).collect();
        fn alike(runs: &[(Key, ())], took: f64) -> Alike<'_, ()> {
            Alike { left: runs.iter().map(|run| (run, None)).collect(), took, ..Alike::default() }
        }
        let mut queue = Queue {
            slow: VecDeque::new(),
            others: names[30..].iter().map(|run| (run, 5.0)).collect(),
            alike: [("long", alike(&names[..20], 50.0)), ("short", alike(&names[20..30], 2.0))]
                .map(|(what, own)| (what.to_string(), own))
                .into(),
            shares: None,
            going: 0,
        };
        let room = Room::new(u64::MAX);
        let ask = |on: &mut Option<String>, queue: &mut Queue<'_, ()>| match queue.next(&room, on) {
            Next::Run((key, ()), _, begins) => format!("{}{}", key.0, if begins { " begins" } else { "" }),
            Next::Wait => "waits".to_string(),
            Next::Over => "over".to_string(),
        };
        let (mut one, mut two) = (None, None);
        assert_eq!(ask(&mut one, &mut queue), "r00 begins");
        // Somebody is at it, so the next one has what begins with nothing, and then the other script.
        assert_eq!((ask(&mut two, &mut queue), two.as_deref()), ("r30".to_string(), None));
        queue.has_begun(&one);
        queue.took(&one, true, 10.0);
        assert_eq!(ask(&mut one, &mut queue), "r01");
        for i in 31..40 {
            assert_eq!(ask(&mut two, &mut queue), format!("r{i}"));
        }
        assert_eq!(ask(&mut two, &mut queue), "r20 begins");
        // The beginning took 10 s, and each of the 18 that are left half a second: nobody else begins with them, for they are over before. With two seconds each they take one runner 36 s, and two of them 23.
        let mut three = None;
        queue.took(&one, false, 0.5);
        assert_eq!(ask(&mut three, &mut queue), "waits");
        queue.took(&one, false, 3.5);
        assert_eq!((ask(&mut three, &mut queue), three.as_deref()), ("r02 begins".to_string(), Some("long")));
        // With a third one all of it is over after 18 s and not 22, with a fourth after 15.5 and with a fifth after 14; and one more would save less than a tenth of its beginning.
        let (mut four, mut five) = (None, None);
        assert_eq!(ask(&mut four, &mut queue), "r03 begins");
        let more = ["r04 begins", "r05 begins", "waits"].map(|what| (what, ask(&mut None, &mut queue)));
        assert!(more.iter().all(|(what, said)| what == said), "{more:?}");
        // Whoever is over with one script goes to another one that is worth it, and a runner that was stopped has nothing of what it had begun with.
        for i in 21..30 {
            assert_eq!(ask(&mut two, &mut queue), format!("r{i}"));
        }
        assert_eq!((ask(&mut two, &mut queue), two), ("waits".to_string(), None));
        for on in [&mut four, &mut Some("long".to_string()), &mut Some("long".to_string())] {
            queue.has_begun(on);
            queue.leaves(on);
        }
        assert_eq!(ask(&mut five, &mut queue), "r06 begins");
        for i in 7..20 {
            assert_eq!(ask(&mut one, &mut queue), format!("r{i:02}"));
        }
        assert_eq!(ask(&mut one, &mut queue), "waits");
        queue.going = 0;
        assert_eq!(ask(&mut one, &mut queue), "over");

        // The longest come first, so that what each of the others took the last time says what is left, and not those that are over by now: of 433 cases most took half a second, and the first ones twelve.
        let long = [12.0, 11.0, 9.0].map(Some);
        let of = |runners: usize, left: usize| Alike {
            left: names
                .iter()
                .cycle()
                .zip(long.into_iter().chain([Some(0.5); 430]))
                .skip(433 - left)
                .collect(),
            took: 0.0,
            runners,
            beginning: 0,
            first: Some(10.0),
            others: (2, 23.0),
        };
        assert!(of(5, 433).is_worth() && of(11, 433).is_worth() && !of(12, 433).is_worth());
        assert!(of(1, 30).is_worth() && !of(1, 20).is_worth() && of(0, 20).is_worth());
    }

    /// spec 004 FR10: where somebody has run them before, as many runners begin with the same at once as it takes to be over soon, and nobody waits until the first one is through with the beginning. Each file of WebGPU's suite takes 73 s to load, and then its cases went one after
    /// the other: a landing waited 260 s for 221 of them with 3.8 of 32 processors busy (Jan 2 2027).
    #[test]
    fn runners_begin_at_once_where_it_is_over_sooner() {
        let files = [("scopes", 46, 3.65), ("javascript", 93, 1.72), ("labels", 19, 2.5), ("submit", 3, 1.7)];
        let names: Vec<(&str, Vec<(Key, ())>)> = files
            .iter()
            .map(|(file, count, _)| {
                (*file, (0..=*count).map(|i| ((format!("{file}{i}"), Mode::Only), ())).collect())
            })
            .collect();
        let of = |known: bool| -> Queue<'_, ()> {
            let alike = names.iter().zip(files).map(|((file, runs), (.., each))| {
                let mut own = Alike::default();
                for (i, run) in runs.iter().enumerate() {
                    own.left.push_back((run, known.then_some(if i == 0 { 75.0 } else { each })));
                }
                own.took = own.left.iter().filter_map(|(_, took)| *took).sum();
                own.first = own.beginning_before();
                (file.to_string(), own)
            });
            Queue {
                slow: VecDeque::new(),
                others: VecDeque::new(),
                alike: alike.collect(),
                shares: None,
                going: 0,
            }
        };
        let room = Room::new(u64::MAX);
        let began = |mut queue: Queue<'_, ()>| -> Vec<usize> {
            let mut all: Vec<Option<String>> = vec![None; 32];
            for on in &mut all {
                queue.next(&room, on);
            }
            files.iter().map(|(file, ..)| all.iter().flatten().filter(|on| on == file).count()).collect()
        };
        assert_eq!(began(of(true)), [5, 5, 3, 1]);
        // Of what nobody has run nobody knows how long the beginning takes.
        assert_eq!(began(of(false)), [1, 1, 1, 1]);
    }

    /// spec 004 FR10: the runs of a suite without long ones share the memory by what each had the last time, and not by what it may have, and those that took long the last time start first. So do long runs, and when the others are over they have more.
    #[test]
    fn runs_share_the_memory_by_what_they_had() {
        let mut demo = Demo::new("shared");
        let suite = demo.suite.suite.join("test/a");
        std::fs::remove_dir_all(&suite).unwrap();
        std::fs::create_dir_all(&suite).unwrap();
        let names: Vec<String> = (0..16).map(|i| format!("r{i:02}")).collect();
        for name in &names {
            std::fs::write(suite.join(format!("{name}.js")), "/*---\nflags: [module]\n---*/").unwrap();
        }
        // How many go at once at the most, and the order in which they start. So many as have room together wait for each other, and not for a clock: where much else is going on their threads begin late.
        let together = |demo: &Demo, count: usize| -> (usize, Vec<String>) {
            let (going, begins) = (Mutex::new((0, 0, Vec::new())), std::sync::Condvar::new());
            let answer = |limits: &Limits, request: &Request| {
                let name = Path::new(&request.test).file_stem().unwrap().to_string_lossy().into_owned();
                {
                    let mut going = going.lock().unwrap();
                    going.0 += 1;
                    going.1 = going.0.max(going.1);
                    going.2.push(name);
                    begins.notify_all();
                    let _ = begins
                        .wait_timeout_while(going, Duration::from_secs(20), |going| going.1 < count)
                        .unwrap();
                }
                std::thread::sleep(Duration::from_millis(3));
                going.lock().unwrap().0 -= 1;
                let is_enough = demo.options.long.is_none() || limits.steps == CYCLE.steps;
                Outcome::Answer(Answer {
                    completion: if is_enough { Completion::Normal } else { Completion::OutOfSteps },
                    in_: None,
                    error: None,
                    printed: vec![],
                    async_: None,
                    steps: 1,
                    recomputed: 0,
                })
            };
            let summary = drive(&Fake { suite: &demo.suite, answer }, &demo.options).unwrap();
            assert_eq!(show_counts(&summary.counts), "16 runs: 16 pass");
            let (_, most, order) = going.into_inner().unwrap();
            (most, order)
        };
        let run = |demo: &Demo| together(demo, 1);
        let had = |demo: &Demo, megabytes: u64, seconds: &dyn Fn(usize) -> f64| {
            let of = |(i, name): (usize, &String)| Logged {
                test: format!("a/{name}.js"),
                mode: Mode::Module,
                status: Status::Pass,
                why: String::new(),
                steps: None,
                seconds: seconds(i),
                megabytes: Some(megabytes),
                parts: Vec::new(),
            };
            let ran = Ran { slices: vec!["a".into()], origin: "before".into(), steps: 1, left: 0 };
            Log { ran, runs: names.iter().enumerate().map(of).collect() }.write(&demo.options.log).unwrap();
        };
        demo.expect("run a\n");
        (demo.options.jobs, demo.options.long, demo.options.shared) = (8, None, Some(300));
        demo.options.limits.memory = 9_000;
        // Nobody knows them: each may be as large as most are.
        let _ = std::fs::remove_file(&demo.options.log);
        assert_eq!(run(&demo).0, 1);
        // Until enough of them are over that say what the others will have.
        let key = |name: &str| (name.to_string(), Mode::Only);
        let mut shares = Shares { known: [(key("a"), 70)].into(), unseen: 500, had: vec![10; 8] };
        assert_eq!((shares.expected(&key("a")), shares.expected(&key("b"))), (70, 500));
        shares.had.extend([90, 20]);
        assert_eq!((shares.expected(&key("a")), shares.expected(&key("b"))), (70, 90));
        shares.had.extend([10; 10]);
        assert_eq!(shares.expected(&key("b")), 20);
        had(&demo, 100, &|_| 1.0);
        assert_eq!(together(&demo, 3).0, 3);
        had(&demo, 10, &|_| 1.0);
        assert!(together(&demo, 4).0 > 3, "all have room, whatever they may have");
        // The longest first, and the others in their order.
        demo.options.jobs = 1;
        had(&demo, 10, &|i| {
            if i == 9 {
                40.0
            } else if i == 14 {
                70.0
            } else {
                9.0
            }
        });
        let (_, order) = run(&demo);
        assert_eq!(order[..4], ["r14", "r09", "r00", "r01"]);
        // One that was cut off says it too, as far as it came.
        let _ = std::fs::remove_file(crate::log::unfinished(&demo.options.log));
        had(&demo, 10, &|i| if i == 5 { 30.0 } else { 1.0 });
        let text = std::fs::read_to_string(&demo.options.log).unwrap();
        std::fs::remove_file(&demo.options.log).unwrap();
        std::fs::write(crate::log::unfinished(&demo.options.log), &text[..text.len() - 20]).unwrap();
        assert_eq!(run(&demo).1[..2], ["r05", "r00"]);

        // Long ones that are known to be small go beside each other where one has room that nobody knows; and there are more when nothing else goes.
        demo.options.jobs = 8;
        demo.options.shared = None;
        let lines: String = names.iter().map(|name| format!("  a/{name}.js [module]\n")).collect();
        demo.expect(&format!("run a\nlong: known\n{lines}"));
        let long = |room, at_the_end| Some(Long { limits: CYCLE, room, at_the_end, expected: 100 });
        demo.options.long = long(100, 100);
        let _ = std::fs::remove_file(&demo.options.log);
        assert_eq!(run(&demo).0, 1);
        had(&demo, 20, &|_| 1.0);
        assert!((2..=5).contains(&run(&demo).0));
        let _ = std::fs::remove_file(&demo.options.log);
        demo.options.long = long(100, 300);
        assert!((2..=3).contains(&run(&demo).0));
    }

    /// spec 004 FR4: a timeout has its own count, and is neither a pass nor a fail.
    #[test]
    fn runner_counts_timeouts_apart() {
        let demo = Demo::new("timeouts");
        demo.expect(EXPECTED);
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "6 runs: 2 pass, 1 fail, 1 crash, 1 timeout, 1 skip");
    }

    /// spec 006 FR16: a suite knows every run that it has: one that no slice of the expectations has, and one on the list of what is not run, is told, and without
    /// expectations nothing has been asked.
    #[test]
    fn a_suite_says_all_that_it_has() {
        let demo = Demo::new("whole");
        let of = |expected: Option<&str>| {
            let file = demo.options.expectations.join("latest.txt");
            match expected {
                Some(text) => demo.expect(text),
                None => drop(std::fs::remove_file(&file)),
            }
            let found = whole(&demo.suite, &demo.options.expectations, "latest").unwrap();
            let passing: usize = found.passing.values().sum();
            let not_asked = found.others.iter().filter(|(_, cause, _)| cause.why == NOT_ASKED);
            let others: usize = found.others.iter().map(|(.., runs)| runs).sum();
            assert_eq!(found.runs, passing + others);
            (found.runs, passing, not_asked.map(|(.., runs)| runs).sum::<usize>())
        };
        // Two of its eight runs are on the skip list.
        assert_eq!(of(Some(EXPECTED)), (8, 2, 0));
        assert_eq!(of(Some("run a/slow.js\n")), (8, 1, 5));
        assert_eq!(of(Some("# nothing\n")), (8, 0, 6));
        assert_eq!(of(None), (8, 0, 6));
        // One that passes with the release's budget or with a limit of its own passes (spec 001 FR10); one that is cut short there as well, or goes wrong, does not.
        for (word, passing) in [("release", 3), ("named", 3), ("timeout-release", 2), ("fail-named", 2)] {
            assert_eq!(of(Some(&EXPECTED.replace("timeout: known", &format!("{word}: x")))), (8, passing, 0));
        }
    }

    /// spec 004 FR10, spec 002 FR13: a landing does not wait for the runs that are listed as too long, and says how
    /// many they are; the cycle does so with those that do not end in its budget either.
    #[test]
    fn a_landing_leaves_long_runs_to_the_cycle() {
        let mut demo = Demo::new("landing");
        demo.expect(EXPECTED);
        demo.options.occasion = Occasion::Landing;
        demo.options.long = None;
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "4 runs: 1 pass, 1 fail, 1 crash, 1 skip");
        let log = Log::read(&std::fs::read_to_string(&demo.options.log).unwrap()).unwrap();
        assert_eq!((log.ran.left, log.runs.len()), (2, 4));
        // The cycle has the long ones, and not the timeouts, whose end is known, unless one is asked for.
        demo.options.occasion = Occasion::Cycle;
        demo.options.long = Some(long(CYCLE));
        demo.options.slices.clear();
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "5 runs: 2 pass, 1 fail, 1 crash, 1 skip");
        demo.options.slices = vec!["a/slow.js".into()];
        assert_eq!(show_counts(&demo.run().counts), "1 run: 1 timeout");
        demo.options.occasion = Occasion::Landing;
        demo.options.long = None;
        demo.options.slices = vec!["a".into()];
        // One that is not listed is a timeout there.
        demo.expect(&EXPECTED.replace("long: known\n  a/long.js [strict]\n", ""));
        assert_eq!(demo.run().reasons[0].cause.word(), "timeout");
    }

    /// spec 004 FR10: one that is out of memory in the cycle says nothing in a landing, where it may be out of steps
    /// before. The cycle has it.
    #[test]
    fn a_landing_leaves_runs_that_are_out_of_memory() {
        let mut demo = Demo::new("landing-memory");
        demo.expect(&EXPECTED.replace("crash: known", "crash: out of memory"));
        assert_eq!(show_counts(&demo.run().counts), "6 runs: 2 pass, 1 fail, 1 crash, 1 timeout, 1 skip");
        demo.options.occasion = Occasion::Landing;
        demo.options.long = None;
        assert_eq!(show_counts(&demo.run().counts), "3 runs: 1 pass, 1 fail, 1 skip");
        let log = Log::read(&std::fs::read_to_string(&demo.options.log).unwrap()).unwrap();
        assert_eq!((log.ran.left, log.runs.len()), (3, 3));
    }

    /// spec 004 FR4: the runs that say the same are counted together, each status by itself, most first.
    #[test]
    fn reasons_are_counted() {
        let mut runs = BTreeMap::new();
        for (status, why, count) in [
            (Status::Skip, "unsupported: x", 3),
            (Status::Fail, "1 is not 2", 2),
            (Status::Crash, "1 is not 2", 4),
            (Status::Fail, "once", 1),
        ] {
            let cause = Cause::of(&Verdict { status, why: why.into() }, None, 0).unwrap();
            for i in 0..count {
                runs.insert((format!("{}/{why}/{i}.js", status.name()), Mode::Strict), cause.clone());
            }
        }
        let show = |reason: &Reason| format!("{} {}, as in {}", reason.runs, reason.cause, reason.test);
        let found: Vec<String> = reasons(&runs).iter().map(show).collect();
        let expected = [
            "4 crash: 1 is not 2, as in crash/1 is not 2/0.js",
            "3 skip: unsupported: x, as in skip/unsupported: x/0.js",
            "2 fail: 1 is not 2, as in fail/1 is not 2/0.js",
            "1 fail: once, as in fail/once/0.js",
        ];
        assert_eq!(found, expected);
    }

    /// spec 004 FR10: on another commit, a test that the suite does not have, or that its expectations do not
    /// run, says nothing; asked for by itself, it is an error.
    #[test]
    fn absent_slices_are_left_out_when_asked() {
        let mut demo = Demo::new("present");
        demo.expect(EXPECTED);
        demo.options.if_present = true;
        for slice in ["a/wrong.js", "a/none.js", "b"] {
            demo.options.slices = vec![slice.into()];
            assert_eq!(demo.run().unexpected, 0, "{slice}");
        }
        demo.expect(&EXPECTED.replace("fail: known\n  a/wrong.js [strict]\n", ""));
        demo.options.slices = vec!["a/wrong.js".into(), "a/none.js".into()];
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.reasons[0].test.as_str()), (1, "a/wrong.js"));
        // The expectations do not run it, so the suite would not have seen it.
        demo.expect("run b\n");
        assert_eq!(demo.run(), Summary::default());
        demo.options.if_present = false;
        assert!(demo.refused().contains("a/none.js"));
    }

    /// spec 002 FR13: a run that was skipped is not a pass: without its line in the expectations it
    /// fails the suite, as anything does that is not a pass.
    #[test]
    fn runner_never_passes_with_skips() {
        let demo = Demo::new("skips");
        assert_eq!(demo.run().unexpected, 5);
        for line in EXPECTED.lines().filter(|line| line.starts_with("  ")) {
            demo.expect(&EXPECTED.replace(&format!("{line}\n"), ""));
            assert_eq!(demo.run().unexpected, 1, "without `{line}`");
        }
    }

    /// spec 004 FR1: when everything runs, every test is in a slice or has a reason not to be.
    #[test]
    fn every_directory_runs_or_is_on_the_skip_list() {
        let mut demo = Demo::new("everything");
        demo.options.slices.clear();
        demo.expect(EXPECTED);
        assert_eq!(demo.run().unexpected, 0);
        std::fs::create_dir_all(demo.suite.suite.join("test/new/in")).unwrap();
        std::fs::write(demo.suite.suite.join("test/new/in/y.js"), "/*---\n---*/").unwrap();
        assert!(demo.refused().contains("new/in/y.js and 0 other tests do not run"), "{}", demo.refused());
        demo.options.slices = vec!["a".into()];
        assert_eq!(demo.run().unexpected, 0);
    }

    /// spec 003 FR16, spec 004 FR10: a run that was cut off goes on where it was, and comes to the same results.
    #[test]
    fn runs_go_on_where_they_were_cut_off() {
        let mut demo = Demo::new("resume");
        demo.expect(EXPECTED);
        let whole = demo.run();
        let log = std::fs::read_to_string(&demo.options.log).unwrap();
        // The first two runs were done.
        let part = demo.options.log.with_file_name("latest.jsonl.part");
        let lines: Vec<&str> = log.lines().take(3).collect();
        assert!(lines[1].contains("a/good.js") && lines[2].contains("a/long.js"), "{lines:?}");
        std::fs::write(&part, format!("{}\n", lines.join("\n"))).unwrap();
        demo.options.last = true;
        demo.options.slices.clear();
        assert!(demo.refused().contains("was cut off"));
        demo.options.last = false;
        demo.options.slices = vec!["a".into()];
        demo.options.resume = true;
        assert_eq!(demo.run(), whole);
        assert!(!part.exists());
        let again: Vec<Logged> =
            Log::read(&std::fs::read_to_string(&demo.options.log).unwrap()).unwrap().runs;
        let before = Log::read(&log).unwrap().runs;
        assert_eq!(again.len(), before.len());
        assert!(again.iter().zip(&before).all(|(a, b)| (a.key(), a.verdict()) == (b.key(), b.verdict())));
        assert!(demo.refused().contains("no run was cut off"));
    }

    /// spec 004 FR5: `--update` writes the expectations that make the same results expected, from this run or
    /// from the last one.
    #[test]
    fn updated_expectations_are_met() {
        let mut demo = Demo::new("update");
        demo.options.update = true;
        demo.run();
        demo.options.update = false;
        demo.options.slices.clear();
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        let written = std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap();

        // An update of everything leaves out what takes long, and an update of a directory does not.
        demo.options.update = true;
        assert_eq!(show_counts(&demo.run().counts), "4 runs: 1 pass, 1 fail, 1 crash, 1 skip");
        assert_eq!(std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap(), written);
        demo.options.update = false;

        // A run that is left out keeps its line, so that one has to be right.
        let expected = EXPECTED.replace("a/wrong.js", "a/good.js");
        demo.expect(&expected.replace("timeout: known", "timeout: out of steps"));
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (1, 1));
        demo.options.last = true;
        assert_eq!(demo.read().unwrap(), summary);
        demo.options.update = true;
        demo.read().unwrap();
        let again = std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap();
        assert_eq!(again, written);

        // With other steps, the last run says something else; and a suite that has changed is another one.
        demo.options.long = Some(long(Limits { steps: 10, ..CYCLE }));
        assert!(demo.refused().contains("not with the budget"));
        demo.options.long = Some(long(CYCLE));
        std::fs::remove_file(demo.suite.suite.join("test/a/good.js")).unwrap();
        assert!(demo.refused().contains("other runs than the suite"));
        demo.options.occasion = Occasion::Landing;
        assert!(demo.refused().contains("the cycle's budget"));
    }
}
