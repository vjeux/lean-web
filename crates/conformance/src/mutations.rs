//! Whether the runs of a suite notice a change of the Lean that they ask (spec 004 FR13).
//!
//! Whoever makes the mutations of some Lean gives a list of them, each with a number, and a program that stands for the suite's runner. That program hears two variables, and answers as the runner does when it is told neither:
//!
//! - `LEAN_WEB_MUTATION=<number>`: it makes this one, from its start to its end.
//! - `LEAN_WEB_REACHED=<file>`: it adds a line there with the number of each place that it comes to, once, before it answers. What it comes to while it starts, every run comes to.
//!
//! So a run is asked for the places that it comes to, once, in a program of its own; and then each mutation is asked the runs that come to its place, the shortest of each directory first, until one does not pass that passes without it.
//! That is the only way in which one is noticed: Lean that does not type any more is no program, and what no run comes to was never tried.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

use crate::drive::{Options, Runs, expected_to_pass};
use crate::expectations::Key;
use crate::judge::{Status, Verdict};
use crate::runner::{Limits, Outcome, Program, Worker};
use crate::runs::Mode;

/// What the program is told.
pub const CHOSEN: &str = "LEAN_WEB_MUTATION";
pub const REACHED: &str = "LEAN_WEB_REACHED";

/// What spec 004 FR13 changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    /// A step left out.
    Step,
    /// A condition turned around.
    Condition,
    /// Two operands or two arguments exchanged.
    Exchange,
    /// A constant replaced by its neighbor.
    Neighbor,
    /// `?` for `!` and the other way round.
    Bang,
    /// A return moved before the step before it.
    Return,
    /// A restriction taken out of a production.
    Production,
    /// The rule of an early error left out.
    Early,
}

impl Kind {
    pub const ALL: [Kind; 8] = [
        Kind::Step,
        Kind::Condition,
        Kind::Exchange,
        Kind::Neighbor,
        Kind::Bang,
        Kind::Return,
        Kind::Production,
        Kind::Early,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Kind::Step => "step",
            Kind::Condition => "condition",
            Kind::Exchange => "exchange",
            Kind::Neighbor => "neighbor",
            Kind::Bang => "bang",
            Kind::Return => "return",
            Kind::Production => "production",
            Kind::Early => "early",
        }
    }
}

/// One single change of some Lean: a line of `places.jsonl`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mutation {
    /// What the program is told to make it, from 1 on. Another build can give it another one.
    pub number: u32,
    /// The declaration that it is in, by its whole name, `Compression.Kraft.sum`, or the algorithm by its unit, `ecma262:sec-tonumber`.
    pub declaration: String,
    pub kind: Kind,
    /// Which of the places of this kind there, from 1 on, in the order of the text. With the declaration and the kind it is its name, also when lines have moved.
    pub at: u32,
    pub was: String,
    pub now: String,
    /// The file and the line, `subprojects/compression/lean/Compression/Kraft.lean:28`, or the step of an algorithm, `3.b.ii`.
    pub place: String,
    /// Why the Lean with it is no program.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub broken: Option<String>,
}

impl Mutation {
    /// `Compression.Kraft.sum neighbor/2`.
    pub fn name(&self) -> String {
        format!("{} {}/{}", self.declaration, self.kind.name(), self.at)
    }
}

/// What a suite makes of a mutation.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fate {
    pub number: u32,
    /// How many of its runs come to the place, and how many of these were asked.
    pub reach: usize,
    pub asked: usize,
    /// The run that passes without it and not with it, with how it ended.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub noticed: Option<Noticed>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Noticed {
    pub run: String,
    pub mode: Mode,
    pub status: Status,
    pub why: String,
}

impl Noticed {
    fn by((run, mode): &Key, ended: Verdict) -> Noticed {
        Noticed { run: run.clone(), mode: *mode, status: ended.status, why: ended.why }
    }
}

/// How a suite went over some mutations.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tried {
    /// How many of its runs were asked of the program without a mutation, and how many of these pass there.
    pub runs: usize,
    pub passing: usize,
    /// Those that do not pass there, though the suite expects them to: the program is not quite the same as the runner, and these can notice nothing.
    pub unlike: Vec<Noticed>,
    /// In the order of the mutations, without those that are no program.
    pub fates: Vec<Fate>,
}

/// How often longer a run may take with a mutation than without, and how much more memory it may have, before it's taken for one that doesn't end; and what it gets beside that. A loop that goes on for ever is noticed so.
const LONGER: u32 = 10;
const LARGER: u64 = 4;
const AT_LEAST: Limits = Limits { steps: 0, time: Duration::from_secs(1), memory: 256 };

/// A run that passes without a mutation, with what it took.
#[derive(Clone, Copy, Debug)]
struct Passed {
    time: Duration,
    megabytes: u64,
}

/// The runs that come to a place.
type Reaching = Vec<u32>;

/// In which order the runs that come to a place are asked. The tests of a directory are much alike, so the shortest run of each directory comes first, and then the second of each: what a hundred
/// runs of one do not notice, one of another can.
fn in_turns(runs: Vec<u32>, directory: &[u32], took: &dyn Fn(usize) -> Duration) -> Vec<usize> {
    let mut own: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for run in runs {
        own.entry(directory[run as usize]).or_default().push(run as usize);
    }
    let mut turns = Vec::new();
    for mut runs in own.into_values() {
        runs.sort_by_key(|run| took(*run));
        turns.extend(runs.into_iter().enumerate());
    }
    turns.sort_by_key(|(turn, run)| (*turn, took(*run)));
    turns.into_iter().map(|(_, run)| run).collect()
}

/// Try these mutations on the runs of a suite that its expectations say pass, each on at most so many of those that come to its place.
pub fn try_all<S: Runs>(suite: &S, options: &Options, mutations: &[Mutation], most: usize) -> Result<Tried> {
    let runs = expected_to_pass(suite, options)?;
    let Options { runner, limits, jobs, .. } = options;
    try_on(suite, &runs, &Asks { runner, limits: *limits, jobs: *jobs, most }, mutations)
}

/// A question that our own program was asked, and its answer, both as they were written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kept {
    pub asked: String,
    pub said: String,
}

/// The cases of a comparison. They have no answers of their own, and were right when somebody else gave the same: so a mutation is noticed by our own answer, when that is another one than without it.
pub struct OfAComparison<'a> {
    pub name: &'a str,
    pub cases: &'a [Kept],
}

impl OfAComparison<'_> {
    /// Try these mutations on the cases, as `try_all` does on the runs of a suite.
    pub fn try_all(&self, asks: &Asks<'_>, mutations: &[Mutation]) -> Result<Tried> {
        let key = |i: usize| (format!("case {}", i + 1), Mode::Only);
        let runs: Vec<(Key, &Kept)> = self.cases.iter().enumerate().map(|(i, own)| (key(i), own)).collect();
        try_on(self, &runs, asks, mutations)
    }
}

impl<'a> Asked for OfAComparison<'a> {
    type Run = &'a Kept;

    fn name(&self) -> &str {
        self.name
    }

    fn ask(&self, worker: &mut Worker, run: &&'a Kept, _: &Limits) -> Result<Verdict> {
        Ok(match worker.ask_line::<Box<RawValue>>(run.asked.clone())? {
            Outcome::Answer(said) if said.get() == run.said.trim() => {
                Verdict { status: Status::Pass, why: String::new() }
            }
            Outcome::Answer(_) => {
                Verdict { status: Status::Fail, why: "another answer than without it".into() }
            }
            Outcome::OutOfTime => Verdict { status: Status::Timeout, why: "no answer in time".into() },
            Outcome::OutOfMemory(megabytes) => {
                Verdict { status: Status::Timeout, why: format!("no answer, with {megabytes} MB") }
            }
            Outcome::Broken(why) => Verdict { status: Status::Crash, why },
        })
    }
}

/// What can be asked: the runs of a suite, or the cases of a comparison.
trait Asked: Sync {
    type Run: Sync;

    fn name(&self) -> &str;

    fn ask(&self, worker: &mut Worker, run: &Self::Run, limits: &Limits) -> Result<Verdict>;
}

impl<S: Runs> Asked for S {
    type Run = S::Run;

    fn name(&self) -> &str {
        Runs::name(self)
    }

    fn ask(&self, worker: &mut Worker, run: &S::Run, limits: &Limits) -> Result<Verdict> {
        Ok(self.run(worker, run, limits)?.verdict)
    }
}

/// What is asked, and how.
pub struct Asks<'a> {
    /// The program with the mutations.
    pub runner: &'a Program,
    /// What a run may take without one.
    pub limits: Limits,
    pub jobs: usize,
    /// How many runs each mutation is asked at most.
    pub most: usize,
}

fn try_on<S: Asked>(
    suite: &S,
    planned: &[(Key, S::Run)],
    asks: &Asks<'_>,
    mutations: &[Mutation],
) -> Result<Tried> {
    let Asks { runner, limits: whole_limits, jobs, most } = *asks;
    // Two can go on at once in one process.
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let scratch = std::env::temp_dir().join(format!("lean-web-reached-{}-{call}", std::process::id()));
    std::fs::create_dir_all(&scratch).with_context(|| format!("creating {}", scratch.display()))?;
    let highest = mutations.iter().map(|own| own.number).max().unwrap_or(0);
    // The runs that come to each place, those that take least; and how many there are of them.
    let reached: Vec<Mutex<Reaching>> = (0..=highest).map(|_| Mutex::default()).collect();
    let passed = in_order(jobs, planned.len(), &|i| -> Result<Result<Passed, Noticed>> {
        let file = scratch.join(i.to_string());
        let mut worker = Worker::new(told(runner, REACHED, &file.to_string_lossy()), whole_limits);
        let ended = suite.ask(&mut worker, &planned[i].1, &whole_limits)?;
        let took = worker.took();
        let places = std::fs::read_to_string(&file).unwrap_or_default();
        let _ = std::fs::remove_file(&file);
        if ended.status != Status::Pass {
            return Ok(Err(Noticed::by(&planned[i].0, ended)));
        }
        for number in places.lines().map(|line| line.trim().parse::<usize>()) {
            let number =
                number.with_context(|| format!("{} has a line that is no number", file.display()))?;
            let Some(place) = reached.get(number) else { continue };
            place.lock().unwrap_or_else(PoisonError::into_inner).push(u32::try_from(i)?);
        }
        Ok(Ok(Passed { time: took.time, megabytes: took.megabytes.unwrap_or_default() }))
    })?;
    let _ = std::fs::remove_dir_all(&scratch);
    let passing = passed.iter().flatten().count();
    ensure!(
        passing > 0 || planned.is_empty(),
        "none of {} runs of {} passes with {}, though its expectations say so: that is another program",
        planned.len(),
        suite.name(),
        runner.path.display()
    );
    let mut directories: BTreeMap<&str, u32> = BTreeMap::new();
    let directory: Vec<u32> = planned
        .iter()
        .map(|((name, _), _)| {
            let next = u32::try_from(directories.len()).unwrap_or(u32::MAX);
            *directories.entry(name.rsplit_once('/').map_or("", |(directory, _)| directory)).or_insert(next)
        })
        .collect();
    let whole: Vec<&Mutation> = mutations.iter().filter(|own| own.broken.is_none()).collect();
    let fates = in_order(jobs, whole.len(), &|i| {
        let own = whole[i];
        let runs =
            std::mem::take(&mut *reached[own.number as usize].lock().unwrap_or_else(PoisonError::into_inner));
        let reach = runs.len();
        let program = told(runner, CHOSEN, &own.number.to_string());
        let mut worker = Worker::new(program.clone(), whole_limits);
        let mut fate = Fate { number: own.number, reach, asked: 0, noticed: None };
        let took = |run: usize| passed[run].as_ref().map_or(Duration::MAX, |own| own.time);
        for run in in_turns(runs, &directory, &took).into_iter().take(most) {
            let (key, what) = &planned[run];
            let limits = passed[run].as_ref().map_or(whole_limits, |own| limits_of(*own, whole_limits));
            worker.limit(limits);
            fate.asked += 1;
            let mut ended = suite.ask(&mut worker, what, &limits)?;
            // An answer is what the program says. That there is none can have another reason, so that it has to come again.
            if matches!(ended.status, Status::Crash | Status::Timeout) {
                ended = suite.ask(&mut Worker::new(program.clone(), limits), what, &limits)?;
            }
            if ended.status != Status::Pass {
                fate.noticed = Some(Noticed::by(key, ended));
                break;
            }
        }
        Ok(fate)
    })?;
    let unlike = passed.into_iter().filter_map(Result::err).collect();
    Ok(Tried { runs: planned.len(), passing, unlike, fates })
}

/// What a run gets with a mutation, by what it took without one.
fn limits_of(passed: Passed, most: Limits) -> Limits {
    Limits {
        steps: most.steps,
        time: (AT_LEAST.time + passed.time * LONGER).min(most.time),
        memory: (AT_LEAST.memory + passed.megabytes * LARGER).min(most.memory),
    }
}

/// The program with a variable set. `env` becomes the program, so that whoever looks at its memory looks at that.
fn told(program: &Program, name: &str, value: &str) -> Program {
    let words = [format!("{name}={value}"), program.path.to_string_lossy().into_owned()];
    Program {
        path: PathBuf::from("env"),
        args: words.into_iter().chain(program.args.iter().cloned()).collect(),
    }
}

/// What comes of each number below `count`, on so many threads, in their order.
fn in_order<T: Send>(
    jobs: usize,
    count: usize,
    each: &(dyn Fn(usize) -> Result<T> + Sync),
) -> Result<Vec<T>> {
    let next = AtomicUsize::new(0);
    let mut found: BTreeMap<usize, T> = std::thread::scope(|scope| {
        let work = || -> Result<Vec<(usize, T)>> {
            let mut own = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= count {
                    return Ok(own);
                }
                own.push((i, each(i)?));
            }
        };
        let threads: Vec<_> = (0..jobs.clamp(1, count.max(1))).map(|_| scope.spawn(work)).collect();
        let all = threads.into_iter().map(|thread| thread.join().expect("no thread panicked"));
        all.collect::<Result<Vec<_>>>().map(|all| all.into_iter().flatten().collect())
    })?;
    Ok((0..count).filter_map(|i| found.remove(&i)).collect())
}

/// The mutations of a file, one on each line.
pub fn read(file: &Path) -> Result<Vec<Mutation>> {
    let text = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
    let of = |line: &str| serde_json::from_str(line).with_context(|| format!("{}: `{line}`", file.display()));
    let all: Vec<Mutation> =
        text.lines().filter(|line| !line.trim().is_empty()).map(of).collect::<Result<_>>()?;
    let mut numbers: Vec<u32> = all.iter().map(|own| own.number).collect();
    numbers.sort_unstable();
    ensure!(
        numbers.first() != Some(&0),
        "{} has a mutation with the number 0, which is for none",
        file.display()
    );
    let twice = numbers.windows(2).find(|two| two[0] == two[1]);
    ensure!(
        twice.is_none(),
        "{} has two mutations with the number {}",
        file.display(),
        twice.map_or(0, |two| two[0])
    );
    Ok(all)
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::*;
    use crate::budget::Occasion;
    use crate::cases::{Case, Inputs, Suite};

    struct Demo;

    impl Suite for Demo {
        fn name(&self) -> &str {
            "demo"
        }

        fn cases(&self, _: &Inputs) -> Result<Vec<Case>> {
            let ids = ["a/first/1", "a/first/2", "a/loop", "a/same", "a/unlike", "a/wrong"];
            let case = |id: &str| Case { id: id.into(), request: json!({ "ask": id }), expected: json!(1) };
            Ok(ids.map(case).into())
        }

        fn judge(&self, case: &Case, answer: &Value) -> Verdict {
            if answer["is"] == case.expected { Verdict::pass() } else { Verdict::fail("another number") }
        }
    }

    /// It has four places, and comes to the fourth in no run. With the second mutation it never ends, with the third it says the same.
    const PROGRAM: &str = r#"#!/bin/sh
while read -r line; do
  case $line in *first*|*wrong*) place=1;; *loop*) place=2;; *) place=3;; esac
  is=1
  case $line in *unlike*) is=5;; esac
  if [ -n "$LEAN_WEB_REACHED" ]; then echo $place >> "$LEAN_WEB_REACHED"; fi
  if [ "$LEAN_WEB_MUTATION" = $place ]; then
    case $place in 1) is=2;; 2) while true; do sleep 1; done;; esac
  fi
  echo "{\"is\":$is}"
done
"#;

    fn mutation(number: u32, kind: Kind, broken: Option<&str>) -> Mutation {
        Mutation {
            number,
            declaration: "Demo.f".into(),
            kind,
            at: number,
            was: "1".into(),
            now: "2".into(),
            place: "lean/Demo.lean:3".into(),
            broken: broken.map(str::to_string),
        }
    }

    /// spec 004 FR13: the shortest run of each directory comes first, and then the second of each, so that many runs of one kind do not keep the others out.
    #[test]
    fn runs_are_asked_in_turns() {
        // runs 0 to 3 are of one directory, 4 and 5 of another, and 6 of a third
        let directory = [0, 0, 0, 0, 1, 1, 2];
        let took = |run: usize| Duration::from_millis([5, 1, 2, 3, 9, 4, 7][run]);
        assert_eq!(in_turns(vec![0, 1, 2, 3, 4, 5, 6], &directory, &took), [1, 5, 6, 2, 4, 3, 0]);
        assert_eq!(in_turns(vec![0, 6], &directory, &took), [0, 6]);
    }

    /// spec 004 FR13: a mutation is asked the runs that come to its place and pass without it, and is noticed by the first that doesn't pass: by a wrong answer, or by none in ten times the time. One that says the same survives, one that no
    /// run comes to was never tried, and one that is no program isn't there at all. A run that is expected to fail is not asked, and one that the program answers otherwise without a mutation is named.
    #[test]
    fn runs_notice_mutations() {
        use std::os::unix::fs::PermissionsExt as _;
        let root = std::env::temp_dir().join(format!("lean-web-mutations-{}", std::process::id()));
        std::fs::create_dir_all(root.join("expected")).unwrap();
        std::fs::write(root.join("expected/latest.txt"), "run a\n\nfail: another number\n  a/wrong\n")
            .unwrap();
        let program = root.join("program");
        std::fs::write(&program, PROGRAM).unwrap();
        std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
        let options = Options {
            expectations: root.join("expected"),
            set: "latest".into(),
            // Another test may have started a program while this file was open for writing, and then nobody can start it: a shell reads it.
            runner: Program { path: "sh".into(), args: vec![program.to_string_lossy().into_owned()] },
            slices: Vec::new(),
            if_present: false,
            last: false,
            resume: false,
            jobs: 4,
            occasion: Occasion::Cycle,
            landing_steps: u64::MAX,
            limits: Limits { steps: 0, time: Duration::from_secs(60), memory: 1024 },
            long: None,
            named: None,
            update: false,
            log: root.join("log.jsonl"),
            origin: String::new(),
        };
        let all = [
            mutation(1, Kind::Neighbor, None),
            mutation(2, Kind::Condition, None),
            mutation(3, Kind::Exchange, None),
            mutation(4, Kind::Step, None),
            mutation(5, Kind::Bang, Some("it does not type")),
        ];
        let tried = crate::cases::with_suite(&Demo, &Inputs::default(), |suite| {
            let tried = try_all(suite, &options, &all, 1)?;
            // With more of the runs the answers are the same.
            assert_eq!(try_all(suite, &options, &all, 100)?.fates[0].reach, 2);
            Ok(tried)
        });
        let tried = tried.unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        assert_eq!((tried.runs, tried.passing), (5, 4));
        assert_eq!(tried.unlike.iter().map(|own| own.run.as_str()).collect::<Vec<_>>(), ["a/unlike"]);
        let of =
            |fate: &Fate| (fate.number, fate.reach, fate.asked, fate.noticed.as_ref().map(|own| own.status));
        assert_eq!(
            tried.fates.iter().map(of).collect::<Vec<_>>(),
            [
                (1, 2, 1, Some(Status::Fail)),
                (2, 1, 1, Some(Status::Timeout)),
                (3, 1, 1, None),
                (4, 0, 0, None)
            ]
        );
        assert_eq!(all[0].name(), "Demo.f neighbor/1");
    }

    /// spec 004 FR13: a case of a comparison has our own program's answer without a mutation, and notices one by any other answer, or by none.
    #[test]
    fn cases_of_a_comparison_notice_by_our_own_answer() {
        let program = std::env::temp_dir().join(format!("lean-web-kept-{}", std::process::id()));
        std::fs::write(&program, PROGRAM).unwrap();
        let runner = Program { path: "sh".into(), args: vec![program.to_string_lossy().into_owned()] };
        let kept = |asked: &str, said: &str| Kept { asked: asked.into(), said: said.into() };
        // The last one had another answer from the program that was compared.
        let cases = [
            kept("\"first\"", "{\"is\":1}"),
            kept("\"loop\"", "{\"is\":1}"),
            kept("\"same\"", "{\"is\":1}"),
            kept("\"other\"", "{\"is\":2}"),
        ];
        let limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 1024 };
        let asks = Asks { runner: &runner, limits, jobs: 4, most: 100 };
        let all = [
            mutation(1, Kind::Neighbor, None),
            mutation(2, Kind::Condition, None),
            mutation(3, Kind::Exchange, None),
            mutation(4, Kind::Step, None),
        ];
        let tried = OfAComparison { name: "demo/other", cases: &cases }.try_all(&asks, &all).unwrap();
        std::fs::remove_file(&program).unwrap();
        assert_eq!((tried.runs, tried.passing), (4, 3));
        assert_eq!(tried.unlike.iter().map(|own| own.run.as_str()).collect::<Vec<_>>(), ["case 4"]);
        let of = |fate: &Fate| (fate.number, fate.reach, fate.noticed.as_ref().map(|own| own.status));
        assert_eq!(
            tried.fates.iter().map(of).collect::<Vec<_>>(),
            [(1, 1, Some(Status::Fail)), (2, 1, Some(Status::Timeout)), (3, 1, None), (4, 0, None)]
        );
    }

    /// spec 004 FR13: a file of mutations has each with a number of its own, and none with that of the program as it is.
    #[test]
    fn mutations_have_their_numbers() {
        let file = std::env::temp_dir().join(format!("lean-web-places-{}", std::process::id()));
        let of = |numbers: &[u32]| {
            let lines = numbers
                .iter()
                .map(|number| serde_json::to_string(&mutation(*number, Kind::Early, None)).unwrap() + "\n");
            std::fs::write(&file, lines.collect::<String>()).unwrap();
            read(&file).map(|all| all.len()).map_err(|why| why.to_string())
        };
        assert_eq!(of(&[2, 1, 7]), Ok(3));
        assert!(of(&[0, 1]).unwrap_err().contains("the number 0"));
        assert!(of(&[1, 2, 1]).unwrap_err().contains("two mutations with the number 1"));
        std::fs::remove_file(&file).unwrap();
    }
}
