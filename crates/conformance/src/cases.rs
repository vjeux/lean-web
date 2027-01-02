//! The suites of the sub-projects (spec 060 FR3): cases that a crate reads from what others publish, and a Lean
//! program of the sub-project answers, a line of JSON for a line of JSON. Statuses, expectations, logs and the
//! scoreboard are those of every suite.
//!
//! A crate with such suites implements `Suite` for each, has `conformance::main(&[…])` for its `main`, and says in its
//! `Cargo.toml` what `cargo xtask conformance <sub-project>/<suite>` needs to know:
//!
//! ```toml
//! [package.metadata.suites.cavp]
//! runner = "lean-web-crypto"  # the Lean executable that answers
//! inputs = ["cavp"]           # what it reads of external.toml
//! landing = ["sha2"]          # what a landing runs; everything without it, and nothing with []
//! seconds = 60                # the most time for a case, and the most memory of the program
//! megabytes = 2048
//! release = 7200              # the most time for the cases that the cycle does not wait for, when there are such
//! ```

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::Value;

use crate::budget::Occasion;
use crate::drive::{Ended, Options, Plan, Runs, Summary, drive, expected, whole};
use crate::expectations::Key;
use crate::expectations::{Cause, is_in};
use crate::judge::{Status, Verdict, without_answer};
use crate::log::Part;
use crate::mutations;
use crate::runner::{Limits, Outcome, Program, Worker, excerpt};
use crate::runs::Mode;

/// A suite of a sub-project.
pub trait Suite: Sync {
    /// Its name: `cavp` in `cargo xtask conformance crypto/cavp`.
    fn name(&self) -> &str;

    /// Every case there is, in any order.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>>;

    /// The case as it is asked and judged. A suite whose requests are too much to have all of them at once makes each one
    /// here, when it is its turn, and it is gone afterwards.
    fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
        Ok(Cow::Borrowed(case))
    }

    /// Whether the answer to a case is right. Runs that say the same are listed together, so what is wrong says it
    /// without the numbers of the case.
    ///
    /// `{"unsupported": "<what>"}` and `{"limit": "<which>"}` never come here: a case that needs something that is
    /// not there yet is skipped, and one that stops at a limit is a timeout (spec 004 FR4, FR17).
    fn judge(&self, case: &Case, answer: &Value) -> Verdict;

    /// A case as it goes: what it asks the program, and what is said of the answers. A case asks once, but for a suite that says otherwise
    /// here: one whose questions depend on the answers before. All of a case are asked of one program. What comes of a part of the case by itself, such as a
    /// subtest of a page, goes to `Asked::part`, and the result of this is then that of the case without its parts.
    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let case = self.ready(case).with_context(|| format!("making the request of {}", case.id))?;
        let answer = program.ask(&case.request)?;
        Ok(self.judge(&case, &answer))
    }

    /// Those that a landing runs, of the cases in its slices: all of them, unless a suite has so many that a landing would take long for them. Such a
    /// suite says it here, mostly by `some_of_each`. The cycle runs every one.
    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        cases
    }

    /// What the program makes for the first of some cases and keeps for the others of them, when that takes long: the realm behind a script with which all of them begin. Few runners get these cases then, and
    /// each has nothing else until they are over.
    fn begins_with(&self, _: &Case) -> Option<String> {
        None
    }

    /// What is in the inputs and is no case, each with why (spec 002 FR13): `Cause::left_out`.
    fn left_out(&self, _inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        Ok(Vec::new())
    }

    /// Why a case is not run as long as no slice of the expectations has it, for a suite that runs one part after the other. Whoever names such a case or its
    /// directory on the command line runs it, and with `--update` it is a slice from then on.
    fn later(&self, _: &Case) -> Option<Cause> {
        None
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    /// A path without spaces, such as `sha2/SHA256ShortMsg/12`. A slice of the suite is the beginning of paths.
    pub id: String,
    /// What the Lean program is asked.
    pub request: Value,
    /// What the suite says is right. It is only for `judge`.
    pub expected: Value,
}

/// Of each kind of cases `most` at the most: the one that asks the least, the one that asks the most, and others at equal distances between these two, in the order of how long
/// what they ask is.
pub fn some_of_each<'a>(cases: Vec<&'a Case>, most: usize, kind: impl Fn(&Case) -> String) -> Vec<&'a Case> {
    let mut kinds: BTreeMap<String, Vec<(usize, &'a Case)>> = BTreeMap::new();
    for case in cases {
        kinds.entry(kind(case)).or_default().push((case.request.to_string().len(), case));
    }
    let some = |mut own: Vec<(usize, &'a Case)>| {
        own.sort_by_key(|(length, case)| (*length, &case.id));
        let last = own.len() - 1;
        let places: BTreeSet<usize> = match most {
            0 => BTreeSet::new(),
            1 => BTreeSet::from([0]),
            _ => (0..most).map(|i| i * last / (most - 1)).collect(),
        };
        places.into_iter().map(|at| own[at].1).collect::<Vec<_>>()
    };
    kinds.into_values().flat_map(some).collect()
}

/// The Lean program, for a case that asks it. It keeps how the case ended when there was no answer, so that no suite can say anything else of it.
pub struct Asked<'a> {
    worker: &'a mut Worker,
    ended: Option<Ended>,
    parts: Vec<Part>,
}

/// Why a suite says nothing of a case: the case is over, for there was no answer; or it could not be asked at all, and there is no result.
pub struct Over(Option<anyhow::Error>);

impl From<anyhow::Error> for Over {
    fn from(why: anyhow::Error) -> Over {
        Over(Some(why))
    }
}

impl Asked<'_> {
    /// The answer to a request. The case is over when there is none, because something is not there yet, at a limit, or when the program breaks;
    /// nothing is asked after that.
    pub fn ask(&mut self, request: &Value) -> Result<Value, Over> {
        if self.ended.is_some() {
            return Err(Over(None));
        }
        let outcome: Outcome<Value> = self.worker.ask(request)?;
        let is_cut_short = outcome.is_cut_short();
        let verdict = match outcome {
            Outcome::Answer(answer) => match stopped(&answer) {
                Some(verdict) => verdict,
                None => return Ok(answer),
            },
            other => without_answer(&other),
        };
        self.ended = Some(Ended { verdict, steps: None, is_cut_short, parts: Vec::new() });
        Err(Over(None))
    }

    /// What came of a part of the case. No other part has its name, and there is no line feed in it.
    pub fn part(&mut self, name: impl Into<String>, verdict: Verdict) {
        self.parts.push(Part { name: name.into(), status: verdict.status, why: verdict.why });
    }
}

/// Where the cases come from.
#[derive(Clone, Debug, Default)]
pub struct Inputs {
    /// Of each input, and of those with other versions for the profiles once more: `unicode@profiles`, which can be several where the engines bring different ones.
    directories: BTreeMap<String, Vec<PathBuf>>,
    own: PathBuf,
    texts: Vec<String>,
}

/// What follows an input's name where a version of the profiles is meant.
const OF_PROFILES: &str = "@profiles";

impl Inputs {
    /// The directory of an input of `external.toml`, in the version that the version set has.
    pub fn directory(&self, input: &str) -> Result<&Path> {
        let found = self.directories.get(input).and_then(|all| all.first());
        Ok(found.with_context(|| format!("the crate's Cargo.toml does not list the input `{input}`"))?)
    }

    /// Every version of an input that the set has, with its name and its directory: its own, and those that its profiles have
    /// where the engines bring others (spec 003 FR12).
    pub fn versions(&self, input: &str) -> Result<Vec<(&str, &Path)>> {
        let of_profiles = self.directories.get(&format!("{input}{OF_PROFILES}")).into_iter().flatten();
        let all = [self.directory(input)?].into_iter().chain(of_profiles.map(PathBuf::as_path));
        all.map(|directory| {
            let name = directory.file_name().and_then(|name| name.to_str());
            Ok((name.with_context(|| format!("{} is no version", directory.display()))?, directory))
        })
        .collect()
    }

    /// The sub-project's own `tests/`.
    pub fn own(&self) -> &Path {
        &self.own
    }

    /// The texts whose examples a suite of the main project runs, as its crate's `Cargo.toml` names them (`examples`).
    pub fn texts(&self) -> &[String] {
        &self.texts
    }
}

impl Verdict {
    pub fn pass() -> Verdict {
        Verdict { status: Status::Pass, why: String::new() }
    }

    pub fn fail(why: impl Into<String>) -> Verdict {
        Verdict { status: Status::Fail, why: why.into() }
    }
}

/// A suite with its cases, sorted by their names.
pub(crate) struct Loaded<'a> {
    suite: &'a dyn Suite,
    /// The suite's name on the command line, with the sub-project's.
    name: String,
    cases: Vec<Case>,
    left_out: Vec<(String, Cause)>,
}

impl<'a> Loaded<'a> {
    fn load(suite: &'a dyn Suite, name: String, inputs: &Inputs) -> Result<Loaded<'a>> {
        let mut cases =
            suite.cases(inputs).with_context(|| format!("reading the cases of {}", suite.name()))?;
        cases.sort_by(|a, b| a.id.cmp(&b.id));
        for case in &cases {
            let is_path =
                case.id.split('/').all(|name| !name.is_empty()) && !case.id.contains(char::is_whitespace);
            ensure!(is_path, "`{}` is no name for a case: a path without spaces", case.id);
        }
        if let Some(two) = cases.windows(2).find(|two| two[0].id == two[1].id) {
            bail!("two cases are called {}", two[0].id);
        }
        Ok(Loaded { suite, name, cases, left_out: suite.left_out(inputs)? })
    }
}

/// Do something with a suite of these inputs, as its program has it.
#[cfg(test)]
pub(crate) fn with_suite<T>(
    suite: &dyn Suite,
    inputs: &Inputs,
    then: impl FnOnce(&Loaded<'_>) -> Result<T>,
) -> Result<T> {
    then(&Loaded::load(suite, suite.name().to_string(), inputs)?)
}

impl Runs for Loaded<'_> {
    /// Where the case is in the list.
    type Run = usize;

    fn name(&self) -> &str {
        &self.name
    }

    fn about(&self) -> String {
        format!("{} cases", self.cases.len())
    }

    fn plan(&self, slices: &[String]) -> Result<Plan<usize>> {
        let is_asked = |id: &str| slices.iter().any(|slice| is_in(id, slice));
        for slice in slices {
            ensure!(self.has(slice), "{} has no case in `{slice}`", self.name());
        }
        let cases = self.cases.iter().enumerate().filter(|(_, case)| is_asked(&case.id));
        let others = self.cases.iter().filter(|case| !is_asked(&case.id));
        let later = others.filter_map(|case| Some((case.id.clone(), self.suite.later(case)?)));
        Ok(Plan {
            runs: cases.map(|(i, case)| ((case.id.clone(), Mode::Only), i)).collect(),
            skipped: self.left_out.iter().cloned().chain(later).collect(),
        })
    }

    fn has(&self, slice: &str) -> bool {
        self.cases.iter().any(|case| is_in(&case.id, slice))
    }

    fn whole(&self) -> Vec<String> {
        let first = |case: &Case| case.id.split('/').next().unwrap_or_default().to_string();
        self.cases.iter().map(first).collect::<BTreeSet<_>>().into_iter().collect()
    }

    fn outside(&self, slices: &[String]) -> Result<Vec<String>> {
        let others = self.cases.iter().filter(|case| !slices.iter().any(|slice| is_in(&case.id, slice)));
        Ok(others.filter(|case| self.suite.later(case).is_none()).map(|case| case.id.clone()).collect())
    }

    fn of_a_landing(&self, planned: &[(Key, usize)]) -> BTreeSet<Key> {
        let cases = planned.iter().map(|(_, at)| &self.cases[*at]).collect();
        self.suite.of_a_landing(cases).into_iter().map(|case| (case.id.clone(), Mode::Only)).collect()
    }

    fn begins_with(&self, run: &usize) -> Option<String> {
        self.suite.begins_with(&self.cases[*run])
    }

    fn run(&self, worker: &mut Worker, run: &usize, _: &Limits) -> Result<Ended> {
        let case = &self.cases[*run];
        let mut program = Asked { worker, ended: None, parts: Vec::new() };
        let said = self.suite.converse(case, &mut program);
        let parts = program.parts;
        if let Some(part) = parts.iter().find(|part| part.name.trim().is_empty() || part.name.contains('\n'))
        {
            bail!("{}: `{}` is no name for a part: some text on one line", case.id, part.name);
        }
        match (program.ended, said) {
            (Some(ended), _) => Ok(Ended { parts, ..ended }),
            (None, Ok(verdict)) => Ok(Ended { verdict, steps: None, is_cut_short: false, parts }),
            (None, Err(Over(Some(why)))) => Err(why),
            (None, Err(Over(None))) => bail!("{} is over, and nothing ended it", case.id),
        }
    }
}

/// An answer that is none: the case needs something that is not there yet, or stops at a limit.
fn stopped(answer: &Value) -> Option<Verdict> {
    let object = answer.as_object().filter(|object| object.len() == 1)?;
    let (word, what) = object.iter().next()?;
    let status = match word.as_str() {
        "unsupported" => Status::Skip,
        "limit" => Status::Timeout,
        _ => return None,
    };
    Some(Verdict { status, why: format!("{word}: {}", excerpt(what.as_str()?)) })
}

/// The program of a crate with suites: `<suite> --expectations <directory> …`, as `cargo xtask conformance` calls it.
/// It ends with 0 when everything went as expected, 1 when something did not, and 2 when it could not run.
pub fn main(suites: &[&dyn Suite]) -> ExitCode {
    match run(suites, std::env::args().skip(1)) {
        Ok(summary) if summary.unexpected == 0 => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(suites: &[&dyn Suite], arguments: impl Iterator<Item = String>) -> Result<Summary> {
    let mut arguments = arguments;
    let name = arguments.next().context("which suite?")?;
    let known = suites.iter().map(|suite| suite.name()).collect::<Vec<_>>().join(", ");
    let suite = suites.iter().find(|suite| suite.name() == name);
    let suite = *suite.with_context(|| format!("no suite `{name}`: there are {known}"))?;
    let mut name = name;
    let mut inputs = Inputs::default();
    let mut summary_file = None;
    let mut is_counted = false;
    let mut whole_file = None;
    let (mut mutations, mut tried_file, mut most) = (None, None, usize::MAX);
    let mut options = Options {
        expectations: PathBuf::new(),
        set: "latest".to_string(),
        runner: Program { path: PathBuf::new(), args: Vec::new() },
        slices: Vec::new(),
        if_present: false,
        last: false,
        resume: false,
        jobs: 1,
        occasion: Occasion::Cycle,
        landing_steps: u64::MAX,
        limits: Limits { steps: 0, time: Duration::from_secs(60), memory: 2_048 },
        long: None,
        shared: None,
        named: None,
        update: false,
        log: PathBuf::new(),
        origin: String::new(),
    };
    while let Some(argument) = arguments.next() {
        let mut value = || arguments.next().with_context(|| format!("{argument} has no value"));
        let number = |text: String| text.parse::<u64>().with_context(|| format!("`{text}` is no number"));
        match argument.as_str() {
            "--name" => name = value()?,
            "--expectations" => options.expectations = value()?.into(),
            "--set" => options.set = value()?,
            "--runner" => options.runner.path = value()?.into(),
            "--input" => {
                let given = value()?;
                let (input, directory) = given.split_once('=').context("--input is <name>=<directory>")?;
                inputs.directories.entry(input.to_string()).or_default().push(directory.into());
            }
            "--own" => inputs.own = value()?.into(),
            "--text" => inputs.texts.push(value()?),
            "--log" => options.log = value()?.into(),
            "--origin" => options.origin = value()?,
            "--summary" => summary_file = Some(PathBuf::from(value()?)),
            "--jobs" => options.jobs = usize::try_from(number(value()?)?)?,
            "--seconds" => options.limits.time = Duration::from_secs(number(value()?)?),
            "--megabytes" => options.limits.memory = number(value()?)?,
            // What all runners may have together, by what each had the last time.
            "--together" => options.shared = Some(number(value()?)?),
            "--landing" => options.occasion = Occasion::Landing,
            // Only what the expectations list as cut short, with the time that it has before a release.
            "--release" => options.occasion = Occasion::Release,
            "--if-present" => options.if_present = true,
            "--last" => options.last = true,
            "--resume" => options.resume = true,
            "--update" => options.update = true,
            "--expected" => is_counted = true,
            "--whole" => whole_file = Some(PathBuf::from(value()?)),
            // Whether its runs notice these mutations, each asked at most so many: `mutations`.
            "--mutations" => mutations = Some(PathBuf::from(value()?)),
            "--tried" => tried_file = Some(PathBuf::from(value()?)),
            "--most" => most = usize::try_from(number(value()?)?)?,
            _ if argument.starts_with("--") => bail!("no option {argument}"),
            _ => options.slices.push(argument),
        }
    }
    let suite = Loaded::load(suite, name, &inputs)?;
    if let Some(file) = whole_file {
        let whole = whole(&suite, &options.expectations, &options.set)?;
        std::fs::write(&file, serde_json::to_string(&whole)?)
            .with_context(|| format!("writing {}", file.display()))?;
        return Ok(Summary::default());
    }
    if let Some(file) = mutations {
        let tried = mutations::try_all(&suite, &options, &mutations::read(&file)?, most)?;
        let to = tried_file.context("--mutations needs `--tried <file>`")?;
        std::fs::write(&to, serde_json::to_string(&tried)?)
            .with_context(|| format!("writing {}", to.display()))?;
        return Ok(Summary::default());
    }
    let summary = match is_counted {
        true => expected(&suite, &options.expectations, &options.set)?,
        false => drive(&suite, &options)?,
    };
    if let Some(file) = summary_file {
        std::fs::write(&file, serde_json::to_string(&summary)?)
            .with_context(|| format!("writing {}", file.display()))?;
    }
    Ok(summary)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;
    use crate::expectations::NO_EDITION;

    /// Cases whose names say what the program answers.
    struct Demo(&'static [&'static str]);

    impl Suite for Demo {
        fn name(&self) -> &str {
            "demo"
        }

        fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
            assert_eq!(inputs.directory("vectors")?, Path::new("/in/vectors"));
            assert!(inputs.directory("other").is_err());
            assert_eq!(inputs.versions("vectors")?, [("vectors", Path::new("/in/vectors"))]);
            let case =
                |id: &&str| Case { id: id.to_string(), request: json!({ "ask": id }), expected: json!(1) };
            Ok(self.0.iter().map(case).collect())
        }

        fn judge(&self, case: &Case, answer: &Value) -> Verdict {
            match answer["is"] == case.expected {
                true => Verdict::pass(),
                false => Verdict::fail("another number"),
            }
        }

        fn left_out(&self, _: &Inputs) -> Result<Vec<(String, Cause)>> {
            Ok(vec![("old.txt".into(), Cause::left_out("of a withdrawn standard", Some(NO_EDITION)))])
        }
    }

    const CASES: Demo = Demo(&["a/good/1", "a/good/2", "a/wrong", "b/big", "b/dead", "b/todo"]);

    const PROGRAM: &str = r#"#!/bin/sh
while read -r line; do
  case $line in
    *good*) echo '{"is":1}';;
    *wrong*) echo '{"is":2}';;
    *todo*) echo '{"unsupported":"curves"}';;
    *big*) echo '{"limit":"output size"}';;
    *) echo 'it fell' >&2; exit 3;;
  esac
done
"#;

    struct Place(PathBuf);

    impl Place {
        fn new(name: &str) -> Place {
            use std::os::unix::fs::PermissionsExt as _;
            let root = std::env::temp_dir().join(format!("lean-web-cases-{name}-{}", std::process::id()));
            std::fs::create_dir_all(&root).unwrap();
            std::fs::write(root.join("program"), PROGRAM).unwrap();
            let is_program = std::fs::Permissions::from_mode(0o755);
            std::fs::set_permissions(root.join("program"), is_program).unwrap();
            // Another test may have started a program while this file was open for writing. That one has it open too, until it has become its
            // program, and nobody can run a file that is open for writing: "Text file busy". So wait until it can be run.
            let is_busy = || {
                let ran = std::process::Command::new(root.join("program"))
                    .stdin(std::process::Stdio::null())
                    .status();
                ran.is_err_and(|why| why.kind() == std::io::ErrorKind::ExecutableFileBusy)
            };
            while is_busy() {
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            Place(root)
        }

        fn run(&self, suite: &dyn Suite, arguments: &[&str]) -> Result<Summary> {
            let path = |name: &str| self.0.join(name).to_str().unwrap().to_string();
            let (expectations, program) = (path("expectations"), path("program"));
            let (log, summary) = (path("log.jsonl"), path("summary.json"));
            let all = ["demo", "--expectations", &expectations, "--runner", &program, "--log", &log];
            let input = ["--input", "vectors=/in/vectors", "--summary", &summary, "--jobs", "2"];
            let arguments = all.iter().chain(&input).chain(arguments).map(|argument| argument.to_string());
            let ran = run(&[suite], arguments)?;
            let written = std::fs::read_to_string(self.0.join("summary.json")).unwrap();
            assert_eq!(serde_json::from_str::<Summary>(&written).unwrap(), ran);
            Ok(ran)
        }
    }

    impl Drop for Place {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 060 FR3, spec 004 FR4, FR5, FR17: the cases of a sub-project have the statuses and the expectations of
    /// every suite: what is not there yet is skipped, what stops at a limit is a timeout, and nothing passes that did
    /// not answer.
    #[test]
    fn cases_are_driven_as_every_suite() {
        let place = Place::new("driven");
        assert!(place.run(&CASES, &[]).unwrap_err().to_string().contains("name no slice to run"));
        place.run(&CASES, &["--update"]).unwrap();
        let written = std::fs::read_to_string(place.0.join("expectations/latest.txt")).unwrap();
        let listed = "run a\nrun b\n\nfail: another number\n  a/wrong\n\n\
            crash: the runner ended (exit status: 3): it fell\n  b/dead\n\n\
            timeout: limit: output size\n  b/big\n\nskip: unsupported: curves\n  b/todo\n";
        assert!(written.ends_with(listed), "{written}");
        let summary = place.run(&CASES, &["a", "b/dead"]).unwrap();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(crate::show_counts(&summary.counts), "4 runs: 2 pass, 1 fail, 1 crash");
        // Another list, and what is not expected any more.
        std::fs::write(
            place.0.join("expectations/latest.txt"),
            written.replace("  a/wrong\n", "  a/good/1\n"),
        )
        .unwrap();
        let summary = place.run(&CASES, &[]).unwrap();
        assert_eq!((summary.unexpected, summary.stale), (1, 1));
        assert_eq!(summary.reasons[0].test, "a/wrong");
        assert!(place.run(&CASES, &["c"]).unwrap_err().to_string().contains("no case in `c`"));
        assert_eq!(place.run(&CASES, &["c", "--if-present"]).unwrap(), Summary::default());
    }

    /// spec 004 FR10, spec 002 FR10: a landing runs the cases that a suite says it has to, and says how many it leaves; the cycle runs every one. What a landing leaves keeps its line in the expectations, and is none that is gone.
    #[test]
    fn a_landing_has_some_of_a_suite_that_says_which() {
        struct Some_;
        impl Suite for Some_ {
            fn name(&self) -> &str {
                "demo"
            }

            fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
                CASES.cases(inputs)
            }

            fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
                some_of_each(cases, 1, |case| case.id.split('/').next().unwrap_or_default().to_string())
            }

            fn judge(&self, case: &Case, answer: &Value) -> Verdict {
                CASES.judge(case, answer)
            }
        }
        let place = Place::new("some");
        let whole = place.run(&Some_, &["--update"]).unwrap();
        assert_eq!(crate::show_counts(&whole.counts), "6 runs: 2 pass, 1 fail, 1 crash, 1 timeout, 1 skip");
        let landing = place.run(&Some_, &["--landing"]).unwrap();
        assert_eq!((landing.unexpected, landing.stale), (0, 0));
        assert_eq!(landing.counts.values().sum::<usize>(), 2);
        // The cycle has all but the one that is known to stop at a limit.
        let cycle = place.run(&Some_, &[]).unwrap();
        assert_eq!(crate::show_counts(&cycle.counts), "5 runs: 2 pass, 1 fail, 1 crash, 1 skip");
    }

    /// spec 004 FR10: a case that is cut short in the cycle runs before a release, and no other does. What passes there is listed as `release`, and the cycle leaves it out from then on.
    #[test]
    fn long_cases_run_before_a_release() {
        let place = Place::new("long");
        place.run(&CASES, &["--update"]).unwrap();
        let written = || std::fs::read_to_string(place.0.join("expectations/latest.txt")).unwrap();
        assert!(written().contains("timeout: limit: output size\n  b/big\n"));
        // It has an answer there.
        let program = PROGRAM.replace("{\"limit\":\"output size\"}", "{\"is\":1}");
        std::fs::write(place.0.join("program"), program).unwrap();
        let release = place.run(&CASES, &["--release", "--update"]).unwrap();
        assert_eq!(crate::show_counts(&release.counts), "1 run: 1 pass");
        assert!(
            written()
                .contains("release: passes with the release's budget, and not with the cycle's\n  b/big\n")
        );
        let again = place.run(&CASES, &["--release"]).unwrap();
        assert_eq!((again.counts.values().sum::<usize>(), again.unexpected, again.stale), (1, 0, 0));
        let cycle = place.run(&CASES, &[]).unwrap();
        assert_eq!(crate::show_counts(&cycle.counts), "5 runs: 2 pass, 1 fail, 1 crash, 1 skip");
    }

    /// spec 004 FR10, spec 002 FR10: some of each kind are its ends and others between them, by how long what they ask is, and all of it where there are few.
    #[test]
    fn some_of_a_kind_has_its_ends() {
        let case = |kind: &str, n: usize| Case {
            id: format!("{kind}/{n}"),
            request: json!("x".repeat(n)),
            expected: Value::Null,
        };
        let all: Vec<Case> = (0..9).map(|n| case("a", n)).chain([case("b", 5)]).collect();
        let some = |most: usize| -> Vec<String> {
            let kind = |case: &Case| case.id.split('/').next().unwrap_or_default().to_string();
            some_of_each(all.iter().rev().collect(), most, kind).iter().map(|case| case.id.clone()).collect()
        };
        assert_eq!(some(3), ["a/0", "a/4", "a/8", "b/5"]);
        assert_eq!(some(2), ["a/0", "a/8", "b/5"]);
        assert_eq!(some(1), ["a/0", "b/5"]);
        assert!(some(0).is_empty());
        assert_eq!(some(20).len(), 10);
    }

    /// spec 060 FR3: a suite may make a request when it is the case's turn, and what it made is what is judged. When it
    /// cannot make one there is no result at all.
    #[test]
    fn a_request_may_be_made_when_it_is_asked() {
        struct Late;
        impl Suite for Late {
            fn name(&self) -> &str {
                "demo"
            }

            fn cases(&self, _: &Inputs) -> Result<Vec<Case>> {
                let case = |i: usize| Case { id: format!("a/{i}"), request: json!(i), expected: Value::Null };
                Ok((0..3).map(case).collect())
            }

            fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
                let asked = ["good", "wrong"].get(case.request.as_u64().unwrap() as usize);
                let request = json!({ "ask": asked.context("no text")? });
                Ok(Cow::Owned(Case { id: case.id.clone(), request, expected: json!(1) }))
            }

            fn judge(&self, case: &Case, answer: &Value) -> Verdict {
                CASES.judge(case, answer)
            }
        }
        let place = Place::new("late");
        std::fs::create_dir_all(place.0.join("expectations")).unwrap();
        std::fs::write(place.0.join("expectations/latest.txt"), "run a\n").unwrap();
        let summary = place.run(&Late, &["a/0", "a/1"]).unwrap();
        assert_eq!(crate::show_counts(&summary.counts), "2 runs: 1 pass, 1 fail");
        let why = format!("{:#}", place.run(&Late, &["a/2"]).unwrap_err());
        assert!(why.contains("making the request of a/2: no text"), "{why}");
    }

    /// spec 060 FR3, spec 004 FR4: a case can ask again with what it was told. Where there is no answer, the case is over with what that means, whatever
    /// its suite says of it.
    #[test]
    fn a_case_can_ask_again() {
        struct Talk;
        impl Suite for Talk {
            fn name(&self) -> &str {
                "demo"
            }

            fn cases(&self, _: &Inputs) -> Result<Vec<Case>> {
                let case = |second: &&str| Case {
                    id: format!("a/{second}"),
                    request: json!(["good", second]),
                    expected: json!([1, 2]),
                };
                Ok(["wrong", "good", "todo", "dead", "dead/taken"].iter().map(case).collect())
            }

            fn judge(&self, _: &Case, _: &Value) -> Verdict {
                Verdict::fail("nobody asks for this")
            }

            fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
                let mut told = Vec::new();
                for ask in case.request.as_array().context("no questions")? {
                    let answer = program.ask(&json!({ "ask": ask, "told": told }));
                    // A suite that takes no answer for a good one.
                    if case.id == "a/dead/taken" && answer.is_err() {
                        return Ok(Verdict::pass());
                    }
                    told.push(answer?["is"].clone());
                }
                Ok(if json!(told) == case.expected {
                    Verdict::pass()
                } else {
                    Verdict::fail("other numbers")
                })
            }
        }
        let place = Place::new("again");
        std::fs::create_dir_all(place.0.join("expectations")).unwrap();
        std::fs::write(place.0.join("expectations/latest.txt"), "run a\n").unwrap();
        let summary = place.run(&Talk, &[]).unwrap();
        assert_eq!(crate::show_counts(&summary.counts), "5 runs: 1 pass, 1 fail, 2 crash, 1 skip");
        let said: Vec<&str> = summary.reasons.iter().map(|reason| reason.cause.why.as_str()).collect();
        assert!(said.contains(&"other numbers") && said.contains(&"unsupported: curves"), "{said:?}");
    }

    /// spec 004 FR2, FR4, FR5: each part of a case has a status and a line of its own, and counts for itself. The case is listed beside its parts when it did not end well itself. What its
    /// expectations say of it, when nobody runs it, is what they say of a part that does not pass.
    #[test]
    fn a_case_can_have_parts() {
        struct Pages;
        impl Suite for Pages {
            fn name(&self) -> &str {
                "demo"
            }

            fn cases(&self, _: &Inputs) -> Result<Vec<Case>> {
                let case = |id: &&str| Case { id: id.to_string(), request: json!(id), expected: Value::Null };
                Ok(["a/mixed", "a/good", "a/todo", "a/dead", "a/late"].iter().map(case).collect())
            }

            fn judge(&self, _: &Case, _: &Value) -> Verdict {
                Verdict::fail("nobody asks for this")
            }

            fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
                let skip = || Verdict { status: Status::Skip, why: "unsupported: x".to_string() };
                match case.id.as_str() {
                    "a/mixed" => {
                        program.part("first | of two", Verdict::pass());
                        program.part("second", Verdict::fail("1 is not 2"));
                    }
                    "a/todo" => (0..3).for_each(|i| program.part(format!("{i}"), skip())),
                    "a/late" => {
                        program.part("one", Verdict::pass());
                        return Ok(Verdict { status: Status::Timeout, why: "the harness".to_string() });
                    }
                    "a/dead" => {
                        program.part("one", Verdict::pass());
                        program.ask(&json!({ "ask": "dead" }))?;
                    }
                    _ => {}
                }
                Ok(Verdict::pass())
            }
        }
        let place = Place::new("parts");
        let first = place.run(&Pages, &["--update"]).unwrap();
        let counts = "10 runs: 4 pass, 1 fail, 1 crash, 1 timeout, 3 skip";
        assert_eq!(crate::show_counts(&first.counts), counts);
        let written = std::fs::read_to_string(place.0.join("expectations/latest.txt")).unwrap();
        let listed = "run a\n\nfail: 1 is not 2\n  a/mixed | second\n\n\
            crash: the runner ended (exit status: 3): it fell\n  a/dead\n\n\
            timeout: the harness\n  a/late\n\nskip: unsupported: x\n  a/todo/ (3 runs)\n";
        assert!(written.ends_with(listed), "{written}");
        // The one that is cut short is left to a release, and what the file says of its parts stays.
        let again = place.run(&Pages, &[]).unwrap();
        assert_eq!((again.unexpected, again.stale), (0, 0));
        assert_eq!(crate::show_counts(&again.counts), "8 runs: 3 pass, 1 fail, 1 crash, 3 skip");
        let known = expected(&loaded(&Pages), &place.0.join("expectations"), "latest").unwrap();
        assert_eq!(crate::show_counts(&known.counts), "5 runs: 1 pass, 1 fail, 1 crash, 1 timeout, 1 skip");
        // A part that goes wrong and is not listed, and one that is listed and passes.
        let file = place.0.join("expectations/latest.txt");
        std::fs::write(&file, written.replace("  a/mixed | second", "  a/mixed | first | of two")).unwrap();
        let wrong = place.run(&Pages, &["a/mixed"]).unwrap();
        assert_eq!((wrong.unexpected, wrong.stale, &*wrong.reasons[0].test), (1, 1, "a/mixed | second"));
    }

    /// spec 004 FR1, FR2, FR5: a suite can have parts that nobody has run yet. They are told with their reason, and a part that is named runs, and is a slice when its expectations are written.
    #[test]
    fn parts_of_a_suite_can_wait() {
        struct Parts;
        impl Suite for Parts {
            fn name(&self) -> &str {
                "demo"
            }

            fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
                CASES.cases(inputs)
            }

            fn judge(&self, case: &Case, answer: &Value) -> Verdict {
                CASES.judge(case, answer)
            }

            fn later(&self, case: &Case) -> Option<Cause> {
                is_in(&case.id, "b").then(|| Cause::left_out("nobody has run it yet", None))
            }
        }
        let place = Place::new("later");
        std::fs::create_dir_all(place.0.join("expectations")).unwrap();
        let file = place.0.join("expectations/latest.txt");
        std::fs::write(&file, "run a\n\nfail: another number\n  a/wrong\n").unwrap();
        // Nothing of `b` runs, and nobody says that it is missing.
        let all = place.run(&Parts, &[]).unwrap();
        assert_eq!((crate::show_counts(&all.counts).as_str(), all.unexpected), ("3 runs: 2 pass, 1 fail", 0));
        let whole = |slices: &[&str]| {
            let slices: Vec<String> = slices.iter().map(|slice| slice.to_string()).collect();
            let inputs = Inputs {
                directories: [("vectors".into(), vec!["/in/vectors".into()])].into(),
                own: PathBuf::new(),
                texts: vec![],
            };
            let suite = Loaded::load(&Parts, "demo".into(), &inputs).unwrap();
            let plan = suite.plan(&slices).unwrap();
            (plan.runs.len(), plan.skipped.len(), suite.outside(&slices).unwrap())
        };
        assert_eq!(whole(&["a"]), (3, 3, vec![]));
        assert_eq!(whole(&["b"]), (3, 0, vec!["a/good/1".into(), "a/good/2".into(), "a/wrong".into()]));
        assert_eq!(whole(&["a", "b/big"]), (4, 2, vec![]));
        assert_eq!(crate::show_counts(&place.run(&Parts, &["b/todo"]).unwrap().counts), "1 run: 1 skip");
        place.run(&Parts, &["b", "--update"]).unwrap();
        let written = std::fs::read_to_string(&file).unwrap();
        assert!(written.contains("run a\nrun b\n") && written.contains("  b/dead\n"), "{written}");
    }

    /// A suite without inputs.
    fn loaded(suite: &dyn Suite) -> Loaded<'_> {
        Loaded::load(suite, suite.name().to_string(), &Inputs::default()).unwrap()
    }

    /// spec 060 FR3, spec 003 FR12: a suite can have cases for each version that the set has: its own, and that of its profiles.
    #[test]
    fn a_suite_has_the_versions_of_the_profiles_too() {
        let of = |input: &str, all: &[&str]| (input.to_string(), all.iter().map(PathBuf::from).collect());
        let inputs = Inputs {
            directories: BTreeMap::from([
                of("ucd", &["/in/ucd/2.1"]),
                of("ucd@profiles", &["/in/ucd/2.0", "/in/ucd/1.9"]),
                of("idna", &["/in/idna/7"]),
            ]),
            own: PathBuf::new(),
            texts: Vec::new(),
        };
        let all = [("2.1", "/in/ucd/2.1"), ("2.0", "/in/ucd/2.0"), ("1.9", "/in/ucd/1.9")];
        assert_eq!(inputs.versions("ucd").unwrap(), all.map(|(name, path)| (name, Path::new(path))));
        assert_eq!(inputs.versions("idna").unwrap(), [("7", Path::new("/in/idna/7"))]);
        assert!(inputs.versions("other").is_err());
    }

    /// spec 060 FR3, spec 002 FR13: a case that nobody runs is an error, and so are two of one name and a name that
    /// the expectations could not hold.
    #[test]
    fn every_case_has_a_name_and_a_place() {
        let place = Place::new("places");
        std::fs::create_dir_all(place.0.join("expectations")).unwrap();
        std::fs::write(place.0.join("expectations/latest.txt"), "run a\n").unwrap();
        let why = place.run(&CASES, &[]).unwrap_err().to_string();
        assert!(why.contains("b/big and 2 other tests do not run"), "{why}");
        for (cases, why) in [
            (&["a/1", "a/1"][..], "two cases are called a/1"),
            (&["a b"], "`a b` is no name"),
            (&["a//b"], "`a//b` is no name"),
        ] {
            let refused = place.run(&Demo(cases), &["a"]).unwrap_err().to_string();
            assert!(refused.contains(why), "{refused}");
        }
        assert!(run(&[&CASES], ["other".to_string()].into_iter()).is_err());
        assert!(run(&[&CASES], ["demo", "--colour"].map(str::to_string).into_iter()).is_err());
    }
}
