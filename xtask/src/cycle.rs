//! `cargo xtask full-check --cycle` (spec 004 FR10): everything there is to check, on one commit; and for
//! what fails, the commit that broke it.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

use anyhow::{Context as _, Result, ensure};
use conformance::{Occasion, Reason};
use versions::Versions;

use crate::bisect::{self, Found, Tried};
use crate::cli::{Args, Verdict};
use crate::gates::{self, CLIPPY, FORMAT, TESTS, takes};
use crate::own_comparisons::{self, OwnComparison};
use crate::own_suites::{self, OwnSuite};
use crate::repo::{self, Repo};
use crate::steps::{self, Ended, Job, Memory, Share, Steps};
use crate::tree::Tree;
use crate::{deps, differential, generate, layout, processes, programs, replay, second_tree, suites};

/// A command line, so that a check is the same here and on any other commit.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Line {
    /// `cargo xtask …`
    Xtask(Vec<String>),
    /// `cargo …`
    Cargo(Vec<String>),
}

impl Line {
    fn xtask(words: &[&str]) -> Line {
        Line::Xtask(words.iter().map(|w| w.to_string()).collect())
    }

    fn cargo(words: &[&str]) -> Line {
        Line::Cargo(words.iter().map(|w| w.to_string()).collect())
    }

    /// It as a command in this checkout.
    fn command(&self, repo: &Repo) -> Result<Command> {
        match self {
            Line::Cargo(words) => {
                let mut command = repo::cargo(repo);
                command.args(words);
                Ok(command)
            }
            Line::Xtask(words) => {
                let words: Vec<&str> = words.iter().map(String::as_str).collect();
                gates::this_program(repo, &words)
            }
        }
    }

    /// How it ended by its exit status; nothing when what ended was not the check: cargo could not build
    /// `xtask` there, or it was killed.
    fn ended(&self, code: Option<i32>) -> Option<Ended> {
        match (self, code?) {
            (_, 0) => Some(Ended::Passed),
            (Line::Xtask(_), 1) | (Line::Cargo(_), _) => Some(Ended::Failed),
            (Line::Xtask(_), 2) => Some(Ended::CouldNotRun),
            _ => None,
        }
    }
}

/// One check of the cycle.
#[derive(Clone, Debug)]
struct Check {
    /// `refs/cycle/<id>` is the last commit that passed it here.
    id: String,
    name: String,
    line: Line,
    /// The suite that it runs, and with which budget: what goes wrong in one has reasons, each to search for.
    suite: Option<(String, Occasion)>,
    /// Where it leaves the cases that it finds, for one that looks for new ones. What those show was there before and says nothing about this commit: it is reported, and does not make the cycle red.
    searches: Option<String>,
    /// The ids of the checks that make what it reads, without which it cannot run.
    after: Vec<String>,
    /// Those of the checks that write where it reads, and have to be over, however they end.
    behind: Vec<String>,
    /// Whether it is about how long something takes by itself: it starts when all others are over.
    is_alone: bool,
    /// How many processors it can keep busy, and its memory.
    processors: usize,
    memory: Memory,
}

impl Check {
    fn new(id: &str, name: &str, line: Line) -> Check {
        let (id, name, memory) = (id.to_string(), name.to_string(), Memory::Takes(takes::LITTLE));
        let (suite, searches, after, behind) = (None, None, vec![], vec![]);
        Check { id, name, line, suite, searches, after, behind, is_alone: false, processors: 1, memory }
    }

    /// All of a suite, or, with the release's budget, what the cycle cuts short of it. `of` begins the ids of what it needs.
    fn of_suite(of: &str, suite: &str, set: &str, together: Option<u64>, occasion: Occasion) -> Check {
        let line = ["conformance", suite, "--budget", occasion.name(), "--versions", set];
        let (long, name) = match occasion {
            Occasion::Release => ("-long", format!("{suite}: long runs")),
            _ => ("", suite.to_string()),
        };
        let id = format!("{}{long}-{set}", suite.replace('/', "-"));
        // It starts as many runners at once as what it gets is enough for, by what each run had the last time. test262 has the longest runs, and needs most.
        let most = if suite == "test262" { takes::MOST_OF_TEST262 } else { takes::MOST_OF_A_SUITE };
        let (processors, memory) = (usize::MAX, Memory::Fills(most.max(together.unwrap_or_default())));
        let needs = [PROGRAMS, BUILD].map(|what| format!("{of}{what}"));
        let check = Check::new(&id, &name, Line::xtask(&line)).after(&needs.each_ref().map(String::as_str));
        Check { suite: Some((suite.to_string(), occasion)), ..check.with(processors, memory) }
    }

    /// The suites with the cycle's budget, each in full; and before a release also what that cuts short, where a suite has such runs (spec 004 FR10).
    fn of_suites(
        of: &str,
        set: &str,
        own_suites: &[&OwnSuite],
        with_test262: bool,
        is_release: bool,
    ) -> Vec<Check> {
        let ours = suites::SUITES.iter().filter(|_| with_test262).map(|suite| (*suite, None, true));
        let own = own_suites.iter().map(|own| (own.name.as_str(), own.together(), own.has_long_cases()));
        let all: Vec<(&str, Option<u64>, bool)> = ours.chain(own).collect();
        let check = |(suite, together, _): &(&str, Option<u64>, bool), occasion| {
            Check::of_suite(of, suite, set, *together, occasion)
        };
        let long = all.iter().filter(|(.., has_long)| is_release && *has_long);
        all.iter()
            .map(|own| check(own, Occasion::Cycle))
            .chain(long.map(|own| check(own, Occasion::Release)))
            .collect()
    }

    fn of_search(of: &str, name: &str, line: &[&str], found: String) -> Check {
        let needs = [PROGRAMS, BUILD].map(|what| format!("{of}{what}"));
        let check = Check::new(name, name, Line::xtask(line)).after(&needs.each_ref().map(String::as_str));
        Check { searches: Some(found), ..check.with(16, Memory::Takes(takes::ENGINES)) }
    }

    /// The same behind those with these ids.
    fn after(self, ids: &[&str]) -> Check {
        Check { after: ids.iter().map(|id| id.to_string()).collect(), ..self }
    }

    /// The same with so many processors and so much memory.
    fn with(self, processors: usize, memory: Memory) -> Check {
        Check { processors, memory, ..self }
    }
}

/// What others wait for: what cargo builds, and the builds of both Leans.
const PROGRAMS: &str = "programs";
const BUILD: &str = "build";
const STOCK: &str = "stock";

/// The two that measure by themselves the modules that took too long beside others (spec 003 FR17), in the build and in `replay`.
const TIMES: &str = "times";
const TIMES_OF_REPLAY: &str = "replay-times";

/// The days on which the tests of `cargo xtask` run once more: the first one of a year and of a month, Feb 29, and the last one of a year. A test that fails only on one of them stops everybody on that day (spec 004 FR10).
const OTHER_DAYS: [&str; 4] = ["2028-01-01", "2028-02-29", "2028-03-01", "2029-12-31"];

/// The checks of some libraries, or of all with none: both builds, and what judges them. `of` begins their ids, `say` says their names. slean builds these programs too, which suites and comparisons run: 21 of them were linked one after the other before, each by who ran it first, with 2 to 4 GB for each (Jan 1 2027).
fn of_lean(of: &str, libraries: &[&str], runs: &BTreeSet<&str>, say: &dyn Fn(&str) -> String) -> Vec<Check> {
    let id = |what: &str| format!("{of}{what}");
    let check = |what: &str, name: &str, words: &[&str]| {
        Check::new(&id(what), &say(name), Line::xtask(&[words, libraries].concat()))
    };
    let third = processors::all() / 3;
    let (build, stock) = (id(BUILD), id(STOCK));
    let by_stock = ["build", "--stock", "--from-nothing", "--times-later"];
    let by_slean: Vec<&str> =
        ["build"].into_iter().chain(runs.iter().flat_map(|program| ["--also", program])).collect();
    vec![
        check(BUILD, "slean builds", &by_slean).with(third, Memory::Takes(takes::BUILD)),
        check(STOCK, "stock Lean builds", &by_stock).with(third, Memory::Fills(takes::ALL_BY_STOCK)),
        check("axioms", "axioms", &["axioms", "--summary"])
            .after(&[&stock])
            .with(8, Memory::Takes(takes::ENGINES)),
        check("replay", "replay", &["replay", "--times-later"])
            .after(&[&stock])
            .with(64, Memory::Fills(takes::MOST_OF_REPLAY)),
        check("compare-builds", "the same from stock Lean", &["compare-builds"])
            .after(&[&build, &stock])
            .with(8, Memory::Takes(takes::BOTH_BUILDS)),
    ]
}

/// What a whole cycle has of the libraries that are built by their name (spec 003 FR17), beside the others. They are built into the same directories, so that whoever reads there waits until these builds are over, however they end.
fn add_apart(checks: &mut Vec<Check>, apart: &[&str]) {
    if apart.is_empty() {
        return;
    }
    // One of them can need another: they are built together, and not beside each other into one directory.
    let name = |name: &str| format!("lean: {}: {name}", apart.join(", "));
    let mut own = of_lean(APART, apart, &BTreeSet::new(), &name);
    for check in &mut own {
        // What is there of all others stays.
        if let Line::Xtask(words) = &mut check.line {
            words.retain(|word| word != "--from-nothing");
        }
        // They are a small part of what a build of everything has.
        (check.processors, check.memory) = (16, Memory::Takes(takes::OF_APART));
    }
    behind_builds(checks, &own);
    for what in [BUILD, STOCK] {
        let id = format!("{APART}{what}");
        let build = own.iter_mut().find(|check| check.id == id).expect("it has both builds");
        build.after = vec![what.to_string()];
    }
    // In front, for where nobody knows yet how long anything takes the first ones begin first, and nearly all others wait for these builds.
    checks.splice(0..0, own);
}

/// What the ids of the checks begin with that are about the libraries that no build of everything has.
const APART: &str = "apart-";

/// Have each of these checks that reads what a Lean has built of everything wait for that one's build of these libraries, where that is among the others.
fn behind_builds(checks: &mut [Check], others: &[Check]) {
    for what in [BUILD, STOCK] {
        let id = format!("{APART}{what}");
        for check in checks.iter_mut().filter(|check| check.after.iter().any(|need| need == what)) {
            check.behind.extend(others.iter().filter(|other| other.id == id).map(|other| other.id.clone()));
        }
    }
}

/// Those that start when all others are over.
fn alone(of: &str, libraries: &[&str], say: &dyn Fn(&str) -> String) -> [Check; 2] {
    let check = |what: &str, name: &str, line: Line, need: &str| {
        let check = Check::new(&format!("{of}{what}"), &say(name), line).after(&[&format!("{of}{need}")]);
        Check { is_alone: true, ..check }
    };
    let times = Line::xtask(&[&["build", "--times"], libraries].concat());
    [
        check(TIMES, "slow modules by themselves", times, STOCK),
        check(
            TIMES_OF_REPLAY,
            "replay of slow modules by themselves",
            Line::xtask(&["replay", "--times"]),
            "replay",
        ),
    ]
}

/// The checker that reads what the modules have as a text: all of them, or the theorems of these libraries.
fn of_texts(of: &str, name: &str, libraries: &[&str]) -> Check {
    let line = Line::xtask(&[&["replay", "--text"], libraries].concat());
    let check = Check::new(&format!("{of}replay-text"), name, line).after(&[&format!("{of}{STOCK}")]);
    check.with(64, Memory::Fills(takes::OF_TEXTS))
}

impl Check {
    /// It as a job that runs beside the others.
    fn job(&self, repo: &Repo, all: &[Check], has_room: bool) -> Result<Job> {
        let mut command = self.line.command(repo)?;
        if self.id == PROGRAMS || self.id.ends_with(&format!("-{PROGRAMS}")) {
            programs::are_to_be_built(&mut command);
        }
        if let Line::Cargo(_) = self.line {
            gates::in_its_own_directory(repo, &mut command);
        }
        let after: Vec<&str> = self.needs(all).map(|check| check.name.as_str()).collect();
        let processors = if has_room { self.processors } else { usize::MAX };
        let job = Job::new(&self.name, command, &after, processors, self.memory);
        let job =
            all.iter().filter(|check| self.is_behind(check)).fold(job, |job, check| job.behind(&check.name));
        let job = if self.suite.is_some() { job.of_many().filling_up() } else { job };
        Ok(if self.searches.is_some() { job.of_search() } else { job })
    }

    /// Whether another one has to be over before this one starts. Of those that are alone the second one waits for the first.
    fn is_behind(&self, other: &Check) -> bool {
        let is_alone =
            self.is_alone && (!other.is_alone || other.id.ends_with(TIMES) && other.id.len() < self.id.len());
        is_alone || self.behind.contains(&other.id)
    }

    /// The checks that make what it reads.
    fn needs<'a>(&'a self, all: &'a [Check]) -> impl Iterator<Item = &'a Check> {
        all.iter().filter(|check| self.after.contains(&check.id))
    }

    /// What is wrong, each with a command line that shows it on any commit, and how many more there are.
    fn wrong(&self, repo: &Repo, set: &str, ended: Ended) -> Result<(Vec<Probe>, usize)> {
        // One that could not run has left nothing, or what an earlier one has left.
        if ended != Ended::Failed {
            return Ok((vec![], 0));
        }
        let (found, all) = match (&self.suite, self.id.as_str()) {
            (Some((suite, occasion)), _) => {
                let reasons = suites::last_summary(repo, suite, set, *occasion)?.reasons;
                (of_reasons(suite, set, *occasion, &reasons), reasons.len())
            }
            (_, "replay") => {
                let refused = replay::last_refused(repo)?;
                (of_modules(&refused), refused.len())
            }
            (_, id) if id.starts_with("numbers-") => {
                let found = of_calculations(set, &differential::differing(repo)?);
                let all = found.len();
                (found, all)
            }
            _ => (vec![], 0),
        };
        let left_out = all - found.len();
        Ok((found, left_out))
    }
}

/// The searches for differences that nobody knows: programs, and texts that are only parsed, for a minute each, and each comparison of a crate for the seconds that it says. `of` begins the ids of what they need; with one, they are those of a sub-project.
fn searches(of: &str, set: &str, comparisons: &[OwnComparison]) -> Vec<Check> {
    let with =
        |line: &[&'static str]| -> Vec<&str> { [line, &["--seconds", SEARCH, "--versions", set]].concat() };
    let [programs, texts] = differential::found_of_node();
    let of_node = [
        ("differential node: new programs", with(&["differential", "node"]), programs),
        ("differential node --parse: new texts", with(&["differential", "node", "--parse"]), texts),
    ];
    let of_node = of_node.into_iter().filter(|_| of.is_empty());
    // These two start an engine for each processor, and find most.
    let of_node = of_node.map(|(name, line, found)| {
        let check = Check::of_search(of, name, &line, found);
        let memory = check.memory;
        check.with(48, memory)
    });
    let of_crates = comparisons.iter().map(|own| {
        let (name, seconds) = (format!("differential {}: new cases", own.name), own.seconds().to_string());
        let line = ["differential", &own.name, "--seconds", &seconds, "--versions", set];
        Check::of_search(of, &name, &line, own.found())
    });
    of_node.chain(of_crates).collect()
}

/// Every check, with the suites on a version set, those of the sub-projects too, and before a release with the long runs. Each is a command of its own, and all of them run beside each other as the steps of a landing do: one after the other they took hours (Jan 1 2027), and a cycle is to begin whenever `main` has moved (spec 007 FR2).
fn checks(
    set: &str,
    own_suites: &[OwnSuite],
    comparisons: &[OwnComparison],
    apart: &[&str],
    is_release: bool,
) -> Vec<Check> {
    let check = Check::new;
    let takes = |megabytes: u64| Memory::Takes(megabytes);
    // Whoever starts one of these programs beside others finds it built.
    let of_suites = own_suites.iter().map(|suite| suite.package.as_str());
    let packages: BTreeSet<&str> = of_suites
        .chain(comparisons.iter().map(OwnComparison::package))
        .chain(["differential", "numbers"])
        .collect();
    let build: Vec<&str> = ["build", "--programs"].into_iter().chain(packages).collect();
    let on = OTHER_DAYS.iter().flat_map(|day| ["--on", day]);
    let on_other_days: Vec<&str> = ["tests"].into_iter().chain(on).chain(["xtask"]).collect();
    let mut checks = vec![
        check(PROGRAMS, "programs", Line::xtask(&build)).with(48, takes(takes::PROGRAMS)),
        check(
            &format!("inputs-{set}"),
            "inputs as pinned",
            Line::xtask(&["fetch", "--verify", "--versions", set]),
        ),
        check("files", "files", Line::xtask(&["files"])),
        check("spec-check", "spec-check", Line::xtask(&["spec-check"])),
        check("gen", "gen --check --all", Line::xtask(&["gen", "--check", "--all"]))
            .after(&[PROGRAMS])
            .with(64, takes(takes::GENERATORS)),
        check("deps", "deps --external", Line::xtask(&["deps", "--external"])),
        check("words", "words", Line::xtask(&["words"])).after(&[PROGRAMS]).with(12, takes(takes::LITTLE)),
        check("format", "rust: format", Line::cargo(FORMAT)),
        check("clippy", "rust: clippy", Line::cargo(CLIPPY)).with(12, takes(takes::CLIPPY)),
        check("rust-tests", "rust: tests", Line::xtask(TESTS))
            .after(&[PROGRAMS])
            .with(48, takes(takes::TESTS)),
        // Behind them, for these build the same programs.
        check("other-days", "rust: tests on other days", Line::xtask(&on_other_days))
            .after(&[PROGRAMS, "rust-tests"])
            .with(16, takes(takes::TESTS_OF_DAYS)),
        check("readmes", "readmes", Line::xtask(&["readmes"]))
            .after(&[BUILD])
            .with(16, takes(takes::EXAMPLES)),
    ];
    let of_all = |name: &str| format!("lean: {name}");
    let runs: BTreeSet<&str> = programs_in_lean(own_suites, comparisons, "")
        .chain([suites::RUNNER.0, differential::NUMBERS.0])
        .collect();
    checks.extend(of_lean("", &[], &runs, &of_all));
    checks.push(of_texts("", "lean: replay from a text", &[]));
    // Half a minute of new cases each time, for the cycle goes on all the time.
    let numbers = ["differential", "node", "--numbers", "--seconds", "30", "--versions", set];
    let numbers = check(&format!("numbers-{set}"), "differential node: Numbers", Line::xtask(&numbers));
    checks.push(numbers.after(&[PROGRAMS, BUILD]).with(8, takes(takes::LITTLE)));
    let knowledge = ["test-knowledge", "--versions", set];
    let knowledge = check(&format!("test-knowledge-{set}"), "test-knowledge", Line::xtask(&knowledge));
    checks.push(knowledge.after(&[PROGRAMS]).with(24, takes(takes::KNOWLEDGE)));
    let profiles = ["profiles", "--versions", set];
    let profiles = check(&format!("profiles-{set}"), "profiles", Line::xtask(&profiles));
    checks.push(profiles.after(&[PROGRAMS, BUILD]).with(48, takes(takes::PROFILES)));
    // A landing compares it with its base; here, that every text can be counted.
    let coverage = check("coverage", "coverage", Line::xtask(&["coverage"]));
    checks.push(coverage.after(&[PROGRAMS]).with(12, takes(takes::COUNTS)));
    checks.extend(Check::of_suites("", set, &own_suites.iter().collect::<Vec<_>>(), true, is_release));
    add_apart(&mut checks, apart);
    checks.extend(alone("", &[], &of_all));
    checks
}

/// The programs in Lean that these suites and comparisons run whose names begin with this.
fn programs_in_lean<'a>(
    suites: &'a [OwnSuite],
    comparisons: &'a [OwnComparison],
    of: &str,
) -> impl Iterator<Item = &'a str> {
    let suites = suites.iter().filter(move |own| own.name.starts_with(of)).map(OwnSuite::runner);
    let comparisons =
        comparisons.iter().filter(move |own| own.name.starts_with(of)).map(OwnComparison::runner);
    suites.chain(comparisons)
}

/// Every check of one sub-project, without what is only for the others: the shared tools check the whole
/// repository in seconds, and all that is built, tested and proved is its own (spec 060 FR3).
fn checks_of(
    sub_project: &str,
    set: &str,
    packages: &[String],
    own_suites: &[OwnSuite],
    comparisons: &[OwnComparison],
) -> Vec<Check> {
    let folder = layout::folder(sub_project);
    let own = |id: &str, name: &str, line: Line| {
        Check::new(&format!("{sub_project}-{id}"), &format!("{sub_project}: {name}"), line)
    };
    let of = format!("{sub_project}-");
    let libraries = layout::libraries(&folder);
    let name = |name: &str| format!("{sub_project}: lean: {name}");
    let (programs, build) = (format!("{of}{PROGRAMS}"), format!("{of}{BUILD}"));
    let takes = |megabytes: u64| Memory::Takes(megabytes);
    let inputs = ["fetch", "--verify", "--sub-project", sub_project, "--versions", set];
    let words: Vec<&str> =
        ["build", "--programs"].into_iter().chain(packages.iter().map(String::as_str)).collect();
    let mut checks = vec![
        own(PROGRAMS, "programs", Line::xtask(&words)).with(48, takes(takes::PROGRAMS)),
        own(&format!("inputs-{set}"), "inputs as pinned", Line::xtask(&inputs)),
        own("files", "files", Line::xtask(&["files"])),
        own("spec-check", "spec-check", Line::xtask(&["spec-check"])),
        own("gen", "gen --check --all", Line::xtask(&["gen", "--check", "--all"]))
            .after(&[&programs])
            .with(64, takes(takes::GENERATORS)),
        own("deps", "deps --external", Line::xtask(&["deps", "--external"])),
        own("format", "rust: format", Line::cargo(FORMAT)),
    ];
    if !packages.is_empty() {
        let named: Vec<&str> = packages.iter().flat_map(|package| ["--package", package]).collect();
        let clippy = ["clippy", "--quiet", "--all-targets"].into_iter().chain(named.iter().copied());
        let clippy: Vec<&str> = clippy.chain(["--", "-D", "warnings"]).collect();
        checks.push(own("clippy", "rust: clippy", Line::cargo(&clippy)).with(12, takes(takes::CLIPPY)));
        let tests: Vec<&str> = TESTS.iter().copied().chain(packages.iter().map(String::as_str)).collect();
        let tests = own("rust-tests", "rust: tests", Line::xtask(&tests));
        checks.push(tests.after(&[&programs]).with(24, takes(takes::TESTS)));
    }
    let runs: BTreeSet<&str> =
        programs_in_lean(own_suites, comparisons, &format!("{sub_project}/")).collect();
    checks.extend(of_lean(&of, libraries, &runs, &name));
    checks.push(of_texts(&of, &name("replay from a text"), libraries));
    let readmes = own("readmes", "its README", Line::xtask(&["readmes", sub_project]));
    checks.push(readmes.after(&[&build]).with(16, takes(takes::EXAMPLES)));
    let own: Vec<&OwnSuite> =
        own_suites.iter().filter(|suite| suite.name.starts_with(&format!("{sub_project}/"))).collect();
    checks.extend(Check::of_suites(&of, set, &own, false, false));
    checks.extend(alone(&of, libraries, &name));
    checks
}

/// One thing that is wrong, and a command line that shows it on any commit.
#[derive(Clone, Debug)]
struct Probe {
    what: String,
    line: Line,
    /// How it ended here: what makes a commit bad.
    ended: Ended,
}

impl Probe {
    /// What running it on a commit says about the commit.
    fn judge(&self, got: Option<Ended>) -> Tried {
        match (self.ended, got) {
            (_, Some(Ended::Passed)) => Tried::Good,
            (wanted, Some(got)) if got == wanted => Tried::Bad,
            // What is wrong here is that it cannot run, and there it runs.
            (Ended::CouldNotRun, Some(_)) => Tried::Good,
            _ => Tried::Unknown,
        }
    }
}

/// How many seconds of each cycle look for differences that nobody knows.
const SEARCH: &str = "60";

/// `cargo xtask full-check --release`: a cycle for each version set, with the release's budget also for what the cycle's cuts short, and then the report of all of it (spec 004 FR10, Annex D; spec 007 FR11).
pub fn release(repo: &Repo, args: &Args) -> Result<Verdict> {
    let versions = Versions::load(&repo.root)?;
    let sets: Vec<String> = versions.sets().map(|set| set.name.to_string()).collect();
    let started = crate::clock::seconds()?;
    let mut verdicts = Vec::new();
    for set in &sets {
        println!("== the release check of the version set `{set}`");
        verdicts.push((set.clone(), run(repo, args, set, true)?));
    }
    let report = crate::release::write(repo, &sets, started)?;
    println!("{report}");
    let good = verdicts.iter().all(|(_, verdict)| *verdict == Verdict::Pass);
    for (set, verdict) in &verdicts {
        println!("version set `{set}`: {}", if *verdict == Verdict::Pass { "passed" } else { "FAILED" });
    }
    Ok(Verdict::pass_if(good))
}

/// The most probes for one check. Each is run on every commit that is tried.
const PROBES: usize = 12;

/// One probe for each reason that runs of a suite gave: the runs that say the same were probably broken
/// together, and one of them stands for all.
fn of_reasons(suite: &str, set: &str, occasion: Occasion, reasons: &[Reason]) -> Vec<Probe> {
    let probe = |Reason { cause, runs, test }: &Reason| Probe {
        what: format!("{suite}: {runs} runs: {cause}\n  tried with {test}"),
        line: Line::xtask(&[
            "conformance",
            suite,
            test,
            "--if-present",
            "--budget",
            occasion.name(),
            "--versions",
            set,
        ]),
        ended: Ended::Failed,
    };
    reasons.iter().take(PROBES).map(probe).collect()
}

/// One probe for each operation: its first calculation whose results differ.
fn of_calculations(set: &str, differing: &[String]) -> Vec<Probe> {
    let mut operations = BTreeSet::new();
    let first = |line: &&String| operations.insert(line.split(' ').next().unwrap_or_default().to_string());
    let probe = |line: &String| Probe {
        what: format!("differential node: {line}"),
        line: Line::xtask(&["differential", "node", "--numbers", "--case", line, "--versions", set]),
        ended: Ended::Failed,
    };
    differing.iter().filter(first).take(PROBES).map(probe).collect()
}

fn of_modules(refused: &[String]) -> Vec<Probe> {
    let probe = |module: &String| Probe {
        what: format!("replay: {module}"),
        line: Line::xtask(&["replay", module, "--if-present"]),
        ended: Ended::Failed,
    };
    refused.iter().take(PROBES).map(probe).collect()
}

pub fn cycle(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET).to_string();
    run(repo, args, &set, false)
}

/// The cycle on one version set, or what a release has of it.
fn run(repo: &Repo, args: &Args, set: &str, is_release: bool) -> Result<Verdict> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let changes = git(&["status", "--porcelain"])?;
    ensure!(
        changes.is_empty(),
        "the cycle is about a commit, and these are in none:\n{}",
        changes.trim_end()
    );
    let head = git(&["rev-parse", "HEAD"])?.trim().to_string();
    let named = match args.value("good") {
        Some(name) => {
            Some(ancestor(repo, name)?.with_context(|| format!("{name} is not before this commit"))?)
        }
        None => None,
    };
    let sub_project = args.value("sub-project");
    let tree = Tree::load(repo)?;
    // What cannot run here is no check, and its programs may be ones that cannot be built. Nothing is known of this commit by it then, so it is not kept as one that passes.
    let (versions, lacking) = (Versions::load(&repo.root)?, generate::lacking(repo)?);
    let mut left_out = Vec::new();
    let is_of = |name: &str| sub_project.is_none_or(|of| name.starts_with(&format!("{of}/")));
    let mut own_suites = own_suites::all(&tree)?;
    own_suites.retain(|suite| is_of(&suite.name));
    let own_suites = there(own_suites, &mut left_out, |own| own.without(&tree, &versions, set, &lacking))?;
    let mut comparisons = own_comparisons::all(&tree)?;
    comparisons.retain(|own| is_of(&own.name));
    let comparisons = there(comparisons, &mut left_out, |own| own.without(&tree, &versions, set, &lacking))?;
    let checks = match sub_project {
        None => {
            let has_begun = |library: &&str| {
                tree.under(&format!("{}/{library}/", layout::source_directory(library)), ".lean")
                    .next()
                    .is_some()
            };
            let apart: Vec<&str> = deps::apart().filter(has_begun).collect();
            checks(set, &own_suites, &comparisons, &apart, is_release)
        }
        Some(name) => {
            let known: Vec<&str> = layout::SUB_PROJECTS.iter().map(|(name, _)| *name).collect();
            ensure!(known.contains(&name), "no sub-project `{name}`: there are {}", known.join(", "));
            let crates = layout::crates(&tree)?.into_iter().filter(|own| own.sub_project == name);
            let packages: Vec<String> = crates.map(|own| own.name).collect();
            checks_of(name, set, &packages, &own_suites, &comparisons)
        }
    };
    let of = sub_project.map_or(String::new(), |name| format!(" for {name} alone"));
    println!("the cycle of {}{of}", describe(repo, &head));

    let mut steps = Steps::start();
    lacking.says().into_iter().chain(left_out).for_each(|without| steps.go_without(without));
    // Whoever reads a module finds all of them there, and no step writes while another one reads.
    if steps.step("gen", || generate::write(repo)) != Ended::Passed {
        return Ok(steps.finish("full-check --cycle", None));
    }
    let mut asked = checks;
    let mut searches =
        searches(&sub_project.map_or(String::new(), |name| format!("{name}-")), set, &comparisons);
    behind_builds(&mut searches, &asked);
    asked.extend(searches);
    if sub_project.is_none() {
        println!(
            "not in the cycle yet: the fastest stack of layers, for there is none above L0 (spec 004 FR8)"
        );
    }
    let all = Share { processors: processors::all(), megabytes: processes::free_memory() };
    let has_room = gates::has_room(all);
    let jobs = asked.iter().map(|check| check.job(repo, &asked, has_room)).collect::<Result<Vec<_>>>()?;
    steps.at_once(jobs, all, if has_room { steps::CROWD } else { 1 }, &repo.path(OUTPUTS))?;
    let mut probes = Vec::new();
    let mut found = Vec::new();
    for check in &asked {
        let ended = steps.ended(&check.name).with_context(|| format!("{} did not run", check.name))?;
        if let Some(place) = &check.searches {
            if ended == Ended::Found {
                found.extend(differential::cases(repo, place)?);
            }
            continue;
        }
        let reference = format!("refs/cycle/{}", check.id);
        if ended == Ended::Passed {
            git(&["update-ref", &reference, &head])?;
            continue;
        }
        // What another one has not made is no fault of this one, and that one is searched for.
        if check.needs(&asked).any(|need| steps.ended(&need.name).is_some_and(|ended| !ended.is_good())) {
            continue;
        }
        let (mut wrong, left_out) = check.wrong(repo, set, ended)?;
        if wrong.is_empty() {
            wrong.push(Probe { what: check.name.clone(), line: check.line.clone(), ended });
        }
        let good = match &named {
            Some(commit) => Some(commit.clone()),
            None => ancestor(repo, &reference)?,
        };
        probes.push((check.name.clone(), good, wrong, left_out));
    }
    let verdict = steps.finish("full-check --cycle", None);
    if !found.is_empty() {
        println!(
            "{} new cases do something else than what they are compared with, and are open until someone says why:",
            found.len()
        );
        found.iter().take(PROBES).for_each(|path| println!("  {}", path.display()));
    }
    for (check, _, found, _) in probes.iter().filter(|(_, good, ..)| good.is_none()) {
        println!(
            "{check}: {} to search for, and no commit is known to pass it: `--good` names one",
            found.len()
        );
    }
    for (check, .., left_out) in probes.iter().filter(|(.., left_out)| *left_out > 0) {
        println!("{check}: {left_out} more things are wrong, and are not searched for");
    }
    let searched = probes.into_iter().filter_map(|(_, good, found, _)| Some((good?, found)));
    let searched: Vec<(String, Probe)> = searched
        .flat_map(|(good, found)| found.into_iter().map(move |probe| (good.clone(), probe)))
        .collect();
    if !searched.is_empty() {
        blame(repo, set, &head, &searched)?;
    }
    Ok(verdict)
}

/// Those of these suites or comparisons that can run here; why the others cannot is added to what is left out.
fn there<T>(
    all: Vec<T>,
    left_out: &mut Vec<String>,
    without: impl Fn(&T) -> Result<Option<String>>,
) -> Result<Vec<T>> {
    let mut found = Vec::new();
    for own in all {
        match without(&own)? {
            Some(why) => left_out.push(why),
            None => found.push(own),
        }
    }
    Ok(found)
}

/// A commit by its name, if there is one of that name and it is `HEAD` or before it.
fn ancestor(repo: &Repo, name: &str) -> Result<Option<String>> {
    let mut parse = repo.command("git");
    parse.args(["rev-parse", "--verify", "--quiet", &format!("{name}^{{commit}}")]);
    let Ok(commit) = repo::output(&mut parse) else { return Ok(None) };
    let commit = commit.trim().to_string();
    let is_before = repo::run(repo.command("git").args(["merge-base", "--is-ancestor", &commit, "HEAD"]))?;
    Ok(is_before.then_some(commit))
}

fn describe(repo: &Repo, commit: &str) -> String {
    let line = repo::output(repo.command("git").args(["log", "-1", "--format=%h %s", commit]));
    line.map_or(commit.to_string(), |line| line.trim().to_string())
}

/// Search for the commit that broke each probe, from its good commit on, and say it.
fn blame(repo: &Repo, set: &str, head: &str, probes: &[(String, Probe)]) -> Result<()> {
    println!("== what broke it");
    // The commits from the oldest good one on. The others are among them, for they are all before `head`.
    let mut commits = vec![head.to_string()];
    for good in probes.iter().map(|(good, _)| good).collect::<BTreeSet<_>>() {
        let range = format!("{good}..{head}");
        let after =
            repo::output(repo.command("git").args(["rev-list", "--first-parent", "--reverse", &range]))?;
        if after.lines().count() >= commits.len() {
            commits = std::iter::once(good.as_str()).chain(after.lines()).map(str::to_string).collect();
        }
    }
    let place = |good: &String| {
        let at = commits.iter().position(|commit| commit == good);
        at.with_context(|| format!("{good} is not on the way to this commit"))
    };
    let good: Vec<usize> = probes.iter().map(|(good, _)| place(good)).collect::<Result<_>>()?;
    let newest = commits.len() - 1;

    let elsewhere = Elsewhere::open(repo, set)?;
    let found = bisect::search(newest, &good, |commit, wanted| {
        let started = Instant::now();
        let hash = &commits[commit];
        elsewhere.go_to(hash)?;
        let tried: Vec<Tried> = wanted
            .iter()
            .map(|&p| Ok(probes[p].1.judge(elsewhere.run(&probes[p].1.line, hash)?)))
            .collect::<Result<_>>()?;
        let count = |what: Tried| tried.iter().filter(|t| **t == what).count();
        println!(
            "tried {}, number {commit} of the {newest} commits to search: {} good, {} bad, {} cannot be tried, in {:.0} s",
            describe(repo, hash),
            count(Tried::Good),
            count(Tried::Bad),
            count(Tried::Unknown),
            started.elapsed().as_secs_f64()
        );
        Ok(tried)
    })?;
    for ((good, probe), found) in probes.iter().zip(found) {
        println!("{}", probe.what);
        let commit = |index: usize| describe(repo, &commits[index]);
        println!(
            "  {}",
            match found {
                Found::Commit(bad) => format!("BROKEN BY {}", commit(bad)),
                Found::Between(good, bad, tried) => format!(
                    "broken after {}, and at the latest by {}; of the {} commits between {tried} were tried, and none could be: {LOGS} says why",
                    commit(good),
                    commit(bad),
                    bad - good - 1
                ),
                Found::Before => format!(
                    "it fails on {} as well, where the search starts: it was broken before that, or not by a commit",
                    describe(repo, good)
                ),
                Found::NotAgain => "it passes when it runs again on this commit".to_string(),
            }
        );
    }
    Ok(())
}

/// What the checks write while they run.
const OUTPUTS: &str = "target/cycle/outputs";

/// What the probes wrote, one file for each commit.
const LOGS: &str = "target/cycle/logs";

/// A second working tree, for the other commits. It stays from one cycle to the next, with what was built.
struct Elsewhere<'a> {
    repo: &'a Repo,
    tree: Repo,
    logs: PathBuf,
    /// The version set of the cycle.
    set: &'a str,
}

impl Elsewhere<'_> {
    fn open<'a>(repo: &'a Repo, set: &'a str) -> Result<Elsewhere<'a>> {
        let tree = second_tree::open(repo, "target/cycle/tree")?;
        let logs = repo.path(LOGS);
        // The logs are of one search.
        let _ = std::fs::remove_dir_all(&logs);
        std::fs::create_dir_all(&logs).with_context(|| format!("creating {}", logs.display()))?;
        Ok(Elsewhere { repo, tree, logs, set })
    }

    fn go_to(&self, commit: &str) -> Result<()> {
        second_tree::go_to(self.repo, &self.tree, commit)?;
        self.run(&Line::xtask(&["fetch", "--versions", self.set]), commit)?;
        Ok(())
    }

    /// Run a line on the commit that is there, as if from a shell in that tree.
    fn run(&self, line: &Line, commit: &str) -> Result<Option<Ended>> {
        let path = self.logs.join(format!("{commit}.txt"));
        let mut log = std::fs::OpenOptions::new();
        let log = log.create(true).append(true).open(&path);
        let mut log = log.with_context(|| format!("writing {}", path.display()))?;
        let (first, words): (&[&str], &Vec<String>) = match line {
            Line::Xtask(words) => (&["xtask"], words),
            Line::Cargo(words) => (&[], words),
        };
        let shown: Vec<&str> = first.iter().copied().chain(words.iter().map(String::as_str)).collect();
        std::io::Write::write_all(&mut log, format!("$ cargo {}\n", shown.join(" ")).as_bytes())?;
        let mut command = second_tree::cargo(&self.tree.root);
        command.args(shown).stdin(Stdio::null()).stdout(log.try_clone()?).stderr(log);
        Ok(line.ended(command.status().context("running cargo")?.code()))
    }
}

#[cfg(test)]
mod tests {
    use conformance::{Cause, Status, Verdict};

    use super::*;
    use crate::COMMANDS;
    use crate::cli::{self, Request};

    /// spec 004 FR9, FR10: the cycle has everything a landing can ask for, every declaration checked from a text of it, and every
    /// suite with its larger budget, and each of its command lines is one that exists.
    #[test]
    fn the_cycle_has_every_check() {
        let checks = checks("latest", &[], &[], &deps::apart().collect::<Vec<_>>(), false);
        let ids: BTreeSet<&str> = checks.iter().map(|check| check.id.as_str()).collect();
        assert_eq!(ids.len(), checks.len(), "two checks share a reference");
        for id in crate::gates::landing_checks().chain(["inputs-latest", "replay-text", "compare-builds"]) {
            assert!(ids.contains(id), "the cycle has no {id}");
        }
        // And everything that it does with all libraries, with those that no build of everything has.
        for id in ["build", "stock", "axioms", "replay", "compare-builds"] {
            let check = checks.iter().find(|check| check.id == format!("{APART}{id}")).unwrap();
            let Line::Xtask(words) = &check.line else { panic!("{:?}", check.line) };
            assert!(deps::apart().all(|library| words.iter().any(|word| word == library)), "{words:?}");
        }
        for suite in suites::SUITES {
            assert!(ids.contains(format!("{suite}-latest").as_str()), "the cycle does not run {suite}");
        }
        for check in &checks {
            let Line::Xtask(words) = &check.line else { continue };
            assert!(matches!(cli::parse(COMMANDS, words), Ok(Request::Run(..))), "{words:?}");
            assert!(words[0] != "conformance" || words.contains(&"cycle".to_string()), "{words:?}");
        }
    }

    /// spec 004 FR10: a release check has each suite as the cycle has it, and besides, with the release's budget, what the cycle cuts short: of test262 and of each suite that says how long such a case may take. Each of its command lines is one that exists.
    #[test]
    fn a_release_runs_every_suite_and_what_was_cut_short() {
        let manifest = "[package]\nname = \"net-tests\"\n[package.metadata.suites.a]\nrunner = \"r\"\n[package.metadata.suites.b]\nrunner = \"r\"\nrelease = 60\n";
        let tree = Tree::of(&[("subprojects/net/crates/net-tests/Cargo.toml", manifest)]);
        let own = own_suites::all(&tree).unwrap();
        let of = |is_release: bool| -> Vec<Vec<String>> {
            let all = checks("latest", &own, &[], &[], is_release);
            check_needs(&all);
            let words = |check: &Check| match &check.line {
                Line::Xtask(words) | Line::Cargo(words) => words.clone(),
            };
            all.iter().filter(|check| check.suite.is_some()).map(words).collect()
        };
        let with = |budget: &str, all: &[Vec<String>]| -> Vec<String> {
            all.iter().filter(|words| words[3] == budget).map(|words| words[1].clone()).collect()
        };
        let (cycle, release) = (of(false), of(true));
        assert_eq!(with("cycle", &cycle), ["test262", "net/a", "net/b"]);
        assert_eq!(with("cycle", &release), with("cycle", &cycle));
        assert!(with("release", &cycle).is_empty());
        assert_eq!(with("release", &release), ["test262", "net/b"]);
        assert!(release.iter().all(|words| matches!(cli::parse(COMMANDS, words), Ok(Request::Run(..)))));
    }

    /// What the checks say of each other: no two have a name or an id together, whoever is waited for is there, and nobody waits for themselves.
    fn check_needs(checks: &[Check]) {
        for of in [|check: &Check| check.id.clone(), |check: &Check| check.name.clone()] {
            assert_eq!(checks.iter().map(of).collect::<BTreeSet<String>>().len(), checks.len());
        }
        let has = |id: &String| checks.iter().any(|check| check.id == *id);
        for check in checks {
            assert!(check.after.iter().chain(&check.behind).all(has), "{check:?}");
        }
        // Each can start when those that it waits for are over: what is left at the end waits for each other.
        let (mut left, mut over): (Vec<&Check>, BTreeSet<&str>) = (checks.iter().collect(), BTreeSet::new());
        while !left.is_empty() {
            let waits = |check: &&Check| {
                let others =
                    checks.iter().filter(|other| check.after.contains(&other.id) || check.is_behind(other));
                others.into_iter().any(|other| !over.contains(other.id.as_str()))
            };
            let (waiting, next): (Vec<&Check>, Vec<&Check>) = left.into_iter().partition(waits);
            assert!(!next.is_empty(), "these wait for each other: {waiting:?}");
            over.extend(next.iter().map(|check| check.id.as_str()));
            left = waiting;
        }
    }

    /// spec 004 FR10: the tests of `cargo xtask` run as on other days too, each of which there is.
    #[test]
    fn the_cycle_tests_on_other_days() {
        let all = checks("latest", &[], &[], &[], false);
        let check = all.iter().find(|check| check.id == "other-days").unwrap();
        let Line::Xtask(words) = &check.line else { panic!("{check:?}") };
        assert!(words.first().is_some_and(|word| word == "tests") && words.last().unwrap() == "xtask");
        let days: Vec<&String> = words.iter().filter(|word| word.starts_with("20")).collect();
        assert_eq!(days, OTHER_DAYS.iter().collect::<Vec<_>>());
        assert!(OTHER_DAYS.iter().all(|day| crate::clock::of_day(day).is_ok()));
    }

    /// spec 004 FR10, spec 003 FR17: the checks of a cycle run beside each other, and none reads what another one writes at that time: what cargo and the two Leans build is there before, no build of a library that is built by its name goes on while
    /// somebody reads where it writes, and a module is measured by itself when nothing else runs.
    #[test]
    fn no_check_of_the_cycle_disturbs_another() {
        let apart: Vec<&str> = deps::apart().collect();
        let own = own_suites::tests::suites(&[("codecs", "a")]);
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let comparisons = own_comparisons::all(&tree).unwrap();
        let mut all = checks("latest", &own, &comparisons, &apart, false);
        let mut searches = searches("", "latest", &comparisons);
        behind_builds(&mut searches, &all);
        all.extend(searches);
        check_needs(&all);
        // What the suites and the comparisons start is built by one call, and what these run in Lean by slean's build.
        let build = all.iter().find(|check| check.id == BUILD).unwrap();
        let Line::Xtask(words) = &build.line else { panic!("{build:?}") };
        let runs = programs_in_lean(&own, &comparisons, "").chain([suites::RUNNER.0]);
        assert!(runs.into_iter().all(|program| words.iter().any(|word| word == program)), "{words:?}");
        let programs = all.iter().find(|check| check.id == PROGRAMS).unwrap();
        let Line::Xtask(build) = &programs.line else { panic!("{programs:?}") };
        assert!(comparisons.iter().all(|own| build.iter().any(|word| word == own.package())), "{build:?}");
        assert!(
            comparisons.len() > 10 && own.iter().all(|suite| build.contains(&suite.package)),
            "{build:?}"
        );
        let words = |check: &Check| match &check.line {
            Line::Xtask(words) | Line::Cargo(words) => words.clone(),
        };
        let waits_for =
            |check: &Check, id: &str| check.after.iter().chain(&check.behind).any(|own| own == id);
        for check in &all {
            let (first, is_apart) = (words(check)[0].clone(), check.id.starts_with(APART));
            let needs: &[&str] = match first.as_str() {
                "axioms" | "replay" => &[STOCK],
                "compare-builds" => &[BUILD, STOCK],
                "readmes" => &[BUILD],
                "conformance" | "profiles" | "differential" => &[PROGRAMS, BUILD],
                "gen" | "words" | "tests" | "test-knowledge" | "coverage" => &[PROGRAMS],
                "build" if check.is_alone => &[STOCK],
                "build" if is_apart => &[],
                "build" | "fetch" | "files" | "spec-check" | "deps" | "fmt" | "clippy" => &[],
                other => panic!("nobody has said what `{other}` waits for"),
            };
            for need in needs.iter().filter(|_| !check.is_alone) {
                let of_apart = format!("{APART}{need}");
                let of = if is_apart { &of_apart } else { *need };
                assert!(waits_for(check, of), "{} reads what {of} makes", check.name);
                // Whoever reads what is built of all libraries waits for the builds of the others, too.
                if [BUILD, STOCK].contains(need) {
                    assert!(waits_for(check, &of_apart), "{check:?}");
                }
            }
        }
        // The builds that share a directory go one after the other, and the second one keeps what the first has built.
        for what in [BUILD, STOCK] {
            let build = all.iter().find(|check| check.id == format!("{APART}{what}")).unwrap();
            assert!(
                build.after == [what] && !words(build).contains(&"--from-nothing".to_string()),
                "{build:?}"
            );
        }
        let stock = all.iter().find(|check| check.id == STOCK).unwrap();
        assert!(words(stock).contains(&"--from-nothing".to_string()));
        let alone: Vec<&Check> = all.iter().filter(|check| check.is_alone).collect();
        assert_eq!(alone.iter().map(|check| check.id.as_str()).collect::<Vec<_>>(), [TIMES, TIMES_OF_REPLAY]);
        let others = || all.iter().filter(|check| !check.is_alone);
        assert!(
            alone.iter().all(|check| others().all(|other| check.is_behind(other) && !other.is_behind(check)))
        );
        assert!(alone[1].is_behind(alone[0]) && !alone[0].is_behind(alone[1]));
    }

    /// spec 060 FR3: the cycle of a sub-project has what the whole cycle has, but for what is about the others:
    /// its own crates and libraries, and none of JavaScript's suites.
    #[test]
    fn the_cycle_of_a_sub_project_is_its_own() {
        let own = own_suites::tests::suites(&[("codecs", "a"), ("net", "b"), ("net", "c")]);
        let whole = checks("latest", &own, &[], &[], false);
        for (name, libraries) in layout::SUB_PROJECTS {
            let packages = ["tables", "vectors"].map(str::to_string);
            let all = checks_of(name, "latest", &packages, &own, &[]).into_iter();
            let (of_suites, checks): (Vec<Check>, Vec<Check>) = all.partition(|check| check.suite.is_some());
            let of_suites: Vec<&str> = of_suites.iter().map(|check| check.id.as_str()).collect();
            assert!(of_suites.iter().all(|id| whole.iter().any(|check| check.id == *id)), "{of_suites:?}");
            match *name {
                "codecs" => assert_eq!(of_suites, ["codecs-a-latest"]),
                "net" => assert_eq!(of_suites, ["net-b-latest", "net-c-latest"]),
                _ => assert!(of_suites.is_empty()),
            }
            // Nobody waits for something that only the whole cycle has.
            check_needs(&checks_of(name, "latest", &packages, &own, &[]));
            let id = |check: &Check| check.id.strip_prefix(&format!("{name}-")).unwrap().to_string();
            let ids: BTreeSet<String> = checks.iter().map(id).collect();
            let missing =
                whole.iter().filter(|check| !check.name.contains('/')).map(|check| check.id.as_str());
            let missing: Vec<&str> = missing.filter(|id| !ids.contains(*id)).collect();
            // The whole cycle holds its modules to every suite, counts every text once, and looks for the words of all of them: a
            // sub-project has no texts of its own to count apart. The tests that run on other days are those of `cargo xtask`.
            let others = [
                "words",
                "other-days",
                "numbers-latest",
                "test-knowledge-latest",
                "profiles-latest",
                "coverage",
                "test262-latest",
            ];
            assert_eq!(missing, others);
            for check in &checks {
                let words = match &check.line {
                    Line::Cargo(words) => words,
                    Line::Xtask(words) => {
                        assert!(matches!(cli::parse(COMMANDS, words), Ok(Request::Run(..))), "{words:?}");
                        words
                    }
                };
                let has = |word: &str| words.iter().any(|w| w == word);
                let of_lean = ["build", "stock", "axioms", "replay", "replay-text", "compare-builds"];
                if of_lean.contains(&id(check).as_str()) {
                    assert!(libraries.iter().all(|library| has(library)), "{words:?}");
                }
                let is_of_all = has("tests") || has("clippy") || has("--programs");
                assert_eq!(is_of_all, has("tables") && has("vectors"), "{words:?}");
            }
            assert!(
                checks_of(name, "latest", &[], &[], &[]).iter().all(|check| !check.name.contains("clippy"))
            );
        }
    }

    /// spec 004 FR10: what fails becomes command lines that exist, one for each reason, the most frequent
    /// first, and one for each module.
    #[test]
    fn probes_are_command_lines() {
        let reason = |why: &str, runs, test: &str| {
            let verdict = Verdict { status: Status::Fail, why: why.into() };
            Reason { cause: Cause::of(&verdict, None, 0).unwrap(), runs, test: test.into() }
        };
        let reasons = [reason("x", 9, "a/b.js"), reason("y", 1, "c.js")];
        let mut probes = of_reasons("test262", "latest", Occasion::Cycle, &reasons);
        assert_eq!(probes[0].what, "test262: 9 runs: fail: x\n  tried with a/b.js");
        probes.extend(of_modules(&["Ecma.Laws".to_string()]));
        assert_eq!(probes.len(), 3);
        let calculations = ["add 1 2", "add 3 4", "digits 5"].map(str::to_string);
        let numbers = of_calculations("latest", &calculations);
        let cases: Vec<String> = numbers.iter().map(|probe| probe.what.clone()).collect();
        assert_eq!(cases, ["differential node: add 1 2", "differential node: digits 5"]);
        for (probe, case) in numbers.iter().zip(["add 1 2", "digits 5"]) {
            let Line::Xtask(words) = &probe.line else { panic!("{:?}", probe.line) };
            let Ok(Request::Run(_, args)) = cli::parse(COMMANDS, words) else { panic!("{words:?}") };
            assert!(args.flag("numbers") && args.values("case") == [case], "{words:?}");
        }
        for (probe, subject) in probes.iter().zip(["a/b.js", "c.js", "Ecma.Laws"]) {
            let Line::Xtask(words) = &probe.line else { panic!("{:?}", probe.line) };
            let Ok(Request::Run(_, args)) = cli::parse(COMMANDS, words) else { panic!("{words:?}") };
            assert!(args.flag("if-present") && args.positional.iter().any(|a| a == subject), "{words:?}");
        }
        let many: Vec<Reason> = (0..PROBES + 5).map(|i| reason(&i.to_string(), 1, "a.js")).collect();
        assert_eq!(of_reasons("test262", "latest", Occasion::Cycle, &many).len(), PROBES);
    }

    /// spec 004 FR10, spec 002 FR13: a commit is bad when the probe ends there as it did here. One where
    /// `xtask` does not build, or where the check cannot run, says nothing about what is wrong.
    #[test]
    fn commits_are_judged_by_how_the_probe_ended() {
        let xtask = Line::xtask(&["replay"]);
        let cargo = Line::cargo(&["test"]);
        for (line, code, ended) in [
            (&xtask, Some(0), Some(Ended::Passed)),
            (&xtask, Some(1), Some(Ended::Failed)),
            (&xtask, Some(2), Some(Ended::CouldNotRun)),
            // Cargo's own, when `xtask` does not compile.
            (&xtask, Some(101), None),
            (&xtask, None, None),
            (&cargo, Some(0), Some(Ended::Passed)),
            (&cargo, Some(101), Some(Ended::Failed)),
            (&cargo, None, None),
        ] {
            assert_eq!(line.ended(code), ended, "{line:?} {code:?}");
        }
        let probe = |ended| Probe { what: String::new(), line: Line::xtask(&[]), ended };
        for (wanted, got, tried) in [
            (Ended::Failed, Some(Ended::Failed), Tried::Bad),
            (Ended::Failed, Some(Ended::Passed), Tried::Good),
            (Ended::Failed, Some(Ended::CouldNotRun), Tried::Unknown),
            (Ended::Failed, None, Tried::Unknown),
            (Ended::CouldNotRun, Some(Ended::CouldNotRun), Tried::Bad),
            (Ended::CouldNotRun, Some(Ended::Failed), Tried::Good),
            (Ended::CouldNotRun, Some(Ended::Passed), Tried::Good),
            (Ended::CouldNotRun, None, Tried::Unknown),
        ] {
            assert_eq!(probe(wanted).judge(got), tried, "wanted {wanted:?}, got {got:?}");
        }
    }
}
