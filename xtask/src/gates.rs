//! What a change has to pass: `cargo xtask pre-push`, on the machine it is made on, and
//! `cargo xtask full-check --landing`, before it lands (spec 002 FR10, spec 003 FR6, spec 004 FR10).

use std::collections::BTreeSet;
use std::process::Command;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use serde::Deserialize;
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::commits::Commit;
use crate::generate::Lacking;
use crate::lanes::Lanes;
use crate::modules::{self, Module};
use crate::own_suites::{self, OwnSuite};
use crate::programs::{self, Programs};
use crate::reach::{self, Differences};
use crate::repo::{self, Repo};
use crate::steps::{self, Ended, Job, Memory, Share, Steps};
use crate::suites::{self, Settings};
use crate::tree::{self, Finding, Tree};
use crate::{
    commits, counts, coverage, cycle, deps, examples, fetch, files, generate, going, lake, large, layout,
    processes, public_check, pushed, readmes, spec_check, specs, stops, units_first,
};

/// What is different between the checks of a landing and those before a hand-off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum For {
    /// What goes to `main` when all of it passes: where every input is, in five minutes.
    Landing,
    /// What a lane gives to who lands it. It is the same list of steps, by the same plan, so that a landing finds nothing that could have been seen before: of 23 landings in an evening 14 failed, nearly all at a step that nobody had run
    /// (Dec 31 2026). Only what stock Lean judges is left to the landing, for its second build of everything takes as long as all the rest; and what needs an input that is not here, which is named.
    HandOff,
}

/// `cargo xtask pre-push`: what the landing of these commits will run, on the machine where they were made. A landing has the commits of many lanes, and one that is wrong keeps all others from `main`.
pub fn pre_push(repo: &Repo, args: &Args) -> Result<Verdict> {
    // What only this machine has goes with it, and a check takes minutes.
    if pushed::check(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let base = base(repo, args)?;
    let mut steps = Steps::start();
    if args.flag("no-public-check") {
        println!("== public-check: NOT RUN, as asked; whoever pushes the branch runs it");
    } else {
        steps.step("public-check", || public_check::check_since(repo, &base));
    }
    checks(repo, &base, versions::DEFAULT_SET, For::HandOff, steps)
}

/// What a landing says of the commits since this one: of their messages, and of what they do with files that a message has to say something about.
fn of_commits(repo: &Repo, base: &str, tree: &Tree) -> Result<(Vec<Commit>, Vec<Finding>)> {
    let commits = commits::since(repo, base)?;
    let specs = specs::read(tree).0;
    let mut findings = commits::check(&commits, &specs);
    findings.extend(units_first::check_named(repo, base, &commits)?);
    let messages: Vec<&str> = commits.iter().map(|commit| commit.message.as_str()).collect();
    findings.extend(spec_check::check_renamed(repo, base, tree, &messages.join("\n"))?);
    findings.extend(large::check(repo, base, tree)?);
    findings.extend(going::check(repo, base, tree, &commits)?);
    findings.extend(stops::check(repo, base, tree, &commits)?);
    findings.extend(commits::check_read(&commits, &Lanes::of(repo)?.names()));
    findings.extend(commits::check_requirements(&commits, &specs));
    let of_examples = examples::wrong_first_runs(repo, base, &commits)?.into_iter();
    findings.extend(of_examples.map(|(hash, what)| Finding::new(&format!("commit {hash}"), 0, what)));
    Ok((commits, findings))
}

/// `cargo xtask commits`: these alone, in seconds and before anything is built. The form of messages stopped three checks of a landing on Jan 1 2027, each of which had the whole machine until then.
pub fn commits(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = base(repo, args)?;
    let (commits, mut findings) = of_commits(repo, &base, &Tree::load(repo)?)?;
    let verdict = tree::report("commits", &mut findings);
    println!("{} commits since {base}", commits.len());
    Ok(verdict)
}

/// The same for whoever hands them over: a line for each thing that is wrong.
pub fn wrong_in_commits(repo: &Repo) -> Result<Vec<String>> {
    let (_, findings) = of_commits(repo, &repo.merge_base()?, &Tree::load(repo)?)?;
    Ok(findings.iter().map(ToString::to_string).collect())
}

/// The checks that only read what is committed.
fn files_and_specs(repo: &Repo, base: &str, steps: &mut Steps) {
    steps.step("files and commits", || {
        let tree = Tree::load(repo)?;
        let mut findings = files::check_repo(repo, &tree)?;
        let (commits, of_commits) = of_commits(repo, base, &tree)?;
        findings.extend(of_commits);
        let verdict = tree::report("files and commits", &mut findings);
        println!("{} files, {} commits since {base}", tree.files.len() + tree.binary.len(), commits.len());
        if !commits::is_rebased(repo)? {
            println!("the branch does not start at the newest origin/main: rebase it (spec 002 FR15)");
            return Ok(Verdict::Fail);
        }
        Ok(verdict)
    });
    steps.step("spec-check", || spec_check::check_repo(repo, false));
}

fn base(repo: &Repo, args: &Args) -> Result<String> {
    args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))
}

pub const FORMAT: &[&str] = &["fmt", "--all", "--check"];
pub const CLIPPY: &[&str] = &["clippy", "--quiet", "--workspace", "--all-targets", "--", "-D", "warnings"];
pub const TESTS: &[&str] = &["tests"];
/// Those of `cargo xtask` read the specs, the pages, the modules and everything else of the repository, so that no file is without them.
const TESTS_OF_TOOLS: &[&str] = &["tests", "xtask"];

/// The longest everything a landing waits for may take (spec 002 FR10).
const LANDING_LIMIT: Duration = Duration::from_secs(5 * 60);

/// Where the map from paths to checks is.
const MAP: &str = "xtask/landing.toml";

/// `cargo xtask full-check`: the check of one of the occasions of spec 004 FR10.
pub fn full_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    match ["landing", "cycle", "ready", "release"].map(|name| args.flag(name)) {
        [true, false, false, false] => landing(repo, args),
        [false, true, false, false] => cycle::cycle(repo, args),
        [false, false, true, false] => ready(repo),
        [false, false, false, true] => cycle::release(repo, args),
        _ => bail!(
            "which check: `--landing`, `--cycle` or `--release`, or `--ready` before the next one of a landing (spec 004 FR10)"
        ),
    }
}

/// `cargo xtask full-check --landing`: what the change can affect, in under five minutes.
fn landing(repo: &Repo, args: &Args) -> Result<Verdict> {
    if pushed::check(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    checks(repo, &base(repo, args)?, set, For::Landing, Steps::start())
}

/// The steps for what a change since this commit can affect.
fn checks(repo: &Repo, base: &str, set: &str, what: For, mut steps: Steps) -> Result<Verdict> {
    let map = Map::load(repo)?;
    let changed = steps.between("what is another one", || reach::since(repo, base, changed(repo, base)?))?;
    let finish = |steps: Steps| match what {
        For::Landing => steps.finish("full-check --landing", Some(LANDING_LIMIT)),
        For::HandOff => steps.finish("pre-push", None),
    };
    files_and_specs(repo, base, &mut steps);
    // Before `deps`, and before what a change reaches: what is generated imports too, and whatever comes after looks at what stands there now.
    if steps.step("gen", || written(repo)) != Ended::Passed {
        return Ok(finish(steps));
    }
    let plan = steps.between("the plan", || {
        if changed.files.is_empty() {
            println!("nothing changed since {base}: every check of {MAP} runs");
            return Ok(map.everything());
        }
        // Of what is not committed nobody knows whether it was the same before.
        let modules = modules::present(repo)?;
        let generated = generate::not_committed(&Tree::load(repo)?, &changed.generators, &modules)?;
        map.plan(&changed, &generated, &modules)
    })?;
    let lacking = generate::lacking(repo)?;
    let plan = plan.without(&lacking.libraries);
    if let Some(without) = lacking.says() {
        // What is only reached is checked where the text is. What the change is about would be checked by nobody.
        let changed = lacking.of_change(&Tree::load(repo)?, &changed)?;
        if !changed.is_empty() && what == For::Landing {
            steps.step("texts", || lacking.refuse(&changed).map(|()| Verdict::Pass));
        }
        steps.go_without(without);
    }
    let tree = Tree::load(repo)?;
    let own = own_suites::of_plan(&tree, &changed, plan.reached.as_ref(), &plan.modules)?;
    let (own, left): (Vec<_>, Vec<_>) = own.into_iter().partition(OwnSuite::is_in_landings);
    let versions = Versions::load(&repo.root)?;
    // Before the builds: the program of one that cannot run here may be one that cannot be built.
    let mut there = Vec::new();
    for suite in own {
        match suite.without(&tree, &versions, set, &lacking)? {
            Some(why) => steps.go_without(why),
            // A lane has the inputs of its own texts, and a landing has all: there one that is missing is an error of the suite.
            None => match lacks(&versions, set, suite.inputs())?.filter(|_| what == For::HandOff) {
                Some(why) => steps.go_without(format!("without {}: {why}", suite.name)),
                None => there.push(suite),
            },
        }
    }
    let own = there;
    let suites = own.iter().map(|suite| suite.name.clone());
    println!("{} files changed since {base}: {}", changed.files.len(), plan.show(suites));
    if let Some(others) = changed.show() {
        println!("what else is another one: {others}");
    }
    let all = Share { processors: processors::all(), megabytes: processes::free_memory() };
    let has_room = has_room(all);
    let mut plan = plan;
    if what == For::HandOff {
        // What a landing asks real engines and test262 is asked here where they are.
        for (check, inputs) in [(Check::Profiles, OF_PROFILES), (Check::TestKnowledge, &[])] {
            let inputs: Vec<String> = inputs.iter().map(ToString::to_string).collect();
            if let Some(why) = lacks(&versions, set, &inputs)?.filter(|_| plan.checks.contains(&check)) {
                steps.go_without(format!("without {check:?}: {why}"));
                plan.checks.remove(&check);
            }
        }
        if let Some(why) =
            lacks(&versions, set, &["test262".to_string()])?.filter(|_| !plan.test262.is_empty())
        {
            steps.go_without(format!("without test262: {why}"));
            plan.test262.clear();
        }
    }
    let modules = modules::names(repo, &lacking)?;
    let jobs = Jobs {
        repo,
        plan: &plan,
        tree: &tree,
        lacking: &lacking,
        modules: &modules,
        own: &own,
        base,
        set,
        has_room,
        what,
    };
    let jobs = steps.between("the steps of the plan", || jobs.all(&changed))?;
    // Where each of them has the whole machine, one comes after the other.
    let crowd = if has_room { steps::CROWD } else { 1 };
    steps.at_once(jobs, all, crowd, &repo.path(LOGS))?;
    if !left.is_empty() {
        let left: Vec<&str> = left.iter().map(|suite| suite.name.as_str()).collect();
        println!("left to the cycle, which the change reaches too: {}", left.join(", "));
    }
    if what == For::Landing {
        println!("public-check is not part of this: whoever pushes the change runs it (spec 006 FR10)");
    } else if plan.has_lean() {
        println!(
            "left to the landing: stock Lean's build of what depends on the modules that have changed, and `replay`"
        );
    }
    let verdict = finish(steps);
    // Whoever takes this commit needs what it has of its texts, and nobody has to think of giving it away. Of a machine that takes others' counts it is no landing.
    if verdict == Verdict::Pass
        && what == For::Landing
        && counts::is_own()
        && let Some(what) = coverage::share_kept(repo, &coverage::said_here)?
    {
        println!("{what}: push it with the commit, `git push <the hub> counts`");
    }
    Ok(verdict)
}

/// What the comparison of the profiles asks: the engines and the locale data.
const OF_PROFILES: &[&str] = &["node", "cldr"];

/// What is not here of these inputs, with what to do to have it.
fn lacks(versions: &Versions, set: &str, inputs: &[String]) -> Result<Option<String>> {
    let set = versions.set(set)?;
    let missing: Vec<String> =
        inputs.iter().filter_map(|input| set.directory(input).err()).map(|why| format!("{why:#}")).collect();
    Ok((!missing.is_empty()).then(|| missing.join("; ")))
}

/// Have the generated Lean be what the generators make of what is here, and hold what is committed to that: git has what they write, and nothing else in their place (spec 003 FR8).
fn written(repo: &Repo) -> Result<Verdict> {
    if generate::write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    Ok(tree::report("gen", &mut generate::differs_from_git(repo)?))
}

/// `cargo xtask full-check --ready`: make what a landing check needs of the commit that a change starts from, so that the next one has only the change to do. It is for a
/// machine that has not landed this commit itself, and checks nothing.
fn ready(repo: &Repo) -> Result<Verdict> {
    ensure!(
        repo.is_clean()?,
        "something here is in no commit, and this is about the one that is checked out"
    );
    let mut steps = Steps::start();
    // The programs of this commit are those of the next one's base, which counts it by them.
    let keep = || -> Result<Verdict> {
        Programs::build(repo)?.keep(repo)?;
        programs::keep_tools(repo)?;
        Ok(Verdict::Pass)
    };
    if steps.step("gen", || generate::write(repo)) == Ended::Passed
        && steps.step("programs", keep) == Ended::Passed
    {
        let command = |args: &[&str]| -> Result<Command> {
            let mut command = Command::new(std::env::current_exe().context("finding this program")?);
            command.args(args).current_dir(&repo.root).env("CARGO_MANIFEST_DIR", repo.path("xtask"));
            generate::is_written(&mut command);
            Ok(command)
        };
        let counts = coverage::kept(repo, "HEAD^{tree}")?;
        std::fs::create_dir_all(counts.parent().context("a file is in a directory")?)?;
        let counts = counts.to_str().context("a path in UTF-8")?.to_string();
        let all = Share { processors: processors::all(), megabytes: processes::free_memory() };
        let (third, of_stock) = (processors::all() / 3, Memory::Fills(takes::MOST_OF_STOCK));
        let jobs = vec![
            Job::new(BUILDS, command(&["build"])?, &[], third, Memory::Takes(takes::BUILD)),
            Job::new(BY_STOCK, command(&["build", "--stock"])?, &[], third, of_stock),
            Job::new(
                COUNTS,
                command(&["coverage", "--counts", &counts])?,
                &[],
                12,
                Memory::Takes(takes::COUNTS),
            ),
        ];
        steps.at_once(jobs, all, 1, &repo.path(LOGS))?;
    }
    Ok(steps.finish("full-check --ready", None))
}

/// Where the steps of a landing write while they run.
const LOGS: &str = "target/landing/logs";

/// Where clippy keeps what it has found of each crate.
const OF_CLIPPY: &str = "target/clippy";

/// The step that others wait for: what they run and look at is built in it.
const BUILDS: &str = "lean: slean builds";

/// The step that makes what the theorems are judged by.
const BY_STOCK: &str = "lean: stock Lean builds";
/// The modules that a hand-off changes, by stock Lean on what slean has built.
const CHANGED: &str = "lean: stock Lean takes what has changed";

/// The step in which stock Lean's kernel looks at that once more.
const REPLAY: &str = "lean: replay";

/// The step in which cargo builds what others start.
const PROGRAMS: &str = "programs";

/// The step that counts the units of the texts, here and at the base.
const COUNTS: &str = "coverage --check";

/// The step that finds what is written and does nothing, once everything is built.
const CALLERS: &str = "lean: callers";

/// Whether the steps of a landing run beside each other: where there are processors and memory for the builds or `replay` with the tests and the suites beside
/// them. On a smaller machine they run one after the other, each with all processors.
pub fn has_room(all: Share) -> bool {
    all.processors >= 64 && all.megabytes >= 60_000
}

/// This program with another command, on this checkout: everything is written that a generator writes, and the step before it has built what cargo builds.
pub fn this_program(repo: &Repo, args: &[&str]) -> Result<Command> {
    let mut command = Command::new(std::env::current_exe().context("finding this program")?);
    // It finds the checkout by its package, as when cargo runs it.
    command.args(args).current_dir(&repo.root).env("CARGO_MANIFEST_DIR", repo.path("xtask"));
    generate::is_written(&mut command);
    programs::are_there(repo, &mut command);
    Ok(command)
}

/// clippy, or another command of cargo that builds nothing for others, in a directory of its own: cargo lets one process at a time use one.
pub fn in_its_own_directory<'a>(repo: &Repo, command: &'a mut Command) -> &'a mut Command {
    command.env("CARGO_TARGET_DIR", repo.path(OF_CLIPPY))
}

/// The memory that a step takes with all that it starts, in MiB: some more than was measured on Dec 30 2026 with 160 processors, `at its own peak`. A step that takes more
/// than it says is named at the end of the check.
pub mod takes {
    /// What a command takes that reads the repository, or a suite whose cases are small.
    pub const LITTLE: u64 = 2_000;
    /// The counts: the reader of ECMA-262 and of the web's texts alone takes 5.5 GB, and a machine that lands asks each reader twice, where it can open everything and where it cannot, and each of the base's too
    /// when that has other ones: 30 GB for everything anew, measured on Dec 31 2026.
    pub const COUNTS: u64 = 31_000;
    /// The check of ECMA-262 and the web, which holds both to their texts at the same time, where it has to follow the steps anew: 7.7 GB on Jan 2 2027. Those of other generators take what their manifests say (`takes`).
    pub const NOTATION: u64 = 8_000;
    /// Compilers.
    pub const PROGRAMS: u64 = 8_000;
    /// Compilers, and then the programs of the tests.
    pub const TESTS: u64 = 10_000;
    pub const CLIPPY: u64 = 6_000;
    /// The profiles of every engine: 9,182 in the cycle of Jan 1 2027, 18:06.
    pub const PROFILES: u64 = 10_000;
    /// Each example is a program of its own, with all of its system: 10,428 in the same cycle.
    pub const EXAMPLES: u64 = 11_500;
    /// All that is built here in one process, and a process for each program.
    pub const CALLERS: u64 = 18_000;
    /// The runner of test262 for each of many processors, and what looks at all that is built.
    pub const ENGINES: u64 = 6_500;
    /// A suite whose manifest does not say what all of it takes (`together`).
    pub const SUITE: u64 = 3_000;
    /// The texts of all tests, and what all modules say.
    pub const KNOWLEDGE: u64 = 4_000;
    /// The tests of `cargo xtask`, built once more, and one program of them for each day: 16,424 on Jan 1 2027.
    pub const TESTS_OF_DAYS: u64 = 18_000;
    /// Every generator checks itself, and that of Node's own C++ makes all of it again: 46,822 on Jan 1 2027.
    pub const GENERATORS: u64 = 52_000;
    /// Runners of a suite with all of its slices, of which a landing has a part. Those of 174 processors have 20 GB in nearly all of them, and the 24 largest runs of AV1 56 GB at their most, which do not
    /// have that at one time: with 24 GB for all of it one of these had to give way after 5,050 s, and began again (Jan 1 2027).
    pub const MOST_OF_A_SUITE: u64 = 48_000;
    /// Runners of test262 whose runs are long, as many as fit: with more than this others would wait for memory.
    pub const MOST_OF_TEST262: u64 = 110_000;
    /// The text of all modules, and the threads of the checker that reads it: 50,656 in the same cycle.
    pub const OF_TEXTS: u64 = 55_000;
    /// What both Leans have built, read by one program.
    pub const BOTH_BUILDS: u64 = 7_000;
    /// A build of everything from nothing by stock Lean, with a process for each of 58 processors: 54,170 on Jan 1 2027.
    pub const ALL_BY_STOCK: u64 = 60_000;
    /// What builds or checks the libraries that a build of everything leaves out.
    pub const OF_APART: u64 = 8_000;
    /// slean's build of everything with a third of 160 processors, but for the libraries that are built by their name (Jan 1 2027: 31,175 and 32,243).
    pub const BUILD: u64 = 34_000;
    /// Stock Lean's: with more than this it is not quicker.
    pub const MOST_OF_STOCK: u64 = 100_000;
    /// Its processes for the modules that a hand-off changes, of which few are large.
    pub const CHANGED_BY_STOCK: u64 = 24_000;
    /// `replay` of everything, all modules of which take 405 GB one after the other (Jan 1 2027): with 140 GB in all it takes 107 s and with 70 it takes 116, and everything else waits for what it keeps.
    pub const MOST_OF_REPLAY: u64 = 75_000;
}

/// The steps of a landing after its first ones. Each is a command that somebody can run again by hand, and reads what is there: what is generated
/// was written before they start.
struct Jobs<'a> {
    repo: &'a Repo,
    plan: &'a Plan,
    tree: &'a Tree,
    /// What cannot be made here, and the modules that are there besides, read once for all steps: that takes a third of a second each time.
    lacking: &'a Lacking,
    modules: &'a BTreeSet<String>,
    own: &'a [OwnSuite],
    base: &'a str,
    set: &'a str,
    has_room: bool,
    what: For,
}

impl Jobs<'_> {
    /// What others wait for comes first, and then what takes longest. The number of each says how many processors it can keep busy: with the double of
    /// them it is hardly quicker (measured on Dec 30 2026, with everything built).
    fn all(&self, changed: &Differences) -> Result<Vec<Job>> {
        let Jobs { repo, plan, tree, lacking, modules, own, base, set, has_room, what } = *self;
        let is_landing = what == For::Landing;
        let has = |check: Check| plan.checks.contains(&check);
        let of_memory =
            |name: &str, command: Command, after: &[&'static str], processors: usize, memory: Memory| {
                Job::new(name, command, after, if has_room { processors } else { usize::MAX }, memory)
            };
        let job =
            |name: &str, command: Command, after: &[&'static str], processors: usize, megabytes: u64| {
                of_memory(name, command, after, processors, Memory::Takes(megabytes))
            };
        // What the others start and is built by cargo: the generators, the readers of the texts, and the programs of the suites and the profiles. Lean's builds need none of it, and begin beside it.
        let of_suites = plan.crates(own);
        let words: Vec<&str> =
            ["build", "--programs"].into_iter().chain(of_suites.iter().map(String::as_str)).collect();
        let mut programs = self.xtask(&words)?;
        programs::are_to_be_built(&mut programs);
        let mut jobs = vec![job(PROGRAMS, programs, &[], 48, takes::PROGRAMS)];
        let libraries = plan.libraries();
        let examples = readmes::of_plan(tree, changed, &|module| plan.reaches(module));
        // What slean builds besides: whatever a later step runs or imports, so that none of them builds while others read what is built.
        let mut also: BTreeSet<String> = plan.programs(own).into_iter().map(str::to_string).collect();
        also.extend(
            readmes::imported(modules, tree, &examples).into_iter().map(|module| format!("+{module}")),
        );
        if plan.has_lean() || !also.is_empty() {
            // slean's build is what runs, and stock Lean's what the theorems are judged by (spec 005 FR11). When no module is another one, only
            // what is asked for by name is built.
            let also: Vec<&str> = also.iter().flat_map(|target| ["--also", target.as_str()]).collect();
            let none = if plan.has_lean() { &[][..] } else { &["--no-library"] };
            let build = self.xtask(&[&["build"], none, &also[..], &libraries[..]].concat())?;
            // Each of the two gets a third. Stock Lean, with a process for each module, takes 189 s with a thread for each of 174 processors, 139 s
            // with 87, and 144 s with 58.
            jobs.push(job(BUILDS, build, &[], processors::all() / 3, takes::BUILD));
        }
        if plan.has_lean() && !is_landing {
            // What no landing takes is known before others wait for it: only these, and not what depends on them.
            let changed = self.xtask(&["build", "--stock", "--changed", base])?;
            let memory = Memory::Fills(takes::CHANGED_BY_STOCK);
            jobs.push(of_memory(CHANGED, changed, &[BUILDS], processors::all() / 3, memory));
        }
        if plan.has_lean() && is_landing {
            // Nothing else has to wait for it but what it is judged by: in most landings slean is done in a third of the time.
            let build = self.xtask(&[&["build", "--stock", "--times-later"], &libraries[..]].concat())?;
            let memory = Memory::Fills(takes::MOST_OF_STOCK);
            jobs.push(of_memory(BY_STOCK, build, &[], processors::all() / 3, memory));
        }
        let is_counted = has(Check::Coverage);
        if is_counted {
            let counts = self.xtask(&["coverage", "--check", "--base", base])?;
            jobs.push(job(COUNTS, counts, &[PROGRAMS], 12, takes::COUNTS));
        }
        // Of the same counts, which `coverage --check` keeps; but a text with its first marks is counted again at the base.
        let is_counting = units_first::needs_counts(repo, base, is_counted)?;
        let (processors, memory) = if is_counting { (12, takes::COUNTS) } else { (1, takes::LITTLE) };
        let units_first = self.xtask(&["units-first", "--base", base])?;
        // What nothing uses is not written, and `callers` finds that: where it could not say it, nothing can be said of what a commit brings (Jan 1 2027: `units first` said of a right
        // commit that it brought nothing, behind a build that had failed). Without counts it reads what the base has, and is behind those that read them too.
        let units_first = match is_counted {
            true => job("units first", units_first, &[PROGRAMS, CALLERS], processors, memory),
            false => job("units first", units_first, &[PROGRAMS], processors, memory).behind(COUNTS),
        };
        jobs.push(units_first);
        if is_counted {
            // Of all libraries, whichever are built anew, also when no module is another one: a program that is another one can ask for less of any of them, and a mark can name Lean that was
            // there before.
            let mut callers = self.xtask(&["callers", "--base", base])?;
            if plan.has_apart() {
                callers.arg("--apart");
            }
            jobs.push(job(CALLERS, callers, &[PROGRAMS, BUILDS], 16, takes::CALLERS).behind(COUNTS));
        }
        for (package, needs, command) in plan
            .generators()
            .map(|these| generate::checks(repo, tree, lacking, &Programs::as_they_are(repo), these))
            .transpose()?
            .into_iter()
            .flatten()
        {
            let memory = if package == "notation" { takes::NOTATION } else { needs };
            jobs.push(job(&format!("gen --check: {package}"), command, &[PROGRAMS], 16, memory));
        }
        // Two calls of cargo that build in one directory wait for each other.
        if has(Check::Rust) {
            jobs.push(job("rust: tests", self.xtask(TESTS)?, &[PROGRAMS], 24, takes::TESTS));
            let mut clippy = self.cargo(CLIPPY);
            in_its_own_directory(repo, &mut clippy);
            jobs.push(job("rust: clippy", clippy, &[], 12, takes::CLIPPY));
            jobs.push(job("rust: format", self.cargo(FORMAT), &[], 1, takes::LITTLE));
        } else {
            // They look at files of every kind.
            let tests = self.xtask(TESTS_OF_TOOLS)?;
            jobs.push(job("rust: tests of the tools", tests, &[PROGRAMS], 24, takes::TESTS));
        }
        // A lane has the inputs of its own texts, and a landing has all. A line that nothing needs is no fault of who lands.
        let here = if is_landing { &["--landing"][..] } else { &["--here"] };
        let words = self.xtask(&[&["words", "--base", base], here].concat())?;
        jobs.push(job("words", words, &[PROGRAMS], 12, takes::LITTLE));
        if has(Check::TestKnowledge) {
            let knowledge = ["test-knowledge", "--versions", set, "--base", base];
            let knowledge = self.xtask(&[&knowledge, here].concat())?;
            // 25 s with 24 processors, of them 14 for the two readings of 8 GB (Jan 1 2027, 160 processors).
            jobs.push(job("test-knowledge", knowledge, &[PROGRAMS], 24, takes::KNOWLEDGE));
        }
        jobs.push(job("deps --external", self.xtask(&["deps", "--external"])?, &[], 1, takes::LITTLE));
        if plan.has_lean() {
            let (of_slean, build) =
                if is_landing { (&[][..], BY_STOCK) } else { (&["--no-stock"][..], BUILDS) };
            let axioms = self.xtask(&[&["axioms", "--summary"], of_slean, &libraries[..]].concat())?;
            let axioms = job("lean: axioms", axioms, &[build], 8, takes::ENGINES);
            // Before a hand-off it reads slean's build, in which `callers` has Lake build all libraries: a trace that Lake writes anew is not there for a moment, and `axioms` read it then
            // (Jan 1 2027). In a landing it reads stock Lean's, in a directory of its own.
            jobs.push(if !is_landing && is_counted { axioms.behind(CALLERS) } else { axioms });
        }
        if plan.has_lean() && is_landing {
            let mut replay = self.xtask(&["replay"])?;
            let reached: Vec<&String> = modules.iter().filter(|module| plan.reaches(module)).collect();
            if reached.is_empty() {
                println!("no module is replayed: the change reaches none that is there");
            } else {
                // The last modules of a build take minutes in which most processors have nothing to do: where there is room, the others are replayed then.
                if has_room {
                    replay.arg("--while").arg(steps::word(&repo.path(LOGS), BY_STOCK));
                }
                if plan.lean != Modules::All || plan.has_apart() {
                    replay.args(reached);
                }
                let memory = Memory::Fills(takes::MOST_OF_REPLAY);
                let after = if has_room { &[][..] } else { &[BY_STOCK] };
                let replay = of_memory(REPLAY, replay, after, 64, memory);
                jobs.push(if has_room { replay.beside(BY_STOCK) } else { replay });
            }
        }
        if !examples.is_empty() {
            let mut readmes = self.xtask(&["readmes"])?;
            readmes.args(examples);
            jobs.push(job("readmes", readmes, &[BUILDS], 16, takes::EXAMPLES));
        }
        if has(Check::Profiles) {
            let profiles = self.xtask(&["profiles", "--versions", set])?;
            jobs.push(job("profiles", profiles, &[PROGRAMS, BUILDS], 48, takes::PROFILES));
        }
        let suite = ["conformance", "--landing", "--versions", set];
        if !plan.test262.is_empty() {
            let mut run = self.xtask(&suite)?;
            run.arg("test262").args(&plan.test262);
            let suite = job("test262", run, &[PROGRAMS, BUILDS], 32, takes::ENGINES);
            jobs.push(suite.of_many());
        }
        for own in own {
            let run = self.xtask(&[&suite[..], &[&own.name]].concat())?;
            let memory = own.together().unwrap_or(takes::SUITE);
            let suite = job(&own.name, run, &[PROGRAMS, BUILDS], 32, memory);
            jobs.push(suite.of_many());
        }
        Ok(jobs)
    }

    fn xtask(&self, args: &[&str]) -> Result<Command> {
        this_program(self.repo, args)
    }

    fn cargo(&self, args: &[&str]) -> Command {
        let mut command = repo::cargo(self.repo);
        command.args(args);
        command
    }
}

/// `cargo xtask versions --check`: every version set there is, built and tested (spec 003 FR13). The
/// generated Lean and the libraries hold every edition, so they are built once.
pub fn versions_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    ensure!(args.flag("check"), "what to do: `versions --check`");
    let versions = Versions::load(&repo.root)?;
    let mut steps = Steps::start();
    steps.step("gen --check", || generate::check(repo, &generate::Which::All));
    steps.step("lean: every library builds", || lake::build_all(repo));
    for set in versions.sets() {
        steps.step(&format!("{}: inputs", set.name), || fetch::bring_set(repo, &versions, set, &[], true));
        steps.step(&format!("{}: test262", set.name), || {
            let summary = suites::test262(repo, set.name, Settings::whole(repo, "test262", set.name)?)?;
            Ok(Verdict::pass_if(summary.unexpected == 0))
        });
    }
    Ok(steps.finish("versions --check", None))
}

/// The files that differ from `base`, in commits and in the working tree.
pub fn changed(repo: &Repo, base: &str) -> Result<Vec<String>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let tracked = git(&["diff", "--name-only", "--no-renames", "-z", base])?;
    let new = git(&["ls-files", "-z", "--others", "--exclude-standard"])?;
    let all: BTreeSet<&str> = tracked.split('\0').chain(new.split('\0')).filter(|p| !p.is_empty()).collect();
    Ok(all.into_iter().map(str::to_string).collect())
}

/// A group of checks a rule of the map can ask for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Check {
    /// Format, clippy and the tests of every crate; those of `cargo xtask` run in every landing.
    Rust,
    /// `gen --check` of every generator: the generated Lean, written twice, and what it promises.
    Gen,
    /// Every library built by slean and by stock Lean, the axioms of all theorems, and stock Lean's second look at every
    /// module. Without this, a landing does all of it for what the change reaches.
    LeanOfAll,
    /// `test-knowledge`: nothing of a test suite is in the libraries.
    TestKnowledge,
    /// `profiles`: what each profile prints for the programs of `tests/profiles/`, and its engine.
    Profiles,
    /// `coverage --check`: nothing of the texts that was done is not any more.
    Coverage,
}

/// The checks that a landing can run besides the suites, by their names in the cycle, which has them all.
#[cfg(test)]
pub fn landing_checks() -> impl Iterator<Item = &'static str> {
    let of = |check: &Check| match check {
        Check::Rust => &["format", "clippy", "rust-tests"][..],
        Check::Gen => &["gen"],
        Check::LeanOfAll => &["build", "stock", "axioms", "replay"],
        Check::TestKnowledge => &["test-knowledge-latest"],
        Check::Profiles => &["profiles-latest"],
        Check::Coverage => &["coverage"],
    };
    let asked =
        [Check::Rust, Check::Gen, Check::LeanOfAll, Check::TestKnowledge, Check::Profiles, Check::Coverage];
    ["files", "spec-check", "deps"].into_iter().chain(asked.iter().flat_map(of).copied().collect::<Vec<_>>())
}

/// The committed map from paths to checks.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Map {
    rule: Vec<Rule>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    #[serde(default)]
    paths: Vec<String>,
    /// Modules: the rule is for every change to a module that reaches one of these, by what imports what.
    #[serde(default)]
    reaches: Vec<String>,
    /// Crates: the rule is for a change to one of these too, or to what it is built from.
    #[serde(default)]
    crates: Vec<String>,
    /// Commands as `used-by` has them: the rule is for a change to an input that one of these reads. `*` stands for any text.
    #[serde(default)]
    inputs: Vec<String>,
    /// Modules of `cargo xtask`: the rule is for a change to one of these, or to one that it uses directly.
    #[serde(default)]
    tools: Vec<String>,
    #[serde(default)]
    checks: Vec<Check>,
    /// Slices of test262.
    #[serde(default)]
    test262: Vec<String>,
}

impl Rule {
    /// Whether it is for something that a change makes different, but for modules.
    fn is_for(&self, changed: &Differences) -> bool {
        let is_read = |command: &String| self.inputs.iter().any(|pattern| matches(pattern, command));
        changed.files.iter().any(|path| self.has(path))
            || self.crates.iter().any(|name| changed.crates.contains(name))
            || self.tools.iter().any(|name| changed.tools.contains(name))
            || changed.commands.iter().any(is_read)
    }

    fn has(&self, path: &str) -> bool {
        self.paths.iter().any(|pattern| matches(pattern, path))
    }
}

/// What to run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Plan {
    checks: BTreeSet<Check>,
    /// The modules that `Check::Lean` is for.
    lean: Modules,
    test262: BTreeSet<String>,
    /// The generators that are checked, those that are other ones, have other data or read something else; nothing when nobody knows.
    generators: Option<BTreeSet<String>>,
    /// The modules that the change reaches, and the programs that it changes as the ones that they start in; nothing when everything
    /// runs.
    reached: Option<BTreeSet<String>>,
    /// The modules that are other ones themselves.
    modules: BTreeSet<String>,
    /// The libraries that cannot be made here.
    gone: BTreeSet<String>,
}

/// Modules that are looked at.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Modules {
    /// The ones that the change reaches, and all of these libraries.
    Reached(BTreeSet<String>),
    All,
}

impl Default for Modules {
    fn default() -> Self {
        Modules::Reached(BTreeSet::new())
    }
}

impl Plan {
    fn add(&mut self, rule: &Rule) {
        self.checks.extend(&rule.checks);
        self.test262.extend(rule.test262.iter().cloned());
        if rule.checks.contains(&Check::LeanOfAll) {
            self.lean = Modules::All;
        }
    }

    /// The same, but for libraries that cannot be made here: nothing of them is built or judged, whatever the change reaches.
    fn without(mut self, libraries: &BTreeSet<String>) -> Plan {
        let is_there = |module: &String| !libraries.contains(module.split('.').next().unwrap_or_default());
        if let Modules::Reached(whole) = &mut self.lean {
            whole.retain(is_there);
        }
        if let Some(reached) = &mut self.reached {
            reached.retain(is_there);
        }
        self.gone.clone_from(libraries);
        self
    }

    /// The libraries of the modules that the change reaches.
    fn of_reached(&self) -> BTreeSet<&str> {
        self.reached.iter().flatten().filter_map(|module| module.split('.').next()).collect()
    }

    /// Whether something is another one in a library that no build of everything has (`deps::is_apart`).
    fn has_apart(&self) -> bool {
        self.of_reached().into_iter().any(deps::is_apart)
    }

    /// Whether the change can make another one of a module, or what is known of it.
    fn reaches(&self, module: &str) -> bool {
        let library = module.split('.').next().unwrap_or(module);
        match &self.lean {
            // What no build of everything has is built only when something in it is another one.
            Modules::All if deps::is_apart(library) => {
                self.reached.as_ref().is_some_and(|reached| reached.contains(module))
            }
            Modules::All => true,
            Modules::Reached(whole) => {
                whole.contains(library)
                    || self.reached.as_ref().is_none_or(|reached| reached.contains(module))
            }
        }
    }

    /// Which generators are checked: these, every one, or nothing when there is nothing to check.
    #[expect(clippy::option_option, reason = "none of them is not every one of them")]
    fn generators(&self) -> Option<Option<&BTreeSet<String>>> {
        match &self.generators {
            _ if self.checks.contains(&Check::Gen) => Some(None),
            Some(others) if others.is_empty() => None,
            others => Some(others.as_ref()),
        }
    }

    /// The programs in Lean that the steps after the builds run, with these suites of the sub-projects.
    fn programs<'a>(&self, own: &'a [OwnSuite]) -> BTreeSet<&'a str> {
        let is_asked = self.checks.contains(&Check::Profiles) || !self.test262.is_empty();
        own.iter().map(OwnSuite::runner).chain(is_asked.then_some(suites::RUNNER.0)).collect()
    }

    /// The crates whose programs these steps start: those of the suites, and what asks the engines for the profiles.
    fn crates(&self, own: &[OwnSuite]) -> BTreeSet<String> {
        let of_profiles = self.checks.contains(&Check::Profiles).then(|| "differential".to_string());
        own.iter().map(|suite| suite.package.clone()).chain(of_profiles).collect()
    }

    /// The libraries to build and to check, for Lake: none stands for all of them.
    fn libraries(&self) -> Vec<&str> {
        let mut libraries = self.of_reached();
        match &self.lean {
            Modules::Reached(whole) => libraries.extend(whole.iter().map(String::as_str)),
            Modules::All if !self.has_apart() => return Vec::new(),
            // Lake has no name for everything, and one that it builds only by its name is another one.
            Modules::All => {
                for library in deps::libraries() {
                    if !deps::is_apart(library) && !self.gone.contains(library) {
                        libraries.insert(library);
                    }
                }
            }
        }
        libraries.into_iter().collect()
    }

    /// Whether some module of Lean is to be built and checked.
    fn has_lean(&self) -> bool {
        self.lean == Modules::All || !self.libraries().is_empty()
    }

    fn show(&self, own_suites: impl Iterator<Item = String>) -> String {
        let mut shown: Vec<String> = vec!["files, commits, specs, imports".to_string()];
        match self.generators() {
            Some(None) => shown.push("gen".to_string()),
            Some(Some(these)) => {
                let these: Vec<&str> = these.iter().map(String::as_str).collect();
                shown.push(format!("gen of {}", these.join(", ")));
            }
            None => {}
        }
        match self.lean {
            Modules::All => shown.push("lean of every library".to_string()),
            _ if self.has_lean() => shown.push(format!("lean of {}", self.libraries().join(", "))),
            _ => {}
        }
        let named = [Check::Gen, Check::LeanOfAll];
        let checks = self.checks.iter().filter(|check| !named.contains(check));
        shown.extend(checks.map(|check| format!("{check:?}").to_lowercase()));
        shown.extend(self.test262.iter().map(|slice| format!("test262/{slice}")).chain(own_suites));
        shown.join("; ")
    }
}

impl Map {
    fn load(repo: &Repo) -> Result<Map> {
        Map::read(&std::fs::read_to_string(repo.path(MAP)).with_context(|| format!("reading {MAP}"))?)
    }

    fn read(text: &str) -> Result<Map> {
        toml::from_str(text).with_context(|| format!("reading {MAP}"))
    }

    fn everything(&self) -> Plan {
        let mut plan = Plan::default();
        self.rule.iter().for_each(|rule| plan.add(rule));
        plan.lean = Modules::All;
        plan
    }

    /// Everything the rules ask for that are for something that is different, or for what that reaches. A file without a
    /// rule is an error: nobody would know that nothing checks it. `generated` are the generated modules that are other ones.
    fn plan(&self, changed: &Differences, generated: &BTreeSet<String>, modules: &[Module]) -> Result<Plan> {
        let unknown: Vec<&str> =
            changed.files.iter().map(String::as_str).filter(|path| !self.has(path)).collect();
        if !unknown.is_empty() {
            bail!("{MAP} has no rule for {}", unknown.join(", "));
        }
        // One that is the same and has the same data writes what it wrote, and its check can still read something else.
        let checked = changed.generators.union(&changed.holding).cloned().collect();
        let mut plan = Plan { generators: Some(checked), ..Plan::default() };
        self.rule.iter().filter(|rule| rule.is_for(changed)).for_each(|rule| plan.add(rule));
        if changed.lake.everything {
            plan.lean = Modules::All;
        }
        if let Modules::Reached(whole) = &mut plan.lean {
            whole.extend(changed.lake.libraries.iter().cloned());
        }
        // The modules that are other ones now, committed and generated.
        let is_module = |path: &&String| path.ends_with(".lean") && layout::inside(path, "lean/").is_some();
        let committed = changed.files.iter().filter(is_module).map(|path| Module::new(path, "").name);
        let mut others: BTreeSet<String> = committed.chain(generated.iter().cloned()).collect();
        if let Modules::Reached(whole) = &plan.lean {
            // A library that is built another way has other modules, and so has what imports them.
            others.extend(modules.iter().filter(|m| whole.contains(m.library())).map(|m| m.name.clone()));
        }
        let others: Vec<&str> = others.iter().map(String::as_str).collect();
        let mut reached = modules::reached(modules, &others);
        reached.extend(changed.lake.programs.values().map(String::as_str));
        for rule in self.rule.iter().filter(|r| r.reaches.iter().any(|m| reached.contains(m.as_str()))) {
            plan.add(rule);
        }
        plan.reached = Some(reached.into_iter().map(str::to_string).collect());
        plan.modules = others.into_iter().map(str::to_string).collect();
        Ok(plan)
    }

    /// Whether a rule names a file.
    fn has(&self, path: &str) -> bool {
        self.rule.iter().any(|rule| rule.has(path))
    }
}

/// Whether a path matches a pattern: `*` stands for any text without `/`, `**` for any text.
pub fn matches(pattern: &str, path: &str) -> bool {
    match pattern.split_once('*') {
        None => pattern == path,
        Some((before, after)) => {
            let Some(rest) = path.strip_prefix(before) else { return false };
            let (deep, after) = match after.strip_prefix('*') {
                Some(after) => (true, after),
                None => (false, after),
            };
            let mut ends = rest.char_indices().map(|(i, _)| i).chain([rest.len()]);
            ends.any(|end| (deep || !rest[..end].contains('/')) && matches(after, &rest[end..]))
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::reach::Lake;

    /// spec 004 FR10: patterns of the map match whole paths.
    #[test]
    fn landing_patterns_match_paths() {
        for (pattern, path, expected) in [
            ("**/*.md", "specs/001/spec.md", true),
            ("**.md", "README.md", true),
            ("**/*.md", "README.md", false),
            ("lean/**", "lean/Ecma/A.lean", true),
            ("lean/**", "xtask/lean/A.lean", false),
            ("crates/*/Cargo.toml", "crates/a/Cargo.toml", true),
            ("crates/*/Cargo.toml", "crates/a/b/Cargo.toml", false),
            ("Cargo.toml", "Cargo.toml", true),
            ("Cargo.toml", "Cargo.toml.orig", false),
        ] {
            assert_eq!(matches(pattern, path), expected, "{pattern} on {path}");
        }
    }

    /// Files that have changed, and nothing else that is known to be different.
    fn files(paths: &[&str]) -> Differences {
        Differences { files: paths.iter().map(|path| path.to_string()).collect(), ..Differences::default() }
    }

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    fn committed_map() -> Map {
        let repo = Repo::find().unwrap();
        Map::read(&std::fs::read_to_string(repo.path(MAP)).unwrap()).unwrap()
    }

    /// spec 004 FR9, FR10, spec 060 FR3: a landing runs what the rules ask for that are for something different, together, has the
    /// modules built and checked again that the change reaches, and no others, and refuses a file that has no rule.
    #[test]
    fn landing_plan_follows_the_map() {
        let map = "[[rule]]\npaths = [\"**.md\", \"**.lean\", \"**.toml\", \"**/spec-data/**\"]\n\
            [[rule]]\npaths = [\"**.rs\"]\nchecks = [\"rust\"]\n\
            [[rule]]\ncrates = [\"differential\"]\ninputs = [\"differential *\"]\nchecks = [\"profiles\"]\n\
            [[rule]]\npaths = [\"lean-toolchain\"]\nchecks = [\"lean-of-all\"]\n\
            [[rule]]\nreaches = [\"Run.Main\"]\ntest262 = [\"a\", \"b\"]\n";
        let map = Map::read(map).unwrap();
        let modules = [
            Module::new("lean/Ecma/A.lean", "import Unicode.Gen.Data"),
            Module::new("lean/Ecma/Laws.lean", "import Ecma.A"),
            Module::new("lean/Run/Main.lean", "import Ecma.A"),
            Module::new("subprojects/unicode/lean/Unicode/Gen/Data.lean", ""),
            Module::new("subprojects/unicode/lean/Unicode/Bidi.lean", ""),
            Module::new("subprojects/net/lean/Net/A.lean", ""),
        ];
        let plan = |changed: &Differences, generated: &[&str]| map.plan(changed, &set(generated), &modules);
        // The libraries that are built, the modules that are checked again, and how many slices run.
        let shown = |changed: &Differences, generated: &[&str]| {
            let plan = plan(changed, generated).unwrap();
            let again =
                modules.iter().map(|module| module.name.as_str()).filter(|module| plan.reaches(module));
            let again = again.collect::<Vec<_>>().join(" ");
            (
                plan.libraries().join(" "),
                if plan.has_lean() { again } else { String::new() },
                plan.test262.len(),
            )
        };
        let same = |changed: Differences, libraries: &str, again: &str, slices: usize| {
            assert_eq!(
                shown(&changed, &[]),
                (libraries.to_string(), again.to_string(), slices),
                "{changed:?}"
            );
        };
        let of = |changed: &[&str]| plan(&files(changed), &[]).unwrap();
        assert!(of(&["README.md"]).checks.is_empty() && !of(&["README.md"]).has_lean());
        assert_eq!(of(&["a.rs", "b.md"]).checks, [Check::Rust].into());
        assert!(!of(&["a.rs"]).has_lean());
        assert!(plan(&files(&["a.rs", "new.xyz"]), &[]).unwrap_err().to_string().contains("new.xyz"));
        // Committed modules, and what imports them.
        same(files(&["lean/Ecma/A.lean"]), "Ecma Run", "Ecma.A Ecma.Laws Run.Main", 2);
        same(files(&["lean/Ecma/Laws.lean"]), "Ecma", "Ecma.Laws", 0);
        same(files(&["subprojects/net/lean/Net/A.lean"]), "Net", "Net.A", 0);
        // One that is gone.
        same(files(&["lean/Host/Old.lean"]), "Host", "", 0);
        // What a generator reads or is made of reaches nothing while it writes the same, and one module when it writes that differently.
        let data = files(&["subprojects/unicode/spec-data/uax9/1/bidi.txt", "crates/a.rs"]);
        same(data.clone(), "", "", 0);
        let reached = "Ecma.A Ecma.Laws Run.Main Unicode.Gen.Data";
        assert_eq!(shown(&data, &["Unicode.Gen.Data"]), ("Ecma Run Unicode".into(), reached.into(), 2));
        // Lake's file: a library that is built another way, a program, and what is said of everything.
        let lake = |lake: Lake| Differences { lake, ..files(&["lakefile.toml"]) };
        same(lake(Lake::default()), "", "", 0);
        same(
            lake(Lake { libraries: set(&["Unicode"]), ..Lake::default() }),
            "Ecma Run Unicode",
            &format!("{reached} Unicode.Bidi"),
            2,
        );
        let program = [("main".to_string(), "Run.Main".to_string())].into();
        same(lake(Lake { programs: program, ..Lake::default() }), "Run", "Run.Main", 2);
        let every = modules.iter().map(|module| module.name.as_str()).collect::<Vec<_>>().join(" ");
        same(lake(Lake { everything: true, ..Lake::default() }), "", &every, 0);
        same(files(&["lean-toolchain", "lean/Ecma/Laws.lean"]), "", &every, 0);
        // Crates and inputs.
        let checks = |changed: &Differences| plan(changed, &[]).unwrap().checks;
        let of_crate = Differences { crates: set(&["differential"]), ..Differences::default() };
        let of_input = Differences { commands: set(&["differential node"]), ..Differences::default() };
        let of_another =
            Differences { crates: set(&["a"]), commands: set(&["gen"]), ..Differences::default() };
        assert_eq!(checks(&of_crate), [Check::Profiles].into());
        assert_eq!(checks(&of_input), [Check::Profiles].into());
        assert!(checks(&of_another).is_empty());
        // Only the generators that are other ones are checked, and all of them when everything is.
        let generators = |names: &[&str]| Differences { generators: set(names), ..Differences::default() };
        assert_eq!(
            plan(&generators(&["unicode"]), &[]).unwrap().generators(),
            Some(Some(&set(&["unicode"])))
        );
        assert_eq!(plan(&generators(&[]), &[]).unwrap().generators(), None);
        // One whose check reads something that has changed is checked, and nothing of what it writes is another one.
        let holding = Differences { holding: set(&["unicode-tables"]), ..generators(&["unicode"]) };
        assert_eq!(
            plan(&holding, &[]).unwrap().generators(),
            Some(Some(&set(&["unicode", "unicode-tables"])))
        );
        let everything = map.everything();
        assert_eq!((everything.generators(), everything.checks.len()), (Some(None), 3));
        assert!(modules.iter().all(|module| everything.reaches(&module.name)));
        assert!(Map::read("[[rule]]\npaths = []\nchecks = [\"rusty\"]").is_err());
    }

    /// spec 003 FR17: what no build of everything has is built, judged and replayed when something in it is another one, also where everything else is; and otherwise nobody asks for it. The cycle
    /// has each of its checks (`the_cycle_has_every_check`).
    #[test]
    fn what_is_built_by_its_name_has_every_check() {
        let apart = "NodeProgram.Gen.All";
        let of =
            |lean: Modules, reached: &[&str]| Plan { lean, reached: Some(set(reached)), ..Plan::default() };
        let plan = of(Modules::default(), &[apart, "Protocol.Json"]);
        assert_eq!(plan.libraries(), ["NodeProgram", "Protocol"]);
        assert!(plan.reaches(apart) && !plan.reaches("NodeProgram.Gen.Other"));
        let plan = of(Modules::All, &[apart, "Protocol.Json"]);
        let is_asked = |library: &str| !deps::is_apart(library) || library == "NodeProgram";
        assert!(deps::libraries().all(|library| plan.libraries().contains(&library) == is_asked(library)));
        assert!(
            plan.reaches(apart) && plan.reaches("Ecma.Anything") && !plan.reaches("NodeProgram.Gen.Other")
        );
        // None stands for all but these.
        for plan in [of(Modules::All, &["Protocol.Json"]), committed_map().everything()] {
            assert!(plan.libraries().is_empty() && plan.has_lean());
            assert!(!plan.reaches(apart) && plan.reaches("Ecma.Anything"));
        }
        // Without a library that cannot be made here.
        let plan = of(Modules::All, &[apart]).without(&set(&["Pdf"]));
        assert!(!plan.libraries().contains(&"Pdf") && plan.libraries().contains(&"NodeProgram"));
    }

    /// What cannot be made here, and the modules that are there.
    fn of_here(repo: &Repo) -> (Lacking, BTreeSet<String>) {
        let lacking = generate::lacking(repo).unwrap();
        let modules = modules::names(repo, &lacking).unwrap();
        (lacking, modules)
    }

    /// spec 004 FR10: each step of a landing is a command that is there, whatever a change reaches, and one that looks at what is built or runs it
    /// comes after the builds.
    #[test]
    fn each_step_is_a_command() {
        let repo = Repo::find().unwrap();
        let tree = Tree::load(&repo).unwrap();
        let own = own_suites::all(&tree).unwrap();
        let own: Vec<OwnSuite> = own.into_iter().filter(OwnSuite::is_in_landings).collect();
        let (lacking, modules) = of_here(&repo);
        let with = |plan: &Plan, own: &[OwnSuite], changed: &Differences, has_room: bool| -> Vec<Job> {
            let (repo, tree, lacking, modules) = (&repo, &tree, &lacking, &modules);
            let (base, set, what) = ("HEAD", "latest", For::Landing);
            Jobs { repo, plan, tree, lacking, modules, own, base, set, has_room, what }.all(changed).unwrap()
        };
        let words = |command: &Command| -> Vec<String> {
            command.get_args().map(|arg| arg.to_string_lossy().into_owned()).collect()
        };
        // What each needs of the builds: that they are over, or that they go on.
        let of = |plan: &Plan,
                  own: &[OwnSuite],
                  changed: &Differences|
         -> Vec<(String, Vec<String>, Vec<String>)> {
            let jobs = with(plan, own, changed, true).into_iter();
            jobs.map(|job| {
                let beside = job.beside.map(str::to_string);
                (job.name, words(&job.command), job.after.into_iter().chain(beside).collect())
            })
            .collect()
        };
        let everything = committed_map().everything();
        let is_all = Differences { tools: set(&["readmes"]), ..Differences::default() };
        let all = of(&everything, &own, &is_all);
        for (name, words, after) in &all {
            if !name.starts_with("gen --check") && !matches!(name.as_str(), "rust: format" | "rust: clippy") {
                assert!(
                    matches!(crate::cli::parse(crate::COMMANDS, words), Ok(crate::cli::Request::Run(..))),
                    "{words:?}"
                );
            }
            // What stock Lean has built is for what judges, and nothing else waits for it. Lean's builds wait for nothing, and whoever starts a program that cargo builds waits for that.
            let needs = match words[0].as_str() {
                "axioms" | "replay" => &[BY_STOCK][..],
                "readmes" => &[BUILDS],
                "callers" | "profiles" | "conformance" => &[PROGRAMS, BUILDS],
                "units-first" => &[PROGRAMS, CALLERS],
                "gen" | "coverage" | "tests" | "words" | "test-knowledge" => &[PROGRAMS],
                "build" | "deps" | "fmt" | "clippy" => &[],
                other => panic!("nobody has said what `{other}` waits for"),
            };
            assert_eq!(after, needs, "{name}");
        }
        let has = |name: &str| all.iter().any(|(own, ..)| own == name);
        assert!(
            [
                "words",
                "deps --external",
                "rust: tests",
                PROGRAMS,
                BUILDS,
                "lean: replay",
                COUNTS,
                "units first",
                "test262"
            ]
            .into_iter()
            .all(has)
        );
        assert!(own.iter().all(|suite| has(&suite.name)));
        let (_, build, _) = all.iter().find(|(name, ..)| name == BUILDS).unwrap();
        assert!(own.iter().all(|suite| build.iter().any(|word| word == suite.runner())), "{build:?}");
        // The programs of every suite are built by one call, and that call alone builds them: nobody has told it that they are there.
        let (_, build, _) = all.iter().find(|(name, ..)| name == PROGRAMS).unwrap();
        assert_eq!(build[..2], ["build", "--programs"]);
        assert!(own.iter().all(|suite| build.contains(&suite.package)), "{build:?}");
        let steps = with(&everything, &own, &is_all, true);
        let builds = |job: &&Job| {
            let says = |(name, value): (&std::ffi::OsStr, Option<&std::ffi::OsStr>)| {
                name == programs::THERE && value.is_some()
            };
            !job.command.get_envs().any(says)
        };
        let builds: Vec<&str> = steps.iter().filter(builds).map(|job| job.name.as_str()).collect();
        assert!(builds.contains(&PROGRAMS) && !builds.contains(&"rust: tests"), "{builds:?}");
        assert_eq!(all.iter().map(|(name, ..)| name).collect::<BTreeSet<_>>().len(), all.len());
        // Without a module that is another one, a suite's program is built, and no library is judged.
        let nothing =
            Plan { generators: Some(BTreeSet::new()), reached: Some(BTreeSet::new()), ..Plan::default() };
        let none = of(&nothing, &own[..1], &Differences::default());
        let names: Vec<&str> = none.iter().map(|(name, ..)| name.as_str()).collect();
        assert_eq!(
            names,
            [
                PROGRAMS,
                BUILDS,
                "units first",
                "rust: tests of the tools",
                "words",
                "deps --external",
                own[0].name.as_str()
            ]
        );
        assert_eq!(none[0].1, ["build", "--programs", own[0].package.as_str()]);
        assert_eq!(none[1].1, ["build", "--no-library", "--also", own[0].runner()]);
        // Of a library, the modules that the change reaches are replayed, and the others not; and when it reaches none that is there, as when a
        // module is gone, none is.
        let replayed = |module: &str| {
            let plan = Plan { reached: Some(set(&[module])), ..nothing.clone() };
            let steps = of(&plan, &[], &Differences::default());
            steps.into_iter().find(|(name, ..)| name == "lean: replay").map(|(_, words, _)| words)
        };
        let word = steps::word(&repo.path(LOGS), BY_STOCK).to_str().unwrap().to_string();
        assert_eq!(replayed("Protocol.Json").unwrap(), ["replay", "--while", word.as_str(), "Protocol.Json"]);
        assert_eq!(replayed("Protocol.Gone"), None);
        // Beside the builds where there is room for both, and behind them where one step comes after the other.
        let by_stock = [BY_STOCK.to_string()];
        for has_room in [true, false] {
            let steps = with(&everything, &[], &is_all, has_room);
            let replay = steps.iter().find(|job| job.name == "lean: replay").unwrap();
            assert_eq!(
                (replay.beside, &replay.after[..]),
                if has_room { (Some(BY_STOCK), &[][..]) } else { (None, &by_stock[..]) }
            );
            assert_eq!(words(&replay.command).contains(&word), has_room);
        }
        // What the examples of a changed README import is built before anything reads what is built.
        let readme = Differences { files: vec!["README.md".to_string()], ..Differences::default() };
        let steps = of(&nothing, &[], &readme);
        let (_, build, _) = steps.iter().find(|(name, ..)| name == BUILDS).unwrap();
        assert!(build.iter().any(|word| word.starts_with('+')), "{build:?}");
        let names: Vec<&str> = steps.iter().map(|(name, ..)| name.as_str()).collect();
        assert!(names.contains(&"readmes") && !names.contains(&"lean: replay"), "{names:?}");
    }

    /// spec 004 FR10: before a hand-off `axioms` reads slean's build after `callers`, which has Lake build all libraries there; in a landing it reads stock Lean's, and waits for nobody else.
    #[test]
    fn what_reads_a_build_waits_for_who_writes_it() {
        let repo = Repo::find().unwrap();
        let tree = Tree::load(&repo).unwrap();
        let own = own_suites::all(&tree).unwrap();
        let (lacking, modules) = of_here(&repo);
        // The generators and the readers say nothing of this.
        let everything = Plan { generators: Some(BTreeSet::new()), ..committed_map().everything() };
        let behind = |what: For| -> Vec<String> {
            let (repo, plan, tree, lacking, modules, own) =
                (&repo, &everything, &tree, &lacking, &modules, &own[..]);
            let (base, set, has_room) = ("HEAD", "latest", true);
            let jobs = Jobs { repo, plan, tree, lacking, modules, own, base, set, has_room, what };
            let jobs = jobs.all(&Differences::default()).unwrap();
            jobs.into_iter().find(|job| job.name == "lean: axioms").unwrap().behind
        };
        assert_eq!(behind(For::HandOff), [CALLERS]);
        assert!(behind(For::Landing).is_empty());
    }

    /// spec 004 FR10, spec 003 FR6: whoever hands something over has run every step of its landing, by the same plan, but for what stock Lean judges: its build and `replay`. Each is a command that is there.
    #[test]
    fn a_hand_off_runs_what_its_landing_runs() {
        let repo = Repo::find().unwrap();
        let tree = Tree::load(&repo).unwrap();
        let own = own_suites::all(&tree).unwrap();
        let (lacking, modules) = of_here(&repo);
        let steps = |plan: &Plan, what: For| -> Vec<(String, Vec<String>)> {
            let (repo, tree, lacking, modules, own) = (&repo, &tree, &lacking, &modules, &own[..]);
            let (base, set, has_room) = ("HEAD", "latest", true);
            let changed = Differences { files: vec!["README.md".to_string()], ..Differences::default() };
            let jobs = Jobs { repo, plan, tree, lacking, modules, own, base, set, has_room, what };
            let words = |command: &Command| {
                command.get_args().map(|arg| arg.to_string_lossy().into_owned()).collect()
            };
            jobs.all(&changed).unwrap().iter().map(|job| (job.name.clone(), words(&job.command))).collect()
        };
        let everything = committed_map().everything();
        let of_a_library = Plan { reached: Some(set(&["Protocol.Json"])), ..Plan::default() };
        for plan in [everything, of_a_library] {
            let (landing, hand_off) = (steps(&plan, For::Landing), steps(&plan, For::HandOff));
            let names = |steps: &[(String, Vec<String>)]| {
                steps.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>()
            };
            // In the place of its build stock Lean takes the modules that have changed, each by itself.
            let (changed, hand_off): (Vec<_>, Vec<_>) =
                hand_off.into_iter().partition(|(name, _)| name == CHANGED);
            let [(_, changed)] = &changed[..] else { panic!("{changed:?}") };
            assert_eq!(changed[..], ["build", "--stock", "--changed", "HEAD"]);
            assert!(matches!(crate::cli::parse(crate::COMMANDS, changed), Ok(crate::cli::Request::Run(..))));
            let of_stock = [BY_STOCK, REPLAY];
            let others: Vec<String> =
                names(&landing).into_iter().filter(|name| !of_stock.contains(&name.as_str())).collect();
            assert_eq!(names(&hand_off), others);
            assert!(others.len() + 2 == landing.len());
            // Nothing here waits for stock Lean, and what of them differs says so.
            for ((name, here), there) in hand_off
                .iter()
                .zip(landing.iter().filter(|(name, _)| !of_stock.contains(&name.as_str())))
                .map(|(here, (_, there))| (here, there))
            {
                let more: Vec<&String> = here.iter().filter(|word| !there.contains(word)).collect();
                let expected = match name.as_str() {
                    "lean: axioms" => vec!["--no-stock"],
                    "test-knowledge" | "words" => vec!["--here"],
                    _ => vec![],
                };
                assert_eq!(more, expected, "{name}");
                if !expected.is_empty() {
                    assert!(
                        matches!(crate::cli::parse(crate::COMMANDS, here), Ok(crate::cli::Request::Run(..))),
                        "{here:?}"
                    );
                }
            }
        }
    }

    /// spec 004 FR10, spec 002 FR10: what later steps run is built while stock Lean still builds: the runner of test262 when one of
    /// its slices is asked for or the profiles are, and the programs of the sub-projects' suites.
    #[test]
    fn programs_are_built_with_the_libraries() {
        let own = own_suites::tests::suites(&[("codecs", "a"), ("net", "b")]);
        let none = Plan::default();
        assert!(none.programs(&[]).is_empty());
        assert_eq!(none.programs(&own), ["r"].into());
        let of_test262 = Plan { test262: ["a".to_string()].into(), ..Plan::default() };
        assert_eq!(of_test262.programs(&[]), ["lean-web-run"].into());
        let profiles = Plan { checks: [Check::Profiles].into(), ..Plan::default() };
        assert_eq!(profiles.programs(&own), ["lean-web-run", "r"].into());
    }

    /// spec 004 FR10: by the committed map, a change to what a check is made of runs that check on everything: to its own module, to one that
    /// it uses, and to its program in Lean.
    #[test]
    fn a_change_to_a_check_runs_it() {
        let repo = Repo::find().unwrap();
        let (map, tree) = (committed_map(), Tree::load(&repo).unwrap());
        let of = |path: &str| {
            assert!(repo.path(path).is_file(), "no {path}");
            let old = |path: &str| tree.files[path].clone();
            let changed = Differences::of(&tree, vec![path.to_string()], &old).unwrap();
            map.plan(&changed, &BTreeSet::new(), &[]).unwrap().checks
        };
        for (path, check) in [
            ("xtask/src/axioms.rs", Check::LeanOfAll),
            ("xtask/lean/Axioms.lean", Check::LeanOfAll),
            ("docs/compiled-overrides.md", Check::LeanOfAll),
            ("lean-toolchain", Check::LeanOfAll),
            ("xtask/src/gates.rs", Check::LeanOfAll),
            ("xtask/src/lake.rs", Check::LeanOfAll),
            ("xtask/src/processes.rs", Check::LeanOfAll),
            ("xtask/src/reach.rs", Check::LeanOfAll),
            ("xtask/src/replay.rs", Check::LeanOfAll),
            ("xtask/src/repo.rs", Check::LeanOfAll),
            ("xtask/src/stock.rs", Check::LeanOfAll),
            ("xtask/src/text.rs", Check::LeanOfAll),
            ("xtask/src/generate.rs", Check::Gen),
            ("xtask/src/layout.rs", Check::Gen),
            ("xtask/src/literals.rs", Check::TestKnowledge),
            ("xtask/src/test_knowledge.rs", Check::TestKnowledge),
            ("xtask/src/differential.rs", Check::Profiles),
            ("xtask/src/suites.rs", Check::Profiles),
            ("xtask/src/coverage.rs", Check::Coverage),
            ("xtask/src/map.rs", Check::Coverage),
            ("crates/units/src/sentences.rs", Check::Coverage),
            ("docs/open-points.md", Check::Coverage),
            ("xtask/landing.toml", Check::Rust),
        ] {
            assert!(of(path).contains(&check), "{path}: no {check:?}");
        }
        for path in ["xtask/src/cli.rs", "xtask/src/pin.rs"] {
            assert_eq!(of(path), [Check::Rust].into(), "{path}");
        }
        // Whoever renames a module changes the map.
        for name in map.rule.iter().flat_map(|rule| &rule.tools) {
            assert!(repo.path(format!("xtask/src/{name}.rs")).is_file(), "{MAP} names the tool {name}");
        }
    }

    /// spec 004 FR10: by the committed map, a file that a crate names in its code or its tests has the tests of every crate run, wherever it
    /// is. Those of `cargo xtask` run in every landing.
    #[test]
    fn what_a_crate_reads_runs_its_tests() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let map = committed_map();
        let programs = tree.under("", ".rs").filter(|(path, _)| !path.starts_with("xtask/"));
        let mut read = BTreeSet::new();
        for (_, text) in programs {
            // `"../../spec-data/ecma262"`, or `docs/spec-issues/{}.md` from the root. What is not there is an example.
            for name in crate::literals::strings_of_rust(text) {
                let inside = name.trim_start_matches("../").split('{').next().unwrap_or_default();
                if !inside.is_empty() && (name.starts_with("../../") || name.starts_with("docs/")) {
                    read.extend(tree.files.keys().filter(|file| file.starts_with(inside)).cloned());
                }
            }
        }
        // Texts that a test has as an example, or that only the reader of the texts looks at, which counts them and checks nothing.
        let read: Vec<&String> = read.iter().filter(|file| !file.ends_with("open-points.md")).collect();
        assert!(read.iter().any(|file| file.starts_with("docs/spec-issues/")), "nothing is found any more");
        for file in read {
            let checks = map.plan(&files(&[file]), &BTreeSet::new(), &[]).unwrap().checks;
            assert!(checks.contains(&Check::Rust), "{file}");
        }
    }

    /// spec 004 FR10, spec 010 FR3: a change to any generator, or to what it reads, has it checked, and what it writes in other words is
    /// built and looked at.
    #[test]
    fn a_change_to_a_generator_builds_its_lean() {
        let repo = Repo::find().unwrap();
        let map = committed_map();
        let tree = Tree::load(&repo).unwrap();
        let of = |path: &str| {
            let changed =
                Differences::of(&tree, vec![path.to_string()], &|path| tree.files[path].clone()).unwrap();
            let generated = if changed.generators.is_empty() { set(&[]) } else { set(&["Ecma.Gen.X"]) };
            let plan = map.plan(&changed, &generated, &[Module::new("lean/Ecma/Gen/X.lean", "")]).unwrap();
            (changed.generators, plan.libraries().join(" "))
        };
        // `cldr`, `node-source`, `tzdb` and `wgsl-gen` are built from the library of `notation`, which reads pages and lays out generated Lean, and that from the tables of `unicode`, whose files of the
        // Character Database `cldr` reads, too. `node-program` is built from `node-source`, and so is `node-host`, which writes algorithms with `notation`. `heif-texts` reads classes with `boxes`, and that, `icc-texts` and
        // `jxl-texts` the lines of a PDF with `codecs-notation`.
        for (package, path) in generate::sources(&tree) {
            let (generators, libraries) = of(&path);
            let others: BTreeSet<String> = generators.into_iter().filter(|other| *other != package).collect();
            let known = match package.as_str() {
                "notation" => set(&["cldr", "node-host", "node-program", "node-source", "tzdb", "wgsl-gen"]),
                "unicode" => {
                    set(&["cldr", "node-host", "node-program", "node-source", "notation", "tzdb", "wgsl-gen"])
                }
                "node-source" => set(&["node-host", "node-program"]),
                "codecs-notation" => set(&["boxes", "heif-texts", "icc-texts", "jxl-texts"]),
                "boxes" => set(&["heif-texts"]),
                _ => set(&[]),
            };
            assert!(others.is_subset(&known), "{path}: {others:?}");
            assert_eq!(libraries, "Ecma", "{path}");
        }
        // One file of each kind in each directory: what differs is the same for the others, and there are hundreds.
        let of_main = layout::under(&tree, "spec-data/").filter(|(path, _)| layout::part(path).0.is_empty());
        let kind = |path: &str| {
            (
                path.rsplit_once('/').map(|(place, _)| place.to_string()),
                path.rsplit_once('.').map(|(_, end)| end.to_string()),
            )
        };
        let kinds: BTreeMap<_, &str> = of_main.map(|(path, _)| (kind(path), path)).collect();
        assert!(kinds.len() > 5);
        // What is said of the units of a text makes no generator write something else.
        let is_about_units =
            |path: &str| path.rsplit('/').next().is_some_and(crate::remembered::is_about_units);
        let (about_units, data): (Vec<&str>, Vec<&str>) =
            kinds.into_values().partition(|path| is_about_units(path));
        assert!(!about_units.is_empty() && !data.is_empty());
        for path in data {
            assert_eq!(
                of(path),
                (
                    set(&["cldr", "node-host", "node-program", "node-source", "notation", "tzdb", "unicode"]),
                    "Ecma".to_string()
                ),
                "{path}"
            );
        }
        for path in about_units {
            assert_eq!(of(path), (set(&[]), String::new()), "{path}");
        }
        // What every generator is built from, and what none is.
        assert!(of("crates/versions/src/lib.rs").0.len() > 2);
        assert_eq!(of("crates/conformance/src/judge.rs"), (set(&[]), String::new()));
    }

    /// spec 004 FR10, FR5: by the committed map, a change to anything a run of test262 goes through runs
    /// the slices of the map, and the expectations say that those slices run. What the runner does not import is no
    /// part of that.
    #[test]
    fn a_change_to_the_semantics_runs_test262() {
        let repo = Repo::find().unwrap();
        let map = committed_map();
        let slices = map.everything().test262;
        assert!(!slices.is_empty());
        let tree = Tree::load(&repo).unwrap();
        let modules = modules::load(&repo).unwrap();
        let of = |path: &str, generated: &[&str]| {
            assert!(repo.path(path).is_file(), "no {path}");
            let changed =
                Differences::of(&tree, vec![path.to_string()], &|path| tree.files[path].clone()).unwrap();
            map.plan(&changed, &set(generated), &modules).unwrap().test262
        };
        for path in [
            "lean/Ecma/Machine/Step.lean",
            "lean/EcmaEngine/Model.lean",
            "lean/EcmaParse/Es2026/Parser.lean",
            "lean/Host/Test/Program.lean",
            "lean/Run/Test262.lean",
            "crates/conformance/src/judge.rs",
            "xtask/src/suites.rs",
            "tests/expectations/test262/skip.toml",
            MAP,
        ] {
            assert_eq!(of(path, &[]), slices, "{path}");
        }
        for path in ["lean/Check/Bfs.lean", "lean/EcmaEngine/MathTest.lean"] {
            assert!(of(path, &[]).is_empty(), "{path}");
        }
        // A generator counts by what it writes: the parser imports these tables.
        let tables = "EcmaEngine.Gen.Unicode.Identifiers";
        assert_eq!(of("crates/unicode/src/lib.rs", &[tables]), slices);
        assert!(of("crates/unicode/src/lib.rs", &[]).is_empty());
        let file = format!("tests/expectations/test262/{}.txt", versions::DEFAULT_SET);
        let expected = std::fs::read_to_string(repo.path(&file)).unwrap();
        let expected = conformance::Expectations::read(&expected).unwrap();
        for slice in slices {
            assert!(expected.runs(&slice), "{file} does not say that {slice} runs");
        }
    }

    /// spec 004 FR10, FR4, spec 002 FR10: each command that reads an input runs again, or is no part of a landing, when that input is
    /// another one.
    #[test]
    fn an_input_runs_what_reads_it() {
        let repo = Repo::find().unwrap();
        let map = committed_map();
        let of = |command: &str| {
            let changed = Differences { commands: set(&[command]), ..Differences::default() };
            map.plan(&changed, &BTreeSet::new(), &[]).unwrap()
        };
        let checks = |command: &str| of(command).checks.into_iter().collect::<Vec<_>>();
        assert_eq!(checks("coverage"), [Check::Coverage]);
        assert_eq!(checks("gen"), [Check::TestKnowledge, Check::Coverage]);
        // Every crate that counts units, too.
        for own in layout::all_crates(&Tree::load(&repo).unwrap()).unwrap() {
            let changed = Differences { crates: set(&[&own.name]), ..Differences::default() };
            let plan = map.plan(&changed, &BTreeSet::new(), &[]).unwrap();
            let counts = own.metadata.coverage.is_some();
            assert!(!counts || plan.checks.contains(&Check::Coverage), "{} counts units", own.name);
        }
        assert_eq!(checks("replay"), [Check::LeanOfAll]);
        assert_eq!(checks("conformance crypto/cavp"), [Check::TestKnowledge]);
        assert_eq!(checks("conformance test262"), [Check::TestKnowledge, Check::Profiles]);
        assert_eq!(of("conformance test262").test262, map.everything().test262);
        assert_eq!(checks("differential node"), [Check::TestKnowledge, Check::Profiles]);
        // Whoever pins an input for a new command has to say here what a landing does then.
        let versions = Versions::load(&repo.root).unwrap();
        let known = |command: &str| {
            let first = command.split(' ').next().unwrap_or_default();
            // The examples that read an input need no rule: `readmes::of_plan` has them. What `examples --ask` asks is asked by hand, and a landing runs with its answers.
            let in_none = [
                "coverage",
                "spec-check",
                "axioms",
                "callers",
                "compare-builds",
                "replay",
                "gen",
                "readmes",
                "examples",
            ];
            first == "conformance" || first == "differential" || in_none.contains(&first)
        };
        for (name, input) in versions.inputs() {
            assert!(input.used_by.iter().all(|command| known(command)), "{name}: {:?}", input.used_by);
        }
    }

    /// spec 004 FR10: every file of this repository has a rule.
    #[test]
    fn landing_map_covers_the_repository() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let paths: Vec<&str> = tree.files.keys().chain(&tree.binary).map(String::as_str).collect();
        committed_map().plan(&files(&paths), &BTreeSet::new(), &[]).unwrap();
    }

    /// spec 060 FR3, spec 004 FR10: whatever is in a sub-project's folder has a rule, and what differs there asks for no part of the main
    /// project.
    #[test]
    fn landing_map_covers_each_sub_project() {
        let map = committed_map();
        for (name, libraries) in layout::SUB_PROJECTS {
            let folder = layout::folder(name);
            let library = libraries[0];
            for (inside, checks, own) in [
                ("README.md", &[][..], ""),
                (&format!("lean/{library}/Decode.lean"), &[Check::TestKnowledge, Check::Coverage], library),
                ("spec-data/rfc/1/a.txt", &[Check::Rust, Check::Coverage], ""),
                ("crates/tables/src/main.rs", &[Check::Rust], ""),
                ("crates/tables/Cargo.toml", &[Check::Rust], ""),
                ("crates/tables/src/page.js", &[Check::Rust], ""),
                ("tests/expectations/vectors/latest.txt", &[Check::Rust, Check::TestKnowledge], ""),
                ("tests/bomb.gz", &[Check::Rust, Check::TestKnowledge], ""),
            ] {
                let path = format!("{folder}{inside}");
                let plan = map.plan(&files(&[&path]), &BTreeSet::new(), &[]).unwrap();
                assert_eq!(plan.checks, checks.iter().copied().collect(), "{path}");
                assert_eq!(plan.libraries().join(" "), own, "{path}");
                assert!(plan.lean != Modules::All && plan.test262.is_empty(), "{path}");
            }
        }
    }
}
