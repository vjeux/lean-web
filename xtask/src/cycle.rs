//! `cargo xtask full-check --cycle` (spec 004 FR10): everything there is to check, on one commit; and for
//! what fails, the commit that broke it.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Stdio;
use std::time::Instant;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Occasion, Reason};
use versions::Versions;

use crate::bisect::{self, Found, Tried};
use crate::cli::{self, Args, Request, Verdict};
use crate::gates::{CLIPPY, FORMAT, TESTS};
use crate::own_suites::{self, OwnSuite};
use crate::repo::{self, Repo};
use crate::steps::{Ended, Steps};
use crate::suites::{self, Settings};
use crate::tree::Tree;
use crate::{COMMANDS, deps, differential, generate, layout, own_comparisons, replay, second_tree};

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

    /// Run it in this checkout.
    fn run(&self, repo: &Repo) -> Result<Verdict> {
        match self {
            Line::Cargo(words) => Ok(Verdict::pass_if(repo::run(repo::cargo(repo).args(words))?)),
            Line::Xtask(words) => match cli::parse(COMMANDS, words) {
                Ok(Request::Run(command, args)) => (command.run)(repo, &args),
                Ok(_) => bail!("`{}` asks for help", words.join(" ")),
                Err(why) => bail!("{why}"),
            },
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
    /// The suite that it runs: what goes wrong in one has reasons, each to search for.
    suite: Option<String>,
}

impl Check {
    fn new(id: &str, name: &str, line: Line) -> Check {
        Check { id: id.to_string(), name: name.to_string(), line, suite: None }
    }

    fn of_suite(suite: &str, set: &str) -> Check {
        let line = ["conformance", suite, "--budget", Occasion::Cycle.name(), "--versions", set];
        let id = format!("{}-{set}", suite.replace('/', "-"));
        Check { suite: Some(suite.to_string()), ..Check::new(&id, suite, Line::xtask(&line)) }
    }
}

/// Every check, with the suites on a version set, those of the sub-projects too.
fn checks(set: &str, own_suites: &[OwnSuite], apart: &[&str]) -> Vec<Check> {
    let check = Check::new;
    let mut checks = vec![
        check(
            &format!("inputs-{set}"),
            "inputs as pinned",
            Line::xtask(&["fetch", "--verify", "--versions", set]),
        ),
        check("files", "files", Line::xtask(&["files"])),
        check("spec-check", "spec-check", Line::xtask(&["spec-check"])),
        check("gen", "gen --check --all", Line::xtask(&["gen", "--check", "--all"])),
        check("deps", "deps --external", Line::xtask(&["deps", "--external"])),
        check("words", "words", Line::xtask(&["words"])),
        check("format", "rust: format", Line::cargo(FORMAT)),
        check("clippy", "rust: clippy", Line::cargo(CLIPPY)),
        check("rust-tests", "rust: tests", Line::xtask(TESTS)),
        check("build", "lean: every library builds", Line::xtask(&["build"])),
        check("stock", "lean: stock Lean builds them", Line::xtask(&["build", "--stock", "--from-nothing"])),
        check("axioms", "lean: axioms", Line::xtask(&["axioms", "--summary"])),
        check("replay", "lean: replay", Line::xtask(&["replay"])),
        check("replay-text", "lean: replay from a text", Line::xtask(&["replay", "--text"])),
        check("compare-builds", "lean: the same from stock Lean", Line::xtask(&["compare-builds"])),
        check("readmes", "readmes", Line::xtask(&["readmes"])),
    ];
    // What a build of everything leaves out (`deps::is_apart`).
    for library in apart {
        let own = |id: &str, name: &str, words: &[&str]| {
            check(
                &format!("{library}-{id}"),
                &format!("lean: {library}: {name}"),
                Line::xtask(&[words, &[library]].concat()),
            )
        };
        checks.extend([
            own("build", "it builds", &["build"]),
            own("stock", "stock Lean builds it", &["build", "--stock"]),
            own("axioms", "axioms", &["axioms", "--summary"]),
            own("replay", "replay", &["replay"]),
            own("compare-builds", "the same from stock Lean", &["compare-builds"]),
        ]);
    }
    // Half a minute of new cases each time, for the cycle goes on all the time.
    let numbers = ["differential", "node", "--numbers", "--seconds", "30", "--versions", set];
    checks.push(check(&format!("numbers-{set}"), "differential node: Numbers", Line::xtask(&numbers)));
    let knowledge = ["test-knowledge", "--versions", set];
    checks.push(check(&format!("test-knowledge-{set}"), "test-knowledge", Line::xtask(&knowledge)));
    let profiles = ["profiles", "--versions", set];
    checks.push(check(&format!("profiles-{set}"), "profiles", Line::xtask(&profiles)));
    // A landing compares it with its base; here, that every text can be counted.
    checks.push(check("coverage", "coverage", Line::xtask(&["coverage"])));
    checks.extend(suites::SUITES.iter().map(|suite| Check::of_suite(suite, set)));
    checks.extend(own_suites.iter().map(|suite| Check::of_suite(&suite.name, set)));
    checks
}

/// Every check of one sub-project, without what is only for the others: the shared tools check the whole
/// repository in seconds, and all that is built, tested and proved is its own (spec 060 FR3).
fn checks_of(sub_project: &str, set: &str, packages: &[String], own_suites: &[OwnSuite]) -> Vec<Check> {
    let folder = layout::folder(sub_project);
    let own = |id: &str, name: &str, line: Line| {
        Check::new(&format!("{sub_project}-{id}"), &format!("{sub_project}: {name}"), line)
    };
    let of_libraries = |words: &[&'static str]| Line::xtask(&[words, layout::libraries(&folder)].concat());
    let inputs = ["fetch", "--verify", "--sub-project", sub_project, "--versions", set];
    let mut checks = vec![
        own(&format!("inputs-{set}"), "inputs as pinned", Line::xtask(&inputs)),
        own("files", "files", Line::xtask(&["files"])),
        own("spec-check", "spec-check", Line::xtask(&["spec-check"])),
        own("gen", "gen --check --all", Line::xtask(&["gen", "--check", "--all"])),
        own("deps", "deps --external", Line::xtask(&["deps", "--external"])),
        own("format", "rust: format", Line::cargo(FORMAT)),
    ];
    if !packages.is_empty() {
        let named: Vec<&str> = packages.iter().flat_map(|package| ["--package", package]).collect();
        let clippy = ["clippy", "--quiet", "--all-targets"].into_iter().chain(named.iter().copied());
        let clippy: Vec<&str> = clippy.chain(["--", "-D", "warnings"]).collect();
        checks.push(own("clippy", "rust: clippy", Line::cargo(&clippy)));
        let tests: Vec<&str> = TESTS.iter().copied().chain(packages.iter().map(String::as_str)).collect();
        checks.push(own("rust-tests", "rust: tests", Line::xtask(&tests)));
    }
    checks.push(own("build", "lean: its libraries build", of_libraries(&["build"])));
    let by_stock = of_libraries(&["build", "--stock", "--from-nothing"]);
    checks.push(own("stock", "lean: stock Lean builds them", by_stock));
    checks.push(own("axioms", "lean: axioms", of_libraries(&["axioms", "--summary"])));
    checks.push(own("replay", "lean: replay", of_libraries(&["replay"])));
    checks.push(own("replay-text", "lean: replay from a text", of_libraries(&["replay", "--text"])));
    let same = of_libraries(&["compare-builds"]);
    checks.push(own("compare-builds", "lean: the same from stock Lean", same));
    checks.push(own("readmes", "its README", Line::xtask(&["readmes", sub_project])));
    let is_own = |suite: &&OwnSuite| suite.name.starts_with(&format!("{sub_project}/"));
    checks.extend(own_suites.iter().filter(is_own).map(|suite| Check::of_suite(&suite.name, set)));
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
const SEARCH: u64 = 60;

/// The most probes for one check. Each is run on every commit that is tried.
const PROBES: usize = 12;

/// One probe for each reason that runs of a suite gave: the runs that say the same were probably broken
/// together, and one of them stands for all.
fn of_reasons(suite: &str, set: &str, reasons: &[Reason]) -> Vec<Probe> {
    let probe = |Reason { cause, runs, test }: &Reason| Probe {
        what: format!("{suite}: {runs} runs: {cause}\n  tried with {test}"),
        line: Line::xtask(&[
            "conformance",
            suite,
            test,
            "--if-present",
            "--budget",
            Occasion::Cycle.name(),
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
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let changes = git(&["status", "--porcelain"])?;
    ensure!(
        changes.is_empty(),
        "the cycle is about a commit, and these are in none:\n{}",
        changes.trim_end()
    );
    let head = git(&["rev-parse", "HEAD"])?.trim().to_string();
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    let named = match args.value("good") {
        Some(name) => {
            Some(ancestor(repo, name)?.with_context(|| format!("{name} is not before this commit"))?)
        }
        None => None,
    };
    let sub_project = args.value("sub-project");
    let tree = Tree::load(repo)?;
    let own_suites = own_suites::all(&tree)?;
    let checks = match sub_project {
        None => {
            let has_begun = |library: &&str| {
                tree.under(&format!("{}/{library}/", layout::source_directory(library)), ".lean")
                    .next()
                    .is_some()
            };
            checks(set, &own_suites, &deps::apart().filter(has_begun).collect::<Vec<_>>())
        }
        Some(name) => {
            let known: Vec<&str> = layout::SUB_PROJECTS.iter().map(|(name, _)| *name).collect();
            ensure!(known.contains(&name), "no sub-project `{name}`: there are {}", known.join(", "));
            let crates = layout::crates(&tree)?.into_iter().filter(|own| own.sub_project == name);
            checks_of(name, set, &crates.map(|own| own.name).collect::<Vec<_>>(), &own_suites)
        }
    };
    let of = sub_project.map_or(String::new(), |name| format!(" for {name} alone"));
    println!("the cycle of {}{of}", describe(repo, &head));

    let versions = Versions::load(&repo.root)?;
    let lacking = generate::lacking(repo)?;
    let mut steps = Steps::start();
    if let Some(without) = lacking.says() {
        steps.go_without(without);
    }
    let mut probes = Vec::new();
    for check in checks {
        let own_suite = own_suites.iter().find(|suite| check.suite.as_ref() == Some(&suite.name));
        let without = own_suite.map(|suite| suite.without(&tree, &versions, set, &lacking));
        if let Some(why) = without.transpose()?.flatten() {
            // Nothing is known of this commit then, so the commit is not kept as one that passes.
            steps.go_without(why);
            continue;
        }
        let mut found = Vec::new();
        let mut left_out = 0;
        let ended = steps.step(&check.name, || match check.id.as_str() {
            "replay" => {
                let refused = replay::check(repo, &[], false)?;
                found = of_modules(&refused);
                left_out = refused.len() - found.len();
                Ok(Verdict::pass_if(refused.is_empty()))
            }
            _ if check.suite.is_some() => {
                let name = check.suite.as_deref().unwrap_or_default();
                let summary = match own_suite {
                    Some(own) => own.run(repo, set, Settings::own(repo, name, set))?,
                    None => suites::test262(repo, set, Settings::whole(repo, name, set)?)?,
                };
                found = of_reasons(name, set, &summary.reasons);
                left_out = summary.reasons.len() - found.len();
                Ok(Verdict::pass_if(summary.unexpected == 0))
            }
            id if id.starts_with("numbers-") => {
                let verdict = check.line.run(repo)?;
                found = of_calculations(set, &differential::differing(repo)?);
                Ok(verdict)
            }
            _ => check.line.run(repo),
        });
        let reference = format!("refs/cycle/{}", check.id);
        if ended == Ended::Passed {
            git(&["update-ref", &reference, &head])?;
            continue;
        }
        if found.is_empty() {
            found.push(Probe { what: check.name.clone(), line: check.line.clone(), ended });
        }
        let good = match &named {
            Some(commit) => Some(commit.clone()),
            None => ancestor(repo, &reference)?,
        };
        probes.push((check.name, good, found, left_out));
    }
    // What new programs find was there before, and says nothing about this commit: it is reported, and does not
    // make the cycle red.
    let mut found = Vec::new();
    if sub_project.is_none() {
        steps.step("differential node: new programs", || {
            found = differential::search(repo, set, false, SEARCH)?;
            Ok(Verdict::Pass)
        });
        steps.step("differential node --parse: new texts", || {
            found.extend(differential::search(repo, set, true, SEARCH)?);
            Ok(Verdict::Pass)
        });
        println!(
            "not in the cycle yet: the fastest stack of layers, for there is none above L0 (spec 004 FR8)"
        );
    }
    let is_asked = |of: &str| sub_project.is_none_or(|name| name == of);
    for comparison in own_comparisons::all(&tree)?.iter().filter(|own| is_asked(own.sub_project)) {
        if let Some(why) = comparison.without(&tree, &versions, set, &lacking)? {
            steps.go_without(why);
            continue;
        }
        steps.step(&format!("differential {}: new cases", comparison.name), || {
            found.extend(comparison.search(repo, set)?);
            Ok(Verdict::Pass)
        });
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
            "tried {} ({} of {newest}): {} good, {} bad, {} cannot be tried, in {:.0} s",
            describe(repo, hash),
            commit,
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
                Found::Between(good, bad) => format!(
                    "broken after {}, and at the latest by {}; the {} commits between cannot be tried: {LOGS} says why",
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

    /// spec 004 FR9, FR10: the cycle has everything a landing can ask for, every declaration checked from a text of it, and every
    /// suite with its larger budget, and each of its command lines is one that exists.
    #[test]
    fn the_cycle_has_every_check() {
        let checks = checks("latest", &[], &deps::apart().collect::<Vec<_>>());
        let ids: BTreeSet<&str> = checks.iter().map(|check| check.id.as_str()).collect();
        assert_eq!(ids.len(), checks.len(), "two checks share a reference");
        for id in crate::gates::landing_checks().chain(["inputs-latest", "replay-text", "compare-builds"]) {
            assert!(ids.contains(id), "the cycle has no {id}");
        }
        // And everything that it does with all libraries, with those that no build of everything has.
        for library in deps::apart() {
            for id in ["build", "stock", "axioms", "replay", "compare-builds"] {
                let check = checks.iter().find(|check| check.id == format!("{library}-{id}")).unwrap();
                let Line::Xtask(words) = &check.line else { panic!("{:?}", check.line) };
                assert_eq!(words.last().unwrap(), library);
            }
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

    /// spec 060 FR3: the cycle of a sub-project has what the whole cycle has, but for what is about the others:
    /// its own crates and libraries, and none of JavaScript's suites.
    #[test]
    fn the_cycle_of_a_sub_project_is_its_own() {
        let own = own_suites::tests::suites(&[("codecs", "a"), ("net", "b"), ("net", "c")]);
        let whole = checks("latest", &own, &[]);
        for (name, libraries) in layout::SUB_PROJECTS {
            let packages = ["tables", "vectors"].map(str::to_string);
            let all = checks_of(name, "latest", &packages, &own).into_iter();
            let (of_suites, checks): (Vec<Check>, Vec<Check>) = all.partition(|check| check.suite.is_some());
            let of_suites: Vec<&str> = of_suites.iter().map(|check| check.id.as_str()).collect();
            assert!(of_suites.iter().all(|id| whole.iter().any(|check| check.id == *id)), "{of_suites:?}");
            match *name {
                "codecs" => assert_eq!(of_suites, ["codecs-a-latest"]),
                "net" => assert_eq!(of_suites, ["net-b-latest", "net-c-latest"]),
                _ => assert!(of_suites.is_empty()),
            }
            let id = |check: &Check| check.id.strip_prefix(&format!("{name}-")).unwrap().to_string();
            let ids: BTreeSet<String> = checks.iter().map(id).collect();
            let missing =
                whole.iter().filter(|check| !check.name.contains('/')).map(|check| check.id.as_str());
            let missing: Vec<&str> = missing.filter(|id| !ids.contains(*id)).collect();
            // The whole cycle holds its modules to every suite, counts every text once, and looks for the words of all of them: a
            // sub-project has no texts of its own to count apart.
            let others = [
                "words",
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
                assert_eq!(has("tests") || has("clippy"), has("tables") && has("vectors"), "{words:?}");
            }
            assert!(checks_of(name, "latest", &[], &[]).iter().all(|check| !check.name.contains("clippy")));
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
        let mut probes = of_reasons("test262", "latest", &reasons);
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
        assert_eq!(of_reasons("test262", "latest", &many).len(), PROBES);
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
