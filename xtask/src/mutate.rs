//! `cargo xtask mutate <entry>`: every single change of a text's Lean, on the runs of its suites that come to it (spec 004 FR13, spec 006 FR16). One that nothing notices says that a test is missing, or that nobody reads the sentence that this
//! Lean is for.
//!
//! It copies the Lean of an entry of `xtask/measures.toml` and all that this imports to `target/mutate/<entry>/`, where `lean/Mutate.lean` has put every change in at once and `LEAN_WEB_MUTATION` chooses one while the program runs. One build has
//! all of them, so that a change costs the runs that it is asked and nothing else. A place whose copy doesn't type goes back to how it is written, and is a change that nobody can make: it is counted apart. What is generated from a text has no
//! places: a change there is one of the generator's, and `gen --check` holds that to the text.
//!
//! The report of each change is `target/mutate/<entry>/report.jsonl`, and the record that `next` and `coverage` go by is `tests/measured/<entry>/mutations.toml` (`measures.rs`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;
use conformance::mutations::{Asks, Kept, Kind, Mutation, Noticed, OfAComparison, Tried};
use conformance::{Limits, Program};
use processors::in_parallel;
use serde::{Deserialize, Serialize};
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::coverage::Texts;
use crate::lanes::Lanes;
use crate::measures::{self, Measure, Measures, Mutated};
use crate::modules::{self, Module};
use crate::mutated::{CHOOSE, Failed, Found, Left, file_of};
use crate::own_comparisons::{self, OwnComparison};
use crate::own_suites::{self, OwnSuite};
use crate::repo::Repo;
use crate::room::{self, Needs};
use crate::same::{self, Same, Stands};
use crate::stock::Toolchain;
use crate::tree::Tree;
use crate::{callers, deps, generate, keep, lake, layout, lean, mutate_tests, mutated, processes, suites};

/// Where the copies are, each with its build.
const COPIES: &str = "target/mutate";

/// What Lean takes for a module at most (spec 003 FR17).
const OF_A_MODULE: Needs = Needs { megabytes: 4_096, of_each: 0 };

/// How the project's modules are read (`lakefile.toml`).
const LEAN_OPTIONS: [&str; 2] = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"];

/// How often a build may stop at places that don't type before that is no news any more: what is behind an error Lean doesn't look at, so that some come up one after the other.
const ROUNDS: usize = 40;

/// How many runs a change is asked at most, those that take least.
const MOST: usize = 100;

/// What `--suite` calls the library's own tests.
const ITS_TESTS: &str = "tests";

/// How many changes that nothing has noticed are shown.
const SHOWN: usize = 40;

/// How long each comparison runs for its cases, from which seed, and how many of these are kept.
const SECONDS: &str = "20";
const SEED: &str = "1";
const CASES: usize = 10_000;

/// What such a process takes most of the time, in MiB: how many there are at once goes by it.
const OF_ONE: u64 = 1_024;

/// What our program may take for such a case without a change.
const OF_A_CASE: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };

/// A line of the report.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Reported {
    #[serde(flatten)]
    own: Mutation,
    /// Which units name the declaration in a mark or a comment.
    units: Vec<String>,
    /// How many runs come to it, of all suites, and how many of these were asked.
    reach: usize,
    asked: usize,
    /// The suite that noticed it first, and the run there.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    noticed: Option<(String, Noticed)>,
    /// What is said of one that nothing notices.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    said: Option<Said>,
}

pub fn mutate(repo: &Repo, args: &Args) -> Result<Verdict> {
    let measures = Measures::of(&Tree::load(repo)?)?.with_context(|| format!("no {}", measures::FILE))?;
    let [entry] = &args.positional[..] else { bail!("which entry of {}?", measures::FILE) };
    let measure = measures.get_entry(entry)?;
    if args.flag("show") || args.value("sign").is_some() {
        return read_lines(repo, args, &measures, entry, measure);
    }
    let most = args.value("most").map_or(Ok(MOST), str::parse).context("`--most` is a number of runs")?;
    generate::write_silently(repo)?;
    // The tests of the library alone take seconds, and have the places that all runners come to.
    let is_of_tests = args.value("suite") == Some(ITS_TESTS);
    let only = args.value("suite").filter(|_| !is_of_tests);
    let mut suites = suites_of(repo, measure, only)?;
    let (mut comparisons, is_without) = comparisons_of(repo, measure, only.is_some())?;
    ensure!(
        !suites.is_empty() || !comparisons.is_empty(),
        "{entry} has no suite and no comparison of a crate, and only these can be asked yet"
    );
    let runners = suites.iter().map(|(suite, _)| suite.runner());
    let runners = runners.chain(comparisons.iter().map(OwnComparison::runner)).map(str::to_string);
    let runners: BTreeSet<String> = runners.collect();
    if is_of_tests {
        (suites, comparisons) = (Vec::new(), Vec::new());
    }
    let copy = Copy::of(repo, entry, measure, &runners)?;
    let started = Instant::now();
    let (mut found, places) = copy.build()?;
    let is_all = args.value("suite").is_none() && args.value("most").is_none() && !is_without;
    if is_all && !found.of_theorems.is_empty() {
        // A program of another part of the project can run one of them, which these modules don't say.
        let asked = callers::asked(repo)?;
        found.of_theorems.retain(|name| !asked.contains(name));
    }
    let broken = places.iter().filter(|own| own.broken.is_some()).count();
    println!(
        "{entry}: {} single changes in {} definitions, {} of them no program; built in {:.0} s",
        grouped(places.len()),
        grouped(places.iter().map(|own| &own.declaration).collect::<BTreeSet<_>>().len()),
        grouped(broken),
        started.elapsed().as_secs_f64()
    );
    let units = units_by_lean(repo)?;
    let units = |own: &Mutation| units.get(&own.declaration).cloned().unwrap_or_default();
    let mut report: Vec<Reported> = places
        .into_iter()
        .map(|own| Reported { units: units(&own), own, reach: 0, asked: 0, noticed: None, said: None })
        .collect();
    let mut unlike = Vec::new();
    // What another one has noticed is asked no more.
    let left = |report: &[Reported]| -> Vec<Mutation> {
        report.iter().filter(|own| own.noticed.is_none()).map(|own| own.own.clone()).collect()
    };
    let mut take = |report: &mut Vec<Reported>, name: &str, what: &str, tried: Tried, started: Instant| {
        let Tried { runs, passing, unlike: others, fates } = tried;
        println!(
            "  {name}: {} of {} {what}, and notice {} more, in {:.0} s",
            grouped(passing),
            grouped(runs),
            grouped(fates.iter().filter(|fate| fate.noticed.is_some()).count()),
            started.elapsed().as_secs_f64()
        );
        unlike.extend(others.into_iter().map(|own| (name.to_string(), own)));
        let by_number: BTreeMap<u32, usize> =
            report.iter().enumerate().map(|(i, own)| (own.own.number, i)).collect();
        for fate in fates {
            let own = &mut report[by_number[&fate.number]];
            own.reach += fate.reach;
            own.asked += fate.asked;
            own.noticed = fate.noticed.map(|by| (name.to_string(), by));
        }
    };
    // The tests of the library first: each is one question, and what they notice is asked of nothing else.
    let tests = copy.tests()?;
    if !tests.is_empty() {
        let started = Instant::now();
        let runner = Program { path: copy.program(mutate_tests::PROGRAM), args: Vec::new() };
        let jobs = usize::try_from(suites::default_jobs().min(processes::jobs(OF_ONE)))?;
        let asks = Asks { runner: &runner, limits: OF_A_CASE, jobs, most };
        let name = format!("{entry}, its tests");
        let tried = OfAComparison { name: &name, cases: &tests }.try_all(&asks, &left(&report))?;
        take(&mut report, &name, "tests hold", tried, started);
    }
    for (suite, slices) in &suites {
        let started = Instant::now();
        let program = copy.program(suite.runner());
        let tried = suite.try_mutations(repo, DEFAULT_SET, &program, slices, &left(&report), most)?;
        take(&mut report, &suite.name, "runs pass", tried, started);
    }
    for comparison in &comparisons {
        let started = Instant::now();
        let cases = copy.cases(comparison)?;
        let runner = Program { path: copy.program(comparison.runner()), args: Vec::new() };
        let jobs = usize::try_from(suites::default_jobs().min(processes::jobs(OF_ONE)))?;
        let asks = Asks { runner: &runner, limits: OF_A_CASE, jobs, most };
        // A suite can have the same name.
        let name = format!("{}, compared", comparison.name);
        let tried = OfAComparison { name: &name, cases: &cases }.try_all(&asks, &left(&report))?;
        take(&mut report, &name, "cases have the same answer", tried, started);
    }
    let lanes = measures.lanes_of(entry, &Lanes::of(repo)?, &Texts::of(repo)?);
    let mut same = Same::of(repo, entry)?;
    let definitions = found.definitions();
    for own in report.iter_mut().filter(|own| own.own.broken.is_none() && own.noticed.is_none()) {
        own.said = match same.stands(&own.own, &definitions, &lanes) {
            Stands::Same => Some(Said::Same),
            Stands::Waits => Some(Said::Waits),
            // A run that comes to it says that something does run it, whatever this has made of its callers.
            Stands::Open if own.reach == 0 && found.of_theorems.contains(&own.own.declaration) => {
                Some(Said::OfTheorems)
            }
            Stands::Open => None,
        };
    }
    let write = |name: &str, text: String| -> Result<PathBuf> {
        let path = copy.root.join(name);
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
        Ok(path)
    };
    let lines: Vec<String> = report.iter().map(serde_json::to_string).collect::<Result<_, _>>()?;
    let path = write("report.jsonl", lines.join("\n") + "\n")?;
    let open = report.iter().filter(|own| own.is_open() && own.said.is_none());
    let lines = open.map(|own| same::Line::of(&own.own).show(&own.own.name()));
    let lines = write("open.toml", lines.collect::<Result<String>>()?)?;
    print!("{}", shown(&report, args.flag("all")));
    println!(
        "every change: {}\nwhat is open, as lines without their reasons: {}",
        path.display(),
        lines.display()
    );
    for (suite, own) in &unlike {
        println!(
            "NOT AS IN THE PROJECT, without any change: {suite} {}: {}. What the copy does so, another compiler can do too: some definition goes by what the compiler does",
            own.run, own.why
        );
    }
    let noticed: BTreeMap<String, String> = report
        .iter()
        .filter_map(|own| {
            own.noticed.as_ref().map(|(suite, by)| (own.own.name(), format!("{} of {suite}", by.run)))
        })
        .collect();
    let wrong = same.wrong(&same::by_name(report.iter().map(|own| &own.own)), &noticed);
    for (name, why) in &wrong {
        let goes = if is_all { ", so that the line goes" } else { "" };
        println!("{}: {name}: {why}{goes}", same::file(entry));
    }
    if is_all && !wrong.is_empty() {
        same.forget(&wrong);
        same.write(repo, entry)?;
    }
    let open = report.iter().filter(|own| own.is_open()).count();
    if is_all && unlike.is_empty() {
        let record = record(repo, entry, measure, &report)?;
        println!("{}", measures::write_mutated(repo, entry, &record)?);
    } else if is_all {
        println!("no record, for the copy is another program than the project's");
    }
    Ok(Verdict::pass_if(open == 0 && unlike.is_empty()))
}

impl Reported {
    /// Whether it is a change that nothing notices, and of which nobody has signed why.
    fn is_open(&self) -> bool {
        self.own.broken.is_none()
            && self.noticed.is_none()
            && !matches!(self.said, Some(Said::Same | Said::OfTheorems))
    }
}

/// What is said of a change that nothing notices.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Said {
    /// A second agent has signed that nobody can tell it from the original (`same.rs`).
    Same,
    /// It has a line about that, which waits for a second agent.
    Waits,
    /// Only theorems use the definition, so that no run comes to it.
    OfTheorems,
}

/// `--show`: the lines about what nobody can tell from the original that wait for a second agent, each with the Lean that it rests on. `--sign <lane>`: sign them, and say so in the record.
fn read_lines(
    repo: &Repo,
    args: &Args,
    measures: &Measures,
    entry: &str,
    measure: &Measure,
) -> Result<Verdict> {
    generate::write_silently(repo)?;
    let all = Lanes::of(repo)?;
    let lanes = measures.lanes_of(entry, &all, &Texts::of(repo)?);
    let mut same = Same::of(repo, entry)?;
    let runners = suites_of(repo, measure, None)?.into_iter().map(|(suite, _)| suite.runner().to_string());
    let (comparisons, _) = comparisons_of(repo, measure, false)?;
    let runners = runners.chain(comparisons.iter().map(|own| own.runner().to_string())).collect();
    let copy = Copy::of(repo, entry, measure, &runners)?;
    let found = copy.found_as_built(&Toolchain::pinned(repo)?)?;
    let definitions = found.definitions();
    let there = same::by_name(&found.mutations(&Left::default()));
    let waits = |same: &Same, name: &str| {
        there.get(name).is_some_and(|own| same.stands(own, &definitions, &lanes) == Stands::Waits)
    };
    if let Some(by) = args.value("sign") {
        ensure!(by == COORDINATOR || all.names().contains(by), "no lane is called `{by}`");
        let signed = same.sign(by, &lanes, args.values("but"), &there, &definitions)?;
        same.write(repo, entry)?;
        let left = same.lines().filter(|(name, _)| waits(&same, name)).count();
        println!("{}: {} lines signed by {by}, {} wait", same::file(entry), grouped(signed), grouped(left));
        return sign_in_record(repo, entry, measure, (same.lines().count() - left, left));
    }
    let wrong = same.wrong(&there, &BTreeMap::new());
    wrong.iter().for_each(|(name, why)| println!("{name}: {why}"));
    let mut shown: BTreeSet<String> = BTreeSet::new();
    let waiting: Vec<_> = same.lines().filter(|(name, _)| waits(&same, name)).collect();
    for (name, line) in &waiting {
        let own = &there[*name];
        for (name, text) in same::rests_on(&own.declaration, line, &definitions) {
            if shown.insert(name.to_string()) {
                println!("\n{}\n", text.trim());
            }
        }
        println!("{name}, {}: `{}` as `{}`\n    {}", own.place, line.was, line.now, line.why);
    }
    println!("\n{entry}: {} lines wait for a second agent", grouped(waiting.len()));
    Ok(Verdict::pass_if(wrong.is_empty()))
}

/// Who reads for every lane, and is none of those that write texts.
const COORDINATOR: &str = "coordinator";

/// Say in the record of an entry how many of its lines are signed now, and how many wait. It has to be about this Lean and these lines, for nothing is asked again here.
fn sign_in_record(
    repo: &Repo,
    entry: &str,
    measure: &Measure,
    (same, waits): (usize, usize),
) -> Result<Verdict> {
    let mut record = match measures::mutated_of(repo, entry)? {
        Some(own)
            if own.lean == measures::number_of(repo, measure)? && own.same + own.waits == same + waits =>
        {
            own
        }
        _ => {
            println!(
                "no record is about this Lean with these lines: `cargo xtask mutate {entry}` writes one"
            );
            return Ok(Verdict::Pass);
        }
    };
    (record.same, record.waits) = (same, waits);
    println!("{}", measures::write_mutated(repo, entry, &record)?);
    Ok(Verdict::Pass)
}

/// The suites of an entry that a crate has, each with the slices of it that are this entry's, or the one that is asked for.
fn suites_of(repo: &Repo, measure: &Measure, only: Option<&str>) -> Result<Vec<(OwnSuite, Vec<String>)>> {
    let all = own_suites::all(&Tree::load(repo)?)?;
    let mut found = Vec::new();
    for (name, _) in measure.suites.named().filter(|(name, _)| only.is_none_or(|only| only == *name)) {
        let Some(suite) = all.iter().find(|suite| conformance::is_in(name, &suite.name)) else {
            println!(
                "  without {name}: no crate has it, or it is the main project's, whose programs are data"
            );
            continue;
        };
        let slice =
            name.strip_prefix(&suite.name).map(|rest| rest.trim_start_matches('/')).unwrap_or_default();
        found.push((suite.clone(), if slice.is_empty() { vec![] } else { vec![slice.to_string()] }));
    }
    ensure!(only.is_none() || !found.is_empty(), "the entry has no suite {}", only.unwrap_or_default());
    Ok(found)
}

/// The comparisons of an entry that a crate has, none when only a suite is asked for; and whether one cannot run here, so that this is not all.
fn comparisons_of(repo: &Repo, measure: &Measure, is_part: bool) -> Result<(Vec<OwnComparison>, bool)> {
    if is_part {
        return Ok((Vec::new(), false));
    }
    let tree = Tree::load(repo)?;
    let (versions, lacking) = (Versions::load(&repo.root)?, generate::lacking(repo)?);
    let all = own_comparisons::all(&tree)?;
    let (mut found, mut is_without) = (Vec::new(), false);
    for (name, _) in measure.comparisons.named() {
        let Some(own) = all.iter().find(|own| own.name == *name) else {
            println!(
                "  without {name}: no crate has it, or it is the main project's, whose programs are data"
            );
            continue;
        };
        match own.without(&tree, &versions, DEFAULT_SET, &lacking)? {
            Some(why) => {
                println!("  {why}");
                is_without = true;
            }
            None => found.push(own.clone()),
        }
    }
    Ok((found, is_without))
}

/// The units whose marks name a declaration, by its name: a sentence of these says what the declaration does, and is where to look when nothing notices a change of it. What only a comment accounts for stands above the declaration itself.
fn units_by_lean(repo: &Repo) -> Result<BTreeMap<String, Vec<String>>> {
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (path, text) in &Tree::load(repo)?.files {
        let inside: Vec<&str> = layout::part(path).1.split('/').collect();
        let ["spec-data", of, _, "marks.txt"] = inside[..] else { continue };
        for line in text.lines().filter(|line| !line.starts_with(['#', ' '])) {
            let Some((unit, mark)) = line.split_once(' ') else { continue };
            // ISO 32000-2's have a number for the words of a sentence in front.
            let is_number = |word: &str| word.len() == 8 && word.bytes().all(|byte| byte.is_ascii_hexdigit());
            let mark = mark.split_once(' ').filter(|(first, _)| is_number(first)).map_or(mark, |own| own.1);
            for mark in units::marks::marks(mark).unwrap_or_default() {
                let units::marks::Mark::Lean(names) = mark else { continue };
                names
                    .into_iter()
                    .for_each(|name| found.entry(name).or_default().push(format!("{of}:{unit}")));
            }
        }
    }
    Ok(found)
}

/// The Lean of an entry with all of its changes, in a place of its own.
struct Copy<'a> {
    repo: &'a Repo,
    root: PathBuf,
    /// What is copied: the modules of the entry, all that they and the runners import, and none of a test.
    modules: Vec<&'a Module>,
    /// Those that have places.
    changed: BTreeSet<&'a str>,
    /// Those that are about these, whose proofs are about what has changed.
    about: BTreeSet<&'a str>,
    runners: Vec<String>,
}

/// The modules are the program's for as long as it runs.
fn all_modules(repo: &Repo) -> Result<&'static [Module]> {
    Ok(Box::leak(modules::load(repo)?.into_boxed_slice()))
}

impl<'a> Copy<'a> {
    fn of(repo: &'a Repo, entry: &str, measure: &Measure, runners: &BTreeSet<String>) -> Result<Copy<'a>> {
        let all = all_modules(repo)?;
        let by_name: BTreeMap<&str, &Module> =
            all.iter().map(|module| (module.name.as_str(), module)).collect();
        let mut open: Vec<&str> = Vec::new();
        let tree = Tree::load(repo)?;
        for runner in runners {
            let root =
                own_suites::root(&tree, runner)?.with_context(|| format!("no executable `{runner}`"))?;
            open.push(by_name.get(root.as_str()).with_context(|| format!("no module {root}"))?.name.as_str());
        }
        // And the tests of its Lean, which `lean-web-tests` asks (`mutate_tests`).
        for module in all {
            let is_of = measure.lean.iter().any(|start| measures::is_within(&module.name, start));
            if is_of && mutate_tests::is_tests(module) {
                open.push(module.name.as_str());
            }
        }
        let is_own = |module: &Module| {
            measure.lean.iter().any(|start| measures::is_within(&module.name, start))
                && !generate::is_generated(&module.path)
                && !deps::is_test(&module.name)
                && !deps::is_of_a_program(&module.name)
        };
        // What a runner comes to is all that runs: Lean that no program has can be noticed by none, and `callers` finds it.
        let mut here: BTreeSet<&str> = BTreeSet::new();
        while let Some(name) = open.pop() {
            let Some(module) = by_name.get(name).filter(|module| here.insert(module.name.as_str())) else {
                continue;
            };
            let imports = lean::header(&module.text).imports.into_iter();
            open.extend(
                imports.filter_map(|import| by_name.get(import.module.as_str()).map(|own| own.name.as_str())),
            );
        }
        let modules: Vec<&Module> = here.iter().map(|name| by_name[name]).collect();
        let changed: BTreeSet<&str> =
            modules.iter().filter(|module| is_own(module)).map(|module| module.name.as_str()).collect();
        ensure!(!changed.is_empty(), "nothing that the runners of {entry} run is its Lean");
        let sources: Vec<&str> = changed.iter().copied().collect();
        let owned: Vec<Module> = modules.iter().map(|module| (*module).clone()).collect();
        let reached = modules::reached(&owned, &sources);
        let about =
            here.iter().copied().filter(|name| reached.contains(name) && !changed.contains(name)).collect();
        let runners = runners.iter().cloned().collect();
        Ok(Copy { repo, root: repo.path(COPIES).join(entry), modules, changed, about, runners })
    }

    fn program(&self, runner: &str) -> PathBuf {
        self.root.join(lake::BUILD).join("bin").join(runner)
    }

    /// Run a comparison for its cases: what it asks the project's own program, and what that says. They are kept beside the copy, for whoever looks at one again.
    fn cases(&self, comparison: &OwnComparison) -> Result<Vec<Kept>> {
        let place = self.root.join("cases").join(&comparison.name);
        let options = ["--seed", SEED, "--seconds", SECONDS];
        // Whether both sides are the same is not what this is about.
        comparison.keep(self.repo, DEFAULT_SET, &options, &place)?;
        let cases = keep::read(&place, CASES)?;
        ensure!(!cases.is_empty(), "{} has asked nothing of {}", comparison.name, comparison.runner());
        std::fs::remove_dir_all(&place).with_context(|| format!("removing {}", place.display()))?;
        let lines = cases.iter().enumerate().map(|(i, own)| {
            let words = serde_json::json!({ "case": i + 1, "asked": own.asked, "said": own.said });
            format!("{words}\n")
        });
        let file = place.with_extension("jsonl");
        std::fs::write(&file, lines.collect::<String>())
            .with_context(|| format!("writing {}", file.display()))?;
        Ok(cases)
    }

    /// Build `lean-web-tests` on the copy that is built, with every test of its modules whose Lean builds there, and give them as questions with the answers
    /// that the copy gives without a change: those that hold. One whose line has an error is left out, and the rest built again.
    fn tests(&self) -> Result<Vec<Kept>> {
        let toolchain = Toolchain::pinned(self.repo)?;
        let tests: Vec<String> = self
            .modules
            .iter()
            .filter(|own| mutate_tests::is_tests(own))
            .map(|own| format!("+{}", own.name))
            .collect();
        if tests.is_empty() {
            return Ok(Vec::new());
        }
        let failed = self.lake(&toolchain, &tests)?;
        ensure!(failed.is_empty(), "the tests of the copy do not build: {}", failed.join(", "));
        let copies = self.root.join(lake::BUILD).join(lake::MODULES);
        let mut left_out = BTreeSet::new();
        for _ in 0..ROUNDS {
            let (lean, names) = mutate_tests::program_module(&self.modules, &left_out);
            let errors = self.check(&toolchain, mutate_tests::ROOT, &lean, &copies)?;
            if errors.is_empty() {
                self.write(&file_of(mutate_tests::ROOT), &lean)?;
                self.write(mutate_tests::NAMES, &(names.join("\n") + "\n"))?;
                let failed = self.lake(&toolchain, &[mutate_tests::PROGRAM.to_string()])?;
                ensure!(failed.is_empty(), "{} does not build: {}", mutate_tests::PROGRAM, failed.join(", "));
                return self.holding(&names);
            }
            let lines: Vec<&str> = lean.lines().collect();
            for error in &errors {
                let line = lines.get(error.line.saturating_sub(1)).copied().unwrap_or_default();
                let name = line
                    .trim()
                    .strip_prefix("| \"")
                    .and_then(|rest| rest.split_once('"'))
                    .map(|(name, _)| name.to_string());
                let name =
                    name.with_context(|| format!("{}:{}: {}", mutate_tests::ROOT, error.line, error.what))?;
                left_out.insert(name);
            }
        }
        bail!("{} does not build after {ROUNDS} rounds", mutate_tests::PROGRAM)
    }

    /// The tests that hold without a change, as questions with their answers.
    fn holding(&self, names: &[String]) -> Result<Vec<Kept>> {
        let asked: Vec<String> =
            names.iter().map(|name| serde_json::json!({ "test": name }).to_string()).collect();
        let said = processes::answer(
            &mut std::process::Command::new(self.program(mutate_tests::PROGRAM)),
            &(asked.join("\n") + "\n"),
        )?;
        let said: Vec<&str> = said.lines().collect();
        ensure!(
            said.len() == asked.len(),
            "{} answers {} of {} questions",
            mutate_tests::PROGRAM,
            said.len(),
            asked.len()
        );
        let holds = "{\"holds\": true}";
        // A test that the program doesn't know, or that doesn't hold without a change, is something wrong with the program: each is one of the library's.
        let wrong: Vec<&str> = said
            .iter()
            .zip(names)
            .filter(|(said, _)| **said != holds)
            .map(|(_, name)| name.as_str())
            .collect();
        ensure!(
            wrong.is_empty(),
            "{} says that these don't hold without a change: {}",
            mutate_tests::PROGRAM,
            wrong.join(", ")
        );
        Ok(asked.into_iter().zip(said).map(|(asked, said)| Kept { asked, said: said.to_string() }).collect())
    }

    fn write(&self, path: &str, text: &str) -> Result<()> {
        let path = self.root.join(path);
        // What stays the same is built no more.
        if std::fs::read_to_string(&path).is_ok_and(|before| before == text) {
            return Ok(());
        }
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))
    }

    /// What the modules have, which are built first: the runners, and the tests, which no runner has. What is asked of a module below reads it as it is built here.
    fn found_as_built(&self, toolchain: &Toolchain) -> Result<Found> {
        let tests = self.modules.iter().filter(|own| mutate_tests::is_tests(own));
        let built: Vec<String> =
            self.runners.iter().cloned().chain(tests.map(|own| format!("+{}", own.name))).collect();
        let built: Vec<&str> = built.iter().map(String::as_str).collect();
        ensure!(lake::lake(self.repo, &["--quiet"], &built)? == Verdict::Pass, "the project does not build");
        self.found(toolchain)
    }

    /// Write the copies and build them, and leave the places as they are written that don't type, until it builds. Gives what the modules have, and every change, with why those are none.
    fn build(&self) -> Result<(Found, Vec<Mutation>)> {
        self.write("lakefile.toml", &self.lakefile()?)?;
        self.write("lake-manifest.json", MANIFEST)?;
        self.write("lean-toolchain", &std::fs::read_to_string(self.repo.path("lean-toolchain"))?)?;
        self.write("Mutate/Choose.lean", CHOOSE)?;
        let mut here = BTreeSet::from(["Mutate/Choose.lean".to_string(), file_of(mutate_tests::ROOT)]);
        for module in &self.modules {
            here.insert(file_of(&module.name));
            if !self.changed.contains(module.name.as_str()) && !self.about.contains(module.name.as_str()) {
                self.write(&file_of(&module.name), &module.text)?;
            }
        }
        self.leave_only(&here)?;
        let toolchain = Toolchain::pinned(self.repo)?;
        let found = self.found_as_built(&toolchain)?;
        ensure!(
            self.lake(&toolchain, &["+Mutate.Choose".to_string()])?.is_empty(),
            "{CHOOSE} does not build"
        );
        // Each module by itself, on the project's own: all at once.
        let own = self.repo.path(lake::BUILD).join(lake::MODULES);
        let names: Vec<&String> = found.modules.keys().collect();
        let alone = in_parallel(&names, |name| self.alone(&toolchain, &found, name, &own));
        let mut left = Left::default();
        for own in alone {
            left.join(own?);
        }
        // And all together, where a type can depend on what another module defines.
        for _ in 0..ROUNDS {
            for name in found.modules.keys() {
                self.write(&file_of(name), &found.copy(name, &left)?)?;
            }
            let failed = self.lake(&toolchain, &self.runners)?;
            let Some(name) = failed.first() else {
                let all = found.mutations(&left);
                return Ok((found, all));
            };
            let copies = self.root.join(lake::BUILD).join(lake::MODULES);
            let errors = self.check(&toolchain, name, &found.copy(name, &left)?, &copies)?;
            // There is one copy, so one is asked at a time.
            let one = Mutex::new(());
            let builds = |own: &Left, declarations: &[String]| -> Result<bool> {
                let _one = one.lock().unwrap_or_else(PoisonError::into_inner);
                for name in found.modules.keys() {
                    self.write(&file_of(name), &found.copy(name, own)?)?;
                }
                // What is in front of the module has to build with these.
                if !self.lake(&toolchain, &[format!("+{name}:deps")])?.is_empty() {
                    return Ok(false);
                }
                let errors = self.check(&toolchain, name, &found.copy(name, own)?, &copies)?;
                Ok(!found.to_blame(name, own, &errors)?.near.iter().any(|(own, _)| own == declarations))
            };
            blame(&found, name, &mut left, &errors, &|_| true, &builds)?;
        }
        bail!("the copy does not build after {ROUNDS} rounds: {}", self.root.display())
    }

    /// What has to stay as it is written so that the copy of a module is Lean, on the project's own modules.
    fn alone(&self, toolchain: &Toolchain, found: &Found, name: &str, modules: &Path) -> Result<Left> {
        let mut left = Left::default();
        for _ in 0..ROUNDS {
            let errors = self.check(toolchain, name, &found.copy(name, &left)?, modules)?;
            if errors.is_empty() {
                return Ok(left);
            }
            let builds = |own: &Left, declarations: &[String]| -> Result<bool> {
                let errors = self.check(toolchain, name, &found.copy(name, own)?, modules)?;
                Ok(!found.to_blame(name, own, &errors)?.near.iter().any(|(own, _)| own == declarations))
            };
            // What it imports has no changes here.
            let own: BTreeSet<u32> = found.modules[name].places.iter().map(|own| own.number).collect();
            blame(found, name, &mut left, &errors, &|number| own.contains(&number), &builds)?;
        }
        bail!("the copy of {name} does not build after {ROUNDS} rounds")
    }

    /// What Lean says is wrong with a text, on the modules of a directory and on what these ask.
    fn check(&self, toolchain: &Toolchain, name: &str, text: &str, modules: &Path) -> Result<Vec<Failed>> {
        // Many are asked at the same time, some of them about one module.
        static ASKED: AtomicUsize = AtomicUsize::new(0);
        let place = self.root.join("alone").join(ASKED.fetch_add(1, Ordering::Relaxed).to_string());
        let file = place.join(file_of(name));
        std::fs::create_dir_all(file.parent().context("a file is in a directory")?)?;
        std::fs::write(&file, text).with_context(|| format!("writing {}", file.display()))?;
        let mut command = toolchain.on(self.repo, &toolchain.program("lean"), modules);
        let own = self.root.join(lake::BUILD).join(lake::MODULES);
        command.env("LEAN_PATH", std::env::join_paths([modules, &own])?);
        let output = room::output(command.arg("--json").args(LEAN_OPTIONS).arg(&file), OF_A_MODULE)?;
        std::fs::remove_dir_all(&place).with_context(|| format!("removing {}", place.display()))?;
        let errors = mutated::errors(&String::from_utf8_lossy(&output.stdout))?;
        ensure!(
            output.status.success() == errors.is_empty(),
            "{name}: lean ended with {} and says {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(errors)
    }

    /// Have Lake build these in the copy. Gives the modules that it can't build, the first ones by what they import first.
    fn lake(&self, toolchain: &Toolchain, targets: &[String]) -> Result<Vec<String>> {
        let mut command = toolchain.lake(self.repo, lake::threads());
        command.args(["build", "--quiet"]).args(targets).current_dir(&self.root);
        let output = command.output().context("starting lake")?;
        if output.status.success() {
            return Ok(Vec::new());
        }
        let said =
            [output.stdout, output.stderr].map(|own| String::from_utf8_lossy(&own).into_owned()).concat();
        let of = |line: &str| {
            let (file, _) = line.strip_prefix("error: ")?.split_once(".lean:")?;
            Some(file.replace('/', "."))
        };
        let failed: BTreeSet<String> = said.lines().filter_map(of).collect();
        ensure!(!failed.is_empty(), "the copy does not build:\n{said}");
        Ok(failed.into_iter().collect())
    }

    /// The files of modules that are no part of it any more would be built with it, or found by an import.
    fn leave_only(&self, here: &BTreeSet<String>) -> Result<()> {
        let mut open = vec![self.root.clone()];
        while let Some(directory) = open.pop() {
            for entry in
                std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
            {
                let path = entry?.path();
                let name = path.strip_prefix(&self.root)?.to_string_lossy().into_owned();
                if path.is_dir() {
                    if name != ".lake" {
                        open.push(path);
                    }
                } else if name.ends_with(".lean") && !here.contains(&name) {
                    std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
                }
            }
        }
        Ok(())
    }

    fn lakefile(&self) -> Result<String> {
        let mut out = String::from(
            "name = \"mutated\"\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n",
        );
        let libraries: BTreeSet<&str> =
            self.modules.iter().map(|module| module.library()).chain(["Mutate"]).collect();
        for library in libraries {
            let _ = write!(out, "\n[[lean_lib]]\nname = \"{library}\"\nglobs = [\"{library}.+\"]\n");
        }
        let tree = Tree::load(self.repo)?;
        for runner in &self.runners {
            let root =
                own_suites::root(&tree, runner)?.with_context(|| format!("no executable `{runner}`"))?;
            let _ = write!(out, "\n[[lean_exe]]\nname = \"{runner}\"\nroot = \"{root}\"\n");
        }
        if self.modules.iter().any(|own| mutate_tests::is_tests(own)) {
            let (name, root) = (mutate_tests::PROGRAM, mutate_tests::ROOT);
            let _ = write!(out, "\n[[lean_exe]]\nname = \"{name}\"\nroot = \"{root}\"\n");
        }
        Ok(out)
    }

    /// Where the places are.
    fn found(&self, toolchain: &Toolchain) -> Result<Found> {
        let (mut input, mut texts) = (String::new(), BTreeMap::new());
        for module in &self.modules {
            let name = module.name.as_str();
            let what = match (self.changed.contains(name), self.about.contains(name)) {
                (true, _) => "places",
                (_, true) if mutate_tests::is_tests(module) => "tests",
                (_, true) => "proofs",
                _ => continue,
            };
            let _ = writeln!(input, "{}\t{name}\t{what}", self.repo.path(&module.path).display());
            texts.insert(module.name.clone(), module.text.clone());
        }
        let own = self.repo.path(lake::BUILD).join(lake::MODULES);
        let mut command = toolchain.on(self.repo, &toolchain.program("lean"), &own);
        let said = processes::answer(command.arg("--run").arg(self.repo.path(mutated::PROGRAM)), &input)
            .context("finding the places")?;
        Found::read(&said, &texts)
    }
}

/// The declarations of a command that has an error at no place, the error, and the changes that can be to blame, the nearest first.
type Wrong<'a> = (&'a [String], &'a str, Vec<Vec<u32>>);

/// Whether the errors of some declarations are gone with this left.
type Builds<'a> = dyn Fn(&Left, &[String]) -> Result<bool> + Sync + 'a;

/// Leave what is to blame for these errors of a module: the places that they stand at, or else, for those that stand at none, as few as can be of those that it can come from, of which some can't be to blame.
fn blame(
    found: &Found,
    name: &str,
    left: &mut Left,
    errors: &[Failed],
    can_be: &dyn Fn(u32) -> bool,
    builds: &Builds<'_>,
) -> Result<()> {
    let blamed = found.to_blame(name, left, errors)?;
    if left.leave(&blamed) {
        return Ok(());
    }
    // Where a type has a value, it can matter that this is a function now. Then its places cost more, and nothing is lost.
    let near = blamed.near.iter().map(|(declarations, _)| (declarations, found.values(declarations, left)));
    let near: Vec<(&Vec<String>, BTreeSet<String>)> = near.filter(|(_, own)| !own.is_empty()).collect();
    let helps = in_parallel(&near, |(declarations, values)| {
        let mut all = left.clone();
        all.constants.extend(values.iter().cloned());
        builds(&all, declarations)
    });
    let mut is_better = false;
    for ((_, values), helps) in near.into_iter().zip(helps) {
        if helps? {
            left.constants.extend(values);
            is_better = true;
        }
    }
    if is_better {
        return Ok(());
    }
    let first =
        || errors.first().map_or(String::new(), |own| format!("{}:{}: {}", own.line, own.column, own.what));
    // What has the same suspects has the same cause most of the time, and is gone with the first one's.
    let mut apart: Vec<Wrong<'_>> = Vec::new();
    for (declarations, why) in &blamed.near {
        let mut levels = found.suspects(declarations, left);
        levels.iter_mut().for_each(|level| level.retain(|number| can_be(*number)));
        levels.retain(|level| !level.is_empty());
        let is_new = |own: &Vec<u32>| {
            apart.iter().all(|(_, _, other)| !other[0].iter().any(|number| own.contains(number)))
        };
        if levels.first().is_some_and(is_new) {
            apart.push((declarations, why, levels));
        }
    }
    ensure!(!apart.is_empty(), "the copy of {name}: {}", first());
    let culprits = in_parallel(&apart, |(declarations, why, levels)| {
        let with = |own: &[u32]| {
            let mut all = left.clone();
            all.places.extend(own.iter().map(|number| (*number, why.to_string())));
            builds(&all, declarations)
        };
        let culprits =
            mutated::culprits(levels, &with).with_context(|| format!("the copy of {name}: {why}"))?;
        Ok::<_, anyhow::Error>(
            culprits.into_iter().map(|number| (number, why.to_string())).collect::<Vec<_>>(),
        )
    });
    for own in culprits {
        left.places.extend(own?);
    }
    Ok(())
}

/// As Lake writes one for a project without packages.
const MANIFEST: &str = "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"mutated\",\n \"lakeDir\": \".lake\"}\n";

/// How many there are of each kind and what came of them, and those that nothing has noticed, by the definitions that have most of them.
fn shown(report: &[Reported], is_all: bool) -> String {
    let mut out = String::from(
        "\n| Kind | Changes | No program | Noticed | Nobody can tell them | Only theorems use them | Survive | No run comes to them |\n|---|---|---|---|---|---|---|---|\n",
    );
    let mut by: BTreeMap<Kind, [usize; 7]> = BTreeMap::new();
    let what = |own: &Reported| match own.said {
        _ if own.own.broken.is_some() => 1,
        _ if own.noticed.is_some() => 2,
        Some(Said::Same) => 3,
        Some(Said::OfTheorems) => 4,
        _ if own.reach > 0 => 5,
        _ => 6,
    };
    for own in report {
        let count = by.entry(own.own.kind).or_default();
        count[0] += 1;
        count[what(own)] += 1;
    }
    let mut all = [0; 7];
    for (kind, count) in &by {
        all.iter_mut().zip(count).for_each(|(all, own)| *all += own);
        let _ = writeln!(out, "| {} | {} |", kind.name(), count.map(grouped).join(" | "));
    }
    let _ = writeln!(out, "| **All** | {} |", all.map(grouped).join(" | "));
    let mut open: BTreeMap<&str, Vec<&Reported>> = BTreeMap::new();
    for own in report.iter().filter(|own| own.is_open()) {
        open.entry(&own.own.declaration).or_default().push(own);
    }
    let mut open: Vec<(&str, Vec<&Reported>)> = open.into_iter().collect();
    open.sort_by_key(|(name, own)| (std::cmp::Reverse(own.len()), *name));
    if !open.is_empty() {
        let _ = writeln!(out, "\nWhat nothing notices, by the definitions that have most of it:");
    }
    let mut of_theorems: BTreeMap<&str, usize> = BTreeMap::new();
    for own in report.iter().filter(|own| own.said == Some(Said::OfTheorems)) {
        *of_theorems.entry(&own.own.declaration).or_default() += 1;
    }
    let one_line = |text: &str| {
        let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
        if text.chars().count() > 90 {
            format!("{}…", text.chars().take(90).collect::<String>())
        } else {
            text
        }
    };
    for (name, own) in open.iter().take(if is_all { usize::MAX } else { SHOWN }) {
        let reached = own.iter().filter(|own| own.reach > 0).count();
        let of_units = match &own[0].units[..] {
            [] => String::new(),
            units => {
                let more =
                    if units.len() > 4 { format!(" and {} more", units.len() - 4) } else { String::new() };
                format!(", for {}{more}", units.iter().take(4).cloned().collect::<Vec<_>>().join(", "))
            }
        };
        let _ =
            writeln!(out, "- {name}: {}, {} of them reached{of_units}", grouped(own.len()), grouped(reached));
        for own in own.iter().take(if is_all { usize::MAX } else { 3 }) {
            let Mutation { place, was, now, .. } = &own.own;
            let mut how =
                if own.reach > 0 { format!("{} runs", grouped(own.asked)) } else { "no run".to_string() };
            if own.said == Some(Said::Waits) {
                how += ", and its line waits for a second agent";
            }
            let _ = writeln!(
                out,
                "    - {place}, {}: `{}` as `{}` ({how})",
                own.own.name(),
                one_line(was),
                one_line(now)
            );
        }
    }
    if !is_all && open.len() > SHOWN {
        let _ = writeln!(out, "- and {} definitions more: `--all` names them", grouped(open.len() - SHOWN));
    }
    if !of_theorems.is_empty() {
        let names = of_theorems.iter().map(|(name, count)| format!("{name} ({count})"));
        let names = names.collect::<Vec<_>>().join(", ");
        let _ = writeln!(out, "\nOnly theorems use these, so that no run comes to them: {names}");
    }
    out
}

/// What is written down of an entry.
fn record(repo: &Repo, entry: &str, measure: &Measure, report: &[Reported]) -> Result<Mutated> {
    let count = |is_so: &dyn Fn(&Reported) -> bool| report.iter().filter(|own| is_so(own)).count();
    let mut noticed: BTreeMap<String, usize> = BTreeMap::new();
    report
        .iter()
        .filter_map(|own| own.noticed.as_ref())
        .for_each(|(suite, _)| *noticed.entry(suite.clone()).or_default() += 1);
    let is_said = |said: Said| move |own: &Reported| own.said == Some(said);
    let is_open = |own: &Reported| own.own.broken.is_none() && own.noticed.is_none() && own.said.is_none();
    let versions = Versions::load(&repo.root)?;
    let _ = versions.set(DEFAULT_SET)?;
    Ok(Mutated {
        lean: measures::number_of(repo, measure)?,
        inputs: measures::inputs_that_are_read(&Tree::load(repo)?, measure)?,
        seed: format!("{SEED}, for the cases of the comparisons: every change was tried"),
        places: Kind::ALL
            .iter()
            .map(|kind| (kind.name().to_string(), count(&|own| own.own.kind == *kind)))
            .collect(),
        broken: count(&|own| own.own.broken.is_some()),
        noticed,
        same: count(&is_said(Said::Same)),
        waits: count(&is_said(Said::Waits)),
        of_theorems: count(&is_said(Said::OfTheorems)),
        not_reached: count(&|own| is_open(own) && own.reach == 0),
        survived: count(&|own| is_open(own) && own.reach > 0),
        time: measures::now().with_context(|| format!("the record of {entry}"))?,
    })
}

/// Where the list of the changes is that a suite is asked, and what it says of them.
pub fn files(repo: &Repo, suite: &str) -> (PathBuf, PathBuf) {
    let directory = repo.path(COPIES);
    let name = suite.replace('/', "-");
    (directory.join(format!("{name}.places.jsonl")), directory.join(format!("{name}.tried.json")))
}

/// Write the list for a suite.
pub fn write_places(path: &Path, places: &[Mutation]) -> Result<()> {
    std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
    let lines: Vec<String> = places.iter().map(serde_json::to_string).collect::<Result<_, _>>()?;
    std::fs::write(path, lines.join("\n") + "\n").with_context(|| format!("writing {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13, spec 006 FR16: what is noticed, survives, is reached by no run and is no program is counted for each kind, and together these are all; and what nothing notices is named with the units whose marks name the definition, but for what
    /// another lane has signed and what only theorems use.
    #[test]
    fn a_report_names_what_nothing_notices() {
        let own =
            |number: u32, declaration: &str, reach: usize, is_noticed: bool, broken: Option<&str>| Reported {
                own: Mutation {
                    number,
                    declaration: declaration.into(),
                    kind: if number == 1 { Kind::Step } else { Kind::Neighbor },
                    at: number,
                    was: "1".into(),
                    now: "2".into(),
                    place: "A.lean:3".into(),
                    texts: None,
                    broken: broken.map(str::to_string),
                },
                units: vec!["rfc1951:3.2.1/4".into()],
                reach,
                asked: reach,
                said: None,
                noticed: is_noticed.then(|| {
                    let by = Noticed {
                        run: "a".into(),
                        mode: conformance::Mode::Only,
                        status: conformance::Status::Fail,
                        why: "b".into(),
                    };
                    ("s/a".to_string(), by)
                }),
            };
        let said = |number: u32, declaration: &str, reach: usize, said: Said| Reported {
            said: Some(said),
            ..own(number, declaration, reach, false, None)
        };
        let report = [
            own(1, "A.f", 2, true, None),
            own(2, "A.f", 3, false, None),
            own(3, "A.g", 0, false, None),
            own(4, "A.g", 0, false, Some("it does not type")),
            said(5, "A.same", 4, Said::Same),
            said(6, "A.waits", 4, Said::Waits),
            said(7, "A.proved", 0, Said::OfTheorems),
        ];
        let out = shown(&report, false);
        assert!(
            out.contains("| step | 1 | 0 | 1 | 0 | 0 | 0 | 0 |\n| neighbor | 6 | 1 | 0 | 1 | 1 | 2 | 1 |\n| **All** | 7 | 1 | 1 | 1 | 1 | 2 | 1 |"),
            "{out}"
        );
        assert!(out.contains("(4 runs, and its line waits for a second agent)"), "{out}");
        assert!(
            !out.contains("A.same")
                && out.contains("\nOnly theorems use these, so that no run comes to them: A.proved (1)\n"),
            "{out}"
        );
        assert!(out.contains("- A.f: 1, 1 of them reached, for rfc1951:3.2.1/4\n    - A.lean:3, A.f neighbor/2: `1` as `2` (3 runs)"), "{out}");
        assert!(out.contains("- A.g: 1, 0 of them reached") && out.contains("(no run)"), "{out}");
    }
}
