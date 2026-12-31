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
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;
use conformance::mutations::{Asks, Kept, Kind, Mutation, Noticed, OfAComparison, Tried};
use conformance::{Limits, Program};
use serde::{Deserialize, Serialize};
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::measures::{self, Measure, Measures, Mutated};
use crate::modules::{self, Module};
use crate::own_comparisons::{self, OwnComparison};
use crate::own_suites::{self, OwnSuite};
use crate::repo::Repo;
use crate::stock::Toolchain;
use crate::tree::Tree;
use crate::{deps, generate, keep, lake, layout, lean, processes, suites};

/// Where the copies are, each with its build.
const COPIES: &str = "target/mutate";

/// The program that finds the places and writes the copies, and what these ask.
const PROGRAM: &str = "xtask/lean/Mutate.lean";
const CHOOSE: &str = include_str!("../lean/Choose.lean");

/// How often a build may stop at places that don't type before that is no news any more: what is behind an error Lean doesn't look at, so that some come up one after the other.
const ROUNDS: usize = 40;

/// How many runs a change is asked at most, those that take least.
const MOST: usize = 100;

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
}

pub fn mutate(repo: &Repo, args: &Args) -> Result<Verdict> {
    let measures = Measures::of(&Tree::load(repo)?)?.with_context(|| format!("no {}", measures::FILE))?;
    let [entry] = &args.positional[..] else { bail!("which entry of {}?", measures::FILE) };
    let measure = measures.get_entry(entry)?;
    let most = args.value("most").map_or(Ok(MOST), str::parse).context("`--most` is a number of runs")?;
    generate::write_silently(repo)?;
    let suites = suites_of(repo, measure, args.value("suite"))?;
    let (comparisons, is_without) = comparisons_of(repo, measure, args.value("suite").is_some())?;
    ensure!(
        !suites.is_empty() || !comparisons.is_empty(),
        "{entry} has no suite and no comparison of a crate, and only these can be asked yet"
    );
    let runners = suites.iter().map(|(suite, _)| suite.runner());
    let runners: BTreeSet<&str> = runners.chain(comparisons.iter().map(OwnComparison::runner)).collect();
    let copy = Copy::of(repo, entry, measure, &runners)?;
    let started = Instant::now();
    let places = copy.build()?;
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
        .map(|own| Reported { units: units(&own), own, reach: 0, asked: 0, noticed: None })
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
    let path = copy.root.join("report.jsonl");
    let lines: Vec<String> = report.iter().map(serde_json::to_string).collect::<Result<_, _>>()?;
    std::fs::write(&path, lines.join("\n") + "\n").with_context(|| format!("writing {}", path.display()))?;
    print!("{}", shown(&report, args.flag("all")));
    println!("every change: {}", path.display());
    for (suite, own) in &unlike {
        println!(
            "NOT AS IN THE PROJECT, without any change: {suite} {}: {}. What the copy does so, another compiler can do too: some definition goes by what the compiler does",
            own.run, own.why
        );
    }
    let open = report.iter().filter(|own| own.own.broken.is_none() && own.noticed.is_none()).count();
    let is_all = args.value("suite").is_none() && args.value("most").is_none() && !is_without;
    if is_all && unlike.is_empty() {
        let record = record(repo, entry, measure, &report)?;
        println!("{}", measures::write_mutated(repo, entry, &record)?);
    } else if is_all {
        println!("no record, for the copy is another program than the project's");
    }
    Ok(Verdict::pass_if(open == 0 && unlike.is_empty()))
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
    fn of(repo: &'a Repo, entry: &str, measure: &Measure, runners: &BTreeSet<&str>) -> Result<Copy<'a>> {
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
        let runners = runners.iter().map(|runner| runner.to_string()).collect();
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

    fn write(&self, path: &str, text: &str) -> Result<()> {
        let path = self.root.join(path);
        // What stays the same is built no more.
        if std::fs::read_to_string(&path).is_ok_and(|before| before == text) {
            return Ok(());
        }
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))
    }

    /// Write the copies and build them, and leave the places as they are written that don't type, until it builds. Gives every change, with why those are none.
    fn build(&self) -> Result<Vec<Mutation>> {
        self.write("lakefile.toml", &self.lakefile()?)?;
        self.write("lake-manifest.json", MANIFEST)?;
        self.write("lean-toolchain", &std::fs::read_to_string(self.repo.path("lean-toolchain"))?)?;
        self.write("Mutate/Choose.lean", CHOOSE)?;
        let mut here = BTreeSet::from(["Mutate/Choose.lean".to_string()]);
        for module in &self.modules {
            here.insert(file_of(&module.name));
            if !self.changed.contains(module.name.as_str()) && !self.about.contains(module.name.as_str()) {
                self.write(&file_of(&module.name), &module.text)?;
            }
        }
        self.leave_only(&here)?;
        let toolchain = Toolchain::pinned(self.repo)?;
        let built: Vec<&str> = self.runners.iter().map(String::as_str).collect();
        ensure!(lake::lake(self.repo, &["--quiet"], &built)? == Verdict::Pass, "the project does not build");
        let mut left: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
        for _ in 0..ROUNDS {
            let places = self.places(&toolchain, &left)?;
            let mut command = toolchain.lake(self.repo, lake::threads());
            command.args(["build", "--quiet"]).args(&self.runners).current_dir(&self.root);
            let output = command.output().context("starting lake")?;
            let said =
                [output.stdout, output.stderr].map(|own| String::from_utf8_lossy(&own).into_owned()).concat();
            if output.status.success() {
                let why = |own: &Place| left.get(&own.module).and_then(|of| of.get(&own.name())).cloned();
                return Ok(places.iter().map(|own| own.mutation(why(own))).collect());
            }
            let before: usize = left.values().map(BTreeMap::len).sum();
            let mut nowhere = Vec::new();
            for error in errors(&said) {
                let text = std::fs::read_to_string(self.root.join(&error.file)).unwrap_or_default();
                let at = byte_of(&text, error.line, error.column);
                let own = places
                    .iter()
                    .filter(|own| file_of(&own.module) == error.file && own.from <= at && at < own.to);
                match own.min_by_key(|own| own.to - own.from) {
                    Some(own) => {
                        left.entry(own.module.clone()).or_default().insert(own.name(), error.what.clone());
                    }
                    None => nowhere.push(error),
                }
            }
            if left.values().map(BTreeMap::len).sum::<usize>() == before {
                // Something that has no place can only be about one that is near: the whole of the declaration that it stands in goes back.
                let Some(error) = nowhere.first() else { bail!("the copy does not build:\n{said}") };
                let text = std::fs::read_to_string(self.root.join(&error.file)).unwrap_or_default();
                let at = byte_of(&text, error.line, error.column);
                let near = places
                    .iter()
                    .filter(|own| file_of(&own.module) == error.file && own.from <= at && own.to > 0);
                let near = near.max_by_key(|own| own.from).map(|own| own.declaration.clone());
                let near = near.with_context(|| format!("the copy does not build:\n{said}"))?;
                for own in places.iter().filter(|own| own.declaration == near) {
                    left.entry(own.module.clone()).or_default().insert(own.name(), error.what.clone());
                }
            }
        }
        bail!("the copy does not build after {ROUNDS} rounds: {}", self.root.display())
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
        Ok(out)
    }

    /// Have the copies written, with these places as they are.
    fn places(
        &self,
        toolchain: &Toolchain,
        left: &BTreeMap<String, BTreeMap<String, String>>,
    ) -> Result<Vec<Place>> {
        let mut input: String =
            self.changed.iter().chain(&self.about).map(|name| format!("{name}\n")).collect();
        input.push('\n');
        for module in &self.modules {
            let name = module.name.as_str();
            let what = match (self.changed.contains(name), self.about.contains(name)) {
                (true, _) => "places",
                (_, true) => "proofs",
                _ => continue,
            };
            let own = left
                .get(name)
                .map(|own| own.keys().cloned().collect::<Vec<_>>().join(";"))
                .unwrap_or_default();
            // It is written beside the one that is there, so that one that stays the same is built no more.
            let copy = self.root.join(format!("{}.new", file_of(name)));
            std::fs::create_dir_all(copy.parent().context("a file is in a directory")?)?;
            let path = self.repo.path(&module.path);
            let _ = writeln!(input, "{}\t{}\t{name}\t{own}\t{what}", path.display(), copy.display());
        }
        let mut command = toolchain.on(
            self.repo,
            &toolchain.program("lean"),
            &self.repo.path(lake::BUILD).join(lake::MODULES),
        );
        let said = processes::answer(command.arg("--run").arg(self.repo.path(PROGRAM)), &input)
            .context("finding the places")?;
        for name in self.changed.iter().chain(&self.about) {
            let new = self.root.join(format!("{}.new", file_of(name)));
            let text = std::fs::read_to_string(&new).with_context(|| format!("reading {}", new.display()))?;
            std::fs::remove_file(&new).with_context(|| format!("removing {}", new.display()))?;
            self.write(&file_of(name), &text)?;
        }
        said.lines().map(Place::read).collect()
    }
}

/// As Lake writes one for a project without packages.
const MANIFEST: &str = "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"mutated\",\n \"lakeDir\": \".lake\"}\n";

fn file_of(module: &str) -> String {
    format!("{}.lean", module.replace('.', "/"))
}

/// A line of `Mutate.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Place {
    number: u32,
    module: String,
    declaration: String,
    kind: Kind,
    at: u32,
    line: u32,
    /// Its bytes in the copy, or 0 twice.
    from: usize,
    to: usize,
    was: String,
    now: String,
}

impl Place {
    fn read(line: &str) -> Result<Place> {
        let fields: Vec<&str> = line.split('\t').collect();
        let ["place", number, module, declaration, kind, at, line_, from, to, was, now] = fields[..] else {
            bail!("{PROGRAM} says `{line}`");
        };
        Ok(Place {
            number: number.parse()?,
            module: module.to_string(),
            declaration: declaration.to_string(),
            kind: serde_json::from_value(kind.into())
                .with_context(|| format!("`{kind}` is no kind of change"))?,
            at: at.parse()?,
            line: line_.parse()?,
            from: from.parse()?,
            to: to.parse()?,
            was: unescaped(was),
            now: unescaped(now),
        })
    }

    /// As it is said to the program that leaves it as it is.
    fn name(&self) -> String {
        self.mutation(None).name()
    }

    fn mutation(&self, broken: Option<String>) -> Mutation {
        Mutation {
            number: self.number,
            declaration: self.declaration.clone(),
            kind: self.kind,
            at: self.at,
            was: self.was.clone(),
            now: self.now.clone(),
            place: format!("{}:{}", file_of(&self.module), self.line),
            broken,
        }
    }
}

/// What `\n`, `\t` and `\\` stand for in a field.
fn unescaped(field: &str) -> String {
    let mut out = String::new();
    let mut characters = field.chars();
    while let Some(c) = characters.next() {
        out.push(match c {
            '\\' => match characters.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some(other) => other,
                None => '\\',
            },
            c => c,
        });
    }
    out
}

/// What Lake says of a file that doesn't build: `error: Compression/Kraft.lean:28:7: unknown constant`, with the line from 1 on and the character from 0 on.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Failed {
    file: String,
    line: usize,
    column: usize,
    what: String,
}

fn errors(said: &str) -> Vec<Failed> {
    let one = |line: &str| {
        let mut fields = line.strip_prefix("error: ")?.splitn(4, ':');
        let (file, line, column) =
            (fields.next()?, fields.next()?.parse().ok()?, fields.next()?.parse().ok()?);
        Some(Failed { file: file.to_string(), line, column, what: fields.next()?.trim().to_string() })
    };
    said.lines().filter_map(one).collect()
}

/// The byte of a character of a line.
fn byte_of(text: &str, line: usize, column: usize) -> usize {
    let before: usize = text.split_inclusive('\n').take(line.saturating_sub(1)).map(str::len).sum();
    let own = text.split_inclusive('\n').nth(line.saturating_sub(1)).unwrap_or_default();
    before + own.chars().take(column).map(char::len_utf8).sum::<usize>()
}

/// How many there are of each kind and what came of them, and those that nothing has noticed, by the definitions that have most of them.
fn shown(report: &[Reported], is_all: bool) -> String {
    let mut out = String::from(
        "\n| Kind | Changes | No program | Noticed | Survive | No run comes to them |\n|---|---|---|---|---|---|\n",
    );
    let mut by: BTreeMap<Kind, [usize; 5]> = BTreeMap::new();
    let what = |own: &Reported| match () {
        () if own.own.broken.is_some() => 1,
        () if own.noticed.is_some() => 2,
        () if own.reach > 0 => 3,
        () => 4,
    };
    for own in report {
        let count = by.entry(own.own.kind).or_default();
        count[0] += 1;
        count[what(own)] += 1;
    }
    let mut all = [0; 5];
    for (kind, count) in &by {
        all.iter_mut().zip(count).for_each(|(all, own)| *all += own);
        let _ = writeln!(out, "| {} | {} |", kind.name(), count.map(grouped).join(" | "));
    }
    let _ = writeln!(out, "| **All** | {} |", all.map(grouped).join(" | "));
    let mut open: BTreeMap<&str, Vec<&Reported>> = BTreeMap::new();
    for own in report.iter().filter(|own| what(own) > 2) {
        open.entry(&own.own.declaration).or_default().push(own);
    }
    let mut open: Vec<(&str, Vec<&Reported>)> = open.into_iter().collect();
    open.sort_by_key(|(name, own)| (std::cmp::Reverse(own.len()), *name));
    if !open.is_empty() {
        let _ = writeln!(out, "\nWhat nothing notices, by the definitions that have most of it:");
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
            let how =
                if own.reach > 0 { format!("{} runs", grouped(own.asked)) } else { "no run".to_string() };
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
    let is_open = |own: &Reported| own.own.broken.is_none() && own.noticed.is_none();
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
        same: 0,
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

    /// What the program says of a file with these lines, each change as `<kind>/<which>: <was> -> <now>`, and the copy.
    fn copied(name: &str, source: &str, left: &str) -> (Vec<String>, String) {
        let repo = Repo::find().unwrap();
        let toolchain = Toolchain::pinned(&repo).unwrap();
        let directory = std::env::temp_dir().join(format!("lean-web-mutate-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let (from, to) = (directory.join("One.lean"), directory.join("Two.lean"));
        std::fs::write(&from, source).unwrap();
        let input = format!("Init\n\n{}\t{}\tOne\t{left}\tplaces\n", from.display(), to.display());
        let mut command = toolchain.run(&repo, &toolchain.program("lean"));
        let said = processes::answer(command.arg("--run").arg(repo.path(PROGRAM)), &input).unwrap();
        let copy = std::fs::read_to_string(&to).unwrap();
        std::fs::remove_dir_all(&directory).unwrap();
        let places: Vec<Place> = said.lines().map(|line| Place::read(line).unwrap()).collect();
        // Where a place is said to stand in the copy, it stands.
        for own in places.iter().filter(|own| own.to > 0) {
            let start = &copy[own.from..own.to];
            assert!(
                start.trim_start_matches('(').starts_with(&format!("if Mutate.at {} then", own.number)),
                "{start}"
            );
        }
        let show = |own: &Place| format!("{}: {} -> {}", own.name(), own.was.replace('\n', "⏎"), own.now);
        (places.iter().map(show).collect(), copy)
    }

    /// spec 004 FR13: the single changes of a definition are a step left out, a condition turned around, two operands exchanged and a comparison with its border, a number and a truth value as the next one, a read that stops as one that
    /// doesn't, a return before the step before it, and an early error left out. Types, patterns, proofs and what a proof is about have none, a commutative operation isn't exchanged, and a value that somebody takes is no step.
    #[test]
    fn single_changes_are_found() {
        let (places, copy) = copied(
            "kinds",
            "namespace A\n\
             def f (n : Nat) (xs : Array Nat) : Except String Nat := do\n  let mut i := 0\n  if n < 2 then throw \"small\"\n  i := i + n * n\n  let x ← pure xs[n]!\n  return i - x\n\
             end A\n\
             theorem f_is : 1 + 1 = 2 := rfl\n\
             def g (b : Bool) (v : Vector Nat 3) (n : Nat) (h : n < 3) : Nat := if b && true then v[n] else (v[n]'h)\n",
            "",
        );
        assert_eq!(
            places,
            [
                "A.f neighbor/1: 0 -> 1",
                "A.f step/1: if n < 2 then throw \"small\" -> ",
                "A.f condition/1: n < 2 -> !(n < 2)",
                "A.f exchange/1: n < 2 -> (2) < (n)",
                "A.f exchange/2: n < 2 -> (n) ≤ (2)",
                "A.f neighbor/2: 2 -> 3",
                "A.f neighbor/3: 2 -> 1",
                "A.f early/1: throw \"small\" -> ",
                "A.f step/2: i := i + n * n -> ",
                "A.f bang/1: xs[n]! -> ((xs)[n]?).getD default",
                "A.f exchange/3: i - x -> (x) - (i)",
                "g condition/1: b && true -> !(b && true)",
                "g condition/2: b && true -> (b) || (true)",
                "g neighbor/1: true -> false",
            ]
            .map(str::to_string)
        );
        // One build has them all, each for itself, and what was proved is not proved again.
        assert!(copy.contains("if Mutate.at 9 then pure () else { i := i + n * n }"), "{copy}");
        assert!(copy.contains("theorem f_is : 1 + 1 = 2 := by sorry"), "{copy}");
    }

    /// spec 004 FR13: a place that is left as it is keeps its number, and the text there stays as it was, with the places inside of it.
    #[test]
    fn a_place_can_be_left_as_it_is() {
        let source = "def f (a b : Nat) : Nat := a - (b / 2)\n";
        let (all, copy) = copied("whole", source, "");
        assert_eq!(all.len(), 4);
        assert!(copy.contains("(if Mutate.at 1 then (((b / 2)) - (a)) else (a - ("), "{copy}");
        let (left, copy) = copied("left", source, "f exchange/1;f neighbor/2");
        assert_eq!(left, all);
        assert!(
            copy.contains(
                ":= a - ((if Mutate.at 2 then ((2) / (b)) else (b / (if Mutate.at 3 then (3) else (2)))))"
            ),
            "{copy}"
        );
    }

    /// spec 004 FR13: what doesn't type is found by where Lean says that the error is: a line from 1 on, and a character from 0 on.
    #[test]
    fn errors_have_their_places() {
        let said = "✖ [2/3] Building A.B\ntrace: x\nerror: A/B.lean:2:4: type mismatch: a\n  b\nerror: build failed\n";
        assert_eq!(
            errors(said),
            [Failed { file: "A/B.lean".into(), line: 2, column: 4, what: "type mismatch: a".into() }]
        );
        let text = "x\n∀ aé b\n";
        assert_eq!(&text[byte_of(text, 2, 4)..], " b\n");
        assert_eq!(unescaped("a\\nb\\\\n\\t"), "a\nb\\n\t");
    }

    /// spec 004 FR13, spec 006 FR16: what is noticed, survives, is reached by no run and is no program is counted for each kind, and together these are all; and what nothing notices is named with the units whose marks name the definition.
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
                    broken: broken.map(str::to_string),
                },
                units: vec!["rfc1951:3.2.1/4".into()],
                reach,
                asked: reach,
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
        let report = [
            own(1, "A.f", 2, true, None),
            own(2, "A.f", 3, false, None),
            own(3, "A.g", 0, false, None),
            own(4, "A.g", 0, false, Some("it does not type")),
        ];
        let out = shown(&report, false);
        assert!(out.contains("| step | 1 | 0 | 1 | 0 | 0 |\n| neighbor | 3 | 1 | 0 | 1 | 1 |\n| **All** | 4 | 1 | 1 | 1 | 1 |"), "{out}");
        assert!(out.contains("- A.f: 1, 1 of them reached, for rfc1951:3.2.1/4\n    - A.lean:3, A.f neighbor/2: `1` as `2` (3 runs)"), "{out}");
        assert!(out.contains("- A.g: 1, 0 of them reached") && out.contains("(no run)"), "{out}");
    }
}
