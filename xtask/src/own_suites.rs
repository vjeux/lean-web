//! The suites that crates have (spec 060 FR3): `cargo xtask conformance <sub-project>/<suite>` for one of a sub-project, and `conformance <suite>` for one of the main project, such as WPT, which
//! needs JavaScript, the DOM and more. The `Cargo.toml` of its crate says what this file needs to run it (`conformance::Suite`), so that a new
//! suite changes nothing outside of its folder but the inputs and the executables that it adds.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use anyhow::{Context as _, Result, ensure};
use conformance::mutations::{Mutation, Tried};
use conformance::{Log, Occasion, Summary, Whole, examples};
use serde::Serialize;
use serde::de::DeserializeOwned;
use versions::{VersionSet, Versions};

use crate::cli::Verdict;
use crate::examples as of_texts;
use crate::generate::Lacking;
use crate::layout::Crate;
use crate::modules::Module;
use crate::passed::{self, Opens};
use crate::reach::{self, Differences};
use crate::repo::{self, Repo};
use crate::suites::Settings;
use crate::tree::{Finding, Tree};
use crate::{answers, counts, fetch, lake, layout, mutate, processes, programs, suites};

/// What the name of the suite ends with that runs the examples of a part's texts (`crypto/examples`, spec 006 FR17). They are in its `spec-data/`.
const OF_EXAMPLES: &str = "/examples";

/// How much more time a case has in a landing and in a cycle than its crate says: there every processor is busy, and two threads of one core do less than two cores. A case that took 28 s by itself took 50 of its 60 then, and once more than that (Jan 1 2027). The limit is for a runner that hangs.
const IN_A_CROWD: u64 = 2;

/// Where the answers of suites are kept that were run for none of their cases.
const KEPT: &str = "target/coverage/suites";

/// A suite of a crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnSuite {
    /// `crypto/cavp`, or `wpt`.
    pub name: String,
    /// The folder of its sub-project; the main project's is the root.
    folder: String,
    /// The crate that has it, and where that is.
    pub package: String,
    directory: String,
    entry: layout::Suite,
}

/// Every suite of every crate, by name.
pub fn all(tree: &Tree) -> Result<Vec<OwnSuite>> {
    let mut found = Vec::new();
    for Crate { sub_project, directory, name: package, metadata } in layout::all_crates(tree)? {
        for (suite, entry) in &metadata.suites {
            let is_of_main = sub_project.is_empty();
            ensure!(
                entry.subsystem.is_some() == is_of_main,
                "{directory}Cargo.toml: {suite}: a suite of the main project says whose it is, `subsystem = \"<a row of the map of spec 006>\"`, and one of a sub-project is its sub-project's"
            );
            let is_free = !suites::SUITES.contains(&suite.as_str()) && !layout::is_sub_project(suite);
            ensure!(!is_of_main || is_free, "{directory}Cargo.toml: something else is called `{suite}`");
        }
        found.extend(metadata.suites.into_iter().map(|(suite, entry)| OwnSuite {
            name: layout::called(sub_project, &suite),
            folder: layout::folder(sub_project),
            package: package.clone(),
            directory: directory.clone(),
            entry,
        }));
    }
    found.sort_by(|a, b| a.name.cmp(&b.name));
    ensure!(found.windows(2).all(|two| two[0].name != two[1].name), "two crates have a suite of one name");
    Ok(found)
}

/// Whether a name looks like that of a suite of a crate: `crypto/cavp`, or one word that is no suite of ours.
pub fn is_name(name: &str) -> bool {
    let (sub_project, suite) = layout::uncalled(name);
    let is_a_word = !suite.is_empty() && !suite.contains('/');
    is_a_word
        && (!sub_project.is_empty() || !suites::SUITES.contains(&suite) && !layout::is_sub_project(suite))
}

pub fn find(repo: &Repo, name: &str) -> Result<OwnSuite> {
    let all = all(&Tree::load(repo)?)?;
    let names: Vec<String> = all.iter().map(|suite| suite.name.clone()).collect();
    let found = all.into_iter().find(|suite| suite.name == name);
    found.with_context(|| match names.is_empty() {
        true => format!("no suite `{name}`: no crate has one yet"),
        false => format!("no suite `{name}`: there are {}", names.join(", ")),
    })
}

pub fn check(tree: &Tree, versions: &Versions) -> Result<Vec<Finding>> {
    let mut findings = Vec::new();
    let modules: Vec<String> = tree
        .files
        .keys()
        .filter(|path| path.ends_with(".lean") && layout::inside(path, "lean/").is_some())
        .map(|path| Module::new(path, "").name)
        .collect();
    for OwnSuite { name, directory, entry, .. } in all(tree)? {
        // A name that is none would leave the suite out of every landing without a word.
        let about = entry.about.iter().flatten();
        let none = about.filter(|own| !modules.iter().any(|module| is_below(module, own)));
        findings.extend(none.map(|own| {
            let message =
                format!("{name}: `about` names {own}, and no module is called so or stands below it");
            Finding::new(&format!("{directory}Cargo.toml"), 0, message)
        }));
        // And so would the name of a text whose examples nobody would ask for.
        let has_text = |text: &&String| tree.under(&format!("spec-data/{text}/"), "").next().is_some();
        findings.extend(entry.examples.iter().filter(|text| !has_text(text)).map(|text| {
            let message = format!("{name}: `examples` names {text}, and spec-data/ has no such text");
            Finding::new(&format!("{directory}Cargo.toml"), 0, message)
        }));
        findings.extend(check_named(
            tree,
            versions,
            &directory,
            ("conformance", &name),
            &entry.runner,
            &entry.inputs,
        )?);
    }
    Ok(findings)
}

/// What a crate names for a command such as `conformance crypto/cavp`: its executable is one of the lakefile, and what
/// it reads is an input that says so, for `fetch` brings what a command reads.
pub fn check_named(
    tree: &Tree,
    versions: &Versions,
    directory: &str,
    (command, name): (&str, &str),
    runner: &str,
    inputs: &[String],
) -> Result<Vec<Finding>> {
    let mut findings = Vec::new();
    let manifest = format!("{directory}Cargo.toml");
    let mut find = |message: String| findings.push(Finding::new(&manifest, 0, format!("{name}: {message}")));
    if root(tree, runner)?.is_none() {
        find(format!("lakefile.toml has no executable `{runner}`"));
    }
    let line = format!("{command} {name}");
    for input in inputs {
        match versions.inputs().find(|(known, _)| known == input) {
            None => find(format!("external.toml has no input `{input}`")),
            Some((_, known)) if !known.used_by.contains(&line) => {
                find(format!("`used-by` of {input} in external.toml does not say `{line}`"));
            }
            Some(_) => {}
        }
    }
    Ok(findings)
}

/// The module that an executable of the lakefile starts in.
pub fn root(tree: &Tree, executable: &str) -> Result<Option<String>> {
    let lakefile: toml::Table = tree.files.get("lakefile.toml").context("no lakefile.toml")?.parse()?;
    let executables = lakefile.get("lean_exe").and_then(toml::Value::as_array).into_iter().flatten();
    let text =
        |table: &toml::Value, key: &str| table.get(key).and_then(toml::Value::as_str).map(str::to_string);
    let mut found = executables.filter(|table| text(table, "name").as_deref() == Some(executable));
    Ok(found.next().and_then(|table| text(table, "root")))
}

/// The suites that a landing runs: those whose executable the change reaches, those whose crate or inputs are other ones, and those of
/// a sub-project whose `tests/` have changed; all of them when nothing says what the change reaches. `modules` are those that are other ones themselves. One that says what it is about runs when
/// that is another one, or a file of its own crate, its inputs or its expectations, and the cycle runs it whatever has changed.
pub fn of_plan(
    tree: &Tree,
    changed: &Differences,
    reached: Option<&BTreeSet<String>>,
    modules: &BTreeSet<String>,
) -> Result<Vec<OwnSuite>> {
    let Some(reached) = reached else { return all(tree) };
    let mut found = Vec::new();
    for suite in all(tree)? {
        let tests = suite.files();
        // The examples of its texts are the cases of one suite.
        let examples = suite.texts();
        let is_example = |path: &String| {
            let is_one = |inside: &str| inside.ends_with(&format!("/{}", examples::FILE));
            examples.iter().any(|folder| path.strip_prefix(folder).is_some_and(is_one))
        };
        let root = root(tree, &suite.entry.runner)?;
        // That what starts every suite, and what its crate rests on, still work is shown by those that are about everything.
        let is_started_otherwise =
            changed.tools.contains("own_suites") || changed.crates.contains(passed::PLACES);
        if root.is_some_and(|root| reached.contains(&root)) && suite.is_about_one_of(modules)
            || changed.crates.contains(&suite.package) && suite.entry.about.is_none()
            || changed.files.iter().any(|path| path.starts_with(&suite.directory))
            || is_started_otherwise && suite.entry.about.is_none()
            || changed.commands.contains(&format!("conformance {}", suite.name))
            || changed.files.iter().any(|path| tests.iter().any(|tests| path.starts_with(tests)))
            || changed.files.iter().any(is_example)
        {
            found.push(suite);
        }
    }
    Ok(found)
}

/// Why a suite or a comparison of this name cannot run with these inputs, when all of them that are missing may be missing.
pub fn without_inputs(
    versions: &Versions,
    set: &str,
    name: &str,
    inputs: &[String],
) -> Result<Option<String>> {
    let set = versions.set(set)?;
    let mut missing = Vec::new();
    for input in inputs {
        // One that is here and is not what is pinned is an error, whoever keeps it.
        if set.if_there(input)?.is_none() {
            missing.extend(set.directory(input).err().map(|why| (input, why)));
        }
    }
    if missing.iter().any(|(input, _)| !versions.may_be_gone(input)) {
        return Ok(None);
    }
    Ok(missing.first().map(|(_, why)| format!("without {name}: {why:#}")))
}

/// Whether a module is this one, or below it.
fn is_below(module: &str, name: &str) -> bool {
    module.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

impl OwnSuite {
    /// Whether it is about one of these modules, which a landing changes. One that does not say what it is about is about all.
    fn is_about_one_of(&self, modules: &BTreeSet<String>) -> bool {
        let Some(about) = &self.entry.about else { return true };
        modules.iter().any(|module| about.iter().any(|name| is_below(module, name)))
    }

    /// The executable that answers its cases.
    pub fn runner(&self) -> &str {
        &self.entry.runner
    }

    /// The memory that all of it takes in a landing, when its crate says so: it takes more than most.
    pub fn together(&self) -> Option<u64> {
        self.entry.together
    }

    /// Whether some of its cases may take longer than the cycle waits, and have a time of their own before a release.
    pub fn has_long_cases(&self) -> bool {
        self.entry.release.is_some()
    }

    /// Whose it is, when its crate says so.
    pub fn subsystem(&self) -> Option<&str> {
        self.entry.subsystem.as_deref()
    }

    /// Where its expectations are, from the root.
    pub fn expectations(&self) -> String {
        format!("{}tests/expectations/{}/", self.folder, layout::uncalled(&self.name).1)
    }

    /// The files beside its crate that it can read, by how their paths begin: all of `tests/` of a sub-project; of the main project's what is called like the suite, for the rest is of others.
    fn files(&self) -> Vec<String> {
        match self.folder.is_empty() {
            false => vec![format!("{}tests/", self.folder)],
            true => vec![self.expectations(), format!("tests/{}/", self.name)],
        }
    }

    /// The folders of the texts whose examples it runs: a sub-project's suite for them has those of all its texts, and another one those of the main project that its crate names.
    fn texts(&self) -> Vec<String> {
        let of_all = format!("{}spec-data/", self.folder);
        match self.name.ends_with(OF_EXAMPLES) {
            true => vec![of_all],
            false => self.entry.examples.iter().map(|text| format!("spec-data/{text}/")).collect(),
        }
    }

    /// Whether a landing runs anything of it. `landing = []` leaves all of it to the cycle.
    pub fn is_in_landings(&self) -> bool {
        self.entry.landing.as_ref().is_none_or(|slices| !slices.is_empty())
    }

    /// Why it cannot run here, when all that is missing of what it reads may be missing: its server does not keep a
    /// version for good, or each person gets a copy of their own (`kept-for`, `by-hand`, spec 003 FR7). Whoever would have run it says that it
    /// goes without. An input that has to be there is an error of the run, whatever else is missing.
    pub fn without(
        &self,
        tree: &Tree,
        versions: &Versions,
        set: &str,
        lacking: &Lacking,
    ) -> Result<Option<String>> {
        if lacking.has_program(tree, self.runner())? {
            return Ok(lacking.says().map(|why| format!("without {}: {why}", self.name)));
        }
        without_inputs(versions, set, &self.name, &self.entry.inputs)
    }

    /// What a landing runs of it: nothing, when that has passed on this machine before with everything that it can open as it is now (`passed`).
    pub fn landing(&self, repo: &Repo, set: &str) -> Result<Verdict> {
        let settings = Settings {
            slices: self.entry.landing.clone().unwrap_or_default(),
            occasion: Occasion::Landing,
            ..Settings::own(repo, &self.name, set)
        };
        self.is_built(repo)?;
        let (tree, versions) = (Tree::load(repo)?, Versions::load(&repo.root)?);
        let set = versions.set(set)?;
        let summary = suites::summary_file(repo, &self.name, set.name, settings.occasion);
        let call = self.call(repo, set, &settings)?;
        // Started by cargo it could be built from what its place does not have.
        if !programs::are_built(repo) {
            return Ok(Verdict::pass_if(self.goes_well(repo, call, &summary)?));
        }
        let given = self.opens(set)?;
        let parts = given.parts(repo, &tree, &call)?;
        let number = parts.as_ref().map(passed::Parts::number);
        if let Some(before) = number.as_ref().and_then(|number| passed::of(repo, &self.name, number)) {
            println!("{}", before.show(&self.name));
            return Ok(Verdict::Pass);
        }
        let each = parts.as_ref().map(passed::Parts::each).unwrap_or_default();
        // What runs again says why, so that whoever reads a landing knows whether that is right.
        if let Some(why) = passed::why_again(repo, &self.name, &each) {
            println!("{why}");
        }
        let known: Vec<&str> = tree.files.keys().chain(&tree.binary).map(String::as_str).collect();
        let Some((inside, _made)) = given.place(repo)?.around(&repo.root, &known, &call)? else {
            return Ok(Verdict::pass_if(self.goes_well(repo, call, &summary)?));
        };
        let is_good = self.goes_well(repo, inside, &summary)?;
        if let Some(number) = number.filter(|_| is_good) {
            let says = suites::read_summary(&summary)?.says();
            passed::keep(repo, &self.name, &number, &suites::origin(repo), &says, each)?;
        }
        Ok(Verdict::pass_if(is_good))
    }

    /// All that it can open of the checkout in a landing, and where it can write. Its crate's program is there, and of its sources only the manifest, which two of them read.
    fn opens(&self, set: VersionSet<'_>) -> Result<Opens> {
        let mut own = Opens::default();
        let (program, compiled) = programs::places_of(&self.package);
        own.reads.insert(program);
        // What is in there has the number of what it is made of in its name, and the program asks for it by that.
        own.writes.insert(compiled);
        own.reads.insert(format!("{}/{}", lake::PROGRAMS, self.runner()));
        own.reads.insert(format!("{}Cargo.toml", self.directory));
        own.reads.extend(self.files());
        own.reads.extend(self.entry.reads.iter().cloned());
        own.reads.extend(self.texts());
        for input in &self.entry.inputs {
            own.inputs.push(set.directory(input)?);
            own.inputs.extend(set.others_of_profiles(input)?);
        }
        own.writes.insert(suites::RESULTS.to_string());
        own.writes.extend(self.entry.writes.iter().cloned());
        Ok(own)
    }

    fn is_built(&self, repo: &Repo) -> Result<()> {
        let runner = self.runner();
        ensure!(lake::lake(repo, &["--quiet"], &[runner])? == Verdict::Pass, "{runner} does not build");
        Ok(())
    }

    /// What its crate is told about its inputs: where each is, and where the versions of the profiles are when the engines of the
    /// set bring others (spec 003 FR12).
    fn given(&self, set: VersionSet) -> Result<Vec<String>> {
        let mut given = Vec::new();
        for input in &self.entry.inputs {
            let others = set.others_of_profiles(input)?.into_iter();
            let others = others.map(|directory| (format!("{input}@profiles"), directory));
            for (name, directory) in [(input.clone(), set.directory(input)?)].into_iter().chain(others) {
                let directory = directory.to_str().context("not UTF-8")?;
                given.extend(["--input".to_string(), format!("{name}={directory}")]);
            }
        }
        Ok(given)
    }

    /// Run slices of it, or all of it. What it reads is there, and its executable is built.
    pub fn run(&self, repo: &Repo, set: &str, settings: Settings) -> Result<Summary> {
        let asked = match settings.last {
            false => {
                of_texts::cases_are_in_a_commit(repo, &self.entry.reads)?;
                of_texts::to_be_asked(repo, &self.folder, &self.name, &self.entry.examples, &settings.log)?
            }
            true => Vec::new(),
        };
        self.is_built(repo)?;
        let versions = Versions::load(&repo.root)?;
        let (log, file) =
            (settings.log.clone(), suites::summary_file(repo, &self.name, set, settings.occasion));
        let call = self.call(repo, versions.set(set)?, &settings)?;
        let summary = self.summary(repo, call, &file)?;
        if !asked.is_empty() {
            let text = std::fs::read_to_string(&log).with_context(|| format!("reading {}", log.display()))?;
            of_texts::write_first_runs(repo, &asked, &Log::read(&text)?)?;
        }
        Ok(summary)
    }

    /// The call of its crate that runs these, by its executable as it is built.
    fn call(&self, repo: &Repo, set: VersionSet<'_>, settings: &Settings) -> Result<Command> {
        let layout::Suite { runner, seconds, release, megabytes, .. } = &self.entry;
        let is_release = settings.occasion == Occasion::Release;
        let seconds = release.filter(|_| is_release).unwrap_or(*seconds);
        ensure!(settings.steps.is_none(), "{} has no steps: --seconds is what stops a case", self.name);
        let mut command = self.command(repo, set)?;
        command.args(["--origin", &suites::origin(repo)]);
        command.arg("--runner").arg(repo.path(lake::PROGRAMS).join(runner));
        command.arg("--log").arg(&settings.log);
        let seconds = settings.seconds.unwrap_or(seconds * IN_A_CROWD).to_string();
        // As many runners as there are processors for, and as many of them at once as the memory is enough for, by what each run had the last time and not by what it may have.
        let (jobs, together) = (settings.jobs.to_string(), (processes::free_memory() / 10 * 9).to_string());
        command.args(["--seconds", &seconds, "--megabytes", &megabytes.to_string()]);
        command.args(["--jobs", &jobs, "--together", &together]);
        let flags = [
            ("--landing", settings.occasion == Occasion::Landing && !settings.update),
            ("--release", is_release),
            ("--if-present", settings.if_present),
            ("--last", settings.last),
            ("--resume", settings.resume),
            ("--update", settings.update),
        ];
        command.args(flags.iter().filter(|(_, is_set)| *is_set).map(|(flag, _)| flag)).args(&settings.slices);
        Ok(command)
    }

    /// What it reads of `external.toml`.
    pub fn inputs(&self) -> &[String] {
        &self.entry.inputs
    }

    /// Whether its runs notice these changes, which a program makes that stands for its runner (`conformance::mutations`), each asked at most so many of the runs that come to it.
    pub fn try_mutations(
        &self,
        repo: &Repo,
        set: &str,
        program: &Path,
        slices: &[String],
        mutations: &[Mutation],
        most: usize,
    ) -> Result<Tried> {
        let layout::Suite { seconds, megabytes, .. } = &self.entry;
        let versions = Versions::load(&repo.root)?;
        let (places, tried) = mutate::files(repo, &self.name);
        mutate::write_places(&places, mutations)?;
        let _ = std::fs::remove_file(&tried);
        let mut command = self.command(repo, versions.set(set)?)?;
        command.arg("--runner").arg(program).arg("--mutations").arg(&places).arg("--tried").arg(&tried);
        let jobs = suites::default_jobs().min(processes::jobs(*megabytes)).to_string();
        command.args([
            "--seconds",
            &seconds.to_string(),
            "--megabytes",
            &megabytes.to_string(),
            "--jobs",
            &jobs,
        ]);
        command.args(["--most", &most.to_string()]).args(slices);
        ensure!(repo::run(&mut command)?, "{} could not try them", self.name);
        let text = std::fs::read_to_string(&tried).with_context(|| format!("reading {}", tried.display()))?;
        serde_json::from_str(&text).with_context(|| format!("reading {}", tried.display()))
    }

    /// How its cases end by what is expected of them: nothing is run.
    pub fn expected(&self, repo: &Repo, tree: &Tree, set: VersionSet<'_>) -> Result<Summary> {
        self.kept(repo, tree, set, "expected", || {
            let mut command = self.command(repo, set)?;
            command.arg("--expected");
            // Beside that of its last run: nothing ran here, and the report of a release has only what did.
            let file = suites::summary_file(repo, &self.name, set.name, Occasion::Cycle);
            self.summary(repo, command, &file.with_extension("expected.json"))
        })
    }

    /// Every case that it has, with what is expected of it: nothing is run.
    pub fn whole(&self, repo: &Repo, tree: &Tree, set: VersionSet<'_>) -> Result<Whole> {
        self.kept(repo, tree, set, "whole", || {
            let file = repo.path(format!(
                "target/conformance/{}-{}.whole.json",
                self.name.replace('/', "-"),
                set.name
            ));
            std::fs::create_dir_all(repo.path("target/conformance"))
                .context("creating target/conformance")?;
            let mut command = self.command(repo, set)?;
            repo::output(command.arg("--whole").arg(&file))?;
            let text =
                std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
            serde_json::from_str(&text).with_context(|| format!("reading {}", file.display()))
        })
    }

    /// What its crate has answered, or what it answered before when nothing that decides that is another one: every count of the texts asks all suites, and some read ten
    /// thousand files each time.
    fn kept<T: Serialize + DeserializeOwned>(
        &self,
        repo: &Repo,
        tree: &Tree,
        set: VersionSet<'_>,
        what: &str,
        ask: impl Fn() -> Result<T>,
    ) -> Result<T> {
        let number = self.number(repo, tree, set)?;
        let place = repo.path(KEPT).join(self.name.replace('/', "-")).join(what);
        answers::kept(&place, number.as_deref(), counts::is_own(), ask)
    }

    /// A number for all that decides how its cases are expected to end: its crate with what that is built from, its expectations, its own files and its inputs. None when an
    /// input is there without its hash, for nobody knows then whether it is the same.
    fn number(&self, repo: &Repo, tree: &Tree, set: VersionSet<'_>) -> Result<Option<String>> {
        let mut parts = vec![("crate".to_string(), reach::number_of(tree, &self.package)?)];
        parts.push(("suite".to_string(), format!("{} {} {:?}", self.name, set.name, self.entry)));
        for folder in self.texts() {
            let all = tree.under(&folder, examples::FILE);
            parts.extend(all.map(|(path, text)| (path.to_string(), text.to_string())));
        }
        for folder in self.files() {
            parts.extend(tree.under(&folder, "").map(|(path, text)| (path.to_string(), text.to_string())));
            for path in tree.binary.iter().filter(|path| path.starts_with(&folder)) {
                let bytes = std::fs::read(repo.path(path)).with_context(|| format!("reading {path}"))?;
                parts.push((path.clone(), fetch::sha256(&bytes)));
            }
        }
        for input in &self.entry.inputs {
            for directory in std::iter::once(set.directory(input)?).chain(set.others_of_profiles(input)?) {
                let Some(stamp) = versions::stamp(&directory) else { return Ok(None) };
                parts.push((directory.display().to_string(), stamp));
            }
        }
        Ok(Some(answers::number_of_parts(&parts)))
    }

    /// The call of its crate, with what it reads.
    fn command(&self, repo: &Repo, set: VersionSet<'_>) -> Result<Command> {
        let suite = layout::uncalled(&self.name).1;
        let mut command = programs::of_a_suite(repo, &self.package)?;
        command.args([suite, "--name", &self.name, "--set", set.name]);
        command.arg("--expectations").arg(repo.path(self.expectations().trim_end_matches('/')));
        command.arg("--own").arg(repo.path(format!("{}tests", self.folder)));
        command.args(self.entry.examples.iter().flat_map(|text| ["--text", text]));
        command.args(self.given(set)?);
        Ok(command)
    }

    /// Run such a call, and read what it says at the end, which it writes into this file.
    fn summary(&self, repo: &Repo, command: Command, file: &Path) -> Result<Summary> {
        self.goes_well(repo, command, file)?;
        suites::read_summary(file)
    }

    /// Run such a call, and say whether that went well: nothing is unexpected, and no line of the expectations untrue.
    fn goes_well(&self, repo: &Repo, mut command: Command, summary: &Path) -> Result<bool> {
        command.arg("--summary").arg(summary);
        std::fs::create_dir_all(repo.path("target/conformance")).context("creating target/conformance")?;
        places::goes_well(&mut command, summary).with_context(|| format!("running {}", self.name))
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;

    /// Suites that some crates would have.
    pub fn suites(named: &[(&str, &str)]) -> Vec<OwnSuite> {
        let manifest = |suite: &str| {
            format!("[package]\nname = \"{suite}\"\n[package.metadata.suites.{suite}]\nrunner = \"r\"\n")
        };
        let files: Vec<(String, String)> = named
            .iter()
            .map(|(of, suite)| (format!("subprojects/{of}/crates/{suite}/Cargo.toml"), manifest(suite)))
            .collect();
        let files: Vec<(&str, &str)> =
            files.iter().map(|(path, text)| (path.as_str(), text.as_str())).collect();
        all(&Tree::of(&files)).unwrap()
    }

    const LAKEFILE: &str = "[[lean_exe]]\nname = \"lean-web-crypto\"\nroot = \"Crypto.Run.Main\"\n";
    const MANIFEST: &str = "[package]\nname = \"crypto-vectors\"\nversion.workspace = true\n\
        [package.metadata.suites.cavp]\nrunner = \"lean-web-crypto\"\ninputs = [\"cavp\"]\nlanding = [\"sha2\"]\n\
        [package.metadata.suites.x509]\nrunner = \"lean-web-x509\"\nseconds = 5\n";
    const EXTERNAL: &str = "[cavp]\ntitle = \"x\"\nused-by = [\"conformance crypto/x509\"]\n\
        latest = { fixed = \"it is of 2016\" }\n[cavp.versions.1]\nfiles = { \"a\" = \"https://x.org/a\" }\n\
        hash = \"sha256:0000000000000000000000000000000000000000000000000000000000000000\"\nlicense = \"MIT\"\n";

    fn tree() -> Tree {
        Tree::of(&[
            ("lakefile.toml", LAKEFILE),
            ("subprojects/crypto/crates/crypto-vectors/Cargo.toml", MANIFEST),
            ("subprojects/net/crates/dns/Cargo.toml", "[package]\nname = \"dns\"\n"),
        ])
    }

    /// spec 004 FR25, spec 002 FR10: what a suite answered is taken again only while its crate, its expectations, its own files and its inputs are the same.
    #[test]
    fn what_a_suite_answers_is_known_by_what_decides_it() {
        let scratch = crate::repo::Scratch::new("own-suite");
        let repo = &scratch.0;
        let write = |path: &str, text: &[u8]| {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let lock = "[[package]]\nname = \"crypto-vectors\"\n[[package]]\nname = \"dns\"\n";
        let files: [(&str, &[u8]); 8] = [
            ("Cargo.lock", lock.as_bytes()),
            ("Cargo.toml", b"[workspace]"),
            ("external.toml", EXTERNAL.as_bytes()),
            ("versions.toml", b"[latest]\ncavp = \"1\"\n"),
            ("subprojects/crypto/crates/crypto-vectors/Cargo.toml", MANIFEST.as_bytes()),
            ("subprojects/net/crates/dns/Cargo.toml", b"[package]\nname = \"dns\"\n"),
            ("subprojects/crypto/tests/expectations/cavp/latest.txt", b"sha2"),
            ("subprojects/crypto/tests/keys/one.bin", &[0xFF, 1]),
        ];
        files.iter().for_each(|(path, text)| write(path, text));
        let stamp = |digit: &str| {
            let hash = digit.repeat(64);
            write("external.toml", EXTERNAL.replace(&"0".repeat(64), &hash).as_bytes());
            write("external/cavp/1.sha256", format!("sha256:{hash}\n").as_bytes());
        };
        stamp("0");
        std::fs::create_dir_all(repo.path("external/cavp/1")).unwrap();
        let number = || {
            let tree = Tree::load(repo).unwrap();
            let suites = all(&tree).unwrap();
            let versions = Versions::load(&repo.root).unwrap();
            suites[0].number(repo, &tree, versions.set("latest").unwrap()).unwrap()
        };
        let own = number();
        assert!(own.is_some() && number() == own);
        // Another input at the same version.
        stamp("1");
        assert_ne!(number(), own);
        stamp("0");
        for (path, now, is_same) in [
            ("subprojects/crypto/tests/expectations/cavp/latest.txt", &b"sha3"[..], false),
            ("subprojects/crypto/tests/keys/one.bin", &[0xFF, 2], false),
            ("subprojects/crypto/crates/crypto-vectors/src/main.rs", b"fn main() {}", false),
            ("subprojects/net/crates/dns/src/main.rs", b"fn main() {}", true),
        ] {
            let before = std::fs::read(repo.path(path)).ok();
            write(path, now);
            assert_eq!(number() == own, is_same, "{path}");
            match before {
                Some(before) => write(path, &before),
                None => std::fs::remove_file(repo.path(path)).unwrap(),
            }
        }
        assert_eq!(number(), own);
    }

    /// spec 060 FR3: a suite is what a crate of a sub-project says it is, and nothing else has to know it.
    #[test]
    fn own_suites_are_found() {
        let suites = all(&tree()).unwrap();
        let names: Vec<&str> = suites.iter().map(|suite| suite.name.as_str()).collect();
        assert_eq!(names, ["crypto/cavp", "crypto/x509"]);
        assert!(names.iter().all(|name| is_name(name)));
        assert!(
            !is_name("crypto") && !is_name("wpt/dom") && !is_name("crypto/cavp/sha2") && !is_name("crypto/")
        );
        assert_eq!((suites[0].entry.seconds, suites[1].entry.seconds), (60, 5));
        let wrong = MANIFEST.replace("landing", "landings");
        assert!(all(&Tree::of(&[("subprojects/crypto/crates/a/Cargo.toml", &wrong)])).is_err());
    }

    /// spec 060 FR3, spec 004 FR2: a suite that needs the whole project, such as WPT, is one of a crate of the main project. It has one word for a name, its crate says whose it is, and of `tests/`
    /// only what is called like it is its own.
    #[test]
    fn the_main_project_has_suites_of_its_crates() {
        let manifest = "[package]\nname = \"wpt-tests\"\n[package.metadata.suites.wpt]\nrunner = \"lean-web-crypto\"\nsubsystem = \"Web platform\"\n";
        let of = |manifest: &str| {
            let files = [
                ("lakefile.toml", LAKEFILE),
                ("crates/wpt-tests/Cargo.toml", manifest),
                ("subprojects/crypto/crates/crypto-vectors/Cargo.toml", MANIFEST),
            ];
            all(&Tree::of(&files))
        };
        let suites = of(manifest).unwrap();
        let names: Vec<&str> = suites.iter().map(|suite| suite.name.as_str()).collect();
        assert_eq!(names, ["crypto/cavp", "crypto/x509", "wpt"]);
        assert_eq!((suites[2].subsystem(), suites[0].subsystem()), (Some("Web platform"), None));
        assert_eq!(suites[2].expectations(), "tests/expectations/wpt/");
        assert_eq!(suites[0].expectations(), "subprojects/crypto/tests/expectations/cavp/");
        assert!(is_name("wpt") && is_name("webgpu-cts") && !is_name("test262") && !is_name("wpt/html"));
        let runs = |path: &str| -> Vec<String> {
            let tree = Tree::of(&[
                ("lakefile.toml", LAKEFILE),
                ("crates/wpt-tests/Cargo.toml", manifest),
                ("subprojects/crypto/crates/crypto-vectors/Cargo.toml", MANIFEST),
            ]);
            let changed = Differences { files: vec![path.to_string()], ..Differences::default() };
            let found = of_plan(&tree, &changed, Some(&BTreeSet::new()), &BTreeSet::new()).unwrap();
            found.into_iter().map(|suite| suite.name).collect()
        };
        assert_eq!(runs("tests/expectations/wpt/latest.txt"), ["wpt"]);
        assert_eq!(runs("tests/wpt/server.json"), ["wpt"]);
        assert_eq!(runs("tests/expectations/test262/latest.txt"), [""; 0]);
        assert_eq!(runs("subprojects/crypto/tests/keys/one.bin"), ["crypto/cavp", "crypto/x509"]);
        // One of the main project says whose it is, one of a sub-project does not, and no name is for two things.
        assert!(of(&manifest.replace("subsystem = \"Web platform\"\n", "")).is_err());
        let wrong = MANIFEST.replacen("runner", "subsystem = \"Web platform\"\nrunner", 1);
        assert!(all(&Tree::of(&[("subprojects/crypto/crates/a/Cargo.toml", &wrong)])).is_err());
        for name in ["test262", "crypto"] {
            assert!(of(&manifest.replace("suites.wpt", &format!("suites.{name}"))).is_err(), "{name}");
        }
    }

    /// spec 060 FR3, spec 004 FR10: a landing runs the suites that a change reaches: by the executable's modules, by
    /// the crate and what it is built from, by an input that is another one, and by the cases and expectations of the sub-project.
    #[test]
    fn a_change_runs_the_suites_it_reaches() {
        let of = |changed: &Differences, reached: &str| -> String {
            let reached = BTreeSet::from([reached.to_string()]);
            let found = of_plan(&tree(), changed, Some(&reached), &reached).unwrap();
            found.into_iter().map(|suite| suite.name).collect::<Vec<_>>().join(" ")
        };
        let file = |path: &str| Differences { files: vec![path.to_string()], ..Differences::default() };
        let nothing = Differences::default();
        assert_eq!(of(&nothing, "Crypto.Run.Main"), "crypto/cavp");
        assert_eq!(of(&nothing, "Crypto.Rsa"), "");
        assert_eq!(
            of(&file("subprojects/crypto/tests/expectations/cavp/latest.txt"), "Crypto.Rsa"),
            "crypto/cavp crypto/x509"
        );
        assert_eq!(of(&file("subprojects/net/tests/a.txt"), "Net.Dns"), "");
        let of_crate =
            Differences { crates: ["crypto-vectors".to_string()].into(), ..Differences::default() };
        assert_eq!(of(&of_crate, "Crypto.Rsa"), "crypto/cavp crypto/x509");
        let of_input = Differences {
            commands: ["conformance crypto/x509".to_string()].into(),
            ..Differences::default()
        };
        assert_eq!(of(&of_input, "Crypto.Rsa"), "crypto/x509");
        // What runs them.
        let of_tool = Differences { tools: ["own_suites".to_string()].into(), ..Differences::default() };
        assert_eq!(of(&of_tool, "Crypto.Rsa"), "crypto/cavp crypto/x509");
        let of_places = Differences { crates: [passed::PLACES.to_string()].into(), ..Differences::default() };
        assert_eq!(of(&of_places, "Crypto.Rsa"), "crypto/cavp crypto/x509");
        assert_eq!(of_plan(&tree(), &nothing, None, &BTreeSet::new()).unwrap().len(), 2);
        // One that says what it is about runs when that changes, and not whenever something below its executable does: each file of WebGPU's suite is loaded in 70 s, and every change of a page reached it (Jan 2 2027).
        let about = MANIFEST.replacen("runner", "about = [\"Crypto.Aes\"]\nrunner", 1);
        let of_modules = |modules: &[&str], path: &str| {
            let tree =
                Tree::of(&[("subprojects/crypto/crates/a/Cargo.toml", &about), ("lakefile.toml", LAKEFILE)]);
            let modules = modules.iter().map(ToString::to_string).collect();
            let reached = BTreeSet::from(["Crypto.Run.Main".to_string()]);
            let found = of_plan(&tree, &file(path), Some(&reached), &modules).unwrap();
            found.into_iter().map(|suite| suite.name).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(of_modules(&["Crypto.Aes"], "a"), "crypto/cavp");
        assert_eq!(of_modules(&["Crypto.Rsa", "Crypto.Aes.Key"], "a"), "crypto/cavp");
        assert_eq!(of_modules(&["Crypto.Rsa", "Crypto.AesSiv"], "a"), "");
        // Its own crate asks for it, and what that rests on and what starts every suite don't: those without `about` show that these work. 832a9ef40 had changed both, and its landing took 193 s more.
        assert_eq!(
            of_modules(&["Crypto.Rsa"], "subprojects/crypto/crates/a/src/main.rs"),
            "crypto/cavp crypto/x509"
        );
        let tree =
            Tree::of(&[("subprojects/crypto/crates/a/Cargo.toml", &about), ("lakefile.toml", LAKEFILE)]);
        for other in [
            Differences { crates: ["crypto-vectors".to_string()].into(), ..Differences::default() },
            Differences { tools: ["own_suites".to_string()].into(), ..Differences::default() },
        ] {
            let found = of_plan(&tree, &other, Some(&BTreeSet::new()), &BTreeSet::new()).unwrap();
            assert_eq!(found.iter().map(|suite| suite.name.as_str()).collect::<Vec<_>>(), ["crypto/x509"]);
        }
        assert_eq!(
            of_modules(&["Crypto.Rsa"], "subprojects/crypto/tests/expectations/cavp/latest.txt"),
            "crypto/cavp crypto/x509"
        );
        // The examples of a part's texts are cases of its suite `examples` (spec 006 FR17), and of no other one.
        let manifest = MANIFEST.replace("suites.cavp]", "suites.examples]");
        let tree = Tree::of(&[
            ("subprojects/crypto/crates/crypto-vectors/Cargo.toml", &manifest),
            ("lakefile.toml", LAKEFILE),
        ]);
        let runs = |path: &str| {
            let found = of_plan(&tree, &file(path), Some(&BTreeSet::new()), &BTreeSet::new()).unwrap();
            found.into_iter().map(|suite| suite.name).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(runs("subprojects/crypto/spec-data/fips197/2023-05/examples.txt"), "crypto/examples");
        assert_eq!(runs("subprojects/crypto/spec-data/fips197/2023-05/marks.txt"), "");
        assert_eq!(runs("subprojects/net/spec-data/rfc1/1/examples.txt"), "");
        // In the main project, whose texts belong to many, a suite names those whose examples it has.
        let manifest = "[package]\nname = \"b\"\n[package.metadata.suites.cldr]\nrunner = \"lean-web-crypto\"\nsubsystem = \"Intl\"\nexamples = [\"uts35\", \"zic\"]\n";
        let tree = Tree::of(&[
            ("crates/b/Cargo.toml", manifest),
            ("spec-data/uts35/49/marks.txt", ""),
            ("lakefile.toml", LAKEFILE),
        ]);
        let runs = |path: &str| {
            let found = of_plan(&tree, &file(path), Some(&BTreeSet::new()), &BTreeSet::new()).unwrap();
            found.into_iter().map(|suite| suite.name).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(runs("spec-data/uts35/49/examples.txt"), "cldr");
        assert_eq!(runs("spec-data/uts35/49/marks.txt"), "");
        assert_eq!(runs("spec-data/rfc1/1/examples.txt"), "");
        let versions =
            Versions::parse(std::path::Path::new("/"), EXTERNAL, "[latest]\ncavp = \"1\"\n").unwrap();
        let found: Vec<String> = check(&tree, &versions).unwrap().into_iter().map(|f| f.message).collect();
        assert_eq!(found, ["cldr: `examples` names zic, and spec-data/ has no such text"]);
        // And so does one of a sub-project whose texts stand there.
        let tree = Tree::of(&[
            ("subprojects/unicode/crates/b/Cargo.toml", &manifest.replace("subsystem = \"Intl\"\n", "")),
            ("spec-data/uts35/49/marks.txt", ""),
            ("lakefile.toml", LAKEFILE),
        ]);
        let found = of_plan(
            &tree,
            &file("spec-data/uts35/49/examples.txt"),
            Some(&BTreeSet::new()),
            &BTreeSet::new(),
        );
        let found: Vec<String> = found.unwrap().into_iter().map(|suite| suite.name).collect();
        assert_eq!(found, ["unicode/cldr"]);
    }

    /// spec 003 FR7, spec 002 FR13: a suite goes without an input that is not fetched and may be gone, and says so. One
    /// that has to be there is an error of the run, also when another one may be gone.
    #[test]
    fn a_suite_can_go_without_what_may_be_gone() {
        let without = |kept: &[&str], inputs: &str| {
            let manifest = MANIFEST.replace("[\"cavp\"]", inputs);
            let tree = Tree::of(&[("subprojects/crypto/crates/crypto-vectors/Cargo.toml", &manifest)]);
            let external: Vec<String> = ["cavp", "acvp"]
                .iter()
                .map(|name| {
                    let kept =
                        if kept.contains(name) { "kept-for = \"a week\"\nlatest = {" } else { "latest = {" };
                    EXTERNAL.replace("cavp", name).replace("latest = {", kept)
                })
                .collect();
            let sets = "[latest]\ncavp = \"1\"\nacvp = \"1\"\n";
            let versions =
                Versions::parse(std::path::Path::new("/nowhere"), &external.concat(), sets).unwrap();
            all(&tree).unwrap()[0].without(&tree, &versions, "latest", &Lacking::default()).unwrap()
        };
        let why = without(&["cavp"], "[\"cavp\"]").unwrap();
        assert!(why.starts_with("without crypto/cavp: cavp 1 is not fetched"), "{why}");
        assert!(without(&["cavp", "acvp"], "[\"cavp\", \"acvp\"]").is_some());
        for (kept, inputs) in [
            (&[][..], "[\"cavp\"]"),
            (&["cavp"], "[\"cavp\", \"acvp\"]"),
            (&["cavp"], "[\"acvp\"]"),
            (&["cavp"], "[]"),
        ] {
            assert_eq!(without(kept, inputs), None, "{kept:?} {inputs}");
        }
        // A text that each person gets is one of those, whichever library the program is of.
        let hash = format!("sha256:{}", "1".repeat(64));
        let external = EXTERNAL.replace("files = {", "by-hand = \"https://example.com/shop\"\nfiles = {");
        let (before, after) = external.split_once("https://x.org/a").unwrap();
        let external = format!("{before}{hash}{after}");
        let versions =
            Versions::parse(std::path::Path::new("/nowhere"), &external, "[latest]\ncavp = \"1\"\n").unwrap();
        let tree = Tree::of(&[("subprojects/crypto/crates/crypto-vectors/Cargo.toml", MANIFEST)]);
        let suite = &all(&tree).unwrap()[0];
        let why = suite.without(&tree, &versions, "latest", &Lacking::default()).unwrap().unwrap();
        assert!(why.contains("https://example.com/shop"), "{why}");
    }

    /// spec 003 FR7: a suite goes without an input that is gone, and not without one that is here and is something else than what is pinned.
    #[test]
    fn a_suite_does_not_go_without_what_is_here() {
        let root = std::env::temp_dir().join(format!("own-suites-stale-{}", std::process::id()));
        let tree = Tree::of(&[("subprojects/crypto/crates/crypto-vectors/Cargo.toml", MANIFEST)]);
        let external = EXTERNAL.replace("latest = {", "kept-for = \"a week\"\nlatest = {");
        let versions = Versions::parse(&root, &external, "[latest]\ncavp = \"1\"\n").unwrap();
        let without = || all(&tree).unwrap()[0].without(&tree, &versions, "latest", &Lacking::default());
        assert!(without().unwrap().is_some());
        let directory = root.join("external/cavp/1");
        std::fs::create_dir_all(&directory).unwrap();
        let why = without().unwrap_err().to_string();
        assert!(why.starts_with("cavp 1 is here, but not as external.toml pins it"), "{why}");
        std::fs::write(versions::stamp_path(&directory), format!("sha256:{}", "0".repeat(64))).unwrap();
        assert_eq!(without().unwrap(), None);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 060 FR3, spec 003 FR12: a suite gets each input in the version of the set, and once more in that of its profiles where
    /// the engines bring another one; and an error when that one is not there.
    #[test]
    fn a_suite_gets_the_version_of_the_profiles_too() {
        let root = std::env::temp_dir().join(format!("own-suites-{}", std::process::id()));
        let there = |input: &str, version: &str| root.join("external").join(input).join(version);
        for (input, version) in [("cavp", "2"), ("cavp", "1"), ("acvp", "1")] {
            std::fs::create_dir_all(there(input, version)).unwrap();
            let hash = format!("sha256:{}", "0".repeat(64));
            std::fs::write(versions::stamp_path(&there(input, version)), hash).unwrap();
        }
        let external: String = ["cavp", "acvp"]
            .map(|name| {
                let second = EXTERNAL[EXTERNAL.find("[cavp.versions.1]").unwrap()..].replace(".1]", ".2]");
                format!("{EXTERNAL}{second}").replace("cavp", name)
            })
            .concat();
        let manifest = MANIFEST.replace("[\"cavp\"]", "[\"cavp\", \"acvp\"]");
        let tree = Tree::of(&[("subprojects/crypto/crates/crypto-vectors/Cargo.toml", &manifest)]);
        let given = |profiles: &str| {
            let sets = format!("[latest]\ncavp = \"2\"\nacvp = \"1\"\n[latest.profiles]\n{profiles}");
            let versions = Versions::parse(&root, &external, &sets).unwrap();
            all(&tree).unwrap()[0].given(versions.set("latest").unwrap())
        };
        let input = |name: &str, input: &str, version: &str| {
            ["--input".to_string(), format!("{name}={}", there(input, version).display())]
        };
        let own = [input("cavp", "cavp", "2"), input("acvp", "acvp", "1")].concat();
        assert_eq!(given("cavp = \"2\"\n").unwrap(), own);
        let both =
            [input("cavp", "cavp", "2"), input("cavp@profiles", "cavp", "1"), input("acvp", "acvp", "1")];
        assert_eq!(given("cavp = \"1\"\n").unwrap(), both.concat());
        let missing = given("acvp = \"2\"\n").unwrap_err().to_string();
        std::fs::remove_dir_all(&root).unwrap();
        assert!(missing.starts_with("acvp 2 is not fetched"), "{missing}");
    }

    /// spec 060 FR3, spec 002 FR13: a suite can be for the cycle alone, and the landing knows which ones are.
    #[test]
    fn a_suite_can_be_left_to_the_cycle() {
        let in_landings = |manifest: &str| -> Vec<bool> {
            let tree = Tree::of(&[("subprojects/crypto/crates/crypto-vectors/Cargo.toml", manifest)]);
            all(&tree).unwrap().iter().map(OwnSuite::is_in_landings).collect()
        };
        assert_eq!(in_landings(MANIFEST), [true, true]);
        assert_eq!(in_landings(&MANIFEST.replace("\"sha2\"", "")), [false, true]);
    }

    /// spec 060 FR3, spec 003 FR7: what a suite names has to be there, and an input says who reads it.
    #[test]
    fn what_a_suite_names_is_there() {
        let versions = |external: &str| {
            Versions::parse(std::path::Path::new("/"), external, "[latest]\ncavp = \"1\"\n").unwrap()
        };
        let messages = |external: &str| -> Vec<String> {
            check(&tree(), &versions(external)).unwrap().into_iter().map(|finding| finding.message).collect()
        };
        assert_eq!(
            messages(EXTERNAL),
            [
                "crypto/cavp: `used-by` of cavp in external.toml does not say `conformance crypto/cavp`",
                "crypto/x509: lakefile.toml has no executable `lean-web-x509`",
            ]
        );
        assert_eq!(messages(&EXTERNAL.replace("crypto/x509", "crypto/cavp")).len(), 1);
    }
}
