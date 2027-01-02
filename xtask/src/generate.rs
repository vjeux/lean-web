//! `cargo xtask gen`: the generated Lean, written again from `spec-data/` and `external/` (spec 003 FR8). Each generator is a crate of its own with one program, and keeps its `Gen/`
//! directories to what it writes.
//!
//! What they write is committed, and a landing holds it to them. So whoever only builds needs neither the texts nor the programs: a generator that reads what it read at the commit that a
//! checkout comes from has written already, and git has its files (`AtBase`). One that is another one now, or has other data or inputs, writes before anybody looks at its Lean, unless it did
//! so here before (`remembered`). A directory that `.gitignore` names, with why, is not committed yet, and its generator writes on every machine.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::modules::{self, Module};
use crate::programs::Programs;
use crate::reach::{self, Differences};
use crate::remembered::{self, Own, Remembered};
use crate::repo::{self, Repo};
use crate::room::{self, Needs};
use crate::tree::{self, Finding, Tree};
use crate::{deps, gates, layout, lean, own_suites, readmes};
use processors::in_parallel;
use versions::{DEFAULT_SET, Versions};

/// A crate whose program writes generated Lean. `<package> gen` writes it, and `<package> gen --check`
/// checks it; both exit with 0 when all is well, 1 when something is wrong, and 2 when they could not
/// run.
#[derive(Clone)]
struct Generator {
    package: String,
    /// The directories it writes, which nothing else writes.
    writes: Vec<String>,
    /// Whether it transcribes a standard: `<package> gen --coverage` lists the standard's clauses, and
    /// which are transcribed.
    transcribes: bool,
    /// The inputs that `<package> gen` reads. Its check can read more, of those that say `gen`.
    reads: Vec<String>,
    /// What `<package> gen --check` reads besides its data and its inputs: patterns of paths.
    checks: Vec<String>,
    /// The memory that it takes.
    needs: Needs,
    /// The directories of the repository that it reads to write.
    sees: Vec<String>,
    /// Whether only the cycle has it make everything again to check it (`layout::Generates`).
    in_the_cycle: bool,
}

impl Generator {
    /// What has to be known of it to say whether it has written already.
    fn own(&self) -> Own<'_> {
        Own { package: &self.package, writes: &self.writes, reads: &self.reads, sees: &self.sees }
    }

    /// Whether it reads what another one writes.
    fn is_behind(&self, other: &Generator) -> bool {
        let is_in = |seen: &String, writes: &String| {
            let seen = format!("{seen}/");
            writes.starts_with(&seen) || seen.starts_with(writes.as_str())
        };
        self.sees.iter().any(|seen| other.writes.iter().any(|writes| is_in(seen, writes)))
    }

    /// What it is asked with to check itself.
    fn check(&self, which: &Which) -> &'static [&'static str] {
        match which {
            Which::All | Which::These(_) if self.in_the_cycle => &["gen", "--check", "--whole"],
            _ => &["gen", "--check"],
        }
    }
}

/// The main project's.
const GENERATORS: &[(&str, &[&str], bool, &[&str])] = &[
    ("unicode", &["lean/EcmaEngine/Gen/Unicode/"], false, &["unicode"]),
    // ECMA-262 and the texts of the web are in `spec-data/`. The grammar of Web IDL is taken from its page, and the names, labels and indexes of the Encoding Standard from its page and the
    // files beside it, the rules of the Public Suffix List from its file for the URL Standard. ECMA-262's own text says which operations a text that came after it can name. Of a text whose words must not
    // be here it writes nothing where that is not.
    (
        "notation",
        &["lean/Ecma/Gen/", "lean/Web/Gen/", "lean/Intl/Gen/"],
        true,
        &[
            "public-suffix-list",
            "ecma262",
            "ecma262-draft",
            "ecma402",
            "ecma404",
            "encoding",
            "tc39-await-dictionary",
            "tc39-defer-import-eval",
            "tc39-error-capturestacktrace",
            "tc39-error-stack-accessor",
            "tc39-import-text",
            "tc39-intl-era-monthcode",
            "tc39-legacy-function-reflection",
            "tc39-nonextensible-applies-to-private",
            "tc39-regexp-buffer-boundaries",
            "tc39-regexp-legacy-features",
            "tc39-source-phase-imports",
            "tc39-temporal",
            "webidl",
        ],
    ),
    // What Node's own JavaScript asks of C++.
    ("node-source", &["lean/Node/Gen/"], false, &["node-source", "zig"]),
];

/// What the check of one of these reads besides its data and its inputs. The notation's holds the steps of the web's texts to what their host defines, and to what the machine takes (`crates/notation/src/web/{names,kinds}.rs`).
const CHECKS: &[(&str, &[&str])] = &[(
    "notation",
    &[
        "lean/Web/*.lean",
        "lean/Web/Assembly/*.lean",
        "lean/Web/Gpu/*.lean",
        "lean/Web/Idl/*.lean",
        "lean/Run/Interfaces.lean",
    ],
)];

/// Every generator: those above, and the crates of the main project and of the sub-projects that say so in their `Cargo.toml`.
fn generators(tree: &Tree) -> Result<Vec<Generator>> {
    let of_main = GENERATORS.iter().map(|&(package, writes, transcribes, reads)| Generator {
        package: package.to_string(),
        writes: writes.iter().map(|directory| directory.to_string()).collect(),
        transcribes,
        reads: reads.iter().map(|input| input.to_string()).collect(),
        checks: CHECKS
            .iter()
            .filter(|(of, _)| *of == package)
            .flat_map(|(_, all)| *all)
            .map(|one| one.to_string())
            .collect(),
        // It has all texts of the web at once, and makes everything twice when it checks.
        needs: if package == "notation" { Needs { megabytes: 6_500, of_each: 0 } } else { Needs::default() },
        sees: Vec::new(),
        in_the_cycle: false,
    });
    let of_crate = |own: layout::Crate| {
        let layout::Generates { writes, transcribes, reads, checks, takes, sees, in_the_cycle } =
            own.metadata.generates?;
        // The main project's own folder is the root.
        let folder = layout::folder(own.sub_project);
        let writes = writes.iter().map(|directory| format!("{folder}{directory}")).collect();
        let checks = checks.iter().map(|pattern| from_the_root(&folder, pattern)).collect();
        let needs = takes.unwrap_or_default();
        let sees = sees.iter().map(|path| format!("{folder}{path}")).collect();
        Some(Generator { package: own.name, writes, transcribes, reads, checks, needs, sees, in_the_cycle })
    };
    let all: Vec<Generator> =
        of_main.chain(layout::all_crates(tree)?.into_iter().filter_map(of_crate)).collect();
    write_apart(&all)?;
    Ok(all)
}

/// A pattern of `checks` in the crate of a sub-project: from its folder, or from the root of the repository with a `/` before it.
pub fn from_the_root(folder: &str, pattern: &str) -> String {
    pattern.strip_prefix('/').map_or_else(|| format!("{folder}{pattern}"), str::to_string)
}

/// An error when a directory is no `Gen/`, or when one is written twice or inside of another one.
fn write_apart(all: &[Generator]) -> Result<()> {
    let written: Vec<(&str, &str)> = all
        .iter()
        .flat_map(|generator| {
            generator.writes.iter().map(|writes| (generator.package.as_str(), writes.as_str()))
        })
        .collect();
    for (i, (package, writes)) in written.iter().enumerate() {
        ensure!(
            is_generated(writes) && writes.ends_with('/'),
            "{package} writes {writes}, which is no `Gen/`"
        );
        let mut others = written.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, other)| other);
        if let Some((other, inside)) = others.find(|(_, other)| other.starts_with(writes)) {
            bail!("{other} writes {inside}, and {package} writes {writes}: that is one place");
        }
    }
    Ok(())
}

/// The programs that generate Lean: each package, and where its `main.rs` is, in `crates/` or in that of a
/// sub-project.
#[cfg(test)]
pub fn sources(tree: &Tree) -> Vec<(String, String)> {
    let find = |package: String| {
        let main = format!("{package}/src/main.rs");
        let path = layout::under(tree, "crates/").find(|(_, inside)| *inside == main);
        let path = path.unwrap_or_else(|| panic!("no program {package}")).0.to_string();
        (package, path)
    };
    generators(tree).unwrap().into_iter().map(|generator| find(generator.package)).collect()
}

/// `cargo xtask gen [--check] [--coverage] [<name>…]`: those that have to, or the named ones whatever they read.
pub fn generate(repo: &Repo, args: &Args) -> Result<Verdict> {
    let all = generators(&Tree::load(repo)?)?;
    let is_called = |generator: &Generator, name: &String| {
        generator.package == *name || generator.writes.iter().any(|writes| library_of(writes) == name)
    };
    for name in &args.positional {
        let packages: Vec<&str> = all.iter().map(|generator| generator.package.as_str()).collect();
        let is_one = all.iter().any(|generator| is_called(generator, name));
        ensure!(
            is_one,
            "nothing generates `{name}`: there are {}, and the libraries that they write",
            packages.join(", ")
        );
    }
    let is_named = |generator: &&Generator| args.positional.iter().any(|name| is_called(generator, name));
    let these: BTreeSet<String> =
        all.iter().filter(is_named).map(|generator| generator.package.clone()).collect();
    ensure!(these.is_empty() || !args.flag("all"), "either `--all` or some by their names");
    let which = match these.is_empty() {
        true if args.flag("all") => Which::All,
        true => Which::Changed,
        false => Which::These(these),
    };
    let mut good = match args.flag("check") {
        true => check(repo, &which)?,
        false => write_which(repo, &which)?,
    } == Verdict::Pass;
    if args.flag("coverage") {
        let (programs, args) = (Programs::build(repo)?, ["gen", "--coverage"]);
        for generator in all.iter().filter(|own| own.transcribes && which.is_for(&own.package)) {
            let status = programs.command(&generator.package).args(args).status().context("starting it")?;
            good &= verdict(generator, &args, status)? == Verdict::Pass;
        }
    }
    Ok(Verdict::pass_if(good))
}

/// Which generators are asked.
pub enum Which {
    /// All of them, whatever they read: for a cycle.
    All,
    /// Those that can say something else than a landing has seen.
    Changed,
    /// These, whatever they read, by their packages.
    These(BTreeSet<String>),
}

impl Which {
    fn is_for(&self, package: &str) -> bool {
        match self {
            Which::These(these) => these.contains(package),
            Which::All | Which::Changed => true,
        }
    }
}

/// What a commit has of the generated Lean, and which generators are other ones since.
struct AtBase {
    commit: String,
    changed: Differences,
    /// Its files in the directories of generators.
    files: BTreeSet<String>,
    /// Those that are another one now or gone, and those that it does not have.
    others: BTreeSet<String>,
}

impl AtBase {
    /// The commit that this checkout comes from: where it left the main branch, for a landing has held that to its generators. None where there is no main branch.
    fn of(repo: &Repo, tree: &Tree) -> Result<Option<AtBase>> {
        repo.merge_base().ok().map(|base| AtBase::at(repo, tree, base)).transpose()
    }

    fn at(repo: &Repo, tree: &Tree, commit: String) -> Result<AtBase> {
        let changed = reach::generators_since(repo, tree, &commit, gates::changed(repo, &commit)?)?;
        let directories: Vec<String> = generators(tree)?.into_iter().flat_map(|own| own.writes).collect();
        let list = |args: &[&str]| -> Result<BTreeSet<String>> {
            let list = repo::output(repo.command("git").args(args).arg("--").args(&directories))?;
            Ok(list.split('\0').filter(|path| !path.is_empty()).map(str::to_string).collect())
        };
        let files = list(&["ls-tree", "-r", "-z", "--name-only", &commit])?;
        let mut others = list(&["diff", "--name-only", "--no-renames", "-z", &commit])?;
        // Those that git ignores too: an earlier branch can have left them.
        others.extend(list(&["ls-files", "-z", "--others"])?);
        Ok(AtBase { commit, changed, files, others })
    }

    /// Whether it has all that a generator writes, and that would be the same now.
    fn has(&self, generator: &Generator) -> bool {
        let is_there = |writes: &String| {
            self.files.range(writes.clone()..).next().is_some_and(|path| path.starts_with(writes.as_str()))
        };
        !self.changed.generators.contains(&generator.package) && generator.writes.iter().all(is_there)
    }

    /// What is another one in these directories though nothing changes it.
    fn others_in(&self, generator: &Generator) -> Vec<&String> {
        let is_its = |path: &&String| generator.writes.iter().any(|writes| path.starts_with(writes.as_str()));
        self.others.iter().filter(is_its).collect()
    }

    /// Have the files of these generators be as the commit has them, whatever somebody has done to them or another branch has left there.
    fn put_back(&self, repo: &Repo, generators: &[&Generator]) -> Result<Vec<String>> {
        let others: BTreeSet<&String> = generators.iter().flat_map(|own| self.others_in(own)).collect();
        let (known, left): (Vec<&String>, Vec<&String>) =
            others.iter().copied().partition(|path| self.files.contains(*path));
        for some in known.chunks(500) {
            let mut restore = repo.command("git");
            restore.args(["restore", "--worktree", &format!("--source={}", self.commit), "--"]).args(some);
            repo::output(&mut restore)?;
        }
        for path in &left {
            std::fs::remove_file(repo.path(path)).with_context(|| format!("removing {path}"))?;
        }
        Ok(others.into_iter().cloned().collect())
    }

    /// The first digits of the commit.
    fn name(&self) -> &str {
        &self.commit[..self.commit.len().min(9)]
    }
}

/// What the generators of a checkout have to do before anybody looks at their Lean.
struct ToDo<'a> {
    writing: Vec<&'a Generator>,
    /// Those whose Lean is as a commit has it, with that commit.
    committed: Vec<&'a Generator>,
    /// Those that have written here before what they would write now.
    written: Vec<&'a Generator>,
    /// The files that were put back.
    put_back: Vec<String>,
}

impl<'a> ToDo<'a> {
    fn of(
        repo: &Repo,
        tree: &Tree,
        generators: &'a [Generator],
        base: Option<&AtBase>,
        which: &Which,
        remembered: &Remembered,
    ) -> Result<ToDo<'a>> {
        let all = generators.iter().filter(|own| which.is_for(&own.package));
        let is_committed =
            |own: &&Generator| matches!(which, Which::Changed) && base.is_some_and(|base| base.has(own));
        let (committed, open): (Vec<_>, Vec<_>) = all.partition(is_committed);
        let put_back = base.map(|base| base.put_back(repo, &committed)).transpose()?.unwrap_or_default();
        let has_written = |own: &&Generator| -> Result<bool> {
            Ok(matches!(which, Which::Changed) && remembered.has(repo, tree, own.own())?)
        };
        let has_written = in_parallel(&open, has_written).into_iter().collect::<Result<Vec<bool>>>()?;
        let (written, writing): (Vec<_>, Vec<_>) =
            open.into_iter().zip(has_written).partition(|(_, has_written)| *has_written);
        let only = |all: Vec<(&'a Generator, bool)>| all.into_iter().map(|(own, _)| own).collect();
        let (mut writing, mut written): (Vec<&Generator>, Vec<&Generator>) = (only(writing), only(written));
        let mut committed = committed;
        add_those_behind(&mut writing, &mut [&mut committed, &mut written]);
        Ok(ToDo { writing, committed, written, put_back })
    }
}

/// Those that read what one of these writes have to write too: what they read is another one then, and nobody knows that before it is there.
fn add_those_behind<'a>(writing: &mut Vec<&'a Generator>, others: &mut [&mut Vec<&'a Generator>]) {
    loop {
        let is_behind = |own: &&Generator| writing.iter().any(|other| own.is_behind(other));
        let found: Vec<&'a Generator> =
            others.iter().flat_map(|others| others.iter().copied().filter(|own| is_behind(own))).collect();
        if found.is_empty() {
            return;
        }
        for others in &mut *others {
            others.retain(|own| !found.iter().any(|found| found.package == own.package));
        }
        writing.extend(found);
    }
}

/// These in turns, in which all of one write at the same time: one that reads what another one writes comes in a turn behind that one's.
fn in_turns<'a>(writing: &[&'a Generator]) -> Result<Vec<Vec<&'a Generator>>> {
    let (mut turns, mut left) = (Vec::new(), writing.to_vec());
    while !left.is_empty() {
        let waits = |own: &&Generator| left.iter().any(|other| own.is_behind(other));
        let (waiting, now): (Vec<_>, Vec<_>) = left.iter().copied().partition(waits);
        ensure!(!now.is_empty(), "each of these generators reads what another one writes: {}", names(&left));
        turns.push(now);
        left = waiting;
    }
    Ok(turns)
}

/// What is not here of what these generators read, by their packages. None of them may write then: its files are committed, and a program that goes on without a text takes away what is made of it. On Jan 1 2027 the
/// notation's took 208 files away without a word, where a proposal had just come and nobody had fetched it, and the next commit would have had them gone.
fn not_fetched(versions: &Versions, generators: &[&Generator]) -> Result<BTreeMap<String, Vec<String>>> {
    let set = versions.set(DEFAULT_SET)?;
    let gone: BTreeMap<&str, Vec<String>> =
        set.picks().fold(BTreeMap::new(), |mut gone, (input, version, _)| {
            let why = versions.fetched(input, version).err().map(|why| why.to_string());
            gone.entry(input).or_insert_with(Vec::new).extend(why);
            gone
        });
    let of = |own: &&Generator| -> (String, Vec<String>) {
        let all = own.reads.iter().filter_map(|input| gone.get(input.as_str()));
        (own.package.clone(), all.flatten().cloned().collect())
    };
    Ok(generators.iter().map(of).filter(|(_, gone)| !gone.is_empty()).collect())
}

/// The same for the inputs of a checkout; nothing where it pins none.
fn not_fetched_here(repo: &Repo, generators: &[&Generator]) -> Result<BTreeMap<String, Vec<String>>> {
    match generators.is_empty() || !repo.path("external.toml").is_file() {
        true => Ok(BTreeMap::new()),
        false => not_fetched(&Versions::load(&repo.root)?, generators),
    }
}

/// What to say of a generator that lacks these.
fn writes_nothing(package: &str, gone: &[String]) -> String {
    format!(
        "{package} writes nothing, and its files stay as they are, for it reads what is not here: {}",
        gone.join("; ")
    )
}

/// The names of generators in a line.
fn names(generators: &[&Generator]) -> String {
    generators.iter().map(|own| own.package.as_str()).collect::<Vec<_>>().join(", ")
}

/// Where the crates of the generators are, and those of this project that they are built from by the lock file, each with a `/` at the end.
pub fn directories(tree: &Tree) -> Result<BTreeSet<String>> {
    directories_of(tree, generators(tree)?.into_iter().map(|generator| generator.package).collect())
}

/// The same for these crates.
pub fn directories_of(tree: &Tree, packages: Vec<String>) -> Result<BTreeSet<String>> {
    let crates: BTreeMap<String, String> =
        layout::all_crates(tree)?.into_iter().map(|own| (own.name, own.directory)).collect();
    let lock = tree.files.get("Cargo.lock").context("no Cargo.lock")?;
    let lock: toml::Table = lock.parse().context("reading Cargo.lock")?;
    let needs = |package: &str| -> Vec<String> {
        let all = lock.get("package").and_then(toml::Value::as_array).into_iter().flatten();
        let own = all.filter(|entry| entry.get("name").and_then(toml::Value::as_str) == Some(package));
        let needs = own.filter_map(|entry| entry.get("dependencies")?.as_array()).flatten();
        // `serde`, or `serde 1.0.219` where there are several.
        needs.filter_map(|one| one.as_str()?.split(' ').next()).map(str::to_string).collect()
    };
    let mut open = packages;
    let mut found = BTreeSet::new();
    while let Some(package) = open.pop() {
        let directory = crates.get(&package).with_context(|| format!("no crate {package}"))?;
        if found.insert(directory.clone()) {
            open.extend(needs(&package).into_iter().filter(|name| crates.contains_key(name)));
        }
    }
    Ok(found)
}

/// The crates that generate Lean whose check reads one of these files, though it writes nothing from it.
pub fn holding(tree: &Tree, files: &[String]) -> Result<BTreeSet<String>> {
    let reads = |generator: &Generator| {
        files.iter().any(|path| generator.checks.iter().any(|pattern| gates::matches(pattern, path)))
    };
    Ok(generators(tree)?.into_iter().filter(reads).map(|generator| generator.package).collect())
}

/// The crates that generate Lean, each with the directories that it writes.
pub fn packages(tree: &Tree) -> Result<BTreeMap<String, Vec<String>>> {
    Ok(generators(tree)?.into_iter().map(|generator| (generator.package, generator.writes)).collect())
}

/// Have the programs of these packages write in another place, which has what they read; those that don't, each with what it says.
pub fn write_in(programs: &Programs, place: &Repo, packages: &[&str]) -> Result<BTreeMap<String, String>> {
    let write = |package: &str| -> Result<Option<String>> {
        let output = programs.command(package).arg("gen").current_dir(&place.root).output();
        let output = output.with_context(|| format!("running {package}"))?;
        let said = String::from_utf8_lossy(&output.stderr).trim().to_string();
        Ok((!output.status.success()).then_some(said))
    };
    let ended: Vec<Result<Option<String>>> = std::thread::scope(|scope| {
        let running: Vec<_> = packages.iter().map(|package| scope.spawn(move || write(package))).collect();
        running.into_iter().map(|one| one.join().expect("no generator panics here")).collect()
    });
    let ended =
        packages.iter().zip(ended).map(|(package, ended)| Ok(ended?.map(|why| (package.to_string(), why))));
    Ok(ended.collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
}

/// The inputs that each generator reads to write, by its package.
pub fn reads(tree: &Tree) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let of = |generator: Generator| (generator.package, generator.reads.into_iter().collect());
    Ok(generators(tree)?.into_iter().map(of).collect())
}

/// The directories of the repository that each generator reads to write, by its package.
pub fn sees(tree: &Tree) -> Result<BTreeMap<String, Vec<String>>> {
    Ok(generators(tree)?.into_iter().map(|generator| (generator.package, generator.sees)).collect())
}

/// The generators that this landing leaves to the cycle, which has them make everything again; none where no landing goes on.
pub fn left_to_the_cycle(tree: &Tree) -> Result<BTreeSet<String>> {
    Ok(if is_there() { in_the_cycle(tree)? } else { BTreeSet::new() })
}

/// The generators that take too long for a landing.
fn in_the_cycle(tree: &Tree) -> Result<BTreeSet<String>> {
    let own = generators(tree)?.into_iter().filter(|generator| generator.in_the_cycle);
    Ok(own.map(|generator| generator.package).collect())
}

/// The library that a directory of generated modules is in.
pub fn library_of(directory: &str) -> &str {
    let inside = layout::inside(directory, "lean/").unwrap_or_default();
    inside.split('/').next().unwrap_or_default()
}

/// The libraries that the modules of each library import.
fn imports_of(modules: &[Module]) -> BTreeMap<&str, BTreeSet<String>> {
    let mut of: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for module in modules {
        let imports = lean::header(&module.text).imports.into_iter();
        let others = imports.map(|import| import.module.split('.').next().unwrap_or_default().to_string());
        of.entry(module.library()).or_default().extend(others.filter(|library| deps::is_library(library)));
    }
    of
}

/// These libraries, and those that their modules import, however indirectly.
fn with_imports(of: &BTreeMap<&str, BTreeSet<String>>, libraries: &BTreeSet<String>) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let mut open: Vec<String> = libraries.iter().cloned().collect();
    while let Some(library) = open.pop() {
        if found.insert(library.clone()) {
            open.extend(of.get(library.as_str()).into_iter().flatten().cloned());
        }
    }
    found
}

/// What is not made here, for nobody can fetch its text, and each person gets a copy of their own (`by-hand`).
#[derive(Debug, Default)]
pub struct Lacking {
    /// Each input that is not here, with what is said of it.
    inputs: BTreeMap<String, String>,
    /// The libraries of which git does not have what is made from it, and those that import them: they are not there.
    pub libraries: BTreeSet<String>,
    /// All libraries that are made from it, and those that import them.
    pub without_text: BTreeSet<String>,
    /// The generators that do not write.
    packages: BTreeSet<String>,
}

impl Lacking {
    /// What to say of a check that goes without them; nothing when everything is here.
    pub fn says(&self) -> Option<String> {
        let inputs: Vec<&str> = self.inputs.values().map(String::as_str).collect();
        let list = |names: &BTreeSet<String>| names.iter().cloned().collect::<Vec<_>>().join(", ");
        // What git has of it is there and is built. Only whether its generator would still write it, nobody can say here.
        let what = match self.libraries.is_empty() {
            true => format!("what {} would write, whose texts are not here", list(&self.packages)),
            false => format!("{}, made from texts that are not here", list(&self.libraries)),
        };
        (!self.inputs.is_empty()).then(|| format!("without {what} ({})", inputs.join("; ")))
    }

    /// Leave in a file which libraries are not made: the readers of texts ask for the modules that others import.
    fn say_to_readers(&self, repo: &Repo) -> Result<()> {
        let said = repo.path(units::NOT_MADE);
        std::fs::create_dir_all(said.parent().context("a file is in a directory")?)?;
        let libraries: String = self.libraries.iter().map(|library| format!("{library}\n")).collect();
        std::fs::write(&said, libraries).with_context(|| format!("writing {}", said.display()))
    }

    /// Whether this executable of Lake cannot be built here.
    pub fn has_program(&self, tree: &Tree, executable: &str) -> Result<bool> {
        if self.libraries.is_empty() {
            return Ok(false);
        }
        let root = own_suites::root(tree, executable)?.unwrap_or_default();
        Ok(self.libraries.contains(root.split('.').next().unwrap_or_default()))
    }

    /// Whether this generator does not write here.
    pub fn has(&self, package: &str) -> bool {
        self.packages.contains(package)
    }

    /// The libraries that cannot be made here and are what a change is about, so that nobody would check it: it is in them, in what writes them,
    /// in how Lake builds them, or in a suite, a comparison or an example that runs them. What only reaches them, such as a crate that others
    /// are built from too or a library that they import, is told and is no part of this.
    pub fn of_change(&self, tree: &Tree, changed: &Differences) -> Result<BTreeSet<String>> {
        if self.packages.is_empty() {
            return Ok(BTreeSet::new());
        }
        let has = |start: &str| changed.files.iter().any(|path| path.starts_with(start));
        let first = |module: &str| module.split('.').next().unwrap_or_default().to_string();
        let mut found: BTreeSet<String> = changed.lake.libraries.clone();
        found.extend(changed.lake.programs.values().map(|root| first(root)));
        let is_module = |path: &&String| path.ends_with(".lean") && layout::inside(path, "lean/").is_some();
        found.extend(
            changed.files.iter().filter(is_module).map(|path| Module::new(path, "").library().to_string()),
        );
        let crates: BTreeMap<String, String> =
            layout::all_crates(tree)?.into_iter().map(|own| (own.name, own.directory)).collect();
        let all = generators(tree)?;
        let mut generated = BTreeSet::new();
        for generator in all.iter().filter(|generator| self.has(&generator.package)) {
            let folder = generator.writes.first().map_or("", |writes| layout::part(writes).0);
            // What it generates from beside its inputs, but for what is of a text that only another one reads.
            let is_data = |path: &String| {
                let Some((text, _)) =
                    path.strip_prefix(&format!("{folder}spec-data/")).and_then(|rest| rest.split_once('/'))
                else {
                    return false;
                };
                let reads = |generator: &Generator| generator.reads.iter().any(|input| input == text);
                reads(generator) || !folder.is_empty() && !all.iter().any(reads)
            };
            if crates.get(&generator.package).is_some_and(|directory| has(directory))
                || changed.files.iter().any(is_data)
                || generator.reads.iter().any(|input| changed.inputs.contains(input))
                || generator.writes.iter().any(|writes| has(writes))
            {
                // Its library is there without the text when git has it, and nobody here knows what it would write now.
                let has_library =
                    generator.writes.iter().all(|writes| !self.libraries.contains(library_of(writes)));
                let libraries = generator.writes.iter().map(|writes| library_of(writes).to_string());
                match has_library {
                    true => drop(generated.insert(generator.package.clone())),
                    false => found.extend(libraries),
                }
            }
        }
        for own in layout::all_crates(tree)? {
            let folder = layout::folder(own.sub_project);
            // The tests of a folder with other libraries can be theirs.
            let is_whole = !folder.is_empty()
                && layout::libraries(&folder).iter().all(|library| self.libraries.contains(*library));
            let of_suites = own.metadata.suites.iter().map(|(name, suite)| (name, &suite.runner));
            let of_comparisons = own.metadata.comparisons.iter().map(|(name, one)| (name, &one.runner));
            for (name, runner) in of_suites.chain(of_comparisons) {
                let expected = format!("{folder}tests/expectations/{name}/");
                if has(&own.directory) || has(&expected) || is_whole && has(&format!("{folder}tests/")) {
                    found.extend(own_suites::root(tree, runner)?.map(|root| first(&root)));
                }
            }
        }
        for path in changed.files.iter().filter(|path| path.ends_with("README.md")) {
            found.extend(readmes::libraries_of(tree, path));
        }
        found.retain(|library| self.libraries.contains(library));
        found.extend(generated);
        Ok(found)
    }

    /// An error when one of these libraries cannot be made here, or one of these generators cannot be asked.
    pub fn refuse(&self, names: &BTreeSet<String>) -> Result<()> {
        let is_one = |name: &&String| self.libraries.contains(*name) || self.packages.contains(*name);
        let wanted: Vec<&str> = names.iter().filter(is_one).map(String::as_str).collect();
        let how: Vec<&str> = self.inputs.values().map(String::as_str).collect();
        ensure!(wanted.is_empty(), "{} needs a text that is not here: {}", wanted.join(", "), how.join("; "));
        Ok(())
    }
}

/// Whether git has something in a directory of generated Lean, or will when all is added that it does not ignore.
fn is_in(tree: &Tree, writes: &str) -> bool {
    tree.under(writes, "").next().is_some()
}

/// The inputs that people get by hand.
fn by_hand(versions: &Versions) -> BTreeSet<String> {
    let is_one = |pin: &versions::Version| pin.by_hand.is_some();
    versions
        .inputs()
        .filter(|(_, input)| input.versions.values().any(is_one))
        .map(|(name, _)| name.to_string())
        .collect()
}

/// These libraries, and those that import one of them, however indirectly.
fn with_importers(modules: &[Module], libraries: BTreeSet<String>) -> BTreeSet<String> {
    let of = imports_of(modules);
    let all: BTreeSet<String> =
        of.keys().map(|library| library.to_string()).chain(libraries.iter().cloned()).collect();
    let has_one = |library: &String| !with_imports(&of, &[library.clone()].into()).is_disjoint(&libraries);
    all.into_iter().filter(has_one).collect()
}

/// The libraries that are made from a text that nobody can fetch and that git does not have, or import one that is: a build of everything has none of them, wherever it
/// runs.
pub fn made_by_hand(repo: &Repo, tree: &Tree, modules: &[Module]) -> Result<BTreeSet<String>> {
    of_copies(repo, tree, modules, &|writes| !is_in(tree, writes))
}

/// The libraries that are made from a text that nobody can fetch, in such directories, and those that import one.
fn of_copies(
    repo: &Repo,
    tree: &Tree,
    modules: &[Module],
    is_asked: &dyn Fn(&str) -> bool,
) -> Result<BTreeSet<String>> {
    if !tree.files.contains_key("external.toml") {
        return Ok(BTreeSet::new());
    }
    let inputs = by_hand(&Versions::load(&repo.root)?);
    if inputs.is_empty() {
        return Ok(BTreeSet::new());
    }
    let reads_one = |generator: &Generator| generator.reads.iter().any(|input| inputs.contains(input));
    let own = generators(tree)?.into_iter().filter(reads_one).flat_map(|generator| generator.writes);
    let own = own.filter(|writes| is_asked(writes)).map(|writes| library_of(&writes).to_string());
    Ok(with_importers(modules, own.collect()))
}

/// The libraries that are made from a copy of somebody's own that is here, whether git has them or not: what they say can be in that text and in no other.
pub fn made_from_copies_here(repo: &Repo) -> Result<BTreeSet<String>> {
    let mut libraries = of_copies(repo, &Tree::load(repo)?, &modules::load(repo)?, &|_| true)?;
    let lacking = lacking(repo)?;
    libraries.retain(|library| !lacking.without_text.contains(library));
    Ok(libraries)
}

/// Those of them that can be made here, for their text is here.
pub fn made_by_hand_here(repo: &Repo) -> Result<BTreeSet<String>> {
    let modules = modules::load(repo)?;
    let mut libraries = made_by_hand(repo, &Tree::load(repo)?, &modules)?;
    if !libraries.is_empty() {
        let lacking = lacking(repo)?;
        let has_begun = |library: &String| modules.iter().any(|module| module.library() == library);
        libraries.retain(|library| has_begun(library) && !lacking.libraries.contains(library));
    }
    Ok(libraries)
}

/// What cannot be made here. An input that `fetch` brings is missing by mistake, and its generator says so.
pub fn lacking(repo: &Repo) -> Result<Lacking> {
    if !repo.path("external.toml").is_file() {
        return Ok(Lacking::default());
    }
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(DEFAULT_SET)?;
    let mut inputs = BTreeMap::new();
    for name in by_hand(&versions) {
        if set.if_there(&name)?.is_none() {
            // That it is not here, or that what is here is an old copy, and how to get it.
            let why = set.directory(&name).err().map_or(String::new(), |why| why.to_string());
            inputs.insert(name, why);
        }
    }
    if inputs.is_empty() {
        return Ok(Lacking::default());
    }
    let tree = Tree::load(repo)?;
    let reads_one = |generator: &Generator| generator.reads.iter().any(|input| inputs.contains_key(input));
    let own: Vec<Generator> = generators(&tree)?.into_iter().filter(reads_one).collect();
    // Of a text whose Lean nobody makes, nothing is missing.
    inputs.retain(|name, _| own.iter().any(|generator| generator.reads.contains(name)));
    if own.is_empty() {
        return Ok(Lacking::default());
    }
    let modules = modules::load(repo)?;
    let made_in = |is_asked: &dyn Fn(&str) -> bool| {
        let writes = own.iter().flat_map(|generator| &generator.writes).filter(|writes| is_asked(writes));
        let libraries: BTreeSet<String> = writes.map(|writes| library_of(writes).to_string()).collect();
        if libraries.is_empty() { libraries } else { with_importers(&modules, libraries) }
    };
    let (libraries, without_text) = (made_in(&|writes| !is_in(&tree, writes)), made_in(&|_| true));
    let packages = own.iter().map(|generator| generator.package.clone()).collect();
    Ok(Lacking { inputs, libraries, without_text, packages })
}

/// The generators that write modules of one of these libraries.
fn of_libraries<'a>(generators: &'a [Generator], libraries: &BTreeSet<String>) -> Vec<&'a Generator> {
    let is_one = |generator: &&Generator| {
        generator.writes.iter().any(|directory| libraries.contains(library_of(directory)))
    };
    generators.iter().filter(is_one).collect()
}

/// The inputs that these libraries and what they import are generated from, or every library without one.
pub fn inputs_of(repo: &Repo, libraries: &[String]) -> Result<BTreeSet<String>> {
    for name in libraries {
        let like = deps::libraries().find(|library| library.eq_ignore_ascii_case(name));
        let like = like.map_or(String::new(), |library| format!("; there is `{library}`"));
        ensure!(deps::is_library(name), "no library is called `{name}`{like}");
    }
    let generators = generators(&Tree::load(repo)?)?;
    let mut own: Vec<&Generator> = generators.iter().collect();
    if !libraries.is_empty() {
        let libraries =
            with_imports(&imports_of(&modules::load(repo)?), &libraries.iter().cloned().collect());
        own = of_libraries(&generators, &libraries);
    }
    Ok(own.into_iter().flat_map(|generator| generator.reads.iter().cloned()).collect())
}

/// Write what these targets of Lake need, so that nobody has to have the inputs of the others: the modules of their libraries, and of
/// those that they import. Without one, and for a target that is no library, no module of one and no program, that is everything. What
/// no generator writes is removed, as `write` does.
pub fn write_for(repo: &Repo, targets: &[&str]) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let library = |target: &&str| -> Result<Option<String>> {
        let name = target.trim_start_matches('+').split(':').next().unwrap_or_default();
        let module = own_suites::root(&tree, name)?.unwrap_or_else(|| name.to_string());
        let library = module.split('.').next().unwrap_or_default();
        Ok(deps::is_library(library).then(|| library.to_string()))
    };
    let libraries: Option<BTreeSet<String>> = targets.iter().map(library).collect::<Result<_>>()?;
    let Some(libraries) = libraries.filter(|libraries| !libraries.is_empty()) else { return write(repo) };
    let needs = |libraries: &BTreeSet<String>| -> Result<BTreeSet<String>> {
        Ok(with_imports(&imports_of(&modules::load(repo)?), libraries))
    };
    if is_there() {
        lacking(repo)?.refuse(&needs(&libraries)?)?;
        return Ok(Verdict::Pass);
    }
    // Of a text that is not here, nothing that an earlier copy has made stays, unless git has it.
    let (there, lacking) = there(repo)?;
    let base = AtBase::of(repo, &tree)?;
    let mut written = BTreeSet::new();
    loop {
        // What a generated module imports is known when it is there.
        let needed = needs(&libraries)?;
        lacking.refuse(&needed)?;
        let mut next: Vec<Generator> = of_libraries(&there, &needed).into_iter().cloned().collect();
        next.retain(|generator| written.insert(generator.package.clone()));
        if next.is_empty() {
            remove_left_over(repo, &generators(&tree)?)?;
            return Ok(Verdict::Pass);
        }
        if write_these(repo, &tree, &next, base.as_ref(), &Which::Changed, false)? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
    }
}

/// A landing says with this to the steps that it starts that it has written what is generated, and which process it is. They run side by side, and
/// nobody writes a module while another one reads it. It counts only for a process that this landing itself has started.
const WRITTEN_BY: &str = "LEAN_WEB_GENERATED_BY";

/// Tell a command that this process starts that everything is written.
pub fn is_written(command: &mut Command) -> &mut Command {
    command.env(WRITTEN_BY, std::process::id().to_string())
}

fn has_written(said: Option<&str>, parent: u32) -> bool {
    said.is_some_and(|said| said == parent.to_string())
}

/// Whether whoever has started this process has written everything, and nothing is to be written now.
pub fn is_there() -> bool {
    has_written(std::env::var(WRITTEN_BY).ok().as_deref(), std::os::unix::process::parent_id())
}

/// The generators that can write here. What the others wrote when their text was here is removed, unless git has it: it would be read as if it were of now.
fn there(repo: &Repo) -> Result<(Vec<Generator>, Lacking)> {
    let lacking = lacking(repo)?;
    let tree = Tree::load(repo)?;
    let (gone, there): (Vec<_>, Vec<_>) =
        generators(&tree)?.into_iter().partition(|own| lacking.has(&own.package));
    let gone = gone.iter().flat_map(|generator| &generator.writes).filter(|writes| !is_in(&tree, writes));
    for directory in gone.map(|writes| repo.path(writes)) {
        if directory.is_dir() {
            std::fs::remove_dir_all(&directory)
                .with_context(|| format!("removing {}", directory.display()))?;
        }
    }
    lacking.say_to_readers(repo)?;
    Ok((there, lacking))
}

/// Have the generated Lean be what the generators make of what is here now: each that is another one, or has other data or inputs, writes, and the files of the others are as they are committed.
/// What no generator writes is removed: Lake would build it.
pub fn write(repo: &Repo) -> Result<Verdict> {
    write_which(repo, &Which::Changed)
}

fn write_which(repo: &Repo, which: &Which) -> Result<Verdict> {
    if is_there() {
        return Ok(Verdict::Pass);
    }
    let (generators, lacking) = there(repo)?;
    if let Which::These(these) = which {
        lacking.refuse(these)?;
    }
    let tree = Tree::load(repo)?;
    let base = AtBase::of(repo, &tree)?;
    let verdict = write_these(repo, &tree, &generators, base.as_ref(), which, true)?;
    if verdict == Verdict::Pass {
        remove_left_over(repo, &self::generators(&tree)?)?;
    }
    if let Some(without) = lacking.says() {
        println!("gen: {without}");
    }
    Ok(verdict)
}

/// Have those of these generators write that have to, all at the same time, each saying what it has to say in one piece, and say of all of them what they did. With `is_all` they are built with
/// the other programs that a check needs; without it only these are built, and nothing when none writes.
fn write_these(
    repo: &Repo,
    tree: &Tree,
    generators: &[Generator],
    base: Option<&AtBase>,
    which: &Which,
    is_all: bool,
) -> Result<Verdict> {
    let ToDo { mut writing, committed, written, put_back } =
        ToDo::of(repo, tree, generators, base, which, &Remembered::at(repo))?;
    say_put_back(&put_back, base);
    let gone = not_fetched_here(repo, &writing)?;
    gone.iter().for_each(|(package, gone)| println!("gen: {}", writes_nothing(package, gone)));
    writing.retain(|own| !gone.contains_key(&own.package));
    let mut good = gone.is_empty();
    if !writing.is_empty() {
        let programs = match is_all {
            true => Programs::build(repo)?,
            false => {
                let packages = writing.iter().map(|generator| generator.package.clone()).collect();
                Programs::build_these(repo, &packages)?
            }
        };
        let (mut times, mut have_written) = (Vec::new(), true);
        for now in in_turns(&writing)? {
            for (own, ended) in now.iter().zip(at_once(&programs, &now, &|_| &["gen"], &|_| Ok(None))) {
                let Ended { verdict, said, time } = ended?;
                have_written &= verdict == Verdict::Pass;
                print!("{said}");
                times.push(format!("{} {:.1} s", own.package, time.as_secs_f64()));
            }
            // What the next ones read is not there.
            if !have_written {
                break;
            }
        }
        println!("gen: written: {}", times.join(", "));
        good &= have_written;
        if have_written {
            remember(repo, tree, &writing)?;
        }
    }
    if !written.is_empty() {
        println!("gen: written here before: {}", names(&written));
    }
    if let Some(base) = base.filter(|_| !committed.is_empty()) {
        println!("gen: as {} has it: {}", base.name(), names(&committed));
    }
    Ok(Verdict::pass_if(good))
}

/// Keep what these have read and written. What one of them reads of another one's is as that one has just written it.
fn remember(repo: &Repo, tree: &Tree, writing: &[&Generator]) -> Result<()> {
    let is_behind = |own: &&Generator| writing.iter().any(|other| own.is_behind(other));
    let now = writing.iter().any(is_behind).then(|| Tree::load(repo)).transpose()?;
    let mut remembered = Remembered::read(repo);
    let tree = now.as_ref().unwrap_or(tree);
    writing.iter().try_for_each(|generator| remembered.put(repo, tree, generator.own()))?;
    remembered.keep(repo)
}

/// Tell which files somebody else had changed that only a generator writes: what they have there is gone.
fn say_put_back(paths: &[String], base: Option<&AtBase>) {
    let at = base.map_or("", AtBase::name);
    for path in paths.iter().take(5) {
        println!("{path}: as {at} has it, for its generator writes what it wrote there");
    }
    if paths.len() > 5 {
        println!("and {} more files", paths.len() - 5);
    }
}

/// What came of a generator that was started.
struct Ended {
    verdict: Verdict,
    said: String,
    time: Duration,
}

/// What each of these generators finds and says, all running at the same time.
/// `args` says what each is asked, and `tried` in which file it is kept that every change of what it reads was tried.
fn at_once(
    programs: &Programs,
    generators: &[&Generator],
    args: &(dyn Fn(&Generator) -> &'static [&'static str] + Sync),
    tried: &(dyn Fn(&Generator) -> Result<Option<PathBuf>> + Sync),
) -> Vec<Result<Ended>> {
    let ask = |generator: &&Generator| -> Result<Ended> {
        let started = Instant::now();
        let (verdict, said) = said(programs, generator, args(generator), tried(generator)?.as_deref())?;
        Ok(Ended { verdict, said, time: started.elapsed() })
    };
    std::thread::scope(|scope| {
        let running: Vec<_> =
            generators.iter().map(|generator| scope.spawn(move || ask(generator))).collect();
        running.into_iter().map(|one| one.join().expect("no generator panics here")).collect()
    })
}

/// Write in this checkout what has to be written, for a command that is about something else. It says nothing; an error has what a generator said.
pub fn write_silently(repo: &Repo) -> Result<()> {
    if is_there() {
        return Ok(());
    }
    write_by(repo, &|packages| Programs::build_these(repo, packages))
}

/// The same with programs that somebody else has, in the tree that they are for: of the generators that write, by their packages.
pub fn write_by(repo: &Repo, programs: &dyn Fn(&BTreeSet<String>) -> Result<Programs>) -> Result<()> {
    write_unless(repo, programs, &Remembered::at(repo))
}

/// The same, but for those that are remembered to have written what they would write now.
fn write_unless(
    repo: &Repo,
    programs: &dyn Fn(&BTreeSet<String>) -> Result<Programs>,
    remembered: &Remembered,
) -> Result<()> {
    let (generators, _) = there(repo)?;
    let tree = Tree::load(repo)?;
    let base = AtBase::of(repo, &tree)?;
    let ToDo { writing, .. } =
        ToDo::of(repo, &tree, &generators, base.as_ref(), &Which::Changed, remembered)?;
    if let Some((package, gone)) = not_fetched_here(repo, &writing)?.iter().next() {
        bail!("{}", writes_nothing(package, gone));
    }
    if !writing.is_empty() {
        let programs = programs(&writing.iter().map(|generator| generator.package.clone()).collect())?;
        for now in in_turns(&writing)? {
            for ended in at_once(&programs, &now, &|_| &["gen"], &|_| Ok(None)) {
                let Ended { verdict, said, .. } = ended?;
                ensure!(verdict == Verdict::Pass, "a generator does not write:\n{said}");
            }
        }
        remember(repo, &tree, &writing)?;
    }
    remove_left_over(repo, &self::generators(&tree)?)
}

/// Whether all of the generated Lean of a checkout is in git; and then nothing else is where it stands, such as what another commit had there.
pub fn is_committed(repo: &Repo) -> Result<bool> {
    let tree = Tree::load(repo)?;
    let directories: Vec<String> = generators(&tree)?.into_iter().flat_map(|own| own.writes).collect();
    let list = repo::output(repo.command("git").args(["ls-files", "-z", "--"]).args(&directories))?;
    if !directories.iter().all(|own| list.split('\0').any(|path| path.starts_with(own.as_str()))) {
        return Ok(false);
    }
    // Also what git ignores.
    let clean = ["clean", "--quiet", "--force", "-d", "-x", "--"];
    repo::output(repo.command("git").args(clean).args(&directories))?;
    Ok(true)
}

/// What git has of the generated Lean, that a commit has it as the generators write it: called right after they have written.
pub fn differs_from_git(repo: &Repo) -> Result<Vec<Finding>> {
    let tree = Tree::load(repo)?;
    let directories: Vec<String> = generators(&tree)?.into_iter().flat_map(|own| own.writes).collect();
    let status = ["status", "--porcelain", "-z", "--untracked-files=all", "--no-renames", "--"];
    let status = repo::output(repo.command("git").args(status).args(&directories))?;
    let what = |line: &str| {
        let (how, path) = line.split_at_checked(3)?;
        let what = match how.trim() {
            "??" => "its generator writes it, and it is in no commit",
            "D" => "is committed, and its generator does not write it",
            _ => "is not committed as its generator writes it",
        };
        Some(Finding::new(path, 0, format!("{what}: commit what `cargo xtask gen` leaves (spec 003 FR8)")))
    };
    Ok(status.split('\0').filter(|line| !line.is_empty()).filter_map(what).collect())
}

/// What is wrong with the generated files that git has or will have: each is in a directory that a generator writes, and what is not committed is ignored on purpose.
pub fn check_committed(tree: &Tree) -> Result<Vec<Finding>> {
    let all = generators(tree)?;
    let left_over = tree.files.keys().filter(|path| is_left_over(path, &all));
    Ok(left_over
        .map(|path| Finding::new(path, 0, "is in a `Gen/`, and no generator writes there (spec 003 FR8)"))
        .collect())
}

/// The modules of these generators that git does not have, for they stand in a directory that it ignores: nobody knows what they were at another commit.
pub fn not_committed(tree: &Tree, these: &BTreeSet<String>, modules: &[Module]) -> Result<BTreeSet<String>> {
    let all = generators(tree)?;
    let own = all.iter().filter(|generator| these.contains(&generator.package));
    let ignored: Vec<&String> =
        own.flat_map(|own| &own.writes).filter(|writes| !is_in(tree, writes)).collect();
    let is_one = |module: &&Module| ignored.iter().any(|writes| module.path.starts_with(writes.as_str()));
    Ok(modules.iter().filter(is_one).map(|module| module.name.clone()).collect())
}

/// Remove what no generator writes: `all` are those of the checkout, and not those alone whose text is here, for git has what the others wrote somewhere else.
fn remove_left_over(repo: &Repo, all: &[Generator]) -> Result<()> {
    let modules = modules::load(repo)?;
    for path in modules.iter().map(|m| m.path.as_str()).filter(|path| is_left_over(path, all)) {
        std::fs::remove_file(repo.path(path)).with_context(|| format!("removing {path}"))?;
        println!("{path}: removed, since no generator writes it");
    }
    Ok(())
}

/// Have the generated Lean be what the generators make now, then have those of them check that can find something else than a landing has: that writing it again gives the same bytes, and what else
/// they promise. They do so at the same time, and each says what it has to say in one piece.
pub fn check(repo: &Repo, which: &Which) -> Result<Verdict> {
    let is_a_commit = repo.is_clean()?;
    if write_which(repo, which)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    // Of a commit it is wrong. While somebody is at work it is only not committed yet.
    let mut others = differs_from_git(repo)?;
    if is_a_commit && tree::report("gen", &mut others) == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let (generators, _) = there(repo)?;
    let tree = Tree::load(repo)?;
    let base = AtBase::of(repo, &tree)?;
    let has_to = |generator: &&Generator| match (which, &base) {
        (Which::Changed, Some(base)) => {
            !base.has(generator) || base.changed.holding.contains(&generator.package)
        }
        _ => which.is_for(&generator.package),
    };
    let (asked, others): (Vec<&Generator>, Vec<&Generator>) = generators.iter().partition(has_to);
    let mut wrong = Vec::new();
    if !asked.is_empty() {
        let mut times = Vec::new();
        // The cycle, which asks for all of them, has each change tried again.
        let is_kept = !matches!(which, Which::All);
        let tried = |generator: &Generator| match is_kept {
            true => remembered::tried(repo, &tree, generator.own()),
            false => Ok(None),
        };
        let ended = at_once(&Programs::build(repo)?, &asked, &|generator| generator.check(which), &tried);
        for (generator, ended) in asked.iter().zip(ended) {
            let Ended { verdict, said, time } = ended?;
            print!("{said}");
            times.push(format!("{} {:.1} s", generator.package, time.as_secs_f64()));
            if verdict == Verdict::Fail {
                wrong.push(generator.package.as_str());
            }
        }
        println!("gen: checked: {}", times.join(", "));
    }
    if let Some(base) = base.filter(|_| matches!(which, Which::Changed) && !others.is_empty()) {
        println!("gen: not asked, for they read what they read at {}: {}", base.name(), names(&others));
    }
    if !wrong.is_empty() {
        println!("gen: WRONG: {}", wrong.join(", "));
    }
    Ok(Verdict::pass_if(wrong.is_empty()))
}

/// The check of each generator, or of each of these, as a command.
pub fn checks(
    repo: &Repo,
    tree: &Tree,
    lacking: &Lacking,
    programs: &Programs,
    these: Option<&BTreeSet<String>>,
) -> Result<Vec<(String, u64, Command)>> {
    let is_asked =
        |package: &String| these.is_none_or(|these| these.contains(package)) && !lacking.has(package);
    let mut own = generators(tree)?;
    own.retain(|generator| is_asked(&generator.package));
    // Each reads what it is built from and what it has written: beside each other, for a plan waits for all.
    let tried = in_parallel(&own, |generator| remembered::tried(repo, tree, generator.own()));
    let command = |(generator, tried): (Generator, Result<Option<PathBuf>>)| {
        let mut command = programs.command(&generator.package);
        command.args(["gen", "--check"]);
        remembered::say_of_tried(&mut command, tried?.as_deref());
        Ok((generator.package, generator.needs.megabytes, command))
    };
    own.into_iter().zip(tried).map(command).collect()
}

/// Whether a file is generated, by where it is.
pub fn is_generated(path: &str) -> bool {
    layout::inside(path, "lean/").is_some_and(|inside| inside.contains("/Gen/"))
}

fn is_left_over(path: &str, generators: &[Generator]) -> bool {
    let mut written = generators.iter().flat_map(|generator| &generator.writes);
    is_generated(path) && !written.any(|directory| path.starts_with(directory))
}

/// What a generator finds, and what it says.
fn said(
    programs: &Programs,
    generator: &Generator,
    args: &[&str],
    tried: Option<&Path>,
) -> Result<(Verdict, String)> {
    let mut command = programs.command(&generator.package);
    remembered::say_of_tried(&mut command, tried);
    let output = room::output(command.args(args), generator.needs).context("starting it")?;
    let text =
        [output.stdout, output.stderr].map(|text| String::from_utf8_lossy(&text).into_owned()).concat();
    let verdict = verdict(generator, args, output.status).with_context(|| text.clone())?;
    Ok((verdict, text))
}

fn verdict(generator: &Generator, args: &[&str], status: std::process::ExitStatus) -> Result<Verdict> {
    let package = generator.package.as_str();
    match status.code() {
        Some(0) => Ok(Verdict::Pass),
        Some(1) => Ok(Verdict::Fail),
        _ => bail!(
            "`{package} {}` could not run ({status}); `cargo xtask fetch {}` brings what it reads",
            args.join(" "),
            generator.reads.join(" ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lake;
    use crate::reach::Lake;
    use crate::repo::Scratch;

    /// spec 003 FR8, spec 060 FR4: a generator is a program of this repository, and what it writes is committed, unless `.gitignore` names the directory. One of a sub-project writes in its own
    /// folder.
    #[test]
    fn generators_exist_and_their_files_are_committed() {
        let repo = Repo::find().unwrap();
        let tree = Tree::load(&repo).unwrap();
        for (Generator { writes, .. }, (_, source)) in generators(&tree).unwrap().iter().zip(sources(&tree)) {
            for directory in writes {
                assert!(directory.starts_with(layout::part(&source).0), "{source} writes {directory}");
                let mut git = repo.command("git");
                let ignored = repo::run(git.args(["check-ignore", "--quiet", directory])).unwrap();
                assert!(ignored != is_in(&tree, directory), "{directory} is neither committed nor ignored");
            }
        }
    }

    /// A checkout with two generators, whose programs copy what they read: `one-gen` from its data, `two-gen` from an input that is not pinned for it, in a directory that git ignores.
    fn with_generators(scratch: &Scratch) -> Programs {
        let repo = &scratch.0;
        let manifest = |name: &str, library: &str| {
            format!("[package]\nname = \"{name}\"\n[package.metadata.gen]\nwrites = \"lean/{library}/Gen/\"")
        };
        let lock = "[[package]]\nname = \"one-gen\"\nversion = \"0.0.0\"\n[[package]]\nname = \"two-gen\"\nversion = \"0.0.0\"";
        let package = |name: &str| format!("[[package]]\nname = \"{name}\"\nversion = \"0.0.0\"\n");
        let lock = format!("{}{}{}{lock}", package("unicode"), package("notation"), package("node-source"));
        let program = |name: &str| format!("fn main() {{}} // {name}");
        scratch.commit(
            &[
                ("external.toml", Some("")),
                ("versions.toml", Some("[latest]")),
                ("Cargo.toml", Some("[workspace]")),
                ("Cargo.lock", Some(&lock)),
                (
                    ".gitignore",
                    Some("target/\n# Its text has no license yet.\n/subprojects/net/lean/Net/Gen/"),
                ),
                ("lean/README.md", Some("Lean")),
                ("subprojects/crypto/crates/one-gen/Cargo.toml", Some(&manifest("one-gen", "Crypto"))),
                ("subprojects/crypto/crates/one-gen/src/main.rs", Some(&program("one"))),
                ("subprojects/net/crates/two-gen/Cargo.toml", Some(&manifest("two-gen", "Net"))),
                ("subprojects/net/crates/two-gen/src/main.rs", Some(&program("two"))),
                ("subprojects/crypto/spec-data/a/1/table.txt", Some("def a := 1")),
                ("subprojects/net/spec-data/b/1/table.txt", Some("def b := 1")),
                ("subprojects/crypto/lean/Crypto/Gen/A.lean", Some("def a := 1")),
                // The main project's own have written, too.
                ("lean/EcmaEngine/Gen/Unicode/A.lean", Some("def u := 1")),
                ("lean/Ecma/Gen/A.lean", Some("def e := 1")),
                ("lean/Web/Gen/A.lean", Some("def w := 1")),
                ("lean/Intl/Gen/A.lean", Some("def i := 1")),
                ("lean/Node/Gen/A.lean", Some("def n := 1")),
            ],
            "One",
        );
        // Each is a program that copies its table, and says in a file that somebody has started it.
        let programs = Programs::as_they_are(repo);
        for (name, from, to) in [
            ("one-gen", "subprojects/crypto/spec-data/a/1/table.txt", "subprojects/crypto/lean/Crypto/Gen"),
            ("two-gen", "subprojects/net/spec-data/b/1/table.txt", "subprojects/net/lean/Net/Gen"),
        ] {
            use std::os::unix::fs::PermissionsExt as _;
            let path = programs.path(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            let text =
                format!("#!/bin/sh\necho {name} >> target/started\nmkdir -p {to}\ncp {from} {to}/A.lean\n");
            std::fs::write(&path, text).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        programs
    }

    /// spec 003 FR8: what a generator writes is committed, and only one that is another one than at the commit where a branch begins, or has other data, writes again: before anybody looks at its
    /// Lean, and once for the same, but for a machine that lands, which takes nobody's word. What somebody else has done to the files of the others is put back. One whose directory git ignores
    /// writes in every checkout.
    #[test]
    fn only_a_generator_that_has_changed_writes() {
        let scratch = Scratch::new("committed");
        let repo = &scratch.0;
        let programs = with_generators(&scratch);
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let write = |path: &str, text: &str| std::fs::write(repo.path(path), text).unwrap();
        let read = |path: &str| std::fs::read_to_string(repo.path(path)).unwrap();
        // Which generators somebody has started since the last time.
        let with = |remembered: &Remembered| -> String {
            write_unless(repo, &|_| Ok(programs.clone()), remembered).unwrap();
            let started = std::fs::read_to_string(repo.path("target/started")).unwrap_or_default();
            let _ = std::fs::remove_file(repo.path("target/started"));
            started.lines().collect::<Vec<_>>().join(" ")
        };
        let run = || with(&Remembered::read(repo));
        let (of_one, of_two) =
            ("subprojects/crypto/lean/Crypto/Gen/A.lean", "subprojects/net/lean/Net/Gen/A.lean");
        assert_eq!(run(), "two-gen");
        assert_eq!((read(of_one), read(of_two)), ("def a := 1\n".into(), "def b := 1\n".into()));
        assert_eq!(run(), "");
        assert_eq!(differs_from_git(repo).unwrap(), []);
        // Marks of a text make nobody write, and its table does, once. What it writes then is not committed yet.
        std::fs::write(repo.path("subprojects/crypto/spec-data/a/1/marks.txt"), "1 reader\n").unwrap();
        assert_eq!(run(), "");
        write("subprojects/crypto/spec-data/a/1/table.txt", "def a := 2\n");
        assert_eq!((run(), run()), ("one-gen".into(), String::new()));
        assert_eq!(read(of_one), "def a := 2\n");
        let found = differs_from_git(repo).unwrap();
        assert!(found.len() == 1 && found[0].path == of_one, "{found:?}");
        assert!(
            found[0].message.starts_with(
                "is not committed as its generator writes it: commit what `cargo xtask gen` leaves"
            ),
            "{found:?}"
        );
        scratch.commit(&[], "Two");
        assert_eq!(differs_from_git(repo).unwrap(), []);
        // On a machine that lands, whose branch comes from the same commit, it writes for the change however often somebody has done so.
        assert_eq!(
            with(&Remembered::default()).split(' ').collect::<BTreeSet<_>>(),
            ["one-gen", "two-gen"].into()
        );
        let tree = Tree::load(repo).unwrap();
        // When it has landed, the commit has it, whoever comes after.
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        std::fs::remove_file(repo.path("target/gen/written.json")).unwrap();
        assert_eq!(run(), "two-gen");
        // Nobody writes there by hand, and nothing of another branch stays.
        write(of_one, "def a := 3\n");
        write("subprojects/crypto/lean/Crypto/Gen/B.lean", "def b := 3\n");
        write("lean/Ecma/Gen/A.lean", "def e := 3\n");
        assert_eq!(run(), "");
        assert_eq!(
            (read(of_one), read("lean/Ecma/Gen/A.lean")),
            ("def a := 2\n".into(), "def e := 1\n".into())
        );
        assert!(!repo.path("subprojects/crypto/lean/Crypto/Gen/B.lean").exists());
        assert!(repo.is_clean().unwrap());
        // Another program writes, too, also when its data are the same.
        write("subprojects/crypto/crates/one-gen/src/main.rs", "fn main() {} // another\n");
        assert_eq!(run(), "one-gen");
        // Whoever has no main branch to compare with has everything written.
        scratch.git(&["update-ref", "-d", "refs/remotes/origin/main"]);
        assert!(AtBase::of(repo, &tree).unwrap().is_none());
    }

    /// spec 003 FR8: what git has of a generator whose text nobody can fetch stays on a machine without that text, for it is what this one writes where the text is; and it is as at the commit where
    /// the branch begins, whatever somebody did to it.
    #[test]
    fn what_is_committed_stays_without_its_text() {
        let scratch = Scratch::new("committed-by-hand");
        let repo = &scratch.0;
        let programs = with_generators(&scratch);
        let pins = format!(
            "[sold]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[sold.versions.1]\nby-hand = \"https://example.com/shop\"\n\
             files = {{ \"a.pdf\" = \"sha256:{}\" }}\nhash = \"sha256:{}\"\nlicense = \"x\"\n",
            "1".repeat(64),
            "0".repeat(64)
        );
        let manifest = "[package]\nname = \"one-gen\"\n[package.metadata.gen]\nwrites = \"lean/Crypto/Gen/\"\nreads = [\"sold\"]\n";
        scratch.commit(
            &[
                ("external.toml", Some(&pins)),
                ("versions.toml", Some("[latest]\nsold = \"1\"")),
                ("subprojects/crypto/crates/one-gen/Cargo.toml", Some(manifest)),
            ],
            "Two",
        );
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let of_one = "subprojects/crypto/lean/Crypto/Gen/A.lean";
        let lacking = lacking(repo).unwrap();
        assert!(lacking.has("one-gen") && lacking.libraries.is_empty(), "{lacking:?}");
        write_unless(repo, &|_| Ok(programs.clone()), &Remembered::default()).unwrap();
        let started = std::fs::read_to_string(repo.path("target/started")).unwrap();
        assert_eq!(started, "two-gen\n");
        assert_eq!(std::fs::read_to_string(repo.path(of_one)).unwrap(), "def a := 1\n");
        assert!(repo.is_clean().unwrap());
    }

    /// spec 003 FR8: a generator that has to write and lacks one of its inputs, whichever, is not started, whoever wants its Lean: what it wrote before stays, and the input is named with how to get it. A program
    /// that goes on without a text takes away what is made of it, and nobody would see that before it is committed.
    #[test]
    fn without_an_input_nothing_is_written() {
        let scratch = Scratch::new("not-fetched");
        let repo = &scratch.0;
        let programs = with_generators(&scratch);
        let pin = |name: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\nfiles = {{ \"a.html\" = \"https://example.com/a\" }}\n\
                 hash = \"sha256:{}\"\nlicense = \"x\"\n",
                "0".repeat(64)
            )
        };
        let inputs = ["first", "second", "third"];
        let manifest = format!(
            "[package]\nname = \"one-gen\"\n[package.metadata.gen]\nwrites = \"lean/Crypto/Gen/\"\nreads = {inputs:?}\n"
        );
        scratch.commit(
            &[
                ("external.toml", Some(&inputs.map(pin).concat())),
                ("versions.toml", Some("[latest]\nfirst = \"1\"\nsecond = \"1\"\nthird = \"1\"\n")),
                ("subprojects/crypto/crates/one-gen/Cargo.toml", Some(&manifest)),
                (".gitignore", Some("target/\nexternal/\n/subprojects/net/lean/Net/Gen/")),
            ],
            "Two",
        );
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let of_one = "subprojects/crypto/lean/Crypto/Gen/A.lean";
        let write = || write_unless(repo, &|_| Ok(programs.clone()), &Remembered::default());
        let started = || {
            let started = std::fs::read_to_string(repo.path("target/started")).unwrap_or_default();
            let _ = std::fs::remove_file(repo.path("target/started"));
            started
        };
        let fetch = |input: &str| {
            std::fs::create_dir_all(repo.path(format!("external/{input}/1"))).unwrap();
            let stamp = format!("sha256:{}\n", "0".repeat(64));
            std::fs::write(repo.path(format!("external/{input}/1.sha256")), stamp).unwrap();
        };
        // What a commit has is there without them.
        write().unwrap();
        assert_eq!(started(), "two-gen\n");
        std::fs::write(repo.path("subprojects/crypto/spec-data/a/1/table.txt"), "def a := 2\n").unwrap();
        for missing in inputs {
            inputs.iter().filter(|input| **input != missing).for_each(|input| fetch(input));
            let error = write().unwrap_err().to_string();
            assert!(
                error.starts_with("one-gen writes nothing, and its files stay as they are")
                    && error.ends_with(&format!(
                        "here: {missing} 1 is not fetched; run `cargo xtask fetch {missing}`"
                    )),
                "{error}"
            );
            assert_eq!(started(), "");
            assert_eq!(std::fs::read_to_string(repo.path(of_one)).unwrap(), "def a := 1\n");
            std::fs::remove_dir_all(repo.path("external")).unwrap();
        }
        // The command that writes says it of each, has the others write, and does not pass.
        let of = |which: &Which| {
            let (tree, generators) =
                (Tree::load(repo).unwrap(), generators(&Tree::load(repo).unwrap()).unwrap());
            let own: Vec<&Generator> = generators.iter().filter(|own| which.is_for(&own.package)).collect();
            (tree, not_fetched_here(repo, &own).unwrap())
        };
        let (_, gone) = of(&Which::These(["one-gen".to_string(), "two-gen".to_string()].into()));
        assert_eq!(gone.keys().collect::<Vec<_>>(), ["one-gen"]);
        assert_eq!(gone["one-gen"].len(), 3);
        inputs.iter().for_each(|input| fetch(input));
        write().unwrap();
        assert!(started().contains("one-gen\n"));
        assert_eq!(std::fs::read_to_string(repo.path(of_one)).unwrap(), "def a := 2\n");
    }

    /// spec 003 FR8: every file of a `Gen/` that git has is one that a generator writes, and of those in ignored directories nobody knows what they were at another commit.
    #[test]
    fn what_is_committed_is_what_generators_write() {
        let tree = Tree::of(&[
            ("lean/Ecma/Gen/A.lean", ""),
            ("lean/Nowhere/Gen/A.lean", ""),
            ("subprojects/net/lean/Net/Gen/A.lean", ""),
            ("lean/Ecma/A.lean", ""),
        ]);
        let found: Vec<String> = check_committed(&tree).unwrap().into_iter().map(|own| own.path).collect();
        assert_eq!(found, ["lean/Nowhere/Gen/A.lean", "subprojects/net/lean/Net/Gen/A.lean"]);
        let modules =
            ["lean/Ecma/Gen/A.lean", "lean/Web/Gen/B.lean", "lean/Node/Gen/C.lean", "lean/Ecma/A.lean"];
        let modules = modules.map(|path| Module::new(path, ""));
        let of = |package: &str| not_committed(&tree, &[package.to_string()].into(), &modules).unwrap();
        assert_eq!(of("notation"), ["Web.Gen.B".to_string()].into());
        assert_eq!(of("node-source"), ["Node.Gen.C".to_string()].into());
    }

    /// spec 003 FR8: what is in a `Gen/` directory and no generator writes is left over from another
    /// branch; nothing else is.
    #[test]
    fn only_unowned_generated_files_are_left_over() {
        for (path, expected) in [
            ("lean/EcmaEngine/Gen/Unicode/Identifiers.lean", false),
            ("lean/EcmaEngine/Gen/Unicodes/Identifiers.lean", true),
            ("lean/EcmaEngine/Gen/Old.lean", true),
            ("lean/Nowhere/Gen/A/B.lean", true),
            ("lean/EcmaEngine/Unicode/Identifiers.lean", false),
            ("lean/EcmaEngine/Generic/A.lean", false),
            ("subprojects/net/lean/Net/Gen/A.lean", true),
        ] {
            assert_eq!(is_left_over(path, &generators(&Tree::default()).unwrap()), expected, "{path}");
        }
    }

    /// spec 003 FR8, FR19: who builds some libraries needs the generators that write their modules, or those of a library that they import, and
    /// the inputs of these alone.
    #[test]
    fn a_library_needs_its_own_generators() {
        let modules = [
            ("lean/EcmaParse/A.lean", "import Ecma.Gen.A\nimport EcmaEngine.B"),
            ("lean/EcmaEngine/B.lean", "import Ecma.Notation\nimport Lean"),
            ("lean/Ecma/Gen/A.lean", ""),
            ("subprojects/crypto/lean/Crypto/A.lean", "import Protocol.Json"),
            ("subprojects/unicode/lean/Unicode/A.lean", "import Init"),
        ]
        .map(|(path, text)| Module::new(path, text));
        let set =
            |names: &[&str]| -> BTreeSet<String> { names.iter().map(|name| name.to_string()).collect() };
        let of = |names: &[&str]| -> Vec<String> {
            let libraries = with_imports(&imports_of(&modules), &set(names));
            let all = generators(&Tree::load(&Repo::find().unwrap()).unwrap()).unwrap();
            of_libraries(&all, &libraries).into_iter().map(|generator| generator.package.clone()).collect()
        };
        assert_eq!(with_imports(&imports_of(&modules), &set(&["Crypto"])), set(&["Crypto", "Protocol"]));
        assert_eq!(
            with_imports(&imports_of(&modules), &set(&["EcmaParse"])),
            set(&["Ecma", "EcmaEngine", "EcmaParse"])
        );
        assert_eq!(of(&["Crypto"]), ["asn1-gen", "cipher-tables", "curve-gen"]);
        assert_eq!(of(&["EcmaParse"]), ["unicode", "notation"]);
        assert_eq!(of(&["Unicode", "Crypto"]), ["asn1-gen", "cipher-tables", "curve-gen", "unicode-tables"]);
        assert_eq!(library_of("subprojects/unicode/lean/Unicode/Gen/"), "Unicode");

        let repo = Repo::find().unwrap();
        let inputs =
            |names: &[&str]| inputs_of(&repo, &names.iter().map(|name| name.to_string()).collect::<Vec<_>>());
        assert_eq!(inputs(&["Unicode"]).unwrap(), set(&["cldr", "uax14", "uax29", "unicode"]));
        // A generator can read many texts, and its own `reads` has them all.
        let all = reads(&Tree::load(&repo).unwrap()).unwrap();
        let own: BTreeSet<String> = ["asn1-gen", "cipher-tables", "curve-gen"]
            .iter()
            .flat_map(|name| all[*name].iter().cloned())
            .collect();
        assert_eq!(inputs(&["Crypto"]).unwrap(), own);
        assert!(set(&["encoding", "rfc5280", "x680"]).is_subset(&own));
        assert_eq!(
            inputs(&["Run"]).unwrap(),
            set(&[
                "adobe-core14-metrics",
                "adobe-glyph-list",
                "av1-spec",
                "cldr",
                "ecma262",
                "ecma262-draft",
                "ecma402",
                "ecma404",
                "encoding",
                "etsi-en-319122-1",
                "fips186-4",
                "gif89a",
                "h264",
                "icc",
                "icc-v2",
                "icu",
                "icu-data",
                "iso-4217",
                "khronos-data-format",
                "khronos-gles",
                "node-source",
                "openssl",
                "pkcs3",
                "png",
                "public-suffix-list",
                "rfc-errata",
                "rfc-errata-later",
                "rfc1320",
                "rfc1321",
                "rfc1950",
                "rfc1951",
                "rfc1952",
                "rfc2268",
                "rfc2315",
                "rfc2409",
                "rfc2630",
                "rfc2985",
                "rfc3161",
                "rfc3217",
                "rfc3279",
                "rfc3281",
                "rfc3394",
                "rfc3526",
                "rfc3713",
                "rfc3739",
                "rfc4055",
                "rfc4231",
                "rfc5035",
                "rfc5208",
                "rfc5280",
                "rfc5480",
                "rfc5639",
                "rfc5649",
                "rfc5652",
                "rfc5756",
                "rfc5758",
                "rfc5794",
                "rfc5911",
                "rfc5912",
                "rfc5915",
                "rfc5940",
                "rfc5958",
                "rfc6211",
                "rfc6386",
                "rfc6716",
                "rfc6818",
                "rfc6960",
                "rfc7292",
                "rfc7468",
                "rfc7633",
                "rfc7692",
                "rfc7693",
                "rfc7914",
                "rfc7919",
                "rfc7932",
                "rfc8017",
                "rfc8018",
                "rfc8251",
                "rfc8410",
                "rfc8813",
                "rfc8878",
                "rfc9295",
                "rfc9345",
                "rfc9549",
                "rfc9598",
                "rfc9608",
                "rfc9618",
                "rfc9629",
                "rfc9649",
                "rfc9654",
                "rfc9659",
                "rfc9814",
                "rfc9841",
                "rfc9842",
                "rfc9879",
                "rfc9881",
                "rfc9909",
                "rfc9919",
                "rfc9925",
                "rfc9935",
                "ripemd160",
                "sdk-api",
                "sec1",
                "sec2",
                "sm2",
                "sm3",
                "sm4",
                "sp800-186",
                "sp800-67",
                "t81",
                "t871",
                "t872",
                "tc39-await-dictionary",
                "tc39-defer-import-eval",
                "tc39-error-capturestacktrace",
                "tc39-error-stack-accessor",
                "tc39-import-text",
                "tc39-intl-era-monthcode",
                "tc39-legacy-function-reflection",
                "tc39-nonextensible-applies-to-private",
                "tc39-regexp-buffer-boundaries",
                "tc39-regexp-legacy-features",
                "tc39-source-phase-imports",
                "tc39-temporal",
                "tzdb",
                "uax14",
                "uax29",
                "unicode",
                "unicode-identifiers",
                "uts35",
                "vp9-bitstream",
                "wasm",
                "webidl",
                "wgsl",
                "win32-docs",
                "windows-rs",
                "wtls",
                "x501",
                "x509",
                "x520",
                "x680",
                "x681",
                "x682",
                "x683",
                "x690",
                "xxhash",
                "zig"
            ])
        );
        assert!(inputs(&["Nothing"]).is_err());
        assert!(inputs(&["compression"]).unwrap_err().to_string().contains("there is `Compression`"));
        // What each reads is an input, and one that says so.
        let versions = versions::Versions::load(&repo.root).unwrap();
        for input in inputs(&[]).unwrap() {
            let found = versions.inputs().find(|(name, _)| *name == input);
            assert!(
                found.is_some_and(|(_, input)| input.used_by.iter().any(|line| line == "gen")),
                "{input}"
            );
        }
    }

    /// spec 003 FR7, FR8: a library whose text nobody can fetch, and what imports it, is in no build of everything. Without the text it is not
    /// made, whoever asks for it by name is told how to get the text, and everything else is made as if it were not there.
    #[test]
    fn what_nobody_can_fetch_is_asked_for_by_name_only() {
        let scratch = Scratch::new("by-hand");
        let repo = &scratch.0;
        let pin = |name: &str, more: &str, of_file: &str| {
            let hash = "0".repeat(64);
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n{more}\
                 files = {{ \"a.pdf\" = \"{of_file}\" }}\nhash = \"sha256:{hash}\"\nlicense = \"x\"\n"
            )
        };
        let generator = |name: &str, library: &str, reads: &str| {
            format!(
                "[package]\nname = \"{name}\"\n[package.metadata.gen]\nwrites = \"lean/{library}/Gen/\"\nreads = [\"{reads}\"]\n"
            )
        };
        let suite = |name: &str, suite: &str| {
            format!(
                "[package]\nname = \"{name}\"\n[package.metadata.suites.{suite}]\nrunner = \"lean-web-net\"\n"
            )
        };
        let sold =
            pin("sold", "by-hand = \"https://example.com/shop\"\n", &format!("sha256:{}", "1".repeat(64)));
        let external = sold + &pin("free", "", "https://example.com/a.pdf");
        for (path, text) in [
            ("external.toml", external.as_str()),
            ("versions.toml", "[latest]\nsold = \"1\"\nfree = \"1\"\n"),
            (".gitignore", "external/\ntarget/\nGen/\n"),
            ("lean/README.md", ""),
            ("lakefile.toml", "[[lean_exe]]\nname = \"lean-web-net\"\nroot = \"Net.Run.Main\"\n"),
            ("subprojects/net/README.md", "## Use it from Lean\n\n```lean\nimport Net.A\n```\n"),
            ("subprojects/crypto/README.md", "## Use it from Lean\n\n```lean\nimport Crypto.A\n```\n"),
            ("subprojects/net/crates/net-tests/Cargo.toml", &suite("net-tests", "alone")),
            ("subprojects/crypto/crates/crypto-tests/Cargo.toml", &suite("crypto-tests", "together")),
            ("subprojects/net/crates/sold-gen/Cargo.toml", &generator("sold-gen", "Net", "sold")),
            ("subprojects/crypto/crates/free-gen/Cargo.toml", &generator("free-gen", "Crypto", "free")),
            ("subprojects/net/lean/Net/A.lean", "import Net.Gen.B\n"),
            ("subprojects/net/lean/Net/Gen/B.lean", "def of_an_old_copy := 1\n"),
            ("subprojects/crypto/lean/Crypto/A.lean", ""),
            ("lean/Web/A.lean", "import Net.A\n"),
            ("lean/Ecma/A.lean", ""),
        ] {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let set =
            |names: &[&str]| -> BTreeSet<String> { names.iter().map(|name| name.to_string()).collect() };
        let packages = |generators: &[Generator]| -> Vec<String> {
            generators
                .iter()
                .map(|generator| generator.package.clone())
                .filter(|package| package.ends_with("-gen"))
                .collect()
        };
        let by_hand =
            || made_by_hand(repo, &Tree::load(repo).unwrap(), &modules::load(repo).unwrap()).unwrap();

        // It is not here: what was made of a copy that has gone is removed.
        assert_eq!(by_hand(), set(&["Net", "Web"]));
        let (there, lacking) = there(repo).unwrap();
        assert_eq!(
            (packages(&there), lacking.libraries.clone()),
            (vec!["free-gen".to_string()], set(&["Net", "Web"]))
        );
        assert!(!repo.path("subprojects/net/lean/Net/Gen").exists());
        assert_eq!(std::fs::read_to_string(repo.path(units::NOT_MADE)).unwrap(), "Net\nWeb\n");
        let says = lacking.says().unwrap();
        assert!(says.contains("Net, Web") && says.contains("https://example.com/shop"), "{says}");
        assert!(lacking.refuse(&set(&["Crypto", "Ecma"])).is_ok());
        let why = lacking.refuse(&set(&["Crypto", "Web"])).unwrap_err().to_string();
        assert!(
            why.starts_with("Web needs a text") && why.contains("`cargo xtask fetch sold --from <file>`"),
            "{why}"
        );
        let names: Vec<String> =
            modules::present(repo).unwrap().into_iter().map(|module| module.name).collect();
        assert_eq!(names, ["Ecma.A", "Crypto.A"]);
        assert_eq!(made_by_hand_here(repo).unwrap(), set(&[]));
        // A change that is about it needs the text. One that only reaches it does not, or everybody would.
        let tree = Tree::load(repo).unwrap();
        let of = |changed: Differences| {
            lacking.of_change(&tree, &changed).unwrap().into_iter().collect::<Vec<_>>().join(" ")
        };
        let file = |path: &str| of(Differences { files: vec![path.to_string()], ..Differences::default() });
        for (path, needs) in [
            ("subprojects/net/lean/Net/A.lean", "Net"),
            ("lean/Web/A.lean", "Web"),
            ("subprojects/net/crates/sold-gen/src/main.rs", "Net"),
            ("subprojects/net/spec-data/sold/1/a.txt", "Net"),
            ("subprojects/net/crates/net-tests/src/main.rs", "Net"),
            ("subprojects/net/tests/a.txt", "Net"),
            ("subprojects/crypto/crates/crypto-tests/src/main.rs", "Net"),
            ("subprojects/crypto/tests/expectations/together/latest.txt", "Net"),
            ("subprojects/net/README.md", "Net"),
            ("subprojects/crypto/README.md", ""),
            ("subprojects/crypto/tests/a.txt", ""),
            ("subprojects/crypto/lean/Crypto/A.lean", ""),
            ("subprojects/crypto/crates/free-gen/src/main.rs", ""),
            ("subprojects/net/spec-data/free/1/a.txt", ""),
            ("lean/Ecma/A.lean", ""),
        ] {
            assert_eq!(file(path), needs, "{path}");
        }
        // Another pin of a text that others read is about them, whatever its generator is built from.
        let shared = || Differences {
            generators: set(&["sold-gen", "free-gen"]),
            commands: set(&["gen"]),
            crates: set(&["sold-gen", "versions"]),
            ..Differences::default()
        };
        assert_eq!(of(Differences { inputs: set(&["free"]), ..shared() }), "");
        assert_eq!(of(Differences { inputs: set(&["sold"]), ..shared() }), "Net");
        let lake = Lake { libraries: set(&["Net", "Crypto"]), ..Lake::default() };
        assert_eq!(of(Differences { lake, ..Differences::default() }), "Net");
        let programs = [("lean-web-net".to_string(), "Net.Run.Main".to_string())].into();
        let lake = Lake { programs, ..Lake::default() };
        assert_eq!(of(Differences { lake, ..Differences::default() }), "Net");

        // It is here: everything is made, and a build of everything has it as little as before.
        let directory = repo.path("external/sold/1");
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(versions::stamp_path(&directory), format!("sha256:{}\n", "0".repeat(64))).unwrap();
        let (there, lacking) = super::there(repo).unwrap();
        assert_eq!((packages(&there).len(), lacking.libraries.len(), lacking.says()), (2, 0, None));
        assert_eq!((by_hand(), modules::present(repo).unwrap().len()), (set(&["Net", "Web"]), 4));
        assert_eq!(made_by_hand_here(repo).unwrap(), set(&["Net", "Web"]));
        // Then a build of all that there is names it, and one of a library has only that.
        std::fs::write(repo.path("lakefile.toml"), "defaultTargets = [\"Ecma\", \"Crypto\"]\n").unwrap();
        assert_eq!(lake::or_all(repo, &[]).unwrap(), ["Ecma", "Crypto", "Net", "Web"]);
        assert_eq!(lake::or_all(repo, &["Ecma"]).unwrap(), ["Ecma"]);
        // An older copy is as good as none, and is called one.
        std::fs::write(versions::stamp_path(&directory), format!("sha256:{}\n", "2".repeat(64))).unwrap();
        let old = super::lacking(repo).unwrap();
        assert_eq!(old.libraries, set(&["Net", "Web"]));
        assert!(old.says().unwrap().contains("sold 1 is here, but not as external.toml pins it"));
        std::fs::remove_dir_all(&directory).unwrap();
        assert_eq!(lake::or_all(repo, &[]).unwrap(), Vec::<String>::new());
    }

    /// spec 004 FR10, spec 003 FR8: the steps that a landing starts write nothing, for it has; and whoever else finds the variable writes.
    #[test]
    fn only_the_children_of_a_landing_go_without_writing() {
        assert!(has_written(Some("12"), 12));
        assert!(!has_written(Some("12"), 13) && !has_written(None, 12) && !has_written(Some(""), 12));
        let mut command = Command::new("sh");
        let said =
            repo::output(is_written(&mut command).args(["-c", "echo $LEAN_WEB_GENERATED_BY $PPID"])).unwrap();
        let (said, parent) = said.trim().split_once(' ').unwrap();
        assert_eq!(said, parent);
    }

    /// spec 003 FR8: a generator can write in several directories. All of them are its own, and none is in another one.
    #[test]
    fn a_generator_writes_in_directories_of_its_own() {
        let of = |package: &str, writes: &[&str]| Generator {
            package: package.to_string(),
            writes: writes.iter().map(|directory| directory.to_string()).collect(),
            transcribes: false,
            reads: Vec::new(),
            checks: Vec::new(),
            needs: Needs { megabytes: 1, of_each: 0 },
            sees: Vec::new(),
            in_the_cycle: false,
        };
        let both = of("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"]);
        assert!(write_apart(&[both, of("unicode", &["lean/EcmaEngine/Gen/Unicode/"])]).is_ok());
        for wrong in [
            &["lean/Ecma/Gen/", "lean/Ecma/Gen/Es2026/"][..],
            &["lean/Ecma/Gen/", "lean/Ecma/Gen/"],
            &["lean/Web/"],
        ] {
            assert!(write_apart(&[of("notation", wrong)]).is_err(), "{wrong:?}");
        }
        let all = [of("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"])];
        let shared = of("unicode", &["lean/Web/Gen/Unicode/"]);
        assert!(write_apart(&[of("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"]), shared]).is_err());
        assert!(!is_left_over("lean/Web/Gen/Dom.lean", &all) && !is_left_over("lean/Ecma/Gen/A.lean", &all));
        assert!(is_left_over("lean/Host/Gen/A.lean", &all));
    }

    /// spec 003 FR8, spec 004 FR10: a check that holds what the pages quote to their texts says that it reads the pages, so that a landing which changes one runs it.
    #[test]
    fn who_reads_the_pages_says_so() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let pages =
            ["docs/open-points.md", "docs/disagreements.md", "docs/spec-issues/README.md", "DIFFERENCES.md"];
        let crates: BTreeMap<String, String> =
            layout::all_crates(&tree).unwrap().into_iter().map(|own| (own.name, own.directory)).collect();
        let mut count = 0;
        for generator in generators(&tree).unwrap() {
            let sources = format!("{}src/", crates[&generator.package]);
            let is_reading = |text: &str| {
                let own = text.split("#[cfg(test)]").next().unwrap_or_default();
                own.contains(".quoted(") && own.contains("DOCUMENTS")
            };
            if !tree.under(&sources, ".rs").any(|(_, text)| is_reading(text)) {
                continue;
            }
            count += 1;
            for page in pages {
                let held = holding(&tree, &[page.to_string()]).unwrap();
                assert!(held.contains(&generator.package), "`checks` of {} lacks {page}", generator.package);
            }
        }
        assert!(count > 3, "{count}");
    }

    /// spec 020 FR1: what the host of a page defines and gives, and what the machine takes, decides whether a run gets past a step of a text. So another one of these modules has the notation's check run.
    #[test]
    fn the_notation_is_held_to_the_host() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        for path in ["lean/Web/Takes.lean", "lean/Web/Idl/Bindings.lean", "lean/Run/Interfaces.lean"] {
            assert!(tree.files.contains_key(path), "{path}");
            assert_eq!(
                holding(&tree, &[path.to_string()]).unwrap(),
                ["notation".to_string()].into(),
                "{path}"
            );
        }
        assert!(holding(&tree, &["lean/Run/Input.lean".to_string()]).unwrap().is_empty());
    }

    /// spec 010 FR10, spec 003 FR8: the programs with later texts go where the notation's generator says that it writes, and it says which texts it
    /// reads for them.
    #[test]
    fn layers_go_where_the_notation_writes() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let all = generators(&tree).unwrap();
        let notation = all.iter().find(|generator| generator.package == "notation").unwrap();
        let of = |file: &'static str| {
            let files = tree
                .files
                .iter()
                .filter(move |(path, _)| path.starts_with("spec-data/") && path.ends_with(file));
            files.flat_map(|(path, text)| text.lines().map(move |line| (path, line)))
        };
        let layers: Vec<_> =
            of("/layers.txt").filter_map(|(path, line)| Some((path, line.split_once(" in ")?.1))).collect();
        assert!(!layers.is_empty());
        for (path, directory) in layers.iter().filter(|(_, directory)| directory.starts_with("lean/")) {
            let is_in = |writes: &String| format!("{directory}/").starts_with(writes.as_str());
            assert!(
                notation.writes.iter().any(is_in),
                "{path} has a layer in {directory}, where notation does not write"
            );
        }
        let inputs: Vec<_> =
            of("/about.txt").filter_map(|(path, line)| Some((path, line.strip_prefix("input: ")?))).collect();
        assert!(!inputs.is_empty());
        for (path, input) in inputs {
            assert!(
                notation.reads.iter().any(|read| read == input),
                "{path} is of {input}, which notation does not say it reads"
            );
        }
    }

    /// spec 060 FR3, spec 003 FR8: a crate of a sub-project is a generator when it says so, and writes in a `Gen/`
    /// of its folder that nobody else writes.
    #[test]
    fn a_crate_says_that_it_generates() {
        let manifest = |name: &str, writes: &str| {
            format!("[package]\nname = \"{name}\"\n[package.metadata.gen]\nwrites = \"{writes}\"\n")
        };
        let with = |writes: &str| {
            let manifest = manifest("tables", writes);
            let tree = Tree::of(&[("subprojects/net/crates/tables/Cargo.toml", &manifest)]);
            generators(&tree).map(|all| all.last().unwrap().writes.clone())
        };
        assert_eq!(with("lean/Net/Gen/").unwrap(), ["subprojects/net/lean/Net/Gen/"]);
        assert!(with("lean/Net/Tables/").is_err() && with("lean/Net/Gen").is_err());
        let (one, other) = (manifest("a", "lean/Net/Gen/"), manifest("b", "lean/Net/Gen/Dns/"));
        let one = ("subprojects/net/crates/a/Cargo.toml", one.as_str());
        let other = ("subprojects/net/crates/b/Cargo.toml", other.as_str());
        assert!(generators(&Tree::of(&[one, other])).is_err());
        let all = generators(&Tree::of(&[one])).unwrap();
        assert!(!is_left_over("subprojects/net/lean/Net/Gen/A.lean", &all));
        assert!(is_left_over("subprojects/fonts/lean/Fonts/Gen/A.lean", &all));
        // One of the main project says it in the same way, and `progress` finds it so on every branch.
        let own = ("crates/cldr/Cargo.toml", manifest("cldr", "lean/Intl/Data/Gen/"));
        let all = generators(&Tree::of(&[(own.0, &own.1)])).unwrap();
        assert_eq!(all.last().unwrap().writes, ["lean/Intl/Data/Gen/"]);
        assert!(!is_left_over("lean/Intl/Data/Gen/A.lean", &all));
    }

    /// spec 003 FR8: a generator that reads what another one writes goes behind that one, and writes whenever that one does.
    #[test]
    fn what_reads_another_ones_lean_goes_behind_it() {
        let manifest = |name: &str, writes: &str, sees: &str| {
            format!(
                "[package]\nname = \"{name}\"\n[package.metadata.gen]\nwrites = \"{writes}\"\nsees = [\"{sees}\"]\n"
            )
        };
        let all = [
            ("last", "lean/Net/Gen/Last/", "lean/Net/Gen/Joined"),
            ("first", "lean/Net/Gen/First/", "lean/Net/Words"),
            ("joined", "lean/Net/Gen/Joined/", "lean/Net/Gen/First"),
            ("other", "lean/Net/Gen/Other/", "lean/Net/Gen/Firsts"),
        ];
        let all = all.map(|(name, writes, sees)| {
            (format!("subprojects/net/crates/{name}/Cargo.toml"), manifest(name, writes, sees))
        });
        let files: Vec<(&str, &str)> =
            all.iter().map(|(path, text)| (path.as_str(), text.as_str())).collect();
        let all = generators(&Tree::of(&files)).unwrap();
        let of = |name: &str| all.iter().find(|own| own.package == name).unwrap();
        let named = |some: &[&Generator]| -> String { names(some) };
        // Nobody else has changed anything, and two others write for what the first one writes.
        let (mut writing, mut committed, mut written) =
            (vec![of("first")], vec![of("other"), of("joined")], vec![of("last")]);
        add_those_behind(&mut writing, &mut [&mut committed, &mut written]);
        assert_eq!(
            [named(&writing), named(&committed), named(&written)],
            ["first, joined, last", "other", ""]
        );
        writing.push(of("other"));
        writing.reverse();
        let turns = in_turns(&writing).unwrap();
        assert_eq!(
            turns.iter().map(|turn| named(turn)).collect::<Vec<_>>(),
            ["other, first", "joined", "last"]
        );
        // Two that read each other's can't be made.
        let round = ["a", "b"].map(|name| {
            let other = if name == "a" { "B" } else { "A" };
            let writes = format!("lean/Net/Gen/{}/", name.to_uppercase());
            (
                format!("subprojects/net/crates/{name}/Cargo.toml"),
                manifest(name, &writes, &format!("lean/Net/Gen/{other}")),
            )
        });
        let files: Vec<(&str, &str)> =
            round.iter().map(|(path, text)| (path.as_str(), text.as_str())).collect();
        let all = generators(&Tree::of(&files)).unwrap();
        let both: Vec<&Generator> =
            all.iter().filter(|own| ["a", "b"].contains(&own.package.as_str())).collect();
        let why = in_turns(&both).map(|turns| turns.len()).unwrap_err().to_string();
        assert!(why.ends_with("reads what another one writes: a, b"), "{why}");
    }

    /// spec 003 FR8: a landing holds what a generator has written to a number of what that was made from, where making it again takes too long; the cycle, and who asks for it by its name, have all of it
    /// made again. What it reads of our own is known.
    #[test]
    fn what_takes_too_long_is_made_again_in_the_cycle() {
        let with = |more: &str| {
            let manifest = format!(
                "[package]\nname = \"slow\"\n[package.metadata.gen]\nwrites = \"lean/Net/Gen/\"\n{more}"
            );
            let tree = Tree::of(&[("subprojects/net/crates/slow/Cargo.toml", &manifest)]);
            let own = generators(&tree).unwrap().pop().unwrap();
            (own, in_the_cycle(&tree).unwrap(), sees(&tree).unwrap().remove("slow").unwrap())
        };
        let (slow, left, seen) = with("in-the-cycle = true\nsees = [\"lean/Net/Words\"]\n");
        assert_eq!(
            (left, seen),
            (["slow".to_string()].into(), vec!["subprojects/net/lean/Net/Words".to_string()])
        );
        let named = || Which::These(["slow".to_string()].into());
        let whole = ["gen", "--check", "--whole"];
        assert_eq!([slow.check(&Which::Changed).len(), slow.check(&Which::All).len()], [2, 3]);
        assert_eq!((slow.check(&Which::All), slow.check(&named())), (&whole[..], &whole[..]));
        let (quick, left, seen) = with("");
        assert!(left.is_empty() && seen.is_empty());
        for which in [Which::Changed, Which::All, named()] {
            assert_eq!(quick.check(&which), ["gen", "--check"]);
        }
    }
}
