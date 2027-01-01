//! What a change makes different (spec 004 FR10). That a file has changed says little: `external.toml` has an entry for each of
//! hundreds of inputs, and a generator can write the same as before. So what a file says about many things is compared with what it
//! said at the base, crates by what they are built from, and generators by all that they read.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result};
use sha2::{Digest as _, Sha256};
use versions::Versions;

use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{generate, layout, literals, remembered};
use processors::in_parallel;

/// What a change makes different, but for the modules.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Differences {
    /// The files that have changed, by their paths.
    pub files: Vec<String>,
    /// The crates that are built from something else: from other files, from other packages from outside, or from such a crate.
    pub crates: BTreeSet<String>,
    /// The commands that read another input now, as `used-by` has them.
    pub commands: BTreeSet<String>,
    /// The inputs that are other ones: new ones, and those with other files or another version in some set.
    pub inputs: BTreeSet<String>,
    /// The modules of `cargo xtask` that have changed, and those that use such a one directly: all of them when a package from outside is
    /// another one. `cli`, which reads the command line for each of them, counts only for itself.
    pub tools: BTreeSet<String>,
    /// The crates that generate Lean, and are other ones or have other data or inputs: they can write something else.
    pub generators: BTreeSet<String>,
    /// Those whose check holds something that has changed to what they generate from, such as the comments of a library or the marks of a text.
    pub holding: BTreeSet<String>,
    /// What of Lake's file is another one.
    pub lake: Lake,
}

/// What differs in `lakefile.toml`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lake {
    /// Something that holds for every module.
    pub everything: bool,
    pub libraries: BTreeSet<String>,
    /// Programs, each with the module that it starts in.
    pub programs: BTreeMap<String, String>,
}

/// What is different since a commit, where these files have changed.
pub fn since(repo: &Repo, base: &str, files: Vec<String>) -> Result<Differences> {
    Differences::of(&Tree::load(repo)?, files, &|path| at(repo, base, path))
}

/// The same of the generators alone.
pub fn generators_since(repo: &Repo, tree: &Tree, base: &str, files: Vec<String>) -> Result<Differences> {
    Differences::of_generators(tree, files, &|path| at(repo, base, path))
}

/// The inputs that are others than at a commit: by what is pinned of them, and by which versions the sets have.
pub fn inputs_since(repo: &Repo, base: &str) -> Result<BTreeSet<String>> {
    let read = |file: &dyn Fn(&str) -> String| {
        let [external, sets] = PINS.map(file);
        Versions::parse(Path::new(""), &external, &sets)
    };
    let is = read(&|path| std::fs::read_to_string(repo.path(path)).unwrap_or_default())?;
    Ok(inputs(read(&|path| at(repo, base, path)).ok().as_ref(), &is))
}

/// A file of a commit; one that it has not, had nothing.
pub fn at(repo: &Repo, commit: &str, path: &str) -> String {
    repo::output(repo.command("git").args(["show", &format!("{commit}:{path}")])).unwrap_or_default()
}

/// The command by which an input says that generators read it.
const GENERATORS: &str = "gen";

/// The command that reads the texts, and everything that the files with the pins say: a text can be one that only people read, and a link
/// leads to it by its addresses.
const OF_ALL_PINS: &str = "coverage";

/// The files with the inputs and their versions.
const PINS: [&str; 2] = ["external.toml", "versions.toml"];

impl Differences {
    /// What is different in a tree where these files have changed; `old` has the text of a file as it was.
    pub fn of(tree: &Tree, files: Vec<String>, old: &dyn Fn(&str) -> String) -> Result<Differences> {
        let has = |path: &str| files.iter().any(|file| file == path);
        let new = |path: &str| tree.files.get(path).cloned().unwrap_or_default();
        let before = |path: &str| if has(path) { old(path) } else { new(path) };
        let mut found = Differences::default();
        if PINS.iter().any(|path| has(path)) {
            let read = |[external, sets]: [String; 2]| Versions::parse(Path::new(""), &external, &sets);
            let (was, is) = (read(PINS.map(before)).ok(), read(PINS.map(new))?);
            found.commands = commands(was.as_ref(), &is);
            found.inputs = inputs(was.as_ref(), &is);
            let says = |text: String| text.parse::<toml::Table>().ok();
            if PINS.iter().any(|path| says(before(path)) != says(new(path))) {
                found.commands.insert(OF_ALL_PINS.to_string());
            }
        }
        if has("lakefile.toml") {
            found.lake = lake(&before("lakefile.toml"), &new("lakefile.toml"));
        }
        let crates = Crates::of(tree)?;
        found.crates = crates.others(&files, &before)?;
        found.tools = tools(tree, &files, crates.is_built_otherwise(TOOLS, &files, &before)?);
        found.files = files;
        found.add_generators(tree)?;
        Ok(found)
    }

    /// Only what says which generators are other ones: that is asked before every build.
    pub fn of_generators(
        tree: &Tree,
        files: Vec<String>,
        old: &dyn Fn(&str) -> String,
    ) -> Result<Differences> {
        let new = |path: &str| tree.files.get(path).cloned().unwrap_or_default();
        let before = |path: &str| if files.iter().any(|file| file == path) { old(path) } else { new(path) };
        let mut found = Differences::default();
        if PINS.iter().any(|path| files.iter().any(|file| file == path)) {
            let read = |[external, sets]: [String; 2]| Versions::parse(Path::new(""), &external, &sets);
            let (was, is) = (read(PINS.map(before)).ok(), read(PINS.map(new))?);
            found.commands = commands(was.as_ref(), &is);
            found.inputs = inputs(was.as_ref(), &is);
        }
        found.crates = Crates::of(tree)?.others(&files, &before)?;
        found.files = files;
        found.add_generators(tree)?;
        Ok(found)
    }

    /// The generators that can write something else now: by their crates, by the inputs and the directories that they say they read, and by the data of their part of the project, but for what is said of its
    /// units, which none of them finds (`test-knowledge`). Those whose check alone can read something else hold it: that reads all of the data, and can read any input of `gen`.
    fn add_generators(&mut self, tree: &Tree) -> Result<()> {
        let (reads, sees) = (generate::reads(tree)?, generate::sees(tree)?);
        let is_below =
            |path: &String, seen: &String| path.strip_prefix(seen).is_some_and(|rest| rest.starts_with('/'));
        for (package, writes) in generate::packages(tree)? {
            let has_seen_others = sees.get(&package).is_some_and(|sees| {
                self.files.iter().any(|path| sees.iter().any(|seen| is_below(path, seen)))
            });
            let data = |writes: &String| format!("{}spec-data/", layout::part(writes).0);
            let data: Vec<String> = writes.iter().map(data).collect();
            let own = self.files.iter().filter(|path| data.iter().any(|data| path.starts_with(data)));
            let is_about_units =
                |path: &&String| path.rsplit('/').next().is_some_and(remembered::is_about_units);
            let (about_units, data): (Vec<&String>, Vec<&String>) = own.partition(is_about_units);
            let has_other_inputs = reads.get(&package).is_some_and(|reads| !reads.is_disjoint(&self.inputs));
            if self.crates.contains(&package) || !data.is_empty() || has_other_inputs || has_seen_others {
                self.generators.insert(package);
            } else if !about_units.is_empty() || self.commands.contains(GENERATORS) {
                self.holding.insert(package);
            }
        }
        self.holding.extend(generate::holding(tree, &self.files)?);
        Ok(())
    }

    /// Everything but the files, in a line; nothing when only files differ.
    pub fn show(&self) -> Option<String> {
        fn list<'a>(what: &str, names: impl Iterator<Item = &'a String>) -> Option<String> {
            let names: Vec<&str> = names.map(String::as_str).collect();
            (!names.is_empty()).then(|| format!("{what} {}", names.join(", ")))
        }
        let Lake { everything, libraries, programs } = &self.lake;
        let parts = [
            list("the crates", self.crates.iter()),
            list("the inputs of", self.commands.iter()),
            list("the tools", self.tools.iter()),
            everything.then(|| "how every module is built".to_string()),
            list("how these libraries are built:", libraries.iter()),
            list("how these programs are built:", programs.keys()),
        ];
        let parts: Vec<String> = parts.into_iter().flatten().collect();
        (!parts.is_empty()).then(|| parts.join("; "))
    }
}

/// The crate of `cargo xtask`.
pub const TOOLS: &str = "xtask";

/// The modules of `cargo xtask` that have changed, and those that use one of them; or all.
fn tools(tree: &Tree, files: &[String], all: bool) -> BTreeSet<String> {
    let name = |path: &str| path.strip_prefix("xtask/src/")?.strip_suffix(".rs").map(str::to_string);
    let changed: BTreeSet<String> = files.iter().filter_map(|path| name(path)).collect();
    // Nobody uses one of none, and to read what 70 modules name takes a second.
    if changed.is_empty() && !all {
        return changed;
    }
    let modules: Vec<(String, &str)> =
        tree.under("xtask/src/", ".rs").filter_map(|(path, text)| Some((name(path)?, text))).collect();
    let is_other = |(_, text): &(String, &str)| {
        all || used(&literals::code_of_rust(text))
            .iter()
            .any(|used| *used != "cli" && changed.contains(*used))
    };
    let users = modules.iter().zip(in_parallel(&modules, is_other)).filter(|(_, is_other)| *is_other);
    users.map(|((name, _), _)| name.clone()).chain(changed.iter().cloned()).collect()
}

/// A number for the modules of `cargo xtask` that these are and all that they use, however indirectly, by their text: what runs a suite in a landing is these, and a change of another one runs it
/// as it ran (n347 of Jan 1 2027 changed `stock` alone, and ran every suite again). `main` and `cli`, which read the command line for all of them, are no part of it.
pub fn number_of_modules(tree: &Tree, starts: &[&str]) -> String {
    let name = |path: &str| path.strip_prefix("xtask/src/")?.strip_suffix(".rs").map(str::to_string);
    let modules: BTreeMap<String, &str> =
        tree.under("xtask/src/", ".rs").filter_map(|(path, text)| Some((name(path)?, text))).collect();
    let (mut open, mut seen): (Vec<String>, BTreeSet<String>) =
        (starts.iter().map(ToString::to_string).collect(), BTreeSet::new());
    while let Some(module) = open.pop() {
        let Some(text) = modules.get(&module) else { continue };
        if ["main", "cli"].contains(&module.as_str()) || !seen.insert(module.clone()) {
            continue;
        }
        open.extend(used(&literals::code_of_rust(text)).into_iter().map(str::to_string));
    }
    let parts: Vec<(String, String)> =
        seen.iter().map(|module| (module.clone(), modules[module].to_string())).collect();
    crate::answers::number_of_parts(&parts)
}

/// What a module of `cargo xtask` names of others in its code: `use crate::{deps, lake}`, `crate::fetch::hash`. Names that are no modules can
/// be among them.
fn used(program: &str) -> BTreeSet<&str> {
    let is_no_word = |c: char| !c.is_alphanumeric() && c != '_';
    let mut found = BTreeSet::new();
    for (at, before) in program.match_indices("crate::") {
        let rest = &program[at + before.len()..];
        match rest.strip_prefix('{') {
            Some(list) => found.extend(list.split(';').next().unwrap_or_default().split(is_no_word)),
            None => found.extend(rest.split(is_no_word).next()),
        }
    }
    found
}

/// What is read of an input: the hashes of its versions, and which of them the sets and their profiles have. Where a file comes from and its
/// license are no part of that.
type Read = (BTreeMap<String, String>, Vec<[Vec<String>; 2]>);

/// What is read of each input.
fn read(versions: &Versions) -> BTreeMap<&str, Read> {
    let of = |(name, input): (&'_ str, &versions::Input)| -> Read {
        let hashes = input.versions.iter().map(|(version, pin)| (version.clone(), pin.hash.clone()));
        let picks = versions.sets().map(|set| {
            let own = set.version(name).into_iter().collect();
            let of_profiles = set.versions_of_profiles(name).unwrap_or_default();
            [own, of_profiles].map(|picks: Vec<&str>| picks.into_iter().map(str::to_string).collect())
        });
        (hashes.collect(), picks.collect())
    };
    versions.inputs().map(|(name, input)| (name, of((name, input)))).collect()
}

/// The inputs that are not what they were. Without the old files, all of them.
fn inputs(old: Option<&Versions>, new: &Versions) -> BTreeSet<String> {
    let old = old.map(read).unwrap_or_default();
    read(new)
        .into_iter()
        .filter(|(name, now)| old.get(name) != Some(now))
        .map(|(name, _)| name.to_string())
        .collect()
}

/// The commands that read something else now: an input more or less, or one that is another one. Without the old files, every command.
fn commands(old: Option<&Versions>, new: &Versions) -> BTreeSet<String> {
    let of = |versions: &Versions| -> BTreeMap<String, BTreeMap<String, Read>> {
        let read = read(versions);
        let mut found: BTreeMap<String, BTreeMap<String, Read>> = BTreeMap::new();
        for (name, input) in versions.inputs() {
            for command in &input.used_by {
                found.entry(command.clone()).or_default().insert(name.to_string(), read[name].clone());
            }
        }
        found
    };
    let (old, new) = (old.map(of).unwrap_or_default(), of(new));
    let names = old.keys().chain(new.keys()).filter(|command| old.get(*command) != new.get(*command));
    names.cloned().collect()
}

/// Which libraries and programs are other ones. What says something of all of them makes everything another one, and so does a file
/// that cannot be read. The list of what is built without a name is no part of any module; `deps` holds it to the layout.
fn lake(old: &str, new: &str) -> Lake {
    let everything = Lake { everything: true, ..Lake::default() };
    let (Ok(mut old), Ok(mut new)) = (old.parse::<toml::Table>(), new.parse::<toml::Table>()) else {
        return everything;
    };
    let mut entries = |key: &str| {
        let take = |file: &mut toml::Table| -> BTreeMap<String, toml::Value> {
            let all = file.remove(key).and_then(|all| all.as_array().cloned()).unwrap_or_default();
            let name = |entry: &toml::Value| Some(entry.get("name")?.as_str()?.to_string());
            all.into_iter().filter_map(|entry| Some((name(&entry)?, entry))).collect()
        };
        let (old, new) = (take(&mut old), take(&mut new));
        new.into_iter().filter(|(name, entry)| old.get(name) != Some(entry)).collect::<BTreeMap<_, _>>()
    };
    let (libraries, programs) = (entries("lean_lib"), entries("lean_exe"));
    for file in [&mut old, &mut new] {
        file.remove("defaultTargets");
    }
    if old != new {
        return everything;
    }
    let root =
        |entry: &toml::Value| entry.get("root").and_then(toml::Value::as_str).unwrap_or_default().to_string();
    Lake {
        everything: false,
        libraries: libraries.into_keys().collect(),
        programs: programs.into_iter().map(|(name, entry)| (name, root(&entry))).collect(),
    }
}

/// The crates of the workspace.
struct Crates {
    /// Where each is, with a `/` at the end, and its `Cargo.toml`.
    own: BTreeMap<String, (String, String)>,
    workspace: String,
    lock: String,
}

/// The entries of a lock file, by name: a name can have several versions.
type Lock = BTreeMap<String, Vec<toml::Value>>;

impl Crates {
    fn of(tree: &Tree) -> Result<Crates> {
        let text = |path: &str| tree.files.get(path).cloned().unwrap_or_default();
        let own = layout::all_crates(tree)?.into_iter().map(|own| (own.name, own.directory));
        let own = own.chain([("xtask".to_string(), "xtask/".to_string())]).map(|(name, directory)| {
            let manifest = text(&format!("{directory}Cargo.toml"));
            (name, (directory, manifest))
        });
        Ok(Crates { own: own.collect(), workspace: text("Cargo.toml"), lock: text("Cargo.lock") })
    }

    /// Those that a change of these files makes other ones; `before` has the text of a file as it was.
    fn others(&self, files: &[String], before: &dyn Fn(&str) -> String) -> Result<BTreeSet<String>> {
        let of_the_workspace = of_the_workspace(&before("Cargo.toml"), &self.workspace);
        let is_of_all = files.iter().any(|path| OF_ALL.contains(&path.as_str()));
        let Some(dependencies) = of_the_workspace.filter(|_| !is_of_all) else {
            return Ok(self.own.keys().cloned().collect());
        };
        let has_changed = |directory: &str| files.iter().any(|path| path.starts_with(directory));
        let mut others = BTreeSet::new();
        for (name, (directory, manifest)) in &self.own {
            let names_one = names_one(manifest, &dependencies);
            if has_changed(directory)
                || names_one.with_context(|| format!("reading {directory}Cargo.toml"))?
            {
                others.insert(name.clone());
            }
        }
        // Of the packages from outside, those with another entry. What depends on one of all these is another one too.
        let (old, new) = (read_lock(&before("Cargo.lock")).unwrap_or_default(), read_lock(&self.lock)?);
        others.extend(
            new.iter().filter(|(name, all)| old.get(*name) != Some(all)).map(|(name, _)| name.clone()),
        );
        let mut open: Vec<String> = others.iter().cloned().collect();
        while let Some(other) = open.pop() {
            let depends = |entry: &toml::Value| needs(entry).contains(&other);
            for (name, _) in new.iter().filter(|(_, entries)| entries.iter().any(depends)) {
                if others.insert(name.clone()) {
                    open.push(name.clone());
                }
            }
        }
        others.retain(|name| self.own.contains_key(name));
        Ok(others)
    }
}

impl Crates {
    /// Whether a crate is compiled from other packages from outside, or by another Rust. What is said of all crates is asked of
    /// `others`.
    fn is_built_otherwise(
        &self,
        name: &str,
        files: &[String],
        before: &dyn Fn(&str) -> String,
    ) -> Result<bool> {
        let outside = |lock: &Lock| {
            let mut seen = BTreeMap::new();
            let mut open = vec![name.to_string()];
            while let Some(next) = open.pop() {
                let Some(entries) = lock.get(&next).filter(|_| !seen.contains_key(&next)) else { continue };
                let is_outside = |entry: &toml::Value| entry.get("source").is_some();
                seen.insert(
                    next,
                    entries.iter().filter(|entry| is_outside(entry)).cloned().collect::<Vec<_>>(),
                );
                open.extend(entries.iter().flat_map(needs));
            }
            seen.retain(|_, entries| !entries.is_empty());
            seen
        };
        let old = read_lock(&before("Cargo.lock")).unwrap_or_default();
        Ok(files.iter().any(|path| OF_ALL.contains(&path.as_str()))
            || outside(&old) != outside(&read_lock(&self.lock)?))
    }
}

/// What builds every crate.
const OF_ALL: [&str; 2] = ["rust-toolchain.toml", ".cargo/config.toml"];

/// What `cargo xtask` is built from in its own directory. The lists beside it are read when it runs.
const PARTS_OF_TOOLS: [&str; 3] = ["xtask/Cargo.toml", "xtask/src/", "xtask/lean/"];

/// A number for what a crate is built from: its files and those of the crates of ours that it needs, the packages from outside by their entries in the lock file, the
/// workspace and the toolchain. Where a checkout stands is no part of that: only tests ask for it (`a_program_is_what_its_crates_have`).
pub fn number_of(tree: &Tree, package: &str) -> Result<String> {
    number_with(tree, package, &PARTS_OF_TOOLS)
}

/// The same of `cargo xtask` without its modules, which `number_of_modules` has by what uses what: its manifest, its Lean, its packages and the workspace.
pub fn number_of_packages(tree: &Tree, package: &str) -> Result<String> {
    number_with(tree, package, &["xtask/Cargo.toml", "xtask/lean/"])
}

fn number_with(tree: &Tree, package: &str, of_tools: &[&str]) -> Result<String> {
    let mut own: BTreeMap<String, Vec<String>> =
        layout::all_crates(tree)?.into_iter().map(|own| (own.name, vec![own.directory])).collect();
    own.insert(TOOLS.to_string(), of_tools.iter().map(ToString::to_string).collect());
    let lock = read_lock(tree.files.get("Cargo.lock").context("no Cargo.lock")?)?;
    let mut parts: BTreeMap<String, String> = BTreeMap::new();
    for path in OF_ALL.into_iter().chain(["Cargo.toml"]) {
        parts.extend(tree.files.get(path).map(|text| (path.to_string(), text.clone())));
    }
    let (mut open, mut seen) = (vec![package.to_string()], BTreeSet::new());
    while let Some(name) = open.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let entries = lock.get(&name).with_context(|| format!("Cargo.lock has no `{name}`"))?;
        open.extend(entries.iter().flat_map(needs));
        match own.get(&name) {
            Some(places) => {
                let files = places.iter().flat_map(|place| tree.under(place, ""));
                parts.extend(files.map(|(path, text)| (path.to_string(), text.to_string())));
            }
            None => {
                let shown = entries.iter().map(ToString::to_string).collect();
                parts.insert(format!("{name} of the lock file"), shown);
            }
        }
    }
    let mut hash = Sha256::new();
    for part in parts.iter().flat_map(|(name, text)| [name, text]) {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    Ok(hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect())
}

/// Whether a crate is built from another one, by the lock file.
pub fn is_built_from(tree: &Tree, package: &str, other: &str) -> Result<bool> {
    let lock = read_lock(tree.files.get("Cargo.lock").context("no Cargo.lock")?)?;
    let (mut open, mut seen) = (vec![package.to_string()], BTreeSet::new());
    while let Some(name) = open.pop() {
        if name == other {
            return Ok(true);
        }
        if seen.insert(name.clone()) {
            open.extend(lock.get(&name).into_iter().flatten().flat_map(needs));
        }
    }
    Ok(false)
}

/// The names of what a package of the lock file depends on: `serde`, or `serde 1.0.219` where there are several.
fn needs(entry: &toml::Value) -> Vec<String> {
    let all = entry.get("dependencies").and_then(toml::Value::as_array).into_iter().flatten();
    all.filter_map(|one| one.as_str()?.split(' ').next()).map(str::to_string).collect()
}

/// Whether a crate has one of these dependencies of the workspace, for its program, its tests, its build script or one kind of machine: in a
/// table of all of them or in one of its own, by its name or by another.
fn names_one(manifest: &str, dependencies: &BTreeSet<String>) -> Result<bool> {
    fn of(table: &toml::Table, dependencies: &BTreeSet<String>) -> bool {
        table.iter().any(|(key, value)| match value.as_table() {
            Some(all) if key.ends_with("dependencies") => all.iter().any(|(name, entry)| {
                // `other = { workspace = true, package = "serde" }` is found by either name.
                let package = entry.get("package").and_then(toml::Value::as_str);
                [Some(name.as_str()), package].into_iter().flatten().any(|name| dependencies.contains(name))
            }),
            // `[target.'cfg(unix)'.dependencies]`
            Some(all) => of(all, dependencies),
            None => false,
        })
    }
    let manifest: toml::Table = manifest.parse()?;
    Ok(of(&manifest, dependencies))
}

fn read_lock(text: &str) -> Result<Lock> {
    let file: toml::Table = text.parse().context("reading Cargo.lock")?;
    let mut lock = Lock::new();
    for entry in file.get("package").and_then(toml::Value::as_array).into_iter().flatten() {
        let name = entry.get("name").and_then(toml::Value::as_str).context("a package has a name")?;
        lock.entry(name.to_string()).or_default().push(entry.clone());
    }
    Ok(lock)
}

/// The dependencies that the workspace has in another way now; nothing when what differs holds for every crate.
fn of_the_workspace(old: &str, new: &str) -> Option<BTreeSet<String>> {
    if old == new {
        return Some(BTreeSet::new());
    }
    let take = |text: &str| -> Option<(toml::Table, toml::Table)> {
        let mut file: toml::Table = text.parse().ok()?;
        let named = file.get_mut("workspace")?.as_table_mut()?.remove("dependencies")?;
        Some((file, named.as_table()?.clone()))
    };
    let ((old_rest, old), (new_rest, new)) = (take(old)?, take(new)?);
    let names = old.keys().chain(new.keys()).filter(|name| old.get(*name) != new.get(*name));
    (old_rest == new_rest).then(|| names.cloned().collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// An input of `external.toml` that these commands read, with one digit for its hash.
    fn input(name: &str, used_by: &str, hash: &str) -> String {
        format!(
            "[{name}]\ntitle = \"x\"\nused-by = [{used_by}]\nlatest = {{ fixed = \"it is old\" }}\n[{name}.versions.1]\n\
             files = {{ a = \"https://example.com/{name}\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
            hash.repeat(64)
        )
    }

    /// spec 004 FR10, spec 003 FR7: a change of `external.toml` or `versions.toml` is one for the commands that read an input whose files or
    /// version are others now, for those that read one input more or less, and for no others.
    #[test]
    fn pins_are_compared_by_who_reads_them() {
        let versions = |inputs: &[String], sets: &str| Versions::parse(Path::new(""), &inputs.concat(), sets);
        let sets = "[latest]\nucd = \"1\"\nzlib = \"1\"\n";
        let (ucd, zlib) = (
            input("ucd", "\"gen\", \"conformance unicode/a\"", "1"),
            input("zlib", "\"conformance b\"", "2"),
        );
        let old = versions(&[ucd.clone(), zlib.clone()], sets).unwrap();
        let since = |inputs: &[String], sets: &str| commands(Some(&old), &versions(inputs, sets).unwrap());
        assert_eq!(since(&[ucd.clone(), zlib.clone()], sets), set(&[]));
        // Other words about it, and another address for the same files.
        let words = ucd.replace("title = \"x\"", "title = \"y\"").replace("example.com", "example.org");
        assert_eq!(since(&[words, zlib.clone()], sets), set(&[]));
        let zlib_2 = input("zlib", "\"conformance b\"", "3");
        assert_eq!(since(&[ucd.clone(), zlib_2], sets), set(&["conformance b"]));
        // A new input, and one that has another reader.
        let zstd = input("zstd", "\"conformance b\", \"coverage\"", "4");
        let more = format!("{sets}zstd = \"1\"\n");
        assert_eq!(since(&[ucd.clone(), zlib.clone(), zstd], &more), set(&["conformance b", "coverage"]));
        let read_by_others = input("ucd", "\"conformance unicode/a\"", "1");
        assert_eq!(since(&[read_by_others, zlib.clone()], sets), set(&["gen"]));
        // Another version for the profiles.
        let both = format!(
            "{ucd}[ucd.versions.0]\nfiles = {{ a = \"https://example.com/0\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
            "0".repeat(64)
        );
        let old = versions(&[both.clone(), zlib.clone()], sets).unwrap();
        let of_profiles =
            versions(&[both, zlib.clone()], &format!("{sets}[latest.profiles]\nucd = \"0\"\n")).unwrap();
        assert_eq!(commands(Some(&old), &of_profiles), set(&["gen", "conformance unicode/a"]));
        // Nobody knows what was there.
        assert_eq!(commands(None, &old), set(&["gen", "conformance unicode/a", "conformance b"]));
    }

    /// spec 004 FR10, FR25: who counts the texts reads all that is said of them, also which are only for people and where they are from.
    #[test]
    fn what_reads_all_of_the_pins_reads_every_word() {
        let external = input("ucd", "\"gen\"", "1");
        let since = |path: &str, new: &str| {
            let tree = Tree::of(&[
                ("external.toml", if path == "external.toml" { new } else { &external }),
                ("versions.toml", if path == "versions.toml" { new } else { "[latest]\nucd = \"1\"\n" }),
                ("Cargo.toml", WORKSPACE),
                ("Cargo.lock", LOCK),
            ]);
            let old = |path: &str| {
                if path == "versions.toml" { "[latest]\nucd = \"1\"\n".to_string() } else { external.clone() }
            };
            Differences::of(&tree, vec![path.to_string()], &old).unwrap().commands
        };
        for (from, to) in [("https://example.com", "https://example.org"), ("it is old", "it is over")] {
            let commands = since("external.toml", &external.replace(from, to));
            assert_eq!(commands, set(&["coverage"]), "{to}");
        }
        let for_people = external.replace("used-by = [\"gen\"]", "read-by = \"people\"");
        assert_eq!(since("external.toml", &for_people), set(&["coverage", "gen"]));
        assert_eq!(since("external.toml", &format!("# A comment.\n{external}")), set(&[]));
        assert_eq!(
            since("versions.toml", "[latest]\nucd = \"1\"\n[other]\nucd = \"1\"\n"),
            set(&["coverage", "gen"])
        );
    }

    /// spec 004 FR10: a module of `cargo xtask` counts with those that name it, but not with what those are named by; the one that reads the
    /// command line counts alone, and all count when they are built from something else.
    #[test]
    fn tools_are_others_with_what_they_use() {
        let tree = |lock: &str| {
            Tree::of(&[
                ("Cargo.toml", WORKSPACE),
                ("Cargo.lock", lock),
                ("xtask/src/main.rs", "mod stock;\nmod replay;\n"),
                ("xtask/src/cli.rs", ""),
                ("xtask/src/fetch.rs", "use crate::cli::Args;\n"),
                ("xtask/src/stock.rs", "use crate::cli::Args;\nfn a() { crate::fetch::b() }\n"),
                ("xtask/src/replay.rs", "use crate::{cli::Args, processes::{self, Largest},\n    stock};\n"),
                ("xtask/src/processes.rs", "#[cfg(test)]\nmod tests {\n    use crate::fetch;\n}\n"),
            ])
        };
        let since = |path: &str, lock: &str| {
            let old = |path: &str| if path == "Cargo.lock" { LOCK.to_string() } else { String::new() };
            Differences::of(&tree(lock), vec![path.to_string()], &old).unwrap().tools
        };
        assert_eq!(since("xtask/src/fetch.rs", LOCK), set(&["fetch", "stock"]));
        assert_eq!(since("xtask/src/processes.rs", LOCK), set(&["processes", "replay"]));
        assert_eq!(since("xtask/src/cli.rs", LOCK), set(&["cli"]));
        assert_eq!(since("xtask/src/gone.rs", LOCK), set(&["gone"]));
        assert_eq!(since("crates/versions/src/lib.rs", LOCK), set(&[]));
        let every = set(&["cli", "fetch", "main", "processes", "replay", "stock"]);
        assert_eq!(since("rust-toolchain.toml", LOCK), every);
        let digest = |version: &str| {
            let old = "name = \"digest\"\nversion = \"0.11.0\"";
            LOCK.replace(old, &format!("name = \"digest\"\nversion = \"{version}\"\nsource = \"registry\""))
        };
        assert_eq!(since("Cargo.lock", &digest("0.11.1")), every);
        // A package that it is not built from.
        let more = format!("{LOCK}[[package]]\nname = \"zip\"\nversion = \"9.0.0\"\nsource = \"registry\"\n");
        assert_eq!(since("Cargo.lock", &more), set(&[]));
    }

    /// spec 004 FR10: what a module of `cargo xtask` uses can be seen in its text: none gives the crate another name, or goes to the module
    /// above by `super`.
    #[test]
    fn tools_name_what_they_use() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        for (path, text) in tree.under("xtask/src/", ".rs") {
            let code = literals::code_of_rust(text);
            for word in ["crate as ", "super::", "self::super"] {
                assert!(!code.contains(word), "{path} says `{word}`");
            }
        }
    }

    /// spec 004 FR10, spec 060 FR3: a library or a program that is new in Lake's file is all that is different then, and what is said of
    /// everything makes everything different.
    #[test]
    fn lakes_file_is_compared_by_entry() {
        let old = "name = \"a\"\ndefaultTargets = [\"Ecma\"]\n[leanOptions]\nautoImplicit = false\n\
            [[lean_lib]]\nname = \"Ecma\"\nglobs = [\"Ecma.+\"]\n[[lean_exe]]\nname = \"run\"\nroot = \"Run.Main\"\n";
        let fonts = "[[lean_lib]]\nname = \"Fonts\"\nglobs = [\"Fonts.+\"]\n[[lean_exe]]\nname = \"fonts\"\nroot = \"Fonts.Run.Main\"\n";
        assert_eq!(lake(old, &format!("# Fonts\n{old}")), Lake::default());
        let new = lake(
            old,
            &old.replace("[\"Ecma\"]", "[\"Ecma\", \"Fonts\"]")
                .replace("[[lean_lib]]\nname = \"Ecma\"", &format!("{fonts}[[lean_lib]]\nname = \"Ecma\"")),
        );
        let programs = [("fonts".to_string(), "Fonts.Run.Main".to_string())].into();
        assert_eq!(new, Lake { everything: false, libraries: set(&["Fonts"]), programs });
        // One that is gone takes its modules with it, which `deps` asks for.
        assert_eq!(lake(&format!("{old}{fonts}"), old), Lake::default());
        let other_options =
            old.replace("globs = [\"Ecma.+\"]", "globs = [\"Ecma.+\"]\nmoreLeanArgs = [\"-M\", \"3500\"]");
        assert_eq!(lake(old, &other_options).libraries, set(&["Ecma"]));
        assert!(lake(old, &old.replace("autoImplicit = false", "autoImplicit = true")).everything);
        assert!(lake(old, &old.replace("name = \"a\"", "name = \"b\"")).everything);
        assert!(lake("", old).everything && lake(old, "[").everything);
    }

    const WORKSPACE: &str = "[workspace]\nmembers = [\"xtask\", \"crates/*\"]\n[workspace.dependencies]\nsha2 = \"0.11\"\ntoml = \"1\"\n";
    const LOCK: &str = "version = 4\n\
        [[package]]\nname = \"digest\"\nversion = \"0.11.0\"\n\
        [[package]]\nname = \"sha2\"\nversion = \"0.11.0\"\ndependencies = [\n \"digest 0.11.0\",\n]\n\
        [[package]]\nname = \"toml\"\nversion = \"1.0.0\"\n\
        [[package]]\nname = \"versions\"\nversion = \"0.0.0\"\ndependencies = [\n \"toml\",\n]\n\
        [[package]]\nname = \"unicode\"\nversion = \"0.0.0\"\ndependencies = [\n \"versions\",\n]\n\
        [[package]]\nname = \"judge\"\nversion = \"0.0.0\"\ndependencies = [\n \"sha2\",\n]\n\
        [[package]]\nname = \"xtask\"\nversion = \"0.0.0\"\ndependencies = [\n \"judge\",\n \"versions\",\n]\n";

    /// spec 004 FR10: a crate is another one with its own files, with those of a crate that it depends on, and with a package from outside
    /// that has another entry in the lock file, however far below; and all of them are when the toolchain is.
    #[test]
    fn crates_are_others_by_what_they_are_built_from() {
        let manifest = |name: &str, needs: &str| {
            format!("[package]\nname = \"{name}\"\n[dependencies]\n{needs}.workspace = true\n")
        };
        let (versions, unicode) = (manifest("versions", "toml"), manifest("unicode", "versions"));
        let (judge, xtask) = (manifest("judge", "sha2"), manifest("xtask", "judge"));
        let others = |files: &[&str], workspace: &str, lock: &str| {
            let tree = Tree::of(&[
                ("Cargo.toml", workspace),
                ("Cargo.lock", lock),
                ("crates/versions/Cargo.toml", &versions),
                ("crates/unicode/Cargo.toml", &unicode),
                ("crates/judge/Cargo.toml", &judge),
                ("xtask/Cargo.toml", &xtask),
            ]);
            let files: Vec<String> = files.iter().map(|path| path.to_string()).collect();
            let before =
                |path: &str| if path == "Cargo.toml" { WORKSPACE.to_string() } else { LOCK.to_string() };
            Crates::of(&tree)
                .unwrap()
                .others(&files, &before)
                .unwrap()
                .into_iter()
                .collect::<Vec<_>>()
                .join(" ")
        };
        let every = "judge unicode versions xtask";
        assert_eq!(others(&["README.md", "lean/A.lean"], WORKSPACE, LOCK), "");
        assert_eq!(others(&["crates/unicode/src/main.rs"], WORKSPACE, LOCK), "unicode");
        assert_eq!(others(&["crates/versions/src/lib.rs"], WORKSPACE, LOCK), "unicode versions xtask");
        assert_eq!(others(&["crates/versions-of/a.rs"], WORKSPACE, LOCK), "");
        assert_eq!(others(&["rust-toolchain.toml"], WORKSPACE, LOCK), every);
        // The packages from outside.
        let lock = LOCK
            .replace("name = \"digest\"\nversion = \"0.11.0\"", "name = \"digest\"\nversion = \"0.11.1\"");
        assert_eq!(others(&["Cargo.lock"], WORKSPACE, &lock), "judge xtask");
        let more = format!("{LOCK}[[package]]\nname = \"zip\"\nversion = \"9.0.0\"\n");
        assert_eq!(others(&["Cargo.lock"], WORKSPACE, &more), "");
        // The workspace: another way to have a dependency, a new one that nobody has, and what holds for all.
        let features =
            WORKSPACE.replace("sha2 = \"0.11\"", "sha2 = { version = \"0.11\", features = [\"asm\"] }");
        assert_eq!(others(&["Cargo.toml"], &features, LOCK), "judge xtask");
        assert_eq!(others(&["Cargo.toml"], &format!("{WORKSPACE}zip = \"9\"\n"), LOCK), "");
        // However a crate writes that it has one.
        let of_sha2 = BTreeSet::from(["sha2".to_string()]);
        for (manifest, has) in [
            ("[dependencies]\nsha2 = { workspace = true }\n", true),
            ("[dependencies.sha2]\nworkspace = true\n", true),
            ("[dev-dependencies]\nsha2.workspace = true\n", true),
            ("[build-dependencies.sha2]\nworkspace = true\n", true),
            ("[target.'cfg(unix)'.dependencies]\nsha2 = { workspace = true }\n", true),
            ("[target.'cfg(unix)'.dev-dependencies.sha2]\nworkspace = true\n", true),
            ("[dependencies]\nhashes = { workspace = true, package = \"sha2\" }\n", true),
            (
                "[dependencies]\nsha2-asm.workspace = true\n[package]\nname = \"sha2\"\n[features]\nsha2 = []\n",
                false,
            ),
        ] {
            assert_eq!(names_one(manifest, &of_sha2).unwrap(), has, "{manifest}");
        }
        assert!(names_one("[dependencies", &of_sha2).is_err());
        assert_eq!(
            others(&["Cargo.toml"], &format!("{WORKSPACE}[profile.dev]\nopt-level = 1\n"), LOCK),
            every
        );
    }

    /// spec 004 FR10, spec 003 FR8: a generator is another one by its crate, by the data of its part and by the inputs that it says it reads. What somebody marks in a text, and an input that
    /// only others read, can change what its check says, and not what it writes.
    #[test]
    fn generators_are_others_by_what_they_read() {
        let tables = "[package]\nname = \"tables\"\n[package.metadata.gen]\nwrites = \"lean/Net/Gen/\"\nreads = [\"ucd\"]\n\
                      checks = [\"lean/Net/Tls*/**.lean\"]\nsees = [\"lean/Net/Seen\"]\n";
        let (used_by_gen, used_by_a_suite) =
            (input("ucd", "\"gen\"", "1"), input("zlib", "\"conformance net/a\"", "2"));
        let external = format!("{used_by_gen}{used_by_a_suite}");
        let since = |path: &str, old: &str| {
            let tree = Tree::of(&[
                ("external.toml", &external),
                ("versions.toml", "[latest]\nucd = \"1\"\nzlib = \"1\"\n"),
                ("Cargo.toml", WORKSPACE),
                ("Cargo.lock", LOCK),
                ("subprojects/net/crates/tables/Cargo.toml", tables),
            ]);
            let found = Differences::of(&tree, vec![path.to_string()], &|_| old.to_string()).unwrap();
            let holding = found.holding.into_iter().map(|package| format!("only the check of {package}"));
            found.generators.into_iter().chain(holding).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(since("README.md", ""), "");
        // It writes the same, and its check reads the comments of the library, in the folder of its own sub-project.
        assert_eq!(
            since("subprojects/net/lean/Net/Tls13/Keys/Schedule.lean", ""),
            "only the check of tables"
        );
        assert_eq!(since("subprojects/net/lean/Net/Http/Fields.lean", ""), "");
        // What it reads of our own to write makes another one of it.
        assert_eq!(since("subprojects/net/lean/Net/Seen/By.lean", ""), "tables");
        assert_eq!(since("subprojects/net/lean/Net/SeenToo/By.lean", ""), "");
        assert_eq!(since("lean/Net/Seen/By.lean", ""), "");
        assert_eq!(since("subprojects/fonts/lean/Net/Tls13/Keys.lean", ""), "");
        assert_eq!(since("spec-data/ecma262/a.txt", ""), "node-source notation unicode");
        assert_eq!(since("subprojects/net/spec-data/rfc1/a.txt", ""), "tables");
        assert_eq!(since("subprojects/net/spec-data/rfc1/marks.txt", ""), "only the check of tables");
        assert_eq!(since("subprojects/net/crates/tables/src/main.rs", ""), "tables");
        assert_eq!(since("subprojects/fonts/spec-data/a.txt", ""), "");
        assert_eq!(since("external.toml", &external.replace("example.com/ucd", "example.org/ucd")), "");
        assert_eq!(since("external.toml", &external.replace(&"2".repeat(64), &"3".repeat(64))), "");
        // Only who says that it reads an input can write something else, and the check of the others can.
        assert_eq!(
            since("external.toml", &external.replace(&"1".repeat(64), &"3".repeat(64))),
            "tables only the check of node-source only the check of notation only the check of unicode"
        );
        // The short way before each build says the same.
        let tree = Tree::of(&[
            ("external.toml", &external),
            ("versions.toml", "[latest]\nucd = \"1\"\nzlib = \"1\"\n"),
            ("Cargo.toml", WORKSPACE),
            ("Cargo.lock", LOCK),
            ("subprojects/net/crates/tables/Cargo.toml", tables),
        ]);
        for (path, old) in [
            ("external.toml", external.replace(&"1".repeat(64), &"3".repeat(64))),
            ("spec-data/ecma262/a.txt", String::new()),
            ("subprojects/net/crates/tables/src/main.rs", String::new()),
            ("Cargo.lock", format!("{LOCK}\n")),
        ] {
            let old = |_: &str| old.clone();
            let whole = Differences::of(&tree, vec![path.to_string()], &old).unwrap();
            let short = Differences::of_generators(&tree, vec![path.to_string()], &old).unwrap();
            assert_eq!((short.generators, short.holding), (whole.generators, whole.holding), "{path}");
        }
    }
}
