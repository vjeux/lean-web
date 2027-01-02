//! What the generators have written, by all that they read for it (spec 003 FR8, spec 004 FR10). Every command that looks at the Lean of the project has those write first that can write something
//! else than what is committed. On a branch that changes one of them that would be at every command, so it is left out when what it is built from, its data, its inputs and what stands in its
//! directories are those of the last time that it wrote.
//!
//! What it reads is what its place in `test-knowledge` has, where each generator has to write the same: the pins of the inputs of its `reads`, and `spec-data/` of its own part of
//! the project, without the files that say what somebody has written or read of a text (`is_about_units`), for these change with every sentence that is written. A machine that lands
//! (`counts::is_own`) has each of them write that a change makes another one, so that nothing that lands rests on this.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use versions::{DEFAULT_SET, Versions};

use crate::repo::Repo;
use crate::tree::Tree;
use crate::{counts, layout, reach, seen};

/// The record, for each generator the number of what it read and wrote.
const RECORD: &str = "target/gen/written.json";

/// Whether a file of `spec-data/` with this name is about units: what makes each true, who has read that, which somebody has looked at, which sections do not count, what examples say, and how many words each has.
pub fn is_about_units(name: &str) -> bool {
    let of_examples = ["examples.txt", "first-runs.txt"];
    of_examples.contains(&name)
        || ["marks.txt", "readings.txt", seen::FILE, "scope.txt", "rules.txt"].contains(&name)
}

/// What is known of the generators of a checkout.
#[derive(Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Remembered(BTreeMap<String, String>);

/// A generator as this module knows it: its package, the directories that it writes and the inputs that it reads.
#[derive(Clone, Copy)]
pub struct Own<'a> {
    pub package: &'a str,
    pub writes: &'a [String],
    pub reads: &'a [String],
    /// The directories of the repository that it reads.
    pub sees: &'a [String],
}

impl Remembered {
    /// The record of a checkout; an empty one on a machine that lands, where each has to write.
    pub fn at(repo: &Repo) -> Remembered {
        if counts::is_own() { Remembered::default() } else { Remembered::read(repo) }
    }

    /// The record itself, for who adds to it.
    pub fn read(repo: &Repo) -> Remembered {
        let text = std::fs::read_to_string(repo.path(RECORD)).unwrap_or_default();
        serde_json::from_str(&text).unwrap_or_default()
    }

    /// Whether what a generator would write is there already.
    pub fn has(&self, repo: &Repo, tree: &Tree, own: Own<'_>) -> Result<bool> {
        let Some(before) = self.0.get(own.package) else { return Ok(false) };
        Ok(number(repo, tree, own)?.is_some_and(|now| now == *before))
    }

    /// Remember what a generator has read and written now.
    pub fn put(&mut self, repo: &Repo, tree: &Tree, own: Own<'_>) -> Result<()> {
        match number(repo, tree, own)? {
            Some(now) => drop(self.0.insert(own.package.to_string(), now)),
            None => drop(self.0.remove(own.package)),
        }
        Ok(())
    }

    pub fn keep(&self, repo: &Repo) -> Result<()> {
        let path = repo.path(RECORD);
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        // Another command may keep its own at the same time: each is there whole.
        let part = path.with_extension(format!("{}", std::process::id()));
        std::fs::write(&part, serde_json::to_string_pretty(self)?)
            .with_context(|| format!("writing {}", part.display()))?;
        std::fs::rename(&part, &path).with_context(|| format!("writing {}", path.display()))
    }
}

/// The generators whose changes were all tried, each with the number of what it was then: what it is built from and reads, and what stands where it writes. For `gen --check` some change each word of their texts, one after the other, and look
/// whether they write something else then. That takes 30 to 40 s with all processors, and nothing else decides it: no page and no comment of the library, for which the check runs again (`checks`).
const TRIED: &str = "target/gen/tried";

/// Where it is kept that the changes were tried of what a generator is now; none when nobody can say what it is.
pub fn tried(repo: &Repo, tree: &Tree, own: Own<'_>) -> Result<Option<PathBuf>> {
    Ok(number(repo, tree, own)?.map(|number| repo.path(TRIED).join(format!("{}-{number}", own.package))))
}

/// Say to a generator's check that its changes were tried, or keep that they are tried now when it passes: it leaves the file itself (`generated::is_tried`), for it alone knows whether it has any.
pub fn say_of_tried(command: &mut Command, tried: Option<&Path>) {
    command.env_remove(generated::TRIED);
    if let Some(tried) = tried {
        command.env(generated::TRIED, tried);
    }
}

/// A number for what a generator is built from and reads, and for what stands where it writes. None when an input is there without its hash: nobody knows then whether it is the same.
fn number(repo: &Repo, tree: &Tree, own: Own<'_>) -> Result<Option<String>> {
    let mut hash = Sha256::new();
    let mut add = |name: &str, content: &[u8]| {
        for part in [name.as_bytes(), content] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    };
    add("program", reach::number_of(tree, own.package)?.as_bytes());
    let folders: Vec<&str> = own.writes.iter().map(|writes| layout::part(writes).0).collect();
    for (path, text) in &tree.files {
        let (folder, inside) = layout::part(path);
        let is_data =
            inside.starts_with("spec-data/") && !inside.rsplit('/').next().is_some_and(is_about_units);
        let is_seen =
            own.sees.iter().any(|seen| path.strip_prefix(seen).is_some_and(|rest| rest.starts_with('/')));
        if folders.contains(&folder) && is_data || is_seen {
            add(path, text.as_bytes());
        }
    }
    let versions = Versions::load(&repo.root)?;
    let pinned = versions.set(DEFAULT_SET)?;
    for (input, about) in versions.inputs().filter(|(name, _)| own.reads.iter().any(|own| own == name)) {
        // An error of an input that has to be there is for the generator to say.
        if pinned.if_there(input).is_err() {
            return Ok(None);
        }
        for set in versions.sets() {
            add(&format!("{input} of {}", set.name), set.version(input).unwrap_or_default().as_bytes());
        }
        for version in about.versions.keys() {
            let place = versions.directory(input, version);
            match versions::stamp(&place) {
                Some(stamp) => add(&format!("{input} {version}"), stamp.as_bytes()),
                None if place.is_dir() => return Ok(None),
                None => add(&format!("{input} {version}"), b"not here"),
            }
        }
    }
    for directory in own.writes {
        add_files(&repo.path(directory), directory, &mut add)?;
    }
    Ok(Some(hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()))
}

/// The files below a directory, in the order of their names; one that is not there has none.
fn add_files(directory: &Path, inside: &str, add: &mut dyn FnMut(&str, &[u8])) -> Result<()> {
    if !directory.is_dir() {
        return Ok(());
    }
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut names = entries
        .map(|entry| Ok(entry?.file_name().to_string_lossy().into_owned()))
        .collect::<Result<Vec<String>>>()?;
    names.sort();
    for name in names {
        let (path, inside) = (directory.join(&name), format!("{}/{name}", inside.trim_end_matches('/')));
        if path.is_dir() {
            add_files(&path, &inside, add)?;
        } else {
            add(&inside, &std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 002 FR17, spec 003 FR8: what `cargo xtask` itself writes of the units of a text is no data of a generator: each such file by its name, and no other one.
    #[test]
    fn what_is_said_of_units_is_no_data() {
        let own = ["marks.txt", "readings.txt", "seen.txt", "scope.txt", "examples.txt", "rules.txt"];
        assert!(own.into_iter().chain(["first-runs.txt"]).all(is_about_units));
        assert!(!["numbers.txt", "phrasebook.txt", "LICENSE.md"].into_iter().any(is_about_units));
    }

    /// spec 003 FR8: a generator is left out only while its crate, its data, the pins of its inputs and all that it wrote are what they were; and what somebody marks in a text, or pins for
    /// others, makes nobody write.
    #[test]
    fn who_has_written_the_same_is_left_out() {
        let scratch = Scratch::new("remembered");
        let repo = &scratch.0;
        let write = |path: &str, text: &str| {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let pin = |name: &str, hash: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\nby-hand = \"https://example.com\"\n\
                 files = {{ a = \"sha256:{}\" }}\nhash = \"sha256:{}\"\nlicense = \"x\"\n",
                "1".repeat(64),
                hash.repeat(64)
            )
        };
        let external = pin("one", "1") + &pin("two", "2");
        let manifest = "[package]\nname = \"a-gen\"\n";
        for (path, text) in [
            ("external.toml", external.as_str()),
            ("versions.toml", "[latest]\none = \"1\"\ntwo = \"1\"\n"),
            ("Cargo.toml", "[workspace]\n"),
            ("Cargo.lock", "[[package]]\nname = \"a-gen\"\nversion = \"0.0.0\"\n"),
            ("crates/a-gen/Cargo.toml", manifest),
            ("crates/a-gen/src/main.rs", "fn main() {}\n"),
            ("crates/b/Cargo.toml", "[package]\nname = \"b\"\n"),
            ("crates/b/src/lib.rs", ""),
            ("spec-data/a/1/table.txt", "1"),
            ("spec-data/a/1/marks.txt", "1 reader"),
            ("subprojects/b/spec-data/b.txt", "b"),
            ("lean/A/Gen/One.lean", "def one := 1"),
            ("lean/Seen/By.lean", "/-- one -/"),
            ("lean/SeenToo/By.lean", "/-- one -/"),
        ] {
            write(path, text);
        }
        let (writes, reads) = (["lean/A/Gen/".to_string()], ["one".to_string()]);
        let sees = ["lean/Seen".to_string()];
        let own = Own { package: "a-gen", writes: &writes, reads: &reads, sees: &sees };
        let has = |all: &Remembered| all.has(repo, &Tree::load(repo).unwrap(), own).unwrap();
        let mut all = Remembered::default();
        assert!(!has(&all));
        all.put(repo, &Tree::load(repo).unwrap(), own).unwrap();
        all.keep(repo).unwrap();
        let all = Remembered::read(repo);
        assert!(has(&all));
        for (path, before, now, is_same) in [
            ("spec-data/a/1/marks.txt", "1 reader", "1 head", true),
            ("spec-data/a/1/readings.txt", "", "1 00ff b", true),
            ("spec-data/a/1/seen.txt", "", "1/2 00ff", true),
            ("spec-data/a/1/rules.txt", "", "1\tall\t5\t0", true),
            ("subprojects/b/spec-data/b.txt", "b", "c", true),
            ("spec-data/a/1/table.txt", "1", "2", false),
            ("crates/a-gen/src/main.rs", "fn main() {}\n", "fn main() { run() }\n", false),
            ("crates/b/src/lib.rs", "", "fn b() {}\n", true),
            ("lean/A/Gen/One.lean", "def one := 1", "def one := 2", false),
            ("lean/Seen/By.lean", "/-- one -/", "/-- two -/", false),
            ("lean/SeenToo/By.lean", "/-- one -/", "/-- two -/", true),
            (
                "versions.toml",
                "[latest]\none = \"1\"\ntwo = \"1\"\n",
                "[latest]\none = \"1\"\ntwo = \"1\"\n\n",
                true,
            ),
        ] {
            write(path, now);
            assert_eq!(has(&all), is_same, "{path}");
            write(path, before);
        }
        write("lean/A/Gen/Two.lean", "def two := 2");
        assert!(!has(&all));
        std::fs::remove_file(repo.path("lean/A/Gen/Two.lean")).unwrap();
        assert!(has(&all));
        std::fs::remove_file(repo.path("lean/A/Gen/One.lean")).unwrap();
        assert!(!has(&all));
    }
}
