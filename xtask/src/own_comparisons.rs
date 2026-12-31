//! What crates compare with others (spec 060 FR3), `cargo xtask differential <sub-project>/<name>`, or `differential <name>` for a crate of the main project: cases that
//! nobody wrote, given to a Lean program and to a reference, such as a decoder that browsers have.
//! The `Cargo.toml` of the crate says what this file needs to run it:
//!
//! ```toml
//! [package.metadata.comparisons.node]
//! runner = "lean-web-compression"  # the Lean executable
//! inputs = ["node"]                # what the crate reads of external.toml
//! seconds = 30                     # how long a cycle looks for something new
//! refuses = "wrong_answers_are_refused"  # the test in which it is given wrong answers
//! ```
//!
//! The crate's program is called as `<package> compare <name> --runner <executable> --input <name>=<directory>…
//! --found <directory> --seed <n> --seconds <n>`, or with `--case <file>…`, which runs only these. What it finds it
//! makes as small as it can, and leaves in the directory, which is empty, in files that `--case` takes. It ends with 0 when all are
//! alike, 1 when something is not, and 2 when it could not run.

use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use versions::Versions;

use crate::cli::Verdict;
use crate::generate::Lacking;
use crate::layout::{self, Crate};
use crate::own_suites::{self, check_named, without_inputs};
use crate::repo::{self, Repo};
use crate::tree::{Finding, Tree};
use crate::{differential, keep, lake, spec_check};

/// A comparison of a crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnComparison {
    /// `compression/node`.
    pub name: String,
    pub sub_project: &'static str,
    /// The crate that has it, and where that is.
    package: String,
    directory: String,
    entry: layout::Comparison,
}

/// Every comparison of every crate, by name.
pub fn all(tree: &Tree) -> Result<Vec<OwnComparison>> {
    let mut found = Vec::new();
    for Crate { sub_project, directory, name: package, metadata } in layout::all_crates(tree)? {
        let other = metadata
            .comparisons
            .keys()
            .find(|name| sub_project.is_empty() && !is_name(&layout::called("", name)));
        ensure!(
            other.is_none(),
            "{directory}Cargo.toml: something else is called `{}`",
            other.map_or("", String::as_str)
        );
        found.extend(metadata.comparisons.into_iter().map(|(name, entry)| OwnComparison {
            name: layout::called(sub_project, &name),
            sub_project,
            package: package.clone(),
            directory: directory.clone(),
            entry,
        }));
    }
    found.sort_by(|a, b| a.name.cmp(&b.name));
    ensure!(
        found.windows(2).all(|two| two[0].name != two[1].name),
        "two crates have a comparison of one name"
    );
    Ok(found)
}

/// Whether a name looks like that of a comparison of a crate: `crypto/noble`, or one word that is none of ours.
pub fn is_name(name: &str) -> bool {
    own_suites::is_name(name) && !differential::OWN.iter().any(|(own, _)| *own == name)
}

pub fn find(repo: &Repo, name: &str) -> Result<OwnComparison> {
    let all = all(&Tree::load(repo)?)?;
    let names: Vec<String> = all.iter().map(|comparison| comparison.name.clone()).collect();
    let found = all.into_iter().find(|comparison| comparison.name == name);
    found.with_context(|| match names.is_empty() {
        true => format!("no comparison `{name}`: no crate has one yet"),
        false => format!("no comparison `{name}`: there are {}", names.join(", ")),
    })
}

/// Those from before Dec 31 2026 whose lanes still owe them the test in which they refuse a wrong answer. Whoever writes it takes the line away, and none may come.
const OWED: &[&str] = &["libraries", "net/http2", "net/openssl", "raster/chromium", "shaders/second-decoder"];

/// Every comparison is shown answers that it has to refuse, in a test of its crate (spec 004 FR6): one that takes everything finds nothing, and looks the same as one that finds nothing wrong. On Dec 31 2026 that of ASTC took a wrong texel.
fn check_refuses(tree: &Tree, own: &[OwnComparison]) -> Vec<Finding> {
    let of_crates =
        own.iter().map(|own| (own.name.as_str(), own.directory.as_str(), own.entry.refuses.as_str()));
    let of_main = differential::REFUSES.iter().copied();
    let tests = spec_check::tests_of_rust(tree);
    let mut findings = Vec::new();
    let mut owed: BTreeSet<&str> = OWED.iter().copied().collect();
    for (name, directory, test) in of_main.chain(of_crates) {
        let is_owed = owed.remove(name);
        let why = match test {
            "" if is_owed => continue,
            "" => "says no test in which it is given wrong answers and refuses them: `refuses = \"<name>\"` (spec 004 FR6)".to_string(),
            _ if !tests.iter().any(|(path, own)| path.starts_with(directory) && own == test) => {
                format!("no `#[test]` of {directory} is called `{test}`, in which it is to refuse wrong answers")
            }
            _ if is_owed => "has a test in which it refuses wrong answers: its line in `OWED` of xtask/src/own_comparisons.rs goes away".to_string(),
            _ => continue,
        };
        findings.push(Finding::new(&format!("{directory}Cargo.toml"), 0, format!("{name}: {why}")));
    }
    findings.extend(owed.iter().map(|name| {
        Finding::new(
            "xtask/src/own_comparisons.rs",
            0,
            format!("`OWED` has `{name}`, which is no comparison"),
        )
    }));
    findings
}

pub fn check(tree: &Tree, versions: &Versions) -> Result<Vec<Finding>> {
    let all = all(tree)?;
    Ok(check_refuses(tree, &all).into_iter().chain(check_inputs(tree, versions, all)?).collect())
}

/// What a comparison names has to be there.
fn check_inputs(tree: &Tree, versions: &Versions, all: Vec<OwnComparison>) -> Result<Vec<Finding>> {
    let mut findings = Vec::new();
    for OwnComparison { name, directory, entry, .. } in all {
        findings.extend(check_named(
            tree,
            versions,
            &directory,
            ("differential", &name),
            &entry.runner,
            &entry.inputs,
        )?);
    }
    Ok(findings)
}

impl OwnComparison {
    /// What it reads of `external.toml`.
    pub fn inputs(&self) -> &[String] {
        &self.entry.inputs
    }

    /// Why it cannot run here, by the rule for a suite.
    pub fn without(
        &self,
        tree: &Tree,
        versions: &Versions,
        set: &str,
        lacking: &Lacking,
    ) -> Result<Option<String>> {
        let name = format!("differential {}", self.name);
        if lacking.has_program(tree, &self.entry.runner)? {
            return Ok(lacking.says().map(|why| format!("without {name}: {why}")));
        }
        without_inputs(versions, set, &name, &self.entry.inputs)
    }

    /// The executable that it asks.
    pub fn runner(&self) -> &str {
        &self.entry.runner
    }

    /// Compare, with these options of the crate's program; whether all are alike.
    pub fn run(&self, repo: &Repo, set: &str, options: &[&str]) -> Result<Verdict> {
        let runner = &self.entry.runner;
        ensure!(lake::lake(repo, &["--quiet"], &[runner])? == Verdict::Pass, "{runner} does not build");
        self.compare(repo, set, options, &repo.path(".lake/build/bin").join(runner), &[])
    }

    /// The same with a program that stands for the runner, `cargo xtask` itself, which writes to a directory what is asked and what the runner says (`keep.rs`).
    pub fn keep(&self, repo: &Repo, set: &str, options: &[&str], directory: &Path) -> Result<Verdict> {
        empty(directory)?;
        let runner = repo.path(".lake/build/bin").join(&self.entry.runner);
        let own = std::env::current_exe().context("where this program is")?;
        let told = [(keep::KEEP, directory.as_os_str()), (keep::KEPT, runner.as_os_str())];
        self.compare(repo, set, options, &own, &told)
    }

    fn compare(
        &self,
        repo: &Repo,
        set: &str,
        options: &[&str],
        runner: &Path,
        told: &[(&str, &OsStr)],
    ) -> Result<Verdict> {
        let inputs = &self.entry.inputs;
        let versions = Versions::load(&repo.root)?;
        if !options.contains(&"--case") {
            empty(&self.found(repo))?;
        }
        let name = layout::uncalled(&self.name).1;
        let mut command = repo::cargo(repo);
        command.args(["run", "--quiet", "--package", &self.package, "--", "compare", name]);
        command.arg("--runner").arg(runner).envs(told.iter().copied());
        command.arg("--found").arg(self.found(repo));
        for input in inputs {
            let directory = versions.set(set)?.directory(input)?;
            command.arg("--input").arg(format!("{input}={}", directory.to_str().context("not UTF-8")?));
        }
        // Whatever it is compared with says the same everywhere.
        command.args(options).env("TZ", "UTC");
        match command.status().context("running cargo")?.code() {
            Some(0) => Ok(Verdict::Pass),
            Some(1) => Ok(Verdict::Fail),
            _ => bail!("{} could not run", self.name),
        }
    }

    /// Look for differences that nobody knows, as long as a cycle does: the cases that show one.
    pub fn search(&self, repo: &Repo, set: &str) -> Result<Vec<PathBuf>> {
        let options = ["--seed", &differential::now()?, "--seconds", &self.entry.seconds.to_string()];
        if self.run(repo, set, &options)? == Verdict::Pass {
            return Ok(Vec::new());
        }
        let directory = self.found(repo);
        let entries =
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
        let mut paths: Vec<PathBuf> = entries.flatten().map(|entry| entry.path()).collect();
        paths.sort();
        Ok(paths)
    }

    /// Where the cases of the last search are that differ.
    fn found(&self, repo: &Repo) -> PathBuf {
        repo.path("target/differential").join(&self.name)
    }
}

/// Make a directory, or empty it: what an earlier search found is not what the next one finds.
fn empty(directory: &Path) -> Result<()> {
    if directory.exists() {
        std::fs::remove_dir_all(directory).with_context(|| format!("emptying {}", directory.display()))?;
    }
    std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{self, Request};

    const MANIFEST: &str = "[package]\nname = \"compression-tests\"\n[package.metadata.comparisons.node]\n\
        runner = \"lean-web-compression\"\ninputs = [\"node\"]\n[package.metadata.comparisons.chromium]\n\
        runner = \"lean-web-deflate\"\nseconds = 5\n";
    const EXTERNAL: &str = "[node]\ntitle = \"x\"\nused-by = [\"differential node\"]\n\
        latest = { fixed = \"x\" }\n[node.versions.1]\nfiles = { \"a\" = \"https://x.org/a\" }\n\
        hash = \"sha256:0000000000000000000000000000000000000000000000000000000000000000\"\nlicense = \"MIT\"\n";

    fn tree(manifest: &str) -> Tree {
        Tree::of(&[
            (
                "lakefile.toml",
                "[[lean_exe]]\nname = \"lean-web-compression\"\nroot = \"Compression.Run.Main\"\n",
            ),
            ("subprojects/compression/crates/tests/Cargo.toml", manifest),
        ])
    }

    /// spec 006 FR16: `measure` runs what the main project compares itself, and looks for none of it in a crate.
    #[test]
    fn no_crate_has_what_the_main_project_compares() {
        assert!(differential::OWN.iter().all(|(name, _)| !is_name(name)));
        assert!(is_name("compression/node"));
    }

    /// spec 060 FR3, FR7, spec 004 FR6: a comparison is what a crate of a sub-project says it is, and the command line takes
    /// it without a list that names it.
    #[test]
    fn own_comparisons_are_found() {
        let found = all(&tree(MANIFEST)).unwrap();
        let shown: Vec<_> = found.iter().map(|c| (c.name.as_str(), c.sub_project, c.entry.seconds)).collect();
        assert_eq!(
            shown,
            [("compression/chromium", "compression", 5), ("compression/node", "compression", 30)]
        );
        for (word, good) in
            [("compression/node", true), ("node", true), ("compression", false), ("wpt/node", false)]
        {
            let line = ["differential", word].map(str::to_string);
            assert_eq!(matches!(cli::parse(crate::COMMANDS, &line), Ok(Request::Run(..))), good, "{word}");
        }
        assert!(all(&tree(&MANIFEST.replace("seconds", "second"))).is_err());
        // One of the main project has one word for a name, which is none of the engines that programs are compared with.
        let of = |manifest: &str| all(&Tree::of(&[("crates/webgpu-tests/Cargo.toml", manifest)]));
        let webgpu = MANIFEST.replace("comparisons.node", "comparisons.webgpu");
        let found = of(&webgpu).unwrap();
        let names: Vec<(&str, &str)> = found.iter().map(|own| (own.name.as_str(), own.sub_project)).collect();
        assert_eq!(names, [("chromium", ""), ("webgpu", "")]);
        assert!(is_name("webgpu") && is_name("compression/node") && !is_name("node") && !is_name("temporal"));
        assert!(of(MANIFEST).is_err());
    }

    /// spec 060 FR3, FR7, spec 003 FR7: what a comparison names has to be there, and an input says who reads it.
    #[test]
    fn what_a_comparison_names_is_there() {
        let messages = |external: &str| -> Vec<String> {
            let versions =
                Versions::parse(std::path::Path::new("/"), external, "[latest]\nnode = \"1\"\n").unwrap();
            let tree = tree(MANIFEST);
            let findings = check_inputs(&tree, &versions, all(&tree).unwrap()).unwrap();
            findings.into_iter().map(|finding| finding.message).collect()
        };
        assert_eq!(
            messages(EXTERNAL),
            [
                "compression/chromium: lakefile.toml has no executable `lean-web-deflate`",
                "compression/node: `used-by` of node in external.toml does not say `differential compression/node`",
            ]
        );
        let says = "\"differential node\", \"differential compression/node\"";
        assert_eq!(messages(&EXTERNAL.replace("\"differential node\"", says)).len(), 1);
    }

    /// spec 004 FR6: each comparison names a test of its crate in which it is given wrong answers and refuses them. One without is told, but for those that owe it from before; and none of these stays on that list that has it, or
    /// that is no comparison any more.
    #[test]
    fn comparisons_are_shown_wrong_answers() {
        let own = |refuses: &str| {
            let line = if refuses.is_empty() { String::new() } else { format!("refuses = \"{refuses}\"\n") };
            let name = if refuses.is_empty() { "openssl" } else { "drafts" };
            let manifest = format!(
                "[package]\nname = \"net-tests\"\n[package.metadata.comparisons.{name}]\nrunner = \"x\"\n{line}\
                 [package.metadata.comparisons.zopfli]\nrunner = \"x\"\n{line}"
            );
            let tree = Tree::of(&[
                ("subprojects/net/crates/tests/Cargo.toml", &manifest),
                (
                    "subprojects/net/crates/tests/src/main.rs",
                    "/// spec 062 FR5: a.\n#[test]\nfn wrong_ones() {}\nfn helper() {}\n",
                ),
                (
                    "crates/differential/src/compare.rs",
                    "#[test]\nfn answers_are_compared() {}\n#[test]\nfn a_row_needs_an_engine_that_agrees() {}\n",
                ),
            ]);
            let found = check_refuses(&tree, &all(&tree).unwrap());
            let found = found.into_iter().filter(|finding| finding.path.starts_with("subprojects/"));
            found.map(|finding| finding.message).collect::<Vec<_>>()
        };
        // `net/openssl` owes it from before, and `net/zopfli` is new.
        let found = own("");
        assert!(found.len() == 1 && found[0].starts_with("net/zopfli: says no test"), "{found:?}");
        assert_eq!(own("wrong_ones"), Vec::<String>::new());
        let found = own("helper");
        assert!(found.len() == 2 && found[0].contains("is called `helper`"), "{found:?}");
        // The list is what is owed now: each is a comparison, and none has its test.
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        assert_eq!(check_refuses(&tree, &all(&tree).unwrap()), []);
    }

    /// spec 060 FR3: a search starts with an empty directory, so that an old find is never taken for a new one.
    #[test]
    fn old_finds_are_gone() {
        let directory =
            std::env::temp_dir().join(format!("lean-web-finds-{}", std::process::id())).join("node");
        for _ in 0..2 {
            empty(&directory).unwrap();
            assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 0);
            std::fs::write(directory.join("00.json"), "").unwrap();
        }
        std::fs::remove_dir_all(directory.parent().unwrap()).unwrap();
    }
}
