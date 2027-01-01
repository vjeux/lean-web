//! The rules on the files of the repository (spec 002 FR2, spec 003 FR5, FR8, FR13, FR14).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};
use conformance::{Expectations, With, long_runs};
use versions::Versions;

use crate::callers;
use crate::citations;
use crate::cli::{Args, Verdict};
use crate::coverage;
use crate::generate;
use crate::layout;
use crate::ports;
use crate::repo::Repo;
use crate::tree::{self, Finding, Tree};
use crate::{fetch, own_comparisons, own_suites, readmes, seen, stock};

/// Scripts by their extension; tools are Rust (spec 002 FR2).
const SCRIPTS: [&str; 9] = ["sh", "bash", "zsh", "fish", "ps1", "bat", "py", "pl", "rb"];
/// Programs whose name on a file's first line makes it a script.
const INTERPRETERS: [&str; 9] = ["sh", "bash", "dash", "zsh", "ksh", "fish", "python", "perl", "ruby"];

const FORBID: &str = "#![forbid(unsafe_code)]";

pub fn files(repo: &Repo, args: &Args) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    if args.flag("links") {
        ports::check(&tree, true)?.1.iter().for_each(|what| println!("{what}"));
        return Ok(Verdict::Pass);
    }
    let verdict = tree::report("files", &mut check_repo(repo, &tree)?);
    println!("files: {} looked at", tree.files.len() + tree.binary.len());
    Ok(verdict)
}

/// Every rule, on the working tree.
pub fn check_repo(repo: &Repo, tree: &Tree) -> Result<Vec<Finding>> {
    let versions = Versions::load(&repo.root).context("reading the versions of the inputs")?;
    let names = versions.inputs().flat_map(|(_, input)| input.versions.keys().map(String::as_str)).collect();
    let mut findings = check(tree);
    findings.extend(generate::check_committed(tree)?);
    findings.extend(check_dependencies(tree)?);
    findings.extend(layout::check(tree));
    findings.extend(own_suites::check(tree, &versions)?);
    findings.extend(own_comparisons::check(tree, &versions)?);
    findings.extend(check_links(tree));
    findings.extend(check_ended(tree));
    findings.extend(readmes::check(tree)?);
    findings.extend(check_spec_data(tree).0);
    findings.extend(fetch::check_own(repo, tree, &versions)?);
    findings.extend(check_versions(tree, &names));
    findings.extend(stock::check_version(tree, &versions)?);
    let sets = versions.sets().map(|set| (set.name, set.picks().map(|(_, version, _)| version).collect()));
    findings.extend(check_expectations(tree, &sets.collect()));
    findings.extend(check_long_runs(tree));
    // What follows another program's source, with its license and its notice (spec 003 FR14).
    let (ported, open) = ports::check(tree, false)?;
    findings.extend(ported);
    open.iter().for_each(|what| println!("open, and no failure: {what}"));
    let of_generators: BTreeSet<String> = versions
        .inputs()
        .filter(|(_, input)| {
            input.used_by.iter().any(|user| user.starts_with("gen") || user.ends_with("-gen"))
        })
        .map(|(name, _)| name.to_string())
        .collect();
    let open_inputs = ports::open_inputs(tree)?;
    open_inputs.iter().for_each(|(input, asked)| {
        println!("open, and no failure: {input}, which a generator reads: {asked}")
    });
    findings.extend(ports::check_inputs(tree, &of_generators, &open_inputs));
    Ok(findings)
}

/// The spec whose FR5 lists the crates from outside, and how that list starts.
const OUTSIDE: (&str, &str) = ("specs/003-repository-and-tooling/spec.md", "  - **Crates from outside.**");

/// A crate that is not ours is one that spec 003 FR5 lists. The workspace says once which there are and in which version,
/// and its members take them from there. A crate of ours has a path instead, in the workspace or where it is used.
fn check_dependencies(tree: &Tree) -> Result<Vec<Finding>> {
    let (spec, start) = OUTSIDE;
    let listed = tree.files.get(spec).and_then(|text| text.lines().find(|line| line.starts_with(start)));
    let listed: BTreeSet<&str> = listed.unwrap_or_default().split('`').skip(1).step_by(2).collect();
    let mut findings = Vec::new();
    for (path, text) in tree.under("", "Cargo.toml") {
        let manifest: toml::Table = text.parse().with_context(|| format!("reading {path}"))?;
        let of_workspace = manifest.get("workspace").and_then(|table| table.get("dependencies"));
        let kinds = ["dependencies", "dev-dependencies", "build-dependencies"];
        let of_crate = kinds.iter().filter_map(|kind| manifest.get(*kind)).map(|table| (table, false));
        for (table, is_workspace) in of_workspace.map(|table| (table, true)).into_iter().chain(of_crate) {
            for (name, entry) in table.as_table().into_iter().flatten() {
                let says = |key: &str| entry.get(key).is_some();
                let wrong = match is_workspace {
                    true if says("path") || listed.contains(name.as_str()) => continue,
                    true => format!("`{name}` is a crate from outside that spec 003 FR5 does not list"),
                    false if says("workspace") || says("path") => continue,
                    false => format!(
                        "`{name}` has a version of its own: say `{name}.workspace = true` (spec 003 FR5)"
                    ),
                };
                findings.push(Finding::new(path, 0, wrong));
            }
        }
    }
    Ok(findings)
}

/// Every expectations file can be read, and what explains a run in one holds (spec 004 FR5, FR16): a page of
/// this repository, a requirement, which `spec-check` finds, or `after <version>`, for a test of what came
/// after a version that the file's version set picks. With a newer version in the set, such a line has to go.
/// For the page of the disagreements it is one of its rows, `docs/disagreements.md, <case>`: the page alone would explain everything.
fn check_expectations(tree: &Tree, sets: &BTreeMap<&str, BTreeSet<&str>>) -> Vec<Finding> {
    let mut findings = Vec::new();
    let rows = coverage::disagreements(tree);
    let files = layout::under(tree, "tests/expectations/").filter(|(path, _)| path.ends_with(".txt"));
    for (path, text) in files.map(|(path, _)| (path, &tree.files[path])) {
        let set = path.rsplit('/').next().and_then(|name| name.strip_suffix(".txt")).unwrap_or_default();
        let picks = |version: &str| sets.get(set).is_some_and(|picked| picked.contains(version));
        let holds = |why: &str| {
            (tree.files.contains_key(why) && why != coverage::DISAGREEMENTS)
                || coverage::row_of(why).is_some_and(|row| rows.contains(row))
                || why.strip_prefix("after ").is_some_and(picks)
                || citations::citations(why).iter().any(|c| c.item.is_some())
        };
        match conformance::Expectations::read(text) {
            Err(why) => findings.push(Finding::new(path, 0, format!("cannot be read: {why:#}"))),
            Ok(expected) => {
                for why in expected.explanations().into_iter().filter(|why| !holds(why)) {
                    let message = format!(
                        "explains a run by `{why}`, which is no page that is there, no `{}, <case>` with a case that has a line there, no requirement, and not \
                         `after` a version of the set `{set}`",
                        coverage::DISAGREEMENTS
                    );
                    findings.push(Finding::new(path, 0, message));
                }
            }
        }
    }
    findings
}

/// Runs with a limit of their own have what it asks for, and need it: the tests that `tests/long-runs.toml` has are those that the expectations of their suite list as `named`, as
/// `--budget release --update` leaves both (spec 001 FR10).
fn check_long_runs(tree: &Tree) -> Vec<Finding> {
    let Some(text) = tree.files.get(long_runs::FILE) else { return Vec::new() };
    let lines = match long_runs::read(text) {
        Ok(lines) => lines,
        Err(why) => return vec![Finding::new(long_runs::FILE, 0, format!("cannot be read: {why:#}"))],
    };
    let mut named = BTreeSet::new();
    for (path, text) in tree.under("tests/expectations/", "/latest.txt") {
        // One that cannot be read is told by itself.
        let suite = path.trim_start_matches("tests/expectations/").trim_end_matches("/latest.txt");
        for (key, _) in Expectations::read(text)
            .iter()
            .flat_map(Expectations::listed)
            .filter(|(_, cause)| cause.with == With::Named)
        {
            named.insert(format!("{suite}/{}", key.0));
        }
    }
    let lines: BTreeSet<String> = lines.into_keys().collect();
    let without = lines
        .difference(&named)
        .map(|test| format!("`{test}` is not listed as `named` in the expectations of its suite"));
    let others = named.difference(&lines).map(|test| {
        format!("`{test}` is listed as `named` in the expectations of its suite, and has no line")
    });
    without.chain(others).map(|message| Finding::new(long_runs::FILE, 0, message)).collect()
}

/// What a page links to in this repository is there: a page that moves leaves links behind (spec 003 FR1).
fn check_links(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    for (path, text) in tree.under("", ".md") {
        let directory = path.rsplit_once('/').map_or("", |(directory, _)| directory);
        let mut is_code = false;
        for (i, line) in text.lines().enumerate() {
            is_code ^= line.trim_start().starts_with("```");
            // Every second piece of a line split at backticks is code.
            let words = line.split('`').step_by(2).filter(|_| !is_code);
            for link in
                words.flat_map(|text| text.split("](").skip(1)).filter_map(|rest| rest.split(')').next())
            {
                let target = link.split('#').next().unwrap_or_default();
                if target.is_empty() || target.contains("://") || target.starts_with("mailto:") {
                    continue;
                }
                if !is_there(tree, directory, target) {
                    findings.push(Finding::new(
                        path,
                        i + 1,
                        format!("links to `{target}`, which is not there"),
                    ));
                }
            }
        }
    }
    findings
}

/// Whether a relative link from a directory leads to a file or a directory of the repository.
fn is_there(tree: &Tree, directory: &str, target: &str) -> bool {
    let mut place: Vec<&str> = directory.split('/').filter(|word| !word.is_empty()).collect();
    for word in target.split('/') {
        match word {
            "" | "." => {}
            ".." if place.pop().is_none() => return false,
            ".." => {}
            word => place.push(word),
        }
    }
    let place = place.join("/");
    let below = if place.is_empty() { String::new() } else { format!("{place}/") };
    tree.files.contains_key(&place) || tree.binary.contains(&place) || tree.under(&below, "").next().is_some()
}

/// Where code may name a version of an input: the records of what differs between releases, and the
/// table of the editions the Lean side holds (spec 003 FR13).
const RECORDS: [&str; 2] = ["Release.lean", "Editions.lean"];

/// Code does not name a version of an input: which one is used is the version set's to say, and what
/// differs between versions is in their data and records, so that adding a version changes no code.
/// Tests may: in Rust they are after `#[cfg(test)]`, and in Lean they are modules of their own, `FileTest.lean` or one in `Test/` (spec 003 FR2). And what a generator writes says what it is made
/// from: its version is that of the data, which nobody has written into it.
fn check_versions(tree: &Tree, names: &BTreeSet<&str>) -> Vec<Finding> {
    let mut findings = Vec::new();
    for (path, text) in tree.under("", ".rs").chain(tree.under("", ".lean")) {
        let is_a_record = RECORDS.iter().any(|record| path.rsplit('/').next() == Some(record));
        let is_a_test = path.ends_with("Test.lean") || path.ends_with(".lean") && path.contains("/Test/");
        if is_a_record || is_a_test || generate::is_generated(path) {
            continue;
        }
        let code = text.lines().take_while(|line| line.trim() != "#[cfg(test)]").enumerate();
        for (i, line) in code.filter(|(_, line)| !line.trim_start().starts_with("//")) {
            // Every second piece of a line split at quotes is the text of a literal. One of a few digits can be anything: `08` is a
            // revision of a draft, and a token that a program can have; `2020` is the edition of a standard, and a year.
            let is_a_number = |text: &str| text.len() < 5 && text.bytes().all(|byte| byte.is_ascii_digit());
            // In front of the number of a paragraph it is a clause, `undefined "7.1.2" 5`: the standards of ISO call what they say by such numbers, and the clauses of C have the form of a version.
            let pieces: Vec<&str> = line.split('"').collect();
            let is_a_clause = |rest: &str| {
                path.ends_with(".lean")
                    && rest.trim_start_matches([' ', ',']).starts_with(|c: char| c.is_ascii_digit())
            };
            let literals = pieces.iter().zip(pieces.iter().skip(1)).skip(1).step_by(2);
            let names = literals
                .filter(|(text, rest)| names.contains(*text) && !is_a_number(text) && !is_a_clause(rest))
                .map(|(text, _)| text);
            for name in names {
                let message = format!(
                    "names the version `{name}`: ask the version set, or put what differs in a record (spec 003 FR13)"
                );
                findings.push(Finding::new(path, i + 1, message));
            }
        }
    }
    findings
}

/// Whether a line is one of those that git puts around what it could not join, `<<<<<<< HEAD`.
fn is_of_a_conflict(line: &str) -> bool {
    ["<", ">", "|"]
        .iter()
        .any(|sign| line.strip_prefix(&sign.repeat(7)).is_some_and(|rest| rest.starts_with(' ')))
}

/// How a page says that an input ends a browser's process.
const ENDED: [&str; 7] = [
    "process ends",
    "process ended",
    "process dies",
    "ends its process",
    "ends the process",
    "crashes",
    "crashed",
];

/// What the pages of differences say of a browser whose process an input ends. It can be a hole that is still open, and everybody reads the repository: so neither the input nor a word of it is
/// there, and who found it tells the project's owner (spec 004 FR26).
fn check_ended(tree: &Tree) -> Vec<Finding> {
    let pages = tree.under("docs/", "disagreements.md").chain(tree.under("tests/profiles/", ".html"));
    let mut findings = Vec::new();
    for (path, text) in pages.chain(tree.under("tests/profiles/", ".md")) {
        for (i, line) in text.lines().enumerate() {
            if ENDED.iter().any(|words| line.to_lowercase().contains(words)) {
                let message = "says of an input that it ends a process: that goes to the owner of the project and not into the repository, neither the input nor a word of it (spec 004 FR26)";
                findings.push(Finding::new(path, i + 1, message));
            }
        }
    }
    findings
}

/// Tools are Rust, and no crate has `unsafe` code. A program in JavaScript is a test, or one that a Rust program gives to an engine (`include_str!`): any other would be a tool.
fn check(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    let is_given_to_an_engine = |path: &str| {
        let (directory, name) = path.rsplit_once('/').unwrap_or(("", path));
        let given = format!("include_str!(\"{name}\")");
        tree.under(&format!("{directory}/"), ".rs").any(|(_, text)| text.contains(&given))
    };
    for (path, text) in &tree.files {
        let extension = path.rsplit_once('.').map_or("", |(_, e)| e);
        if SCRIPTS.contains(&extension) || is_script(text) {
            findings.push(Finding::new(
                path,
                0,
                "is a script: tools are Rust, run by `cargo xtask` (spec 002 FR2)",
            ));
        }
        // Whoever joins two branches can overlook one, and prose reads on over it.
        if let Some(line) = text.lines().position(is_of_a_conflict) {
            findings.push(Finding::new(
                path,
                line + 1,
                "stands between two versions that git could not join",
            ));
        }
        let is_a_test = path.starts_with("tests/") || path.contains("/tests/") || path.starts_with("inputs/");
        if ["js", "mjs", "cjs", "ts"].contains(&extension) && !is_a_test && !is_given_to_an_engine(path) {
            findings.push(Finding::new(
                path,
                0,
                "is a program in JavaScript that is no test and that no Rust program beside it gives to an engine: tools are Rust (spec 002 FR2)",
            ));
        }
    }
    for (manifest, _) in tree.under("", "Cargo.toml") {
        let directory = manifest.strip_suffix("Cargo.toml").unwrap_or_default();
        for (path, text) in
            tree.under(directory, ".rs").filter(|(path, _)| is_crate_root(&path[directory.len()..]))
        {
            if !text.lines().any(|line| line.trim() == FORBID) {
                findings.push(Finding::new(
                    path,
                    0,
                    format!("is the root of a crate without `{FORBID}` (spec 003 FR5)"),
                ));
            }
        }
    }
    findings
}

/// `#!/bin/sh` or `#!/usr/bin/env python3` on the first line. Rust's `#![…]` is none, and neither is
/// the `#!` line of a JavaScript test.
fn is_script(text: &str) -> bool {
    let Some(line) = text.lines().next().and_then(|l| l.strip_prefix("#!")) else { return false };
    line.split(|c: char| !c.is_ascii_alphabetic()).any(|word| INTERPRETERS.contains(&word))
}

/// Whether a source file, by its path in its package, is where a crate starts.
fn is_crate_root(path: &str) -> bool {
    matches!(
        path.split('/').collect::<Vec<_>>()[..],
        ["build.rs"]
            | ["src", "main.rs" | "lib.rs"]
            | ["src", "bin", _]
            | ["src", "bin", _, "main.rs"]
            | ["tests" | "benches" | "examples", _]
    )
}

/// What is made from a text whose words may not be here, and has none of them, so that no license goes with it (`crates/units`, `conformance::examples`). A text whose words may
/// be here has no such rules, and how its sentences begin stands under its marks.
const WITHOUT_WORDS: &str = "rules.txt";
const WITH_THESE: [&str; 4] = ["annex-j.txt", "differences.txt", "examples.txt", "marks.txt"];

/// `cargo xtask spec-data --check`: every version of a standard has its license beside it, because
/// the text there is the standard's (spec 003 FR14).
pub fn spec_data(repo: &Repo, args: &Args) -> Result<Verdict> {
    anyhow::ensure!(args.flag("check"), "what to do: `spec-data --check`");
    let (mut findings, versions) = check_spec_data(&Tree::load(repo)?);
    let verdict = tree::report("spec-data", &mut findings);
    println!("spec-data: {versions} versions of standards checked");
    Ok(verdict)
}

fn check_spec_data(tree: &Tree) -> (Vec<Finding>, usize) {
    let mut findings = Vec::new();
    let mut versions = BTreeSet::new();
    for (path, inside) in layout::under(tree, "spec-data/") {
        match inside.split('/').collect::<Vec<_>>()[..] {
            [_, _, WITHOUT_WORDS] => {}
            // What does not count, and what is used later, of every text of the part.
            [units::scope::FILE | callers::LATER] => {}
            // Names of sentences, and numbers for their words, and for the Lean beside them.
            [_, _, seen::FILE | units::marked::READINGS] => {}
            [standard, version, file]
                if WITH_THESE.contains(&file)
                    && tree.files.contains_key(&format!(
                        "{}spec-data/{standard}/{version}/{WITHOUT_WORDS}",
                        layout::part(path).0
                    )) => {}
            [standard, version, _, ..] => {
                versions.insert(format!("{}spec-data/{standard}/{version}", layout::part(path).0));
            }
            _ => {
                findings.push(Finding::new(path, 0, "belongs to no version: spec-data/<standard>/<version>/"))
            }
        }
    }
    for version in &versions {
        let license = tree.files.get(&format!("{version}/LICENSE.md"));
        if license.is_none_or(|text| text.trim().is_empty()) {
            let message =
                "has no LICENSE.md with its standard's copyright notice and license (spec 003 FR14)";
            findings.push(Finding::new(version, 0, message));
        }
    }
    (findings, versions.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(findings: Vec<Finding>) -> Vec<String> {
        findings.into_iter().map(|f| f.path).collect()
    }

    /// spec 003 FR15: what git could not join is joined by somebody before it is committed.
    #[test]
    fn nothing_of_a_conflict_is_committed() {
        let mark = |sign: &str| format!("a\n{} HEAD\nb\n", sign.repeat(7));
        let (ours, theirs) = (mark("<"), mark(">"));
        let found =
            check(&Tree::of(&[("a.md", &ours), ("b.md", &theirs), ("c.md", "a\n=======\n<<<<<<<< b\n")]));
        let places: Vec<_> = found.iter().map(|own| (own.path.as_str(), own.line)).collect();
        assert_eq!(places, [("a.md", 2), ("b.md", 2)]);
    }

    /// spec 004 FR26: no page of differences names an input that ends a browser's process.
    #[test]
    fn inputs_that_end_a_browser_are_not_here() {
        let tree = Tree::of(&[
            ("docs/disagreements.md", "| a | as the text says |\n| b | its process ends |\n"),
            ("docs/other.md", "the process ends"),
            ("tests/profiles/css/a/ask.html", "<p>\n\n<!-- Crashes one of them. -->"),
            ("tests/profiles/css/a/README.md", "All three answer."),
            ("tests/profiles/node/a.js", "// The process ends with 1."),
        ]);
        let findings = check_ended(&tree);
        let found: Vec<String> = findings.iter().map(|f| format!("{}:{}", f.path, f.line)).collect();
        assert_eq!(found, ["docs/disagreements.md:2", "tests/profiles/css/a/ask.html:3"]);
    }

    /// spec 002 FR2: shell and Python scripts are refused, by name and by their first line, and so is JavaScript that is no test and that no Rust program beside it
    /// gives to an engine.
    #[test]
    fn scripts_are_refused() {
        let tree = Tree::of(&[
            ("tools/a.sh", "ls"),
            ("tools/b.py", "print()"),
            ("tools/c", "#!/bin/sh\nls"),
            ("tools/d", "#!/usr/bin/env python3\n"),
            ("tests/hashbang.js", "#!/usr/bin/env node\n"),
            ("xtask/src/other.rs", "#![allow(unused)]\n"),
            ("crates/a/src/count.js", "1"),
            ("crates/a/src/page.js", "2"),
            ("crates/a/src/sides.rs", "const PAGE: &str = include_str!(\"page.js\");\n"),
            ("subprojects/b/tests/c/d.js", "3"),
            ("docs/a.md", "run `sh x`"),
        ]);
        assert_eq!(
            found(check(&tree)),
            ["crates/a/src/count.js", "tools/a.sh", "tools/b.py", "tools/c", "tools/d"]
        );
    }

    /// spec 003 FR8: a file in a `Gen/` that no generator writes is refused, whoever has added it.
    #[test]
    fn committed_generated_files_have_their_generator() {
        let tree = Tree::of(&[
            ("lean/Ecma/Gen/A.lean", ""),
            ("lean/Nowhere/Gen/A.lean", ""),
            ("subprojects/net/lean/Net/Gen/A.lean", ""),
            ("lean/Ecma/Generic.lean", ""),
            ("spec-data/a/1/Gen/x.txt", ""),
        ]);
        assert_eq!(found(check(&tree)), [""; 0]);
        let found = check_repo(&Repo::find().unwrap(), &tree).unwrap();
        let found: Vec<&str> = found
            .iter()
            .filter(|own| own.message.contains("no generator writes there"))
            .map(|own| own.path.as_str())
            .collect();
        assert_eq!(found, ["lean/Nowhere/Gen/A.lean", "subprojects/net/lean/Net/Gen/A.lean"]);
    }

    /// spec 001 FR10: a run has a limit of its own where it needs one: the expectations have it as one that ends with that, and no other.
    #[test]
    fn long_runs_are_in_the_expectations() {
        let list = |test: &str| {
            format!(
                "[\"{test}\"]\nsteps = 2_000_000_000\nseconds = 2_000\nmegabytes = 500\nmeasured = \"Dec 29 2026\"\n\
                 limit_steps = 3_000_000_000\nlimit_seconds = 3_000\nwhy = \"a loop\"\n"
            )
        };
        let expected = "run a\nlong: known\n  a/long.js [strict]\ntimeout: out of steps\n  a/cut.js [strict]\nnamed: passes\n  a/slow.js [strict]\n";
        let found = |list: &str| {
            let files = [("tests/long-runs.toml", list), ("tests/expectations/demo/latest.txt", expected)];
            check_long_runs(&Tree::of(&files)).iter().map(Finding::to_string).collect::<Vec<_>>()
        };
        assert_eq!(found(&list("demo/a/slow.js")), Vec::<String>::new());
        for other in ["demo/a/long.js", "demo/a/cut.js", "demo/a/none.js", "other/a/slow.js", "demo"] {
            let found = found(&list(other));
            assert!(found.len() == 2 && found[0].contains("is not listed as `named`"), "{other}: {found:?}");
            assert!(found[1].contains("`demo/a/slow.js`") && found[1].contains("has no line"), "{found:?}");
        }
        assert_eq!(found("# none\n").len(), 1);
        assert!(found(&list("demo/a/slow.js").replace("3_000\n", "1\n"))[0].contains("cannot be read"));
        assert!(check_long_runs(&Tree::of(&[])).is_empty());
    }

    /// spec 004 FR5, FR16: an expectations file that cannot be read is refused, and so is an explanation that
    /// is no page, no requirement and not `after` a version of the file's own set.
    #[test]
    fn explanations_of_expectations_exist() {
        let requirement = "fail (§ 901 FR1): x\n  a.js [strict]".replace('§', "spec");
        let sets = [("latest", ["es2026"]), ("older", ["es2025"])].map(|(set, picks)| (set, picks.into()));
        let sets = BTreeMap::from(sets);
        for (line, refused) in [
            ("fail (docs/a.md): x\n  a.js [strict]", false),
            (requirement.as_str(), false),
            ("fail: x\n  a.js [strict]", false),
            ("fail (after es2026): x\n  a.js [strict]", false),
            ("fail (after es2025): x\n  a.js [strict]", true),
            ("fail (after): x\n  a.js [strict]", true),
            ("fail (docs/b.md): x\n  a.js [strict]", true),
            ("fail (docs/disagreements.md, a-case): x\n  a.js [strict]", false),
            ("fail (docs/disagreements.md, b): x\n  a.js [strict]", true),
            ("fail (docs/disagreements.md): x\n  a.js [strict]", true),
            ("fail (a gap in the standard): x\n  a.js [strict]", true),
            ("fails a.js [strict]: x", true),
        ] {
            let tree = Tree::of(&[
                ("tests/expectations/suite/latest.txt", line),
                ("docs/a.md", ""),
                (coverage::DISAGREEMENTS, "| `a-case` | it does otherwise |"),
            ]);
            assert_eq!(check_expectations(&tree, &sets).len(), usize::from(refused), "{line}");
        }
    }

    /// spec 003 FR5: a crate from outside is one that the spec lists, and only the workspace says which version of it.
    #[test]
    fn crates_from_outside_are_listed() {
        let spec = "# FR5\n  - **Crates from outside.** Those: `anyhow` (errors), `toml`.\n";
        let found = |workspace: &str, member: &str| -> Vec<String> {
            let workspace = format!("[workspace.dependencies]\n{workspace}\n");
            let member = format!("[package]\nname = \"a\"\n[dependencies]\n{member}\n");
            let files = [(OUTSIDE.0, spec), ("Cargo.toml", &workspace), ("crates/a/Cargo.toml", &member)];
            check_dependencies(&Tree::of(&files)).unwrap().iter().map(Finding::to_string).collect()
        };
        let none: [String; 0] = [];
        assert_eq!(found("anyhow = \"1\"\na = { path = \"crates/a\" }", "anyhow.workspace = true"), none);
        assert!(found("rand = \"1\"", "").concat().contains("`rand` is a crate from outside"));
        assert!(found("", "anyhow = \"1\"").concat().contains("a version of its own"));
        assert_eq!(found("", "b = { path = \"../b\" }"), none);
        assert!(found("rand = \"1\"", "rand = { workspace = true }").len() == 1);
    }

    /// spec 003 FR5: every crate forbids `unsafe`, in each file that starts one.
    #[test]
    fn crates_forbid_unsafe_code() {
        let forbid = "#![forbid(unsafe_code)]\n";
        let tree = Tree::of(&[
            ("Cargo.toml", ""),
            ("crates/a/Cargo.toml", ""),
            ("crates/a/src/lib.rs", forbid),
            ("crates/a/src/main.rs", "fn main() {}"),
            ("crates/a/src/other.rs", ""),
            ("crates/a/src/bin/x.rs", ""),
            ("crates/a/tests/y.rs", "// #![forbid(unsafe_code)]"),
            ("crates/a/tests/data/z.rs", ""),
            ("crates/b/Cargo.toml", ""),
            ("crates/b/build.rs", ""),
        ]);
        let roots =
            ["crates/a/src/bin/x.rs", "crates/a/src/main.rs", "crates/a/tests/y.rs", "crates/b/build.rs"];
        assert_eq!(found(check(&tree)), roots);
    }

    /// spec 003 FR13: a version is named only where versions are recorded; tests may name them, and what is generated from a version says so. A number of one to four digits is not
    /// taken for one, for a program that a test writes can have it as well; nor is the clause of a standard in front of the number of a paragraph.
    #[test]
    fn no_version_checks_outside_records() {
        let tree = Tree::of(&[
            (
                "crates/a/src/lib.rs",
                "// \"es2026\"\nif edition == \"es2026\" {\n#[cfg(test)]\nlet x = \"es2026\";",
            ),
            ("crates/a/src/other.rs", "let x = \"es2026.html\"; // es2026"),
            ("lean/Run/Main.lean", "def edition := \"es2026\""),
            ("lean/Run/MainTest.lean", "example : version \"es2026\" = none := rfl"),
            ("subprojects/a/lean/A/Test/Cases.lean", "def cases := [\"es2026\"]"),
            ("lean/Run/Editions.lean", "def edition := \"es2026\""),
            ("lean/Ecma/Gen/Es2026/Tables.lean", "def edition := \"es2026\""),
            ("external.toml", "\"es2026\""),
            ("crates/a/src/tokens.rs", "[\"010\", \"08\", \"2020\", \"1.4\"]"),
            // The clause of a standard, in front of a paragraph's number; and a version where none is.
            ("subprojects/a/lean/A/Clauses.lean", "undefined \"7.1.2\" 5\n(\"7.1.2\", 5)\nask \"7.1.2\""),
        ]);
        let names = BTreeSet::from(["es2026", "26.15.1", "08", "010", "2020", "1.4", "7.1.2"]);
        let findings = check_versions(&tree, &names);
        let found: Vec<String> = findings.iter().map(|f| format!("{}:{}", f.path, f.line)).collect();
        let wrong = [
            "crates/a/src/lib.rs:2",
            "crates/a/src/tokens.rs:1",
            "lean/Run/Main.lean:1",
            "subprojects/a/lean/A/Clauses.lean:3",
        ];
        assert_eq!(found, wrong);
    }

    /// spec 003 FR15: a link to what is not there is refused, from wherever the page is.
    #[test]
    fn links_lead_somewhere() {
        let tree = Tree::of(&[
            ("README.md", "[a](specs/1/a.md) and [b](specs/1/) and [c](https://x.org/y) and [d](#e)"),
            (
                "specs/1/a.md",
                "[a](../../README.md#x)\n[b](../2/b.md)\n`[c](d.md)`\n```\n[e](f.md)\n```\n[g](../../../h)",
            ),
        ]);
        let found: Vec<String> =
            check_links(&tree).iter().map(|f| format!("{}:{}", f.path, f.line)).collect();
        assert_eq!(found, ["specs/1/a.md:2", "specs/1/a.md:7"]);
    }

    /// spec 003 FR14: a version of a standard without its license is refused.
    #[test]
    fn spec_data_has_licenses() {
        let tree = Tree::of(&[
            ("spec-data/a/1/LICENSE.md", "Copyright"),
            ("spec-data/a/1/x.txt", ""),
            ("spec-data/a/2/x.txt", ""),
            ("spec-data/b/1/LICENSE.md", " "),
            ("spec-data/README.md", ""),
            ("spec-data/scope.txt", "a only 1: people do it"),
            ("spec-data/callers.txt", "A.b: a caller: a#1"),
            // The numbers of a text's sentences are none of its words.
            ("spec-data/c/1/rules.txt", "1\t1\t5\t0"),
            ("spec-data/c/1/marks.txt", "1/1 reader"),
            ("spec-data/c/1/readings.txt", "1/1 0 net"),
            ("spec-data/c/1/examples.txt", "1/2\n  00\n    text 1"),
            ("spec-data/e/1/seen.txt", "1/2 0011223344556677"),
            ("spec-data/f/1/readings.txt", "1/1 0 net"),
            ("spec-data/a/2/rules.txt", "1\t1\t5\t0"),
            // Under the marks of a text that is quoted stand its words.
            ("spec-data/d/1/marks.txt", "1/1 reader\n  It is so."),
        ]);
        let (findings, versions) = check_spec_data(&tree);
        assert_eq!(
            found(findings),
            ["spec-data/README.md", "spec-data/a/2", "spec-data/b/1", "spec-data/d/1"]
        );
        assert_eq!(versions, 4);
    }
}
