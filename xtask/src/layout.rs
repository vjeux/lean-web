//! Where the parts of the repository are (spec 003 FR1, spec 060 FR1): the main project at its root, and each
//! sub-project in a folder of its own, with directories of the same names.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result};
use serde::Deserialize;

use crate::room::Needs;
use crate::tree::{Finding, Tree};
use crate::{gates, generate};

/// The folders of `subprojects/`, and the Lean libraries of each.
pub const SUB_PROJECTS: &[(&str, &[&str])] = &[
    ("c-cpp", &["Atomics", "IsoC", "IsoCpp"]),
    ("codecs", &["Codecs", "Mp4"]),
    ("compression", &["Compression"]),
    ("crypto", &["Crypto"]),
    ("fonts", &["Fonts"]),
    ("images", &["Images", "Heif", "JpegXl"]),
    ("net", &["Net"]),
    ("pdf", &["Pdf"]),
    ("raster", &["Raster"]),
    ("rust", &["Rust"]),
    ("shaders", &["Shaders"]),
    ("unicode", &["Unicode"]),
    ("wasm", &["Wasm"]),
];

const FOLDERS: &str = "subprojects/";

/// What a sub-project's folder can hold besides its README.md.
const DIRECTORIES: [&str; 5] = ["specs", "lean", "spec-data", "tests", "crates"];

/// The cargo workspace's pattern for the crates of the sub-projects.
const CRATES: &str = "\"subprojects/*/crates/*\"";

/// The folder of the part that a path is in, with a `/` at its end, and the path from there. The main project's
/// folder is the root: "".
pub fn part(path: &str) -> (&str, &str) {
    let end = path.strip_prefix(FOLDERS).and_then(|rest| rest.find('/'));
    end.map_or(("", path), |end| path.split_at(FOLDERS.len() + end + 1))
}

/// A path from a directory of its part: `subprojects/fonts/lean/Fonts/A.lean` is `Fonts/A.lean` from `lean/`.
pub fn inside<'a>(path: &'a str, directory: &str) -> Option<&'a str> {
    part(path).1.strip_prefix(directory)
}

/// The folder of every part, the main project's first.
pub fn folders() -> impl Iterator<Item = String> {
    [String::new()].into_iter().chain(SUB_PROJECTS.iter().map(|(name, _)| folder(name)))
}

pub fn is_sub_project(name: &str) -> bool {
    SUB_PROJECTS.iter().any(|(known, _)| *known == name)
}

/// The libraries of the sub-project whose folder this is.
pub fn libraries(folder: &str) -> &'static [&'static str] {
    SUB_PROJECTS.iter().find(|(name, _)| self::folder(name) == folder).map_or(&[], |(_, libraries)| libraries)
}

/// The folder of a sub-project; the main project's, which has no name, is the root.
pub fn folder(sub_project: &str) -> String {
    if sub_project.is_empty() { String::new() } else { format!("{FOLDERS}{sub_project}/") }
}

/// What something of a crate is called for a command: `crypto/cavp`, or `wpt` for one of the main project.
pub fn called(sub_project: &str, name: &str) -> String {
    if sub_project.is_empty() { name.to_string() } else { format!("{sub_project}/{name}") }
}

/// The sub-project and the name in it of what is called so.
pub fn uncalled(name: &str) -> (&str, &str) {
    name.split_once('/').filter(|(sub_project, _)| is_sub_project(sub_project)).unwrap_or(("", name))
}

/// The directory above a library's: `lean`, or that of its sub-project.
pub fn source_directory(library: &str) -> String {
    let own = SUB_PROJECTS.iter().find(|(_, libraries)| libraries.contains(&library));
    own.map_or("lean".to_string(), |(name, _)| format!("{}lean", folder(name)))
}

/// A crate, and what its `Cargo.toml` says to the tools, so that what one of a sub-project adds changes nothing outside
/// of its folder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Crate {
    pub sub_project: &'static str,
    /// Where it is, with a `/` at the end.
    pub directory: String,
    pub name: String,
    pub metadata: Metadata,
}

/// `[package.metadata]`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Metadata {
    /// The suites that its program runs.
    #[serde(default)]
    pub suites: BTreeMap<String, Suite>,
    /// What its program compares with others.
    #[serde(default)]
    pub comparisons: BTreeMap<String, Comparison>,
    /// Its program generates Lean.
    #[serde(rename = "gen")]
    pub generates: Option<Generates>,
    /// Its program counts the units of texts.
    pub coverage: Option<Counts>,
    /// Its program asks another one for the answers of examples.
    pub examples: Option<OfExamples>,
}

/// `[package.metadata.examples]`: its program is asked `examples ask <input> <file>…`, as `examples.rs` says.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfExamples {
    /// What it reads of `external.toml`: each has a program that is asked, one after the other.
    pub inputs: Vec<String>,
}

/// `[package.metadata.suites.<name>]`, what `cargo xtask conformance <sub-project>/<name>` needs to know, or `conformance <name>` for one of a crate of the main project.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Suite {
    /// The Lean executable that answers the cases.
    pub runner: String,
    /// Whose it is, a row of spec 006's map, for one of the main project: that of a sub-project is its sub-project's.
    pub subsystem: Option<String>,
    /// What the crate reads of `external.toml`.
    #[serde(default)]
    pub inputs: Vec<String>,
    /// The slices that a landing runs: everything without it, and nothing when it is empty.
    pub landing: Option<Vec<String>>,
    /// The texts whose examples it runs, `spec-data/<text>/<version>/examples.txt`, for one of the main project, where the texts belong to many. The suite `examples` of a sub-project has those of all its texts.
    #[serde(default)]
    pub examples: Vec<String>,
    /// What it is about, as how the names of modules begin: a landing that changes none of these leaves it to the cycle. Without this it runs whenever a change reaches its executable.
    pub about: Option<Vec<String>>,
    /// The most time for a case.
    #[serde(default = "seconds")]
    pub seconds: u64,
    /// The most time for a case that the cycle does not wait for: those that its expectations list as cut short run before a release, with this (spec 004 FR10).
    pub release: Option<u64>,
    /// The most memory for the executable, in MiB.
    #[serde(default = "megabytes")]
    pub megabytes: u64,
    /// The most memory that all of it took together in a landing, in MiB, for one that takes more than most do.
    pub together: Option<u64>,
    /// What it opens of the checkout beside its crate, its expectations, its own files and its inputs, by paths from the root: a file, or a directory with a `/` behind it. In a landing it finds nothing else
    /// there (`crates/places`).
    #[serde(default)]
    pub reads: Vec<String>,
    /// Where it writes besides `target/conformance/`: such a file is made from what its number has.
    #[serde(default)]
    pub writes: Vec<String>,
}

fn seconds() -> u64 {
    60
}

fn megabytes() -> u64 {
    2_048
}

/// `[package.metadata.comparisons.<name>]`, what `cargo xtask differential <sub-project>/<name>` needs to know, or `differential <name>`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Comparison {
    /// The Lean executable that is compared.
    pub runner: String,
    /// What the crate reads of `external.toml`: what it is compared with is there.
    #[serde(default)]
    pub inputs: Vec<String>,
    /// How long a cycle looks for something new.
    #[serde(default = "search")]
    pub seconds: u64,
    /// The test of the crate in which it is given wrong answers, and refuses each: one with a number changed by one, an error where there is none, an answer that is not there.
    #[serde(default)]
    pub refuses: String,
}

fn search() -> u64 {
    30
}

/// A string, or a list of some.
fn one_or_more<'de, D: serde::Deserializer<'de>>(given: D) -> std::result::Result<Vec<String>, D::Error> {
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Given {
        One(String),
        More(Vec<String>),
    }
    Ok(match Given::deserialize(given)? {
        Given::One(one) => vec![one],
        Given::More(all) => all,
    })
}

/// `[package.metadata.gen]`: its program is a generator, as `generate.rs` says.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Generates {
    /// The directory that it writes, from the folder of the sub-project, or a list of several: one for each library that it makes something of.
    #[serde(deserialize_with = "one_or_more")]
    pub writes: Vec<String>,
    /// Whether it lists the clauses of a standard, and which are transcribed.
    #[serde(default)]
    pub transcribes: bool,
    /// The inputs that `gen` reads: all that somebody needs who only builds the library.
    #[serde(default)]
    pub reads: Vec<String>,
    /// What `gen --check` reads besides its data and its inputs, such as the comments of the library: patterns of paths from the folder of the
    /// sub-project, where `*` is any part of a name and `**` any part of a path.
    #[serde(default)]
    pub checks: Vec<String>,
    /// How much memory it takes, as `[package.metadata.coverage]` says it.
    pub takes: Option<Needs>,
    /// The directories of the repository that `gen` reads besides its data and its inputs, from the folder of the sub-project.
    #[serde(default)]
    pub sees: Vec<String>,
    /// Whether it takes too long for a landing. Its `gen` writes nothing where what is there was made from the same, and `gen --check` holds what is committed to a number of what it was made from; only
    /// the cycle, and whoever asks for it by its name, has it make everything again, with `gen --check --whole`.
    #[serde(default, rename = "in-the-cycle")]
    pub in_the_cycle: bool,
}

/// `[package.metadata.coverage]`: its program counts the units of texts, as `coverage.rs` says.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Counts {
    /// The texts that it counts, by the names of their inputs.
    #[serde(default)]
    pub inputs: Vec<String>,
    /// Every text with a file of such a name that no crate has in its `inputs`: `*.html`, where `*` is any part of a name.
    #[serde(default)]
    pub every: Vec<String>,
    /// What it reads beside them, and is no text whose units count.
    #[serde(default)]
    pub reads: Vec<String>,
    /// What it opens of the repository by itself: paths from its root, a directory with all that is in it. All else it asks for (`crates/asked`), and it runs where nothing else can be opened. What it has
    /// said is taken again as long as these files and all that it asked for are the same (`answers.rs`).
    #[serde(default)]
    pub sees: Vec<String>,
    /// How much memory it takes for all of its texts, when that is more than a gigabyte. Whoever asks many readers at the same time starts no more than there is room for (`room.rs`).
    pub takes: Option<Needs>,
    /// Whether it says which comments name each unit (`units::cited_line`): of its texts nobody else can tell that, and `callers` goes by it.
    #[serde(default)]
    pub cites: bool,
    /// What its program is asked for what units say (`cargo xtask next --words`), by the text, or `*` for every other one. `<text>` stands for the name of
    /// the text and `<units>` for those of the units, and `<inputs>` for the inputs, as for `coverage`. When the first word is the name of another crate with a
    /// program, that one is asked.
    #[serde(default)]
    pub words: BTreeMap<String, Vec<String>>,
    /// The same for who reads what another one has written (`--waiting`): it shows the mark of each unit and the Lean that this names beside what it says. A text
    /// without one has `words`.
    #[serde(default)]
    pub beside: BTreeMap<String, Vec<String>>,
}

/// Every crate of every sub-project.
pub fn crates(tree: &Tree) -> Result<Vec<Crate>> {
    Ok(all_crates(tree)?.into_iter().filter(|own| !own.sub_project.is_empty()).collect())
}

/// Those, and before them the main project's, whose sub-project has no name.
pub fn all_crates(tree: &Tree) -> Result<Vec<Crate>> {
    #[derive(Deserialize)]
    struct Manifest {
        package: Package,
    }
    #[derive(Deserialize)]
    struct Package {
        name: String,
        #[serde(default)]
        metadata: Metadata,
    }
    let mut found = Vec::new();
    let sub_projects = SUB_PROJECTS.iter().map(|(name, _)| (*name, folder(name)));
    for (sub_project, folder) in [("", String::new())].into_iter().chain(sub_projects) {
        for (path, text) in tree.under(&format!("{folder}crates/"), "/Cargo.toml") {
            let manifest: Manifest = toml::from_str(text).with_context(|| format!("reading {path}"))?;
            let Package { name, metadata } = manifest.package;
            let directory = path.trim_end_matches("Cargo.toml").to_string();
            found.push(Crate { sub_project, directory, name, metadata });
        }
    }
    Ok(found)
}

/// The files in a directory of any part, by their paths, with what is after the directory.
pub fn under<'a>(tree: &'a Tree, directory: &'a str) -> impl Iterator<Item = (&'a str, &'a str)> {
    tree.files.keys().filter_map(move |path| Some((path.as_str(), inside(path, directory)?)))
}

/// Everything in `subprojects/` belongs to a sub-project of the list, whose folder holds what the specs say.
pub fn check(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut crates = BTreeMap::new();
    let paths = tree.files.keys().chain(&tree.binary);
    for path in paths.filter(|path| path.starts_with(FOLDERS)) {
        let (folder, inside) = part(path);
        let name = folder.strip_prefix(FOLDERS).and_then(|name| name.strip_suffix('/')).unwrap_or_default();
        let Some((_, libraries)) = SUB_PROJECTS.iter().find(|(known, _)| *known == name) else {
            findings.push(Finding::new(path, 0, "is in no sub-project (spec 060 FR1)"));
            continue;
        };
        let words: Vec<&str> = inside.split('/').collect();
        let is_known = match words[..] {
            ["README.md"] => true,
            ["lean", library, _, ..] => libraries.contains(&library),
            ["lean", ..] => false,
            [directory, _, ..] => DIRECTORIES.contains(&directory),
            _ => false,
        };
        if !is_known {
            let libraries: Vec<String> = libraries.iter().map(|library| format!("lean/{library}/")).collect();
            let message = format!(
                "a sub-project's folder holds README.md, specs/, {}, spec-data/, tests/ and crates/ (spec 060 FR1)",
                libraries.join(", ")
            );
            findings.push(Finding::new(path, 0, message));
        }
        if let ["crates", package, "Cargo.toml"] = words[..] {
            crates.insert(package, path);
        }
    }
    // Cargo does not say that it leaves a crate out.
    let workspace = tree.files.get("Cargo.toml").map_or("", String::as_str);
    for path in crates.values().filter(|_| !workspace.contains(CRATES)) {
        findings.push(Finding::new(
            path,
            0,
            format!("is no member of the workspace: Cargo.toml needs {CRATES}"),
        ));
    }
    // A pattern that no file has would have the check run for nothing that changes, and nobody would know.
    for own in self::all_crates(tree).unwrap_or_default() {
        let folder = folder(own.sub_project);
        for pattern in own.metadata.generates.iter().flat_map(|own| &own.checks) {
            let is_one = |path: &String| gates::matches(&generate::from_the_root(&folder, pattern), path);
            if !tree.files.keys().any(is_one) {
                let message =
                    format!("its check reads `{pattern}`, and no file is called like that (spec 003 FR8)");
                findings.push(Finding::new(&format!("{}Cargo.toml", own.directory), 0, message));
            }
        }
        findings.extend(without_its_toolchain(tree, &own));
    }
    findings
}

/// The file that says which version of Rust the repository has.
const TOOLCHAIN: &str = "rust-toolchain.toml";

/// A reader that starts Rust's compiler runs where it can open only what its manifest says, and there this has to be among it: on most machines nobody would see that it's missing, for these have a version for all other directories.
fn without_its_toolchain(tree: &Tree, own: &Crate) -> Option<Finding> {
    let counts = own.metadata.coverage.as_ref()?;
    let starts = ["rustc", "cargo", "rustdoc"].map(|program| format!("Command::new(\"{program}\")"));
    let source = format!("{}src/", own.directory);
    let (path, _) =
        tree.under(&source, ".rs").find(|(_, text)| starts.iter().any(|start| text.contains(start)))?;
    let is_seen = counts.sees.iter().any(|path| path == TOOLCHAIN);
    let message = format!(
        "{path} starts Rust's compiler, and `sees` in `[package.metadata.coverage]` doesn't have {TOOLCHAIN}, which says which one (spec 003 FR5)"
    );
    (!is_seen).then(|| Finding::new(&format!("{}Cargo.toml", own.directory), 0, message))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::repo::Repo;

    /// spec 060 FR1, FR3: what is in a sub-project's folder is found there as at the root.
    #[test]
    fn paths_are_in_their_parts() {
        for (path, folder, rest) in [
            ("lean/Ecma/A.lean", "", "lean/Ecma/A.lean"),
            ("subprojects/fonts/lean/Fonts/A.lean", "subprojects/fonts/", "lean/Fonts/A.lean"),
            ("subprojects/fonts/README.md", "subprojects/fonts/", "README.md"),
            ("subprojects/README.md", "", "subprojects/README.md"),
        ] {
            assert_eq!(part(path), (folder, rest));
        }
        assert_eq!(inside("subprojects/wasm/specs/016-x/spec.md", "specs/"), Some("016-x/spec.md"));
        assert_eq!(inside("subprojects/wasm/specs/016-x/spec.md", "lean/"), None);
        assert_eq!(source_directory("Ecma"), "lean");
        assert_eq!(source_directory("Wasm"), "subprojects/wasm/lean");
    }

    /// spec 003 FR1: the layout in that spec has everything that is at the root, every crate and every library.
    #[test]
    fn the_layout_names_what_there_is() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let spec = &tree.files["specs/003-repository-and-tooling/spec.md"];
        let layout = spec.split("```").nth(1).unwrap();
        let words: BTreeSet<&str> = layout.split_whitespace().collect();
        let mut missing = BTreeSet::new();
        for path in tree.files.keys().chain(&tree.binary) {
            let parts: Vec<&str> = path.split('/').collect();
            let names = match parts[..] {
                [file] => vec![file.to_string()],
                [directory @ ("crates" | "lean"), inside, ..] => {
                    vec![format!("{directory}/"), format!("{inside}/")]
                }
                [".cargo", ..] => vec![path.clone()],
                [directory, ..] => vec![format!("{directory}/")],
                [] => vec![],
            };
            missing.extend(names.into_iter().filter(|name| !words.contains(name.as_str())));
        }
        assert!(missing.is_empty(), "the layout of spec 003 lacks {missing:?}");
    }

    /// spec 060 FR3: the tools that read what is committed find it in a sub-project's folder: a spec, a version of
    /// a standard and what a suite is expected to do. (Modules are `modules_are_listed_after_they_are_written`.)
    #[test]
    fn tools_find_sub_projects() {
        let spec = "**ID**: `901-demo`";
        let tree = Tree::of(&[
            ("subprojects/net/specs/901-demo/spec.md", spec),
            ("subprojects/net/specs/README.md", ""),
            ("subprojects/net/spec-data/rfc9110/2022/a.txt", ""),
            ("subprojects/net/tests/expectations/vectors/latest.txt", "what is this"),
        ]);
        let (specs, findings) = crate::specs::read(&tree);
        assert_eq!(specs[&901].path, "subprojects/net/specs/901-demo/spec.md");
        assert!(
            findings.iter().any(|finding| finding.path == "subprojects/net/specs/README.md"),
            "{findings:?}"
        );
        let findings = crate::files::check_repo(&Repo::find().unwrap(), &tree).unwrap();
        for path in ["spec-data/rfc9110/2022", "tests/expectations/vectors/latest.txt"] {
            let path = format!("subprojects/net/{path}");
            assert!(findings.iter().any(|finding| finding.path == path), "{path}: {findings:?}");
        }
    }

    /// spec 060 FR3, spec 003 FR16: the crates of a sub-project are found in its folder, with what they say to the tools.
    /// A word that the tools do not know is an error, and not something that they pass over.
    #[test]
    fn a_sub_project_has_its_own_crates() {
        let hinting = "[package]\nname = \"font-hinting\"\nversion.workspace = true\n\
            [package.metadata.gen]\nwrites = \"lean/Fonts/Gen/\"\nchecks = [\"lean/**.lean\"]\n";
        let tree = |hinting: &str| {
            Tree::of(&[
                ("subprojects/fonts/crates/hinting/Cargo.toml", hinting),
                ("subprojects/fonts/crates/hinting/src/main.rs", ""),
                ("subprojects/net/crates/dns/Cargo.toml", "[package]\nname = \"dns\"\n"),
                ("crates/versions/Cargo.toml", "[package]\nname = \"versions\"\n"),
            ])
        };
        let found = crates(&tree(hinting)).unwrap();
        let shown: Vec<_> =
            found.iter().map(|c| (c.sub_project, c.name.as_str(), c.directory.as_str())).collect();
        let expected = [
            ("fonts", "font-hinting", "subprojects/fonts/crates/hinting/"),
            ("net", "dns", "subprojects/net/crates/dns/"),
        ];
        assert_eq!(shown, expected);
        let generates = found[0].metadata.generates.as_ref().unwrap();
        assert_eq!(
            (&generates.writes[..], &generates.checks[..]),
            (&["lean/Fonts/Gen/".to_string()][..], &["lean/**.lean".to_string()][..])
        );
        assert_eq!(found[1].metadata, Metadata::default());
        let two = hinting.replace("\"lean/Fonts/Gen/\"", "[\"lean/Fonts/Gen/\", \"lean/Hints/Gen/\"]");
        let of_two = crates(&tree(&two)).unwrap()[0].metadata.generates.clone().unwrap();
        assert_eq!(of_two.writes, ["lean/Fonts/Gen/", "lean/Hints/Gen/"]);
        assert!(crates(&tree(&hinting.replace("writes", "write"))).is_err());
        assert!(crates(&tree(&hinting.replace("metadata.gen", "metadata.generator"))).is_err());
    }

    /// spec 003 FR5: a reader that starts Rust's compiler sees which one the repository has. One without that works only where a machine has a version for all directories.
    #[test]
    fn who_compiles_rust_sees_the_toolchain() {
        let own = |sees: &str, code: &str| {
            let manifest = format!(
                "[package]\nname = \"sources\"\n[package.metadata.coverage]\ninputs = [\"zlib\"]\nsees = [{sees}]\n"
            );
            let tree = Tree::of(&[
                ("crates/sources/Cargo.toml", &manifest),
                ("crates/sources/src/compile.rs", code),
            ]);
            check(&tree).into_iter().map(|finding| finding.message).collect::<Vec<_>>()
        };
        let code = "fn f() { Command::new(\"rustc\"); }\n";
        assert_eq!(own("\"rust-toolchain.toml\"", code), [""; 0]);
        assert_eq!(own("", "fn f() { Command::new(\"git\"); }\n"), [""; 0]);
        let found = own("\"spec-data\"", code);
        assert!(
            found.len() == 1 && found[0].starts_with("crates/sources/src/compile.rs starts Rust's compiler"),
            "{found:?}"
        );
    }

    /// spec 003 FR8: what a generator says that its check reads is there: a pattern that no file has would leave it out of every landing.
    #[test]
    fn patterns_of_nothing_are_refused() {
        let of = |pattern: &str| {
            let manifest = format!(
                "[package]\nname = \"dns\"\n[package.metadata.gen]\nwrites = \"lean/Net/Gen/\"\nchecks = [\"{pattern}\"]\n"
            );
            let tree = Tree::of(&[
                ("subprojects/net/crates/dns/Cargo.toml", &manifest),
                ("subprojects/net/lean/Net/Tls/A.lean", ""),
                ("subprojects/fonts/lean/Fonts/A.lean", ""),
                ("docs/open-points.md", ""),
                ("Cargo.toml", "members = [\"subprojects/*/crates/*\"]"),
            ]);
            check(&tree).iter().map(Finding::to_string).collect::<Vec<_>>()
        };
        assert_eq!(of("lean/Net/**.lean"), [""; 0]);
        assert_eq!(of("/docs/open-*.md"), [""; 0]);
        for wrong in [
            "lean/Nett/**.lean",
            "lean/Net/*.lean",
            "lean/Fonts/**.lean",
            "docs/open-*.md",
            "/lean/Net/**.lean",
        ] {
            let expected = format!(
                "subprojects/net/crates/dns/Cargo.toml: its check reads `{wrong}`, and no file is called like that (spec 003 FR8)"
            );
            assert_eq!(of(wrong), [expected]);
        }
    }

    /// spec 060 FR1: nothing is in `subprojects/` that is no part of a sub-project, or that nothing would build.
    #[test]
    fn files_outside_the_folders_are_refused() {
        let member = "members = [\"xtask\", \"subprojects/*/crates/*\"]";
        for (path, workspace, good) in [
            ("subprojects/fonts/README.md", "", true),
            ("subprojects/fonts/lean/Fonts/A.lean", "", true),
            ("subprojects/fonts/tests/expectations/fonts/latest.txt", "", true),
            ("subprojects/fonts/crates/hinting/Cargo.toml", member, true),
            ("subprojects/fonts/crates/hinting/Cargo.toml", "members = [\"crates/*\"]", false),
            ("subprojects/fonts/lean/Unicode/A.lean", "", false),
            ("subprojects/fonts/lean/A.lean", "", false),
            ("subprojects/fonts/notes.md", "", false),
            ("subprojects/fonts/docs/a.md", "", false),
            ("subprojects/sql/README.md", "", false),
            ("subprojects/README.md", "", false),
        ] {
            let found = check(&Tree::of(&[(path, ""), ("Cargo.toml", workspace)]));
            assert_eq!(found.is_empty(), good, "{path}: {found:?}");
        }
    }

    /// spec 060 FR1: every sub-project has its folder, with a README.md, its specs and a directory for each of its
    /// libraries. `deps` holds the lakefile to them.
    #[test]
    fn sub_projects_have_their_folders() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        for (name, libraries) in SUB_PROJECTS {
            let has = |inside: &str| tree.under(&format!("{}{inside}", folder(name)), "").next().is_some();
            assert!(has("README.md") && has("specs/"), "{name}");
            assert!(
                libraries.iter().all(|library| has(&format!("lean/{library}/"))),
                "{name}: {libraries:?}"
            );
        }
    }
}
