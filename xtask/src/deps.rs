//! `cargo xtask deps`: which Lean library may import which (spec 003 FR2), and, with
//! `--external`, that nothing but Lean's own library is used (spec 003 FR4).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};

use crate::axioms;
use crate::cli::{Args, Verdict};
use crate::generate;
use crate::layout;
use crate::lean;
use crate::modules::{self, Module};
use crate::repo::Repo;
use crate::tree::{self, Finding, Tree};

/// Spec 003 FR2's graph: each library, and the libraries named for it. What those may import, it
/// may import too ("and below").
const GRAPH: &[(&str, &[&str])] = &[
    // The standalone sub-projects, which know nothing of JavaScript (spec 060 FR2).
    ("Unicode", &[]),
    ("Compression", &[]),
    ("Crypto", &[]),
    ("Raster", &[]),
    ("Wasm", &[]),
    ("Atomics", &[]),
    ("IsoC", &["Unicode", "Atomics"]),
    ("IsoCpp", &["Unicode", "Atomics", "IsoC"]),
    ("Fonts", &["Unicode", "Compression", "Raster"]),
    ("Codecs", &["Raster", "Compression", "Crypto"]),
    ("Images", &["Compression", "Raster", "Codecs"]),
    ("Mp4", &["Raster", "Codecs"]),
    ("Heif", &["Images", "Mp4"]),
    ("JpegXl", &["Images", "Heif"]),
    ("Shaders", &["Raster"]),
    ("Net", &["Compression", "Crypto"]),
    ("Pdf", &["Unicode", "Compression", "Crypto", "Fonts", "Raster", "Images"]),
    ("Rust", &["Unicode"]),
    // JSON and the loop of the runners. Of a sub-project only its runners know it.
    (PROTOCOL, &[]),
    // JavaScript, its environments, and what is said about programs in them.
    ("Ecma", &[]),
    ("EcmaEngine", &["Ecma", "Unicode"]),
    ("EcmaParse", &["EcmaEngine"]),
    ("Host", &["EcmaParse", PROTOCOL]),
    ("Intl", &["Host"]),
    ("Web", &["Intl", "Fonts", "Images", "Shaders", "Net", "Wasm"]),
    ("Node", &["Intl", "Fonts", "Images", "Shaders", "Net", "Wasm"]),
    ("NodeProgram", &["Node"]),
    ("NodeHost", &["NodeProgram", "Web"]),
    ("Compiled", &["Web", "Node"]),
    ("Fast", &["EcmaEngine"]),
    ("Closure", &["Compiled", "EcmaParse"]),
    ("Models", &["Closure", "Fast"]),
    ("Check", &["Models"]),
    ("Logic", &["Check"]),
    ("Effects", &["Logic"]),
    ("React", &["Effects", "Models"]),
    ("Run", &["Check", "React"]),
];

const PROTOCOL: &str = "Protocol";

/// The modules of a sub-project's runners, `Crypto.Run.…`: the programs that answer its suites. They speak the
/// protocol of the tools, and nothing else of the library is about it (spec 003 FR2, spec 060 FR8).
fn is_runner(module: &str) -> bool {
    let mut words = module.split('.');
    let library = words.next().unwrap_or_default();
    layout::source_directory(library) != "lean" && words.next() == Some("Run")
}

/// The modules of every program that our own programs talk to: those runners, and the main project's, `Run.Test262`.
pub fn is_of_a_program(module: &str) -> bool {
    is_runner(module) || module.starts_with("Run.")
}

/// The modules of test cases: `EcmaEngine.MathTest`, and in a sub-project also what is in a directory of them,
/// `Crypto.Test.Hash`. In the main project, `Host.Test` is the host of test262.
pub fn is_test(module: &str) -> bool {
    let mut words = module.split('.');
    let library = words.next().unwrap_or_default();
    let is_in_a_directory = layout::source_directory(library) != "lean" && words.next() == Some("Test");
    is_in_a_directory || module.ends_with("Test")
}

/// What ships with Lean and any module may import. `Lean` itself is for tactics and code
/// generation only (spec 003 FR4).
const CORE: [&str; 3] = ["Init", "Std", "Lean"];

/// The directories whose modules may import `Lean`.
const META: [&str; 2] = ["Meta", "Tactic"];

pub fn deps(repo: &Repo, args: &Args) -> Result<Verdict> {
    check(repo, &modules::after(repo, generate::write)?, args.flag("external"))
}

/// Check modules and the lakefile; `external` adds spec 003 FR4 to FR2.
fn check(repo: &Repo, modules: &[Module], external: bool) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let mut findings = check_imports(modules);
    findings.extend(check_switches(modules));
    findings.extend(check_there(modules));
    findings.extend(check_lakefile(&tree, &generate::made_by_hand(repo, &tree, &modules::load(repo)?)?)?);
    if external {
        findings.extend(check_external(&tree, modules)?);
    }
    let verdict = tree::report("deps", &mut findings);
    println!("deps: {} modules checked", modules.len());
    Ok(verdict)
}

/// The libraries that no build of everything has, each with why: whoever needs one asks for it by its name, and a landing builds and checks it when the change reaches it.
const APART: &[(&str, &str)] = &[
    (
        "NodeProgram",
        "what runs Node needs it and nothing else, and it has as much to build as all of `Node` below it",
    ),
    ("NodeHost", "it is V8 for Node's own C++, so it needs all of `NodeProgram`"),
];

/// Whether a build of everything leaves a library out (spec 003 FR17).
pub fn is_apart(library: &str) -> bool {
    APART.iter().any(|(own, _)| *own == library)
}

/// The libraries that a build of everything leaves out.
pub fn apart() -> impl Iterator<Item = &'static str> {
    APART.iter().map(|(library, _)| *library)
}

/// The libraries of the layout.
pub fn libraries() -> impl Iterator<Item = &'static str> {
    GRAPH.iter().map(|(library, _)| *library)
}

/// Whether the layout has a library of this name.
pub fn is_library(name: &str) -> bool {
    libraries().any(|library| library == name)
}

/// Modules that are there for a comparison alone, and who may import them beside tests. Node does what the standards say, and has nothing of what the pinned one does otherwise (spec 021 DEC-12, spec 069 DEC-15).
const COMPARED: &[(&str, &[&str])] = &[("Net.Profile.Node", &["Net.Run.Connections"])];

/// The structures with what a stack does against a text (spec 069 DEC-15). Each extends another one with what the texts leave open, which is for everybody.
const AGAINST_A_TEXT: [&str; 2] = ["Departures", "Served"];

/// Where the library has them.
const OF_THE_STACKS: &str = "Net.Http.";

/// What the library has of them, as it stands there.
#[derive(Default)]
struct Switches<'a> {
    /// The fields that only these structures have.
    fields: BTreeSet<String>,
    /// The modules that have the structures.
    homes: Vec<&'a str>,
    /// The structures that have one of them, `Parser`, and in which field, `departs`.
    holders: BTreeSet<String>,
    places: BTreeSet<String>,
}

fn switches(modules: &[Module]) -> Switches<'_> {
    let mut found = Switches::default();
    for module in modules.iter().filter(|module| module.name.starts_with(OF_THE_STACKS)) {
        // The structure that a line is in.
        let mut inside = String::new();
        for line in lean::split(&module.text).code.lines() {
            if let Some(rest) = line.strip_prefix("structure ") {
                inside = rest.split_whitespace().next().unwrap_or_default().to_string();
                if AGAINST_A_TEXT.contains(&inside.as_str()) {
                    found.homes.push(&module.name);
                }
            } else if !line.starts_with(' ') && !line.is_empty() {
                inside.clear();
            } else if !inside.is_empty()
                && let Some(field) = line.strip_prefix("  ").filter(|rest| !rest.starts_with(' '))
                && let Some((names, kind)) = field.split_once(" : ")
            {
                let names = names.split_whitespace().map(str::to_string);
                let kind = kind.split_whitespace().next().unwrap_or_default();
                if AGAINST_A_TEXT.contains(&inside.as_str()) {
                    found.fields.extend(names);
                } else if AGAINST_A_TEXT.contains(&kind.rsplit('.').next().unwrap_or_default()) {
                    found.holders.insert(inside.clone());
                    found.places.extend(names);
                }
            }
        }
    }
    found
}

/// What goes against a text is switched on by a profile, by the comparison with that stack and by the tests, and by nobody else, one by one either: no other module that can reach these
/// structures names them or a field that only they have, and the library itself, which goes by them, sets none. Nor is one made without the names of its fields, by their places alone:
/// what has one gets it as `{ … }`, and is itself never made with `.mk` or `⟨…⟩`. Without the types of Lean that is seen only where the name stands beside it.
fn check_switches(modules: &[Module]) -> Vec<Finding> {
    let Switches { fields, homes, holders, places } = switches(modules);
    let reached = modules::reached(modules, &homes);
    let is_of_a_name = |c: char| c.is_alphanumeric() || "_'?!".contains(c);
    let mut findings = Vec::new();
    for module in modules.iter().filter(|module| reached.contains(module.name.as_str())) {
        let name = module.name.as_str();
        if name.starts_with("Net.Profile.")
            || is_test(name)
            || COMPARED.iter().any(|(_, by)| by.contains(&name))
        {
            continue;
        }
        let is_own = name.starts_with(OF_THE_STACKS);
        let code = lean::split(&module.text).code;
        // The word before this one, when nothing but a point is between them.
        let (mut at, mut last) = (0, "");
        while let Some(start) = code[at..].find(is_of_a_name).map(|n| at + n) {
            let before = if &code[at..start] == "." { last } else { "" };
            let end = code[start..].find(|c| !is_of_a_name(c)).map_or(code.len(), |n| start + n);
            let word = &code[start..end];
            (at, last) = (end, word);
            // What it is set to.
            let value = code[end..].trim_start().strip_prefix(":=").map(str::trim_start);
            let is_named = fields.contains(word) || AGAINST_A_TEXT.contains(&word);
            let is_by_place = word == "mk" && holders.contains(before)
                || holders.contains(word) && value.is_some_and(|own| own.starts_with('⟨'))
                || places.contains(word) && value.is_some_and(|own| !own.starts_with('{'));
            if if is_own { fields.contains(word) && value.is_some() } else { is_named || is_by_place } {
                let what = if is_named { "names" } else { "sets without the names of its fields" };
                let message = format!(
                    "{what} `{word}`, with which a stack goes against a text: that is for the profiles, the comparison and the tests (spec 069 DEC-15)"
                );
                findings.push(Finding::new(&module.path, code[..start].matches('\n').count() + 1, message));
            }
        }
    }
    findings
}

/// Every library a library may import.
fn allowed(library: &str) -> BTreeSet<&'static str> {
    let mut found = BTreeSet::new();
    for (name, named) in GRAPH {
        if *name == library {
            for below in *named {
                found.insert(*below);
                found.extend(allowed(below));
            }
        }
    }
    found
}

/// The import rules on every module.
fn check_imports(modules: &[Module]) -> Vec<Finding> {
    let mut findings = Vec::new();
    // Every beginning of a module's name is a directory's.
    let beginnings =
        |name: &str| name.match_indices('.').map(|(end, _)| name[..end].to_string()).collect::<Vec<_>>();
    let directories: BTreeSet<String> = modules.iter().flat_map(|module| beginnings(&module.name)).collect();
    for module in modules {
        let (path, library) = (&module.path, module.library());
        if directories.contains(&module.name) && module.name != library {
            let message = "has the name of a directory with modules, and `leanchecker` would replay them all with it (spec 003 FR2)";
            findings.push(Finding::new(path, 0, message));
        }
        if module.name == library {
            findings.push(Finding::new(path, 0, "a module is in the directory of its library"));
            continue;
        }
        if !GRAPH.iter().any(|(name, _)| *name == library) {
            let message = format!("`{library}` is not a library of the layout (spec 003 FR1)");
            findings.push(Finding::new(path, 0, message));
            continue;
        }
        let place = format!("{}/{library}/", layout::source_directory(library));
        if !path.starts_with(&place) {
            findings.push(Finding::new(path, 0, format!("{library} is in {place} (spec 060 FR1)")));
        }
        let mut allowed = allowed(library);
        if is_runner(&module.name) {
            allowed.insert(PROTOCOL);
        }
        for import in lean::header(&module.text).imports {
            let root = import.module.split('.').next().unwrap_or_default();
            if is_runner(&import.module) && !(is_runner(&module.name) && root == library) {
                let message = format!("{} is part of a runner, which only the runner imports", import.module);
                findings.push(Finding::new(path, import.line, message));
            }
            // A program that answers a suite can have what the suite asks: that is a test of its library, which no library may use.
            let answers = is_of_a_program(&module.name) && root == library && axioms::is_program(module);
            if is_test(&import.module) && !is_test(&module.name) && !answers {
                let message = format!(
                    "{} holds others to something, and only tests import it (spec 003 FR2)",
                    import.module
                );
                findings.push(Finding::new(path, import.line, message));
            }
            let compared = COMPARED.iter().find(|(own, _)| *own == import.module);
            if let Some((own, by)) = compared
                && !is_test(&module.name)
                && !by.contains(&module.name.as_str())
            {
                let message = format!(
                    "{own} is there for a comparison alone, and only {} and tests import it (spec 069 DEC-15)",
                    by.join(", ")
                );
                findings.push(Finding::new(path, import.line, message));
            }
            if root != library && !allowed.contains(root) && !CORE.contains(&root) {
                let named: Vec<&str> = allowed.iter().copied().collect();
                let may = if named.is_empty() { "no other library".to_string() } else { named.join(", ") };
                let message = format!("{library} may not import {}: it may import {may}", import.module);
                findings.push(Finding::new(path, import.line, message));
            }
        }
    }
    findings
}

/// A module of ours that is imported is there. A landing builds what a change reaches, and nothing says that it reaches a module when what that
/// imports is gone with the generator that wrote it.
fn check_there(modules: &[Module]) -> Vec<Finding> {
    let there: BTreeSet<&str> = modules.iter().map(|module| module.name.as_str()).collect();
    let mut findings = Vec::new();
    for module in modules {
        for import in lean::header(&module.text).imports {
            let root = import.module.split('.').next().unwrap_or_default();
            if is_library(root) && !there.contains(import.module.as_str()) {
                let message = format!("imports {}, which is not there", import.module);
                findings.push(Finding::new(&module.path, import.line, message));
            }
        }
    }
    findings
}

/// Every library of the layout that has begun is declared, and built whole: a module that no library builds would
/// never be checked. `by_hand` are those made from a text that nobody can fetch: whoever builds everything goes without them.
fn check_lakefile(tree: &Tree, by_hand: &BTreeSet<String>) -> Result<Vec<Finding>> {
    let path = "lakefile.toml";
    let lakefile = parse_lakefile(tree)?;
    let mut findings = Vec::new();
    let mut libraries: BTreeMap<&str, (Vec<&str>, &str)> = BTreeMap::new();
    for library in lakefile.get("lean_lib").and_then(toml::Value::as_array).into_iter().flatten() {
        let text = |key: &str| library.get(key).and_then(toml::Value::as_str).unwrap_or_default();
        let globs = library.get("globs").and_then(toml::Value::as_array).into_iter().flatten();
        let globs = globs.filter_map(toml::Value::as_str).collect();
        libraries.insert(text("name"), (globs, text("srcDir")));
    }
    let defaults = default_targets(&lakefile);
    for (library, _) in GRAPH {
        let directory = layout::source_directory(library);
        let has_begun = tree.under(&format!("{directory}/{library}/"), "").next().is_some();
        let Some((globs, source)) = libraries.get(library) else {
            if has_begun {
                findings.push(Finding::new(path, 0, format!("does not declare the library {library}")));
            }
            continue;
        };
        if *globs != [format!("{library}.+")] {
            let message = format!("{library} is built whole: `globs = [\"{library}.+\"]`");
            findings.push(Finding::new(path, 0, message));
        }
        if *source != directory {
            let message = format!("{library} has its modules in `srcDir = \"{directory}\"`");
            findings.push(Finding::new(path, 0, message));
        }
        let is_default = defaults.iter().any(|name| name == library);
        if let Some((_, why)) = APART.iter().find(|(own, _)| own == library) {
            if is_default {
                let message = format!("`defaultTargets` has {library}, which is built by its name: {why}");
                findings.push(Finding::new(path, 0, message));
            }
            continue;
        }
        match (is_default, by_hand.contains(*library)) {
            (false, false) => {
                findings.push(Finding::new(path, 0, format!("`defaultTargets` leaves out {library}")))
            }
            (true, true) => {
                let message = format!(
                    "`defaultTargets` has {library}, which is made from a text that nobody can fetch (`by-hand`, spec 003 FR7), or imports what is"
                );
                findings.push(Finding::new(path, 0, message));
            }
            _ => {}
        }
    }
    Ok(findings)
}

/// What `lake build` builds when it is told no name: every library that there is, which `check` holds it to.
pub fn default_targets(lakefile: &toml::Table) -> Vec<String> {
    let targets = lakefile.get("defaultTargets").and_then(toml::Value::as_array);
    targets.into_iter().flatten().filter_map(toml::Value::as_str).map(str::to_string).collect()
}

fn parse_lakefile(tree: &Tree) -> Result<toml::Table> {
    let text = tree.files.get("lakefile.toml").context("no lakefile.toml")?;
    text.parse().context("reading lakefile.toml")
}

/// Nothing but what ships with Lean (spec 003 FR4).
fn check_external(tree: &Tree, modules: &[Module]) -> Result<Vec<Finding>> {
    let mut findings = Vec::new();
    if parse_lakefile(tree)?.contains_key("require") {
        findings.push(Finding::new("lakefile.toml", 0, "requires a package: there are none"));
    }
    let manifest = tree.files.get("lake-manifest.json").context("no lake-manifest.json")?;
    let manifest: serde_json::Value = serde_json::from_str(manifest).context("reading lake-manifest.json")?;
    let packages = manifest.get("packages").and_then(serde_json::Value::as_array);
    match packages.context("lake-manifest.json has no `packages`")?.len() {
        0 => {}
        n => findings.push(Finding::new(
            "lake-manifest.json",
            0,
            format!("lists {n} packages: there are none"),
        )),
    }
    for module in modules {
        let (path, library) = (&module.path, module.library());
        let is_meta = module.name.split('.').rev().skip(1).any(|part| META.contains(&part));
        let header = lean::header(&module.text);
        if header.prelude {
            let message = "is a `prelude`: without Lean's own library a module can give its names another meaning (spec 003 FR4)";
            findings.push(Finding::new(path, 0, message));
        }
        for import in header.imports {
            let root = import.module.split('.').next().unwrap_or_default();
            if root == "Lean" && !is_meta {
                let message = format!(
                    "imports {}: only modules under a `Meta/` or `Tactic/` directory may import Lean",
                    import.module
                );
                findings.push(Finding::new(path, import.line, message));
            } else if root != library && !CORE.contains(&root) && !GRAPH.iter().any(|(name, _)| *name == root)
            {
                let message = format!("imports {}, which is not part of Lean's own library", import.module);
                findings.push(Finding::new(path, import.line, message));
            }
        }
    }
    Ok(findings)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn findings(path: &str, text: &str) -> Vec<String> {
        check_imports(&[Module::new(path, text)]).iter().map(Finding::to_string).collect()
    }

    /// spec 003 FR2: the graph is the one the spec lists, library by library.
    #[test]
    fn the_graph_is_the_specs() {
        let standalone = "Codecs Compression Crypto Fonts Images Net Raster Shaders Unicode Wasm";
        let engine = "Ecma EcmaEngine EcmaParse Unicode";
        let environment = format!("{standalone} {engine} Protocol Host Intl");
        let closure = format!("{environment} Web Node Compiled");
        let models = format!("{closure} Closure Fast");
        for (library, may) in [
            ("Unicode", ""),
            ("Compression", ""),
            ("Crypto", ""),
            ("Raster", ""),
            ("Wasm", ""),
            ("Atomics", ""),
            ("IsoC", "Unicode Atomics"),
            ("IsoCpp", "Unicode Atomics IsoC"),
            ("Fonts", "Unicode Compression Raster"),
            ("Codecs", "Raster Compression Crypto"),
            ("Images", "Compression Raster Codecs Crypto"),
            ("Mp4", "Raster Codecs Compression Crypto"),
            ("Heif", "Images Mp4 Compression Raster Codecs Crypto"),
            ("JpegXl", "Images Heif Mp4 Compression Raster Codecs Crypto"),
            ("Shaders", "Raster"),
            ("Net", "Compression Crypto"),
            ("Pdf", "Unicode Compression Crypto Fonts Raster Images Codecs"),
            ("Rust", "Unicode"),
            ("Protocol", ""),
            ("Ecma", ""),
            ("EcmaEngine", "Ecma Unicode"),
            ("EcmaParse", "Ecma EcmaEngine Unicode"),
            ("Host", &format!("{engine} Protocol")),
            ("Intl", &format!("{engine} Protocol Host")),
            ("Web", &environment),
            ("Node", &environment),
            ("NodeProgram", &format!("{environment} Node")),
            ("NodeHost", &format!("{environment} Node NodeProgram Web")),
            ("Compiled", &format!("{environment} Web Node")),
            ("Fast", "Ecma EcmaEngine Unicode"),
            ("Closure", &closure),
            ("Models", &models),
            ("Check", &format!("{models} Models")),
            ("Logic", &format!("{models} Models Check")),
            ("Effects", &format!("{models} Models Check Logic")),
            ("React", &format!("{models} Models Check Logic Effects")),
            ("Run", &format!("{models} Models Check Logic Effects React")),
        ] {
            assert_eq!(allowed(library), may.split_whitespace().collect(), "for {library}");
        }
        assert_eq!(GRAPH.len(), 37);
        // What no build of everything has is imported by nothing that such a build has.
        for library in libraries().filter(|library| !is_apart(library)) {
            assert!(!allowed(library).iter().any(|below| is_apart(below)), "{library}");
        }
        assert!(apart().all(is_library));
    }

    /// spec 003 FR2, spec 060 FR9: what a sub-project may import is what the spec's list says, read from the spec: "`Fonts`:
    /// `Unicode`, `Compression`, `Raster`."
    #[test]
    fn sub_projects_import_what_the_spec_lists() {
        let path = Repo::find().unwrap().path("specs/003-repository-and-tooling/spec.md");
        let spec = std::fs::read_to_string(path).unwrap();
        let start = "  - The standalone sub-projects (spec 060): ";
        let line = spec.lines().find_map(|line| line.strip_prefix(start)).unwrap();
        let names = |text: &str| -> BTreeSet<String> {
            text.split('`').skip(1).step_by(2).map(str::to_string).collect()
        };
        let mut listed = BTreeMap::new();
        for sentence in line.split(". ") {
            // The libraries before the colon, and what each of them may import.
            let Some((libraries, may)) = sentence.split_once(": ") else { continue };
            let may = if may.starts_with("none") { BTreeSet::new() } else { names(may) };
            listed.extend(names(libraries).into_iter().map(|library| (library, may.clone())));
        }
        let standalone = GRAPH
            .iter()
            .filter(|(library, _)| *library != PROTOCOL && layout::source_directory(library) != "lean");
        let graph: BTreeMap<String, BTreeSet<String>> = standalone
            .map(|(library, may)| (library.to_string(), may.iter().map(|name| name.to_string()).collect()))
            .collect();
        assert_eq!(listed, graph);
        assert_eq!(listed.len(), layout::SUB_PROJECTS.iter().map(|(_, own)| own.len()).sum::<usize>());
    }

    /// spec 003 FR2, spec 005 FR3: no module has the name of a directory: `leanchecker` takes a name for the beginning of
    /// names, and would hold all the modules in it in memory at once.
    #[test]
    fn modules_are_no_directories() {
        let modules = |paths: &[&str]| paths.iter().map(|path| Module::new(path, "")).collect::<Vec<_>>();
        let found = check_imports(&modules(&["lean/Ecma/A.lean", "lean/Ecma/A/B.lean", "lean/Ecma/AB.lean"]));
        assert_eq!(
            found.iter().map(|finding| finding.path.as_str()).collect::<Vec<_>>(),
            ["lean/Ecma/A.lean"]
        );
        assert!(found[0].message.contains("name of a directory"), "{found:?}");
        assert!(check_imports(&modules(&["lean/Ecma/A/Run.lean", "lean/Ecma/A/B.lean"])).is_empty());
    }

    /// spec 003 FR2: what a test module says costs only who asks for it: the tests, and the program that answers a suite from it.
    #[test]
    fn tests_are_imported_by_nobody() {
        let with = |path: &str, import: &str, more: &str| {
            let found = check_imports(&[Module::new(path, &format!("import {import}\n{more}"))]);
            found.iter().any(|finding| finding.message.contains("only tests import it"))
        };
        let refused = |path: &str, import: &str| with(path, import, "");
        assert!(refused("lean/Ecma/A.lean", "Ecma.BTest") && refused("lean/Ecma/A.lean", "Ecma.Test"));
        assert!(!refused("lean/Ecma/ATest.lean", "Ecma.Test"));
        assert!(!refused("lean/Run/A.lean", "Host.Test.Program"));
        let main = "def main : IO Unit := pure ()\n";
        assert!(refused("lean/Run/A.lean", "Run.BTest") && !with("lean/Run/A.lean", "Run.BTest", main));
        assert!(with("lean/Run/A.lean", "Ecma.BTest", main) && with("lean/Ecma/A.lean", "Ecma.BTest", main));
    }

    /// spec 069 FR22, spec 021 FR25: nothing goes through what the pinned Node does otherwise than a standard but the comparison with it, which is one module of the runner, and the tests; and both are there.
    #[test]
    fn what_node_does_is_for_the_comparison_alone() {
        let refused = |path: &str| {
            let found = check_imports(&[Module::new(path, "import Net.Profile.Node\n")]);
            found.iter().any(|finding| finding.message.contains("for a comparison alone"))
        };
        let library = "subprojects/net/lean/Net";
        assert!(
            refused(&format!("{library}/Http/Http1.lean")) && refused(&format!("{library}/Run/Main.lean"))
        );
        assert!(refused("lean/Node/Http.lean"));
        assert!(
            !refused(&format!("{library}/Run/Connections.lean"))
                && !refused(&format!("{library}/Test/Http1.lean"))
        );
        let repo = Repo::find().unwrap();
        for (own, by) in COMPARED {
            for module in [own].into_iter().chain(*by) {
                let path = format!("subprojects/net/lean/{}.lean", module.replace('.', "/"));
                assert!(repo.path(&path).is_file(), "{path}");
            }
        }
    }

    /// spec 069 FR22, spec 021 FR25: nobody but a profile, the comparison and the tests can switch on what goes against a text, one by one either, however it is written; what the
    /// texts leave open is for everybody. The fields are read from the structures, so that a new one counts at once.
    #[test]
    fn nobody_switches_on_what_goes_against_a_text() {
        let home = "structure Leeway where\n  takesOtherNames : Bool := false\n\n/-- Of `takesTe`. -/\nstructure Departures extends Leeway where\n  \
             /-- One. -/\n  takesTe : Bool := false\n  takesBoth dropsBoth : Option Nat :=\n    none\nderiving Repr\n\nstructure Parser where\n  departs : Departures := {}\n";
        let found = |path: &str, line: &str| {
            let modules = [
                Module::new("subprojects/net/lean/Net/Http/Home.lean", home),
                Module::new("lean/Node/Between.lean", "import Net.Http.Home\n"),
                Module::new(path, &format!("import Node.Between\n{line}\n")),
            ];
            check_switches(&modules).len()
        };
        let node = "lean/Node/Http.lean";
        for line in [
            "  let own : Http1.Parser := { isServer := true, departs := { takesTe := true } }",
            "  departs := {\n    takesTe := true }",
            "  departs := { toLeeway := {}, takesTe := true }",
            "  { own with departs.takesTe := true }",
            "  { own with departs.dropsBoth := some 1 }",
            "def own : Net.Http1.Departures := {}",
            "def own := Http1.Departures.lenient",
            "  { own with departs := .mk {} true none none }",
            "  { own with departs :=\n      ⟨{}, true, none, none⟩ }",
            "def own := Http1.Parser.mk ⟨{}, true, none, none⟩",
            "def own : Http1.Parser := ⟨⟨{}, true, none, none⟩⟩",
        ] {
            assert_eq!(found(node, line), 1, "{line}");
            assert_eq!(found("subprojects/net/lean/Net/Run/Main.lean", line), 1, "{line}");
            for path in ["Profile/Chromium.lean", "Run/Connections.lean", "Test/Http1.lean"] {
                assert_eq!(found(&format!("subprojects/net/lean/Net/{path}"), line), 0, "{path}: {line}");
            }
        }
        for line in [
            "{ isServer, departs := { toLeeway := { takesOtherNames := true } } }",
            "-- `takesTe` is for the profiles\ndef own := \"takesTe\"",
            "def takesTea := dropsBoths",
            "def own : Http1.Parser := { departs := {} }\ndef other := Offer.mk 1\ndef third : Pair := ⟨own.departs, 2⟩",
        ] {
            assert_eq!(found(node, line), 0, "{line}");
        }
        // The library goes by them, and sets none.
        let library = "subprojects/net/lean/Net/Http/Http1.lean";
        assert_eq!(found(library, "def isGood (departs : Departures) := !departs.takesTe"), 0);
        assert_eq!(found(library, "  let own := { departs with takesTe := true }"), 1);
        // Another library can have such a name.
        assert!(
            check_switches(&[Module::new(node, "import Node.Buffer\ndef Served := takesTe\n")]).is_empty()
        );
        // And the structures are where they are read from.
        let repo = Repo::find().unwrap();
        let there = modules::load(&repo).unwrap();
        let Switches { fields, homes, holders, places } = switches(&there);
        assert_eq!(homes, ["Net.Http.Departures", "Net.Http.Http1Messages", "Net.Http.Http2Departures"]);
        assert_eq!(holders.into_iter().collect::<Vec<_>>(), ["Connection", "Parser", "Stack"]);
        assert_eq!(places.into_iter().collect::<Vec<_>>(), ["departs", "served"]);
        assert!(
            ["onlyVersions", "takesAnyHost", "takesTe"].iter().all(|own| fields.contains(*own)),
            "{fields:?}"
        );
        assert!(["mostHead", "needsHost"].iter().all(|own| !fields.contains(*own)), "{fields:?}");
    }

    /// spec 003 FR2, spec 060 FR2: no library imports one above it: the machine names neither a concrete model
    /// nor the host interface.
    #[test]
    fn imports_outside_the_graph_are_refused() {
        for (path, import) in [
            ("lean/Ecma/Machine/Step.lean", "Host.Hooks"),
            ("lean/Ecma/Machine/Step.lean", "EcmaEngine.Ops"),
            ("lean/Compiled/Call.lean", "Fast.Shape"),
            ("lean/Check/Search.lean", "Logic.Shapes"),
            ("lean/Web/Dom.lean", "Node.Fs"),
            ("subprojects/raster/lean/Raster/Path.lean", "Ecma.Model"),
            ("subprojects/net/lean/Net/Http.lean", "Web.Fetch"),
            ("subprojects/images/lean/Images/Png.lean", "Fonts.Glyph"),
            ("subprojects/crypto/lean/Crypto/Sha2.lean", "Protocol.Json"),
            ("subprojects/crypto/lean/Crypto/Sha2.lean", "Crypto.Run.Main"),
            ("subprojects/net/lean/Net/Run/Main.lean", "Crypto.Run.Main"),
            ("lean/Logic/Rules.lean", "Mathlib.Logic.Basic"),
        ] {
            let found = findings(path, &format!("import Init.Data.List\nimport {import}\n"));
            assert_eq!(found.len(), 1, "{path} imports {import}: {found:?}");
            assert!(found[0].starts_with(&format!("{path}:2: ")), "{found:?}");
        }
        for (path, import) in [
            ("lean/Ecma/Machine/Step.lean", "Ecma.Model"),
            ("lean/Ecma/Machine/Step.lean", "Std.Data.HashMap"),
            ("lean/Web/Dom.lean", "Ecma.Model"),
            ("lean/Web/Graphics/Canvas.lean", "Raster.Path"),
            ("subprojects/images/lean/Images/Png.lean", "Compression.Deflate"),
            ("subprojects/crypto/lean/Crypto/Run/Main.lean", "Protocol.Batch"),
            ("subprojects/crypto/lean/Crypto/Run/Main.lean", "Crypto.Run.Hex"),
            ("lean/Run/Test262.lean", "Host.Test.Host"),
        ] {
            assert_eq!(findings(path, &format!("import {import}\n")), Vec::<String>::new());
        }
    }

    /// spec 003 FR2, spec 004 FR10: what a module imports is there, also when a generator that wrote it is gone; what ships with Lean is not
    /// looked for.
    #[test]
    fn imports_of_what_is_gone_are_refused() {
        let of = |paths: &[&str]| {
            let text = "import Std.Data.HashMap\nimport Compression.Gen.Dictionary\n";
            let mut modules = vec![Module::new("subprojects/compression/lean/Compression/Brotli.lean", text)];
            modules.extend(paths.iter().map(|path| Module::new(path, "import Lean\n")));
            check_there(&modules).iter().map(Finding::to_string).collect::<Vec<_>>()
        };
        let expected = "subprojects/compression/lean/Compression/Brotli.lean:2: imports Compression.Gen.Dictionary, which is not there";
        assert_eq!(of(&[]), [expected]);
        assert_eq!(of(&["subprojects/compression/lean/Compression/Gen/Dictionary.lean"]), [""; 0]);
    }

    /// spec 003 FR1, FR17, spec 060 FR1: a module belongs to a library of the layout, or nothing would build it.
    #[test]
    fn modules_outside_the_layout_are_refused() {
        assert_eq!(findings("lean/Ecma.lean", "").len(), 1);
        assert_eq!(findings("lean/Extra/A.lean", "").len(), 1);
        assert_eq!(findings("lean/Raster/A.lean", "").len(), 1);
        assert_eq!(findings("subprojects/fonts/lean/Ecma/A.lean", "").len(), 1);
        let lakefile = "defaultTargets = [\"Ecma\", \"Raster\"]\n\
            [[lean_lib]]\nname = \"Ecma\"\nsrcDir = \"lean\"\nglobs = [\"Ecma\"]\n\
            [[lean_lib]]\nname = \"Raster\"\nsrcDir = \"lean\"\nglobs = [\"Raster.+\"]\n\
            [[lean_lib]]\nname = \"Run\"\nsrcDir = \"lean\"\nglobs = [\"Run.+\"]\n";
        let tree =
            Tree::of(&[("lakefile.toml", lakefile), ("lean/Ecma/A.lean", ""), ("lean/Host/README.md", "")]);
        let found = check_lakefile(&tree, &BTreeSet::new()).unwrap();
        let has = |message: &str| found.iter().any(|f| f.message.starts_with(message));
        assert!(has("Ecma is built whole") && has("does not declare the library Host"), "{found:?}");
        assert!(has("`defaultTargets` leaves out Run"), "{found:?}");
        assert_eq!(found.iter().filter(|f| f.message.ends_with(" Ecma")).count(), 0, "{found:?}");
        assert!(has("Raster has its modules in `srcDir = \"subprojects/raster/lean\"`"), "{found:?}");
        // One without files does not have to be there.
        assert!(!has("does not declare the library Fonts"), "{found:?}");
        // What is made from a text that nobody can fetch is in no build of everything.
        let found = check_lakefile(&tree, &["Ecma", "Run"].map(str::to_string).into()).unwrap();
        let has = |message: &str| found.iter().any(|f| f.message.starts_with(message));
        assert!(has("`defaultTargets` has Ecma") && !has("`defaultTargets` leaves out Run"), "{found:?}");
        // One that is built by its name only has to be left out, and is built whole when somebody asks for it.
        let with = |defaults: &str, globs: &str| {
            let lakefile = format!(
                "defaultTargets = [{defaults}]\n[[lean_lib]]\nname = \"NodeProgram\"\nsrcDir = \"lean\"\nglobs = [\"{globs}\"]\n"
            );
            let tree = Tree::of(&[("lakefile.toml", &lakefile), ("lean/NodeProgram/Gen/A.lean", "")]);
            let found = check_lakefile(&tree, &BTreeSet::new()).unwrap();
            found.into_iter().map(|finding| finding.message).collect::<Vec<_>>()
        };
        assert_eq!(with("", "NodeProgram.+"), [""; 0]);
        let found = with("\"NodeProgram\"", "NodeProgram.Gen.All");
        assert!(
            found[0].starts_with("NodeProgram is built whole")
                && found[1].starts_with("`defaultTargets` has NodeProgram, which is built by its name: "),
            "{found:?}"
        );
    }

    /// spec 003 FR4: no package, nothing from outside Lean's library, `Lean` only for tactics and
    /// code generation.
    #[test]
    fn external_code_is_refused() {
        let check = |lakefile: &str, manifest: &str, path: &str, text: &str| -> usize {
            let tree = Tree::of(&[("lakefile.toml", lakefile), ("lake-manifest.json", manifest)]);
            check_external(&tree, &[Module::new(path, text)]).unwrap().len()
        };
        let none = "{\"packages\": []}";
        assert_eq!(check("", none, "lean/Logic/Tactic/Step.lean", "import Lean.Elab\nimport Std.Do\n"), 0);
        assert_eq!(check("", none, "lean/Ecma/Meta/Gen.lean", "import Lean\nimport Ecma.Model\n"), 0);
        assert_eq!(check("[[require]]\nname = \"batteries\"\n", none, "a", ""), 1);
        assert_eq!(check("", "{\"packages\": [{\"name\": \"mathlib\"}]}", "a", ""), 1);
        assert_eq!(check("", none, "lean/Ecma/Meta.lean", "import Lean.Elab\n"), 1);
        assert_eq!(check("", none, "lean/Ecma/Model.lean", "import Batteries.Data.List\n"), 1);
        assert_eq!(check("", none, "lean/Ecma/Model.lean", "prelude\nimport Init.Core\n"), 1);
        assert_eq!(check("", none, "lean/Ecma/Model.lean", "/-! no\nprelude -/\nimport Init.Core\n"), 0);
    }
}
