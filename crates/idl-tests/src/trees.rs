//! The suite `trees` (`tests/trees/README.md`): the tree construction tests of web-platform-tests, `html/syntax/parsing/resources/*.dat`, in the format of html5lib-tests. A case is `template/45`, the 45th of
//! `template.dat`. What it gives the parser is parsed as WPT's own page for it does: a document, and a fragment by `innerHTML` of its context element, and the tree is written as the file has it.
//!
//! A document is parsed by `DOMParser`, where scripting is disabled, as it is in the window of this suite: a case that asks for scripts (`#script-on`) waits for a page that loads documents, and is on the list of
//! what is skipped.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Status, Suite, Verdict, excerpt};
use serde_json::{Value, json};

/// Where the files are in WPT, and the script that parses and writes a tree, from the project's `tests/`.
const FILES: &str = "html/syntax/parsing/resources";
const SCRIPT: &str = "trees/tree.js";

pub struct Trees;

/// A case of a file: what is parsed, where, and the tree that comes of it.
#[derive(Debug, Default, PartialEq)]
struct Tree {
    data: String,
    document: String,
    /// The context element of a fragment: `div`, or `svg path`.
    fragment: Option<String>,
    /// Whether scripting is enabled: both, where the case says nothing.
    scripting: Option<bool>,
}

/// The sections of a case.
const SECTIONS: [&str; 8] = [
    "description",
    "data",
    "errors",
    "new-errors",
    "document",
    "document-fragment",
    "script-on",
    "script-off",
];

/// The cases of a file. Each section has a line `#name` before it. `#data` begins a case, or a `#description` in front of it.
fn read(text: &str) -> Result<Vec<Tree>> {
    let mut all: Vec<BTreeMap<&str, String>> = Vec::new();
    let mut section: Option<&str> = None;
    for line in text.strip_suffix('\n').unwrap_or(text).split('\n') {
        match line.strip_prefix('#').filter(|name| SECTIONS.contains(name)) {
            Some(name) if name == "description" || name == "data" && section != Some("description") => {
                all.push(BTreeMap::from([(name, String::new())]));
                section = Some(name);
            }
            Some(name) => {
                all.last_mut().context("a file begins with `#data`")?.insert(name, String::new());
                section = Some(name);
            }
            None => {
                let (Some(case), Some(section)) = (all.last_mut(), section) else {
                    bail!("a line before `#data`: {line}")
                };
                let own = case.entry(section).or_default();
                own.push_str(line);
                own.push('\n');
            }
        }
    }
    let one = |case: BTreeMap<&str, String>| -> Result<Tree> {
        // The end of a section's last line is none of its own, and an empty line stands between two cases.
        let of = |name: &str| case.get(name).map(|own| own.strip_suffix('\n').unwrap_or(own).to_string());
        let scripting = match (case.contains_key("script-on"), case.contains_key("script-off")) {
            (false, false) => None,
            (on, _) => Some(on),
        };
        let document = of("document").context("a case without `#document`")?;
        let document = document.strip_suffix('\n').unwrap_or(&document).to_string();
        Ok(Tree {
            data: of("data").unwrap_or_default(),
            document,
            fragment: of("document-fragment"),
            scripting,
        })
    };
    all.into_iter()
        .enumerate()
        .map(|(at, case)| one(case).with_context(|| format!("case {}", at + 1)))
        .collect()
}

/// The expression that parses a case: `treeOf` of the script.
fn expression(tree: &Tree) -> String {
    format!(
        "treeOf({}, {}, {})",
        json!(tree.data),
        json!(tree.fragment),
        json!(tree.scripting != Some(false))
    )
}

/// The cases of a directory of `.dat` files.
fn of_files(directory: &Path, script: &str) -> Result<Vec<Case>> {
    let mut paths: Vec<_> = std::fs::read_dir(directory)
        .with_context(|| format!("reading {}", directory.display()))?
        .map(|entry| Ok(entry?.path()))
        .collect::<Result<Vec<_>>>()?;
    paths.retain(|path| path.extension().is_some_and(|ending| ending == "dat"));
    paths.sort();
    ensure!(!paths.is_empty(), "{} has no file `….dat`", directory.display());
    let mut all = Vec::new();
    for path in paths {
        let name = path.file_stem().and_then(|name| name.to_str()).context("a name that is not UTF-8")?;
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let trees = read(&text).with_context(|| format!("in {}", path.display()))?;
        for (at, tree) in trees.iter().enumerate() {
            // A document with scripts is one that a window shows.
            let waits = tree.scripting == Some(true) && tree.fragment.is_none();
            let request =
                json!({ "global": "Window", "script": script, "expression": expression(tree), "name": null });
            all.push(Case {
                id: format!("{name}/{}", at + 1),
                request,
                expected: json!({ "tree": tree.document, "waits": waits }),
            });
        }
    }
    Ok(all)
}

impl Suite for Trees {
    fn name(&self) -> &str {
        "trees"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let script = inputs.own().join(SCRIPT);
        of_files(&inputs.directory("wpt")?.join(FILES), script.to_str().context("a path that is not UTF-8")?)
    }

    /// The program keeps the realm of a window behind a script, which is the same for every tree.
    fn begins_with(&self, case: &Case) -> Option<String> {
        case.request["script"].as_str().map(str::to_string)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.expected["waits"] == true {
            return Verdict { status: Status::Skip, why: "a document whose scripts run".to_string() };
        }
        let Some(gives) = answer["gives"].as_str() else {
            let why = excerpt(answer["stopped"].as_str().unwrap_or("no answer that can be read"));
            return Verdict { status: Status::Crash, why };
        };
        // The script gives a String, which the program shows with its quotes.
        match serde_json::from_str::<String>(gives) {
            Ok(tree) if case.expected["tree"] == *tree => Verdict::pass(),
            Ok(tree) => Verdict::fail(excerpt(&format!("another tree: {tree}"))),
            Err(_) => Verdict { status: Status::Crash, why: excerpt(&format!("it gives {gives}")) },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TWO: &str = "#data\n<p>One\n\n#two\n#errors\n(1,3): expected\n#document\n| <html>\n|   <head>\n|   <body>\n|     <p>\n|       \"One\n\n#two\"\n\n#data\n<g>\n#errors\n#document-fragment\nsvg path\n\
        #script-off\n#document\n| <svg g>\n";

    /// spec 020 FR4: a file is read as html5lib's format has it: sections by their names, a line `#two` of the data is none of them, and one empty line ends a case.
    #[test]
    fn files_of_trees_are_read() {
        let all = read(TWO).unwrap();
        assert_eq!(all.len(), 2);
        assert_eq!(all[0].data, "<p>One\n\n#two");
        assert_eq!(all[0].document, "| <html>\n|   <head>\n|   <body>\n|     <p>\n|       \"One\n\n#two\"");
        assert_eq!((&all[0].fragment, all[0].scripting), (&None, None));
        assert_eq!(
            all[1],
            Tree {
                data: "<g>".to_string(),
                document: "| <svg g>".to_string(),
                fragment: Some("svg path".to_string()),
                scripting: Some(false)
            }
        );
        assert_eq!(expression(&all[1]), "treeOf(\"<g>\", \"svg path\", false)");
        assert!(read("| <p>\n").is_err() && read("#data\n<p>\n#errors\n").is_err());
        // What a case is about stands in front of it, and is none of it.
        let told =
            "#description\nA paragraph\n#data\n<p>\n#document\n| <p>\n\n#data\n<b>\n#document\n| <b>\n";
        let told = read(told).unwrap();
        assert_eq!(told.iter().map(|tree| &*tree.data).collect::<Vec<_>>(), ["<p>", "<b>"]);
    }

    /// spec 020 FR4, spec 004 FR4: only the same tree passes, and what the program can't say is no tree.
    #[test]
    fn a_tree_is_judged() {
        let case = |waits: bool| Case {
            id: "a/1".to_string(),
            request: Value::Null,
            expected: json!({ "tree": "| <p>", "waits": waits }),
        };
        let status = |waits: bool, answer: Value| Trees.judge(&case(waits), &answer).status;
        assert_eq!(status(false, json!({ "gives": "\"| <p>\"" })), Status::Pass);
        assert_eq!(status(false, json!({ "gives": "\"| <b>\"" })), Status::Fail);
        assert_eq!(status(false, json!({ "gives": "undefined" })), Status::Crash);
        assert_eq!(status(false, json!({ "stopped": "stuck" })), Status::Crash);
        assert_eq!(status(true, json!({ "gives": "\"| <p>\"" })), Status::Skip);
    }
}
