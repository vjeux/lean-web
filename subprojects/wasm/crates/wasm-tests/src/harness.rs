//! The suites whose cases are files of web-platform-tests' kind: `wasm/js-api` and those of the proposals for the JavaScript API. A case is a file, such as `memory/grow`. It runs in a realm where
//! `testharness.js` has run, in the version of web-platform-tests that is pinned, and it is right when the harness came to its end and every test in it passed. What is wrong names the tests that did not.
//!
//! A file says in lines `// META: script=…` which scripts come before it. They are beside it, or under `/wasm/jsapi/`, which is where web-platform-tests has this directory. Its line `// META: global=…` says in which scopes it
//! runs. It runs in the shell of `lean-web-idl`, as an engine's repository runs it in the engine's own, and a file that is not for shells runs in a window.
//!
//! The tests of modules in a graph (`wasm/esm-integration`) load what lies beside them, so each of them is the script of a page that `lean-web-page` opens, with these files behind a server.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Cause, Inputs, Status, Suite, Verdict, excerpt};
use serde_json::{Value, json};

/// The scripts before and behind `testharness.js`, from the sub-project's `tests/`, and the one behind the test.
const BEGIN: &str = "js-api/begin.js";
const END: &str = "js-api/end.js";
const LOADED: &str = "js-api/loaded.js";
const HARNESS: &str = "resources/testharness.js";

/// Where web-platform-tests has the files of `test/js-api`.
const SERVED: &str = "/wasm/jsapi/";

/// The file that `left_out` is about.
const LIMITS: &str = "limits";

/// The scopes that a file without a line about them runs in.
const SCOPES: &str = "window,dedicatedworker";

/// The ending of a test that runs in every scope.
const ENDING: &str = ".any.js";

/// The proposals that V8, SpiderMonkey and JavaScriptCore have on, each of them (spec 016 FR4): their repositories have these tests, too, and run them so.
const FEATURES: &str = "threads legacy-exceptions";

/// The most steps that one script or one task of a test may take. The longest, `js-string/constants`, makes modules with a name of 100,000 characters in JavaScript, and takes half an hour.
const STEPS: u64 = 10_000_000_000;

pub struct Harness {
    name: &'static str,
    input: &'static str,
    /// The directory of the files that are served under `SERVED`, and the part of it with the tests.
    root: &'static str,
    tests: &'static str,
    /// Another directory with tests, and what stands before their names.
    more: Option<(&'static str, &'static str)>,
}

/// The tests of the JavaScript API in the specification's repository, and those of it with the legacy instructions for exceptions.
pub const JS_API: Harness = Harness {
    name: "js-api",
    input: "wasm",
    root: "test/js-api",
    tests: "",
    more: Some(("test/legacy/exceptions/js-api", "legacy-exceptions/")),
};

/// The test of the proposal for JavaScript Promise Integration. The others of its repository are older versions of the specification's.
pub const PROMISES: Harness = Harness {
    name: "js-promise-integration",
    input: "wasm-js-promise-integration",
    root: "test/js-api",
    tests: "js-promise-integration",
    more: None,
};

/// The tests of the proposal for WebAssembly modules as ECMAScript modules. The others of its repository are older versions of the specification's.
pub struct Graphs;

const GRAPHS: &str = "wasm-esm-integration";

/// The tests in a directory and in those that are in it.
fn files(directory: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    files_with(ENDING, directory, out)
}

/// The files with an ending in a directory and in those that are in it.
fn files_with(ending: &str, directory: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() {
            files_with(ending, &path, out)?;
        } else if path.to_str().is_some_and(|name| name.ends_with(ending)) {
            out.push(path);
        }
    }
    Ok(())
}

/// What a file says of itself in its lines `// META: <key>=…`.
fn meta<'a>(text: &'a str, key: &'a str) -> impl Iterator<Item = &'a str> {
    let said = text.lines().filter_map(|line| line.strip_prefix("// META: ")?.split_once('='));
    said.filter(move |(name, _)| *name == key).map(|(_, value)| value.trim())
}

/// The global object that a file's test gets: that of the shell, if it is one for shells, or a window.
fn global(text: &str) -> Result<&'static str> {
    let scopes = meta(text, "global").next().unwrap_or(SCOPES);
    let has = |scope: &str| scopes.split(',').any(|one| one.trim() == scope);
    ensure!(has("jsshell") || has("window"), "no scope of `{scopes}` is here");
    Ok(if has("jsshell") { "ShellGlobalScope" } else { "Window" })
}

fn path_of(path: &Path) -> Result<&str> {
    path.to_str().context("a path that is not UTF-8")
}

impl Suite for Harness {
    fn name(&self) -> &str {
        self.name
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.directory(self.input)?.join(self.root);
        let harness = inputs.directory("wpt")?.join(HARNESS);
        let own = inputs.own();
        let begin = [own.join(BEGIN), harness, own.join(END)];
        let begin = begin.iter().map(|path| path_of(path)).collect::<Result<Vec<_>>>()?;
        let mut tests = Vec::new();
        let more = self
            .more
            .map(|(directory, before)| (inputs.directory(self.input).map(|own| own.join(directory)), before));
        for (directory, before) in [(Ok(root.join(self.tests)), "")].into_iter().chain(more) {
            let directory = directory?;
            let mut paths = Vec::new();
            files(&directory, &mut paths)?;
            ensure!(!paths.is_empty(), "no tests in {}", directory.display());
            paths.sort();
            for path in paths {
                let name = format!("{before}{}", path_of(path.strip_prefix(&directory)?)?);
                tests.push((name, path));
            }
        }
        let mut cases = Vec::new();
        for (name, path) in tests {
            let id = name.strip_suffix(ENDING).context("a name without its ending")?;
            if id == LIMITS {
                continue;
            }
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            ensure!(
                !text.contains("explicit_done"),
                "{name} ends its tests itself, and `{LOADED}` would do that too early"
            );
            let mut scripts = Vec::new();
            for script in meta(&text, "script") {
                let script = match (script.strip_prefix(SERVED), script.starts_with('/')) {
                    (Some(served), _) => root.join(served),
                    (None, true) => inputs.directory("wpt")?.join(&script[1..]),
                    (None, false) => path.with_file_name(script),
                };
                // One that is not there is an error of the file, which a browser only says in its log.
                if script.is_file() {
                    scripts.push(path_of(&script)?.to_string());
                }
            }
            scripts.push(path_of(&path)?.to_string());
            scripts.push(path_of(&own.join(LOADED))?.to_string());
            let global = global(&text).with_context(|| name.to_string())?;
            let request = json!({ "global": global, "features": FEATURES, "begin": begin, "scripts": scripts, "expression": "results()", "steps": STEPS });
            cases.push(Case { id: id.to_string(), request, expected: Value::Null });
        }
        Ok(cases)
    }

    fn left_out(&self, _: &Inputs) -> Result<Vec<(String, Cause)>> {
        let why = "it makes modules with up to ten million definitions in JavaScript, each in thousands of steps; what every limit does is measured in `lean/Web/Assembly/LimitsTest.lean`";
        Ok(match self.name == JS_API.name {
            true => vec![(LIMITS.to_string(), Cause::left_out(why, None))],
            false => vec![],
        })
    }

    fn judge(&self, _: &Case, answer: &Value) -> Verdict {
        verdict(answer)
    }

    fn begins_with(&self, _: &Case) -> Option<String> {
        Some(HARNESS.to_string())
    }
}

/// What an answer says of its case.
fn verdict(answer: &Value) -> Verdict {
    match judged(answer) {
        Ok(()) => Verdict::pass(),
        Err((status, why)) => Verdict { status, why: excerpt(&why) },
    }
}

impl Suite for Graphs {
    fn name(&self) -> &str {
        "esm-integration"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let directory = inputs.directory(GRAPHS)?.join("test/js-api/esm-integration");
        let own = inputs.own();
        let harness = inputs.directory("wpt")?.join(HARNESS);
        let named = [("begin.js", own.join(BEGIN)), ("testharness.js", harness), ("end.js", own.join(END))];
        let mut served = Vec::new();
        for (name, file) in &named {
            served.push(json!([name, path_of(file)?]));
        }
        let mut paths = Vec::new();
        files_with("", &directory, &mut paths)?;
        paths.sort();
        for path in &paths {
            served.push(json!([path_of(path.strip_prefix(&directory)?)?, path_of(path)?]));
        }
        let mut cases = Vec::new();
        for path in &paths {
            let name = path_of(path.strip_prefix(&directory)?)?;
            let Some(id) = name.strip_suffix(ENDING) else { continue };
            let text =
                std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            ensure!(
                meta(&text, "script").next().is_none(),
                "{name} asks for scripts, and no page of ours has them"
            );
            let scripts = named.iter().map(|(name, _)| *name).chain([name]);
            let scripts: String = scripts.map(|name| format!("<script src=\"{name}\"></script>")).collect();
            let page = format!("<!doctype html><title>{id}</title>{scripts}");
            let request = json!({ "page": page, "served": served, "expression": "JSON.stringify(results())", "steps": STEPS });
            cases.push(Case { id: id.to_string(), request, expected: Value::Null });
        }
        ensure!(!cases.is_empty(), "no tests in {}", directory.display());
        Ok(cases)
    }

    fn judge(&self, _: &Case, answer: &Value) -> Verdict {
        verdict(answer)
    }
}

/// What the harness says of the tests of a file.
fn judged(answer: &Value) -> Result<(), (Status, String)> {
    let stopped = || answer["stopped"].as_str().unwrap_or("no answer that can be read").to_string();
    let gives = answer["gives"].as_str().ok_or_else(|| (Status::Crash, stopped()))?;
    let unread = || (Status::Crash, format!("it gives {gives}"));
    let text: String = serde_json::from_str(gives).map_err(|_| unread())?;
    let results: Value = serde_json::from_str(&text).map_err(|_| unread())?;
    if results.is_null() {
        return Err((Status::Fail, "the harness did not come to its end".to_string()));
    }
    let tests = results["tests"].as_array().ok_or_else(unread)?;
    let said = |message: &Value| message.as_str().map(|message| format!(": {message}")).unwrap_or_default();
    if results["harness"][0] != 0 {
        return Err((Status::Fail, format!("the harness has an error{}", said(&results["harness"][1]))));
    }
    // A test that is made behind the end of the harness is in no list of it.
    let made = results["made"].as_u64().ok_or_else(unread)?;
    if made > tests.len() as u64 {
        return Err((Status::Fail, format!("the harness ended with {} of the {made} tests", tests.len())));
    }
    let wrong: Vec<String> = tests
        .iter()
        .filter(|test| test[1] != 0)
        .map(|test| format!("“{}”{}", test[0].as_str().unwrap_or_default(), said(&test[2])))
        .collect();
    match (tests.is_empty(), wrong.len()) {
        (true, _) => Err((Status::Fail, "the file has no tests".to_string())),
        (_, 0) => Ok(()),
        (_, n) => Err((Status::Fail, format!("{n} of {} tests: {}", tests.len(), wrong.join("; ")))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn said(results: &Value) -> Result<(), (Status, String)> {
        let text = serde_json::to_string(&results.to_string()).unwrap();
        judged(&json!({ "gives": text }))
    }

    /// spec 016 FR5, FR8: a file is right only when its harness came to an end without an error, has tests, and all of them passed.
    #[test]
    fn a_file_is_right_when_every_test_passed() {
        let passed = json!(["one", 0, null]);
        assert_eq!(said(&json!({ "made": 2, "harness": [0, null], "tests": [passed, passed] })), Ok(()));
        let why = |results: Value| said(&results).unwrap_err();
        let failed = json!(["two", 1, "assert_true"]);
        assert_eq!(
            why(json!({ "made": 3, "harness": [0, null], "tests": [passed, failed, ["three", 2, null]] })),
            (Status::Fail, "2 of 3 tests: “two”: assert_true; “three”".to_string())
        );
        assert_eq!(why(json!({ "made": 0, "harness": [0, null], "tests": [] })).1, "the file has no tests");
        assert_eq!(
            why(json!({ "made": 6, "harness": [0, null], "tests": [passed] })).1,
            "the harness ended with 1 of the 6 tests"
        );
        assert_eq!(
            why(json!({ "made": 1, "harness": [1, "a SyntaxError"], "tests": [passed] })).1,
            "the harness has an error: a SyntaxError"
        );
        assert_eq!(why(Value::Null).1, "the harness did not come to its end");
        assert_eq!(judged(&json!({ "stopped": "a limit" })), Err((Status::Crash, "a limit".to_string())));
        assert_eq!(judged(&json!({ "gives": "undefined" })).unwrap_err().0, Status::Crash);
    }

    /// spec 016 FR5, FR8: the scripts that come before a test are those of its lines `META`, in their order, and the scope is the shell's where it may be.
    #[test]
    fn a_file_names_its_scripts_and_scopes() {
        let text = "// META: global=window,jsshell\n// META: script=/wasm/jsapi/a.js\n// META: script= b.js \n\ntest(() => {});\n";
        assert_eq!(meta(text, "script").collect::<Vec<_>>(), ["/wasm/jsapi/a.js", "b.js"]);
        assert_eq!(global(text).unwrap(), "ShellGlobalScope");
        assert_eq!(global("// META: global=window,dedicatedworker\n").unwrap(), "Window");
        assert_eq!(global("test(() => {});\n").unwrap(), "Window");
        assert!(global("// META: global=serviceworker\n").is_err());
    }
}
