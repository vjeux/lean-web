#![forbid(unsafe_code)]
//! The suite `node` (spec 004 FR3, spec 021 FR26): programs that our Node runs, each held to what the pinned release does with it. `programs/paths` is the file `tests/node/programs/paths.js`, and `programs/esm` is `esm/main.js`
//! there. Both are started in the directory of all programs, by a symbolic link that leads to the program. Ours has to end with the same code, and to write the same bytes to its output and to its errors.
//!
//! The release is asked when the cases are read, so that nobody keeps what it has said. It has the environment that ours has, and no more: what a program prints may depend on nothing else. A program that
//! shows something that is another one in each run, as a time or a path of this machine, belongs elsewhere.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

struct Node;

/// Where the programs are, from the project's `tests/`.
const PROGRAMS: &str = "node/programs";

/// The path by which every program is started. For the release it is a symbolic link as long as that runs. Ours is told where it leads, and keeps the state of Node before it asks for that, which is the same for every program and comes
/// after nine tenths of what a small one takes (`answer` in `lean/NodeHost/Main.lean`).
struct Link(PathBuf);

impl Link {
    fn new() -> Link {
        Link(std::env::temp_dir().join(format!("lean-web-node-program-{}", std::process::id())))
    }

    /// What something gives while the link leads to a program.
    fn to<T>(&self, program: &str, what: impl FnOnce(&str) -> Result<T>) -> Result<T> {
        std::os::unix::fs::symlink(program, &self.0)
            .with_context(|| format!("making {}", self.0.display()))?;
        let given = utf8(&self.0).and_then(what);
        std::fs::remove_file(&self.0).with_context(|| format!("removing {}", self.0.display()))?;
        given
    }
}

/// The most steps of a run: a start takes near 90 million.
const STEPS: u64 = 3_000_000_000;

/// The environment of a process in `directory`, besides what a case sets: what `lean-web-node` gives each (`started` in `lean/NodeHost/Main.lean`).
fn environment(directory: &str) -> Vec<(&'static str, String)> {
    vec![("PATH", "/usr/bin".to_string()), ("HOME", "/".to_string()), ("PWD", directory.to_string())]
}

/// The only directory of the release in the input.
fn release(node: &Path) -> Result<PathBuf> {
    let place = node.join("release");
    let entries = std::fs::read_dir(&place).with_context(|| format!("reading {}", place.display()))?;
    let found = entries.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
    let [only] = &found[..] else { bail!("{} releases in {}", found.len(), place.display()) };
    Ok(only.clone())
}

/// Bytes as the runner says them: a text, or a list where they are no UTF-8 (`Protocol.Json.ofBytes`).
fn said(bytes: &[u8]) -> Value {
    std::str::from_utf8(bytes).map_or_else(|_| json!(bytes), |text| json!(text))
}

/// What a process of the release does: the code with which it ends, and what it writes.
fn of_release(program: &Path, directory: &str, arguments: &[&str]) -> Result<Value> {
    let mut command = Command::new(program);
    command.args(arguments).current_dir(directory).env_clear().envs(environment(directory));
    let output =
        command.stdin(Stdio::null()).output().with_context(|| format!("starting {}", program.display()))?;
    let code =
        output.status.code().with_context(|| format!("the release ends by a signal: {arguments:?}"))?;
    Ok(json!({ "exit": code, "stdout": said(&output.stdout), "stderr": said(&output.stderr) }))
}

fn utf8(path: &Path) -> Result<&str> {
    path.to_str().with_context(|| format!("{} is not UTF-8", path.display()))
}

/// The first line in which two texts differ, each as it is there.
fn first_difference(ours: &Value, theirs: &Value) -> String {
    let (Some(ours), Some(theirs)) = (ours.as_str(), theirs.as_str()) else {
        return "other bytes".to_string();
    };
    let (mut ours, mut theirs) = (ours.lines(), theirs.lines());
    for number in 1.. {
        let (one, other) = (ours.next(), theirs.next());
        if one != other {
            let shown = |line: Option<&str>| {
                line.map_or("nothing".to_string(), |line| format!("`{}`", excerpt(line)))
            };
            return format!("line {number} is {}, and the release has {}", shown(one), shown(other));
        }
        if one.is_none() {
            break;
        }
    }
    "the same lines with other ends".to_string()
}

impl Suite for Node {
    fn name(&self) -> &str {
        "node"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let node = inputs.directory("node")?;
        let release = release(node)?;
        let own = release.join("bin/node");
        let dependencies = inputs.directory("node-source")?.join("deps");
        let configuration = release.join("include/node/config.gypi");
        let directory = inputs.own().join(PROGRAMS).canonicalize().context("finding our programs")?;
        let directory = utf8(&directory)?;
        // A program is a file, or a directory with others that it asks for: then it is `main.js` there.
        let mut programs = Vec::new();
        for entry in std::fs::read_dir(directory)? {
            let entry = entry?;
            let name = entry.file_name();
            let name = name.to_str().context("a name is not UTF-8")?.to_string();
            if entry.path().join("main.js").is_file() {
                programs.push((format!("{name}/main.js"), name));
            } else {
                let own = name.strip_suffix(".js").with_context(|| format!("{name} is no program"))?;
                programs.push((name.clone(), own.to_string()));
            }
        }
        ensure!(!programs.is_empty(), "no program in {directory}");
        let link = Link::new();
        let case = |(file, name): &(String, String)| -> Result<Case> {
            let program = format!("{directory}/{file}");
            Ok(Case {
                id: format!("programs/{name}"),
                request: json!({
                    "library": utf8(&node.join("lib").canonicalize()?)?,
                    "dependencies": utf8(&dependencies.canonicalize()?)?,
                    "configuration": utf8(&configuration.canonicalize()?)?,
                    "directory": directory,
                    "arguments": ["node", utf8(&link.0)?],
                    "link": [utf8(&link.0)?, program],
                    "steps": STEPS,
                }),
                expected: link.to(&program, |link| of_release(&own, directory, &[link]))?,
            })
        };
        programs.iter().map(case).collect()
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if let Some(why) = answer["broken"].as_str() {
            return Verdict::fail(format!("it has no end: {}", excerpt(why)));
        }
        for what in ["stdout", "stderr"] {
            if answer[what] != case.expected[what] {
                return Verdict::fail(format!(
                    "{what}: {}",
                    first_difference(&answer[what], &case.expected[what])
                ));
            }
        }
        match answer["exit"] == case.expected["exit"] {
            true => Verdict::pass(),
            false => Verdict::fail(format!(
                "it ends with {}, and the release with {}",
                answer["exit"], case.expected["exit"]
            )),
        }
    }
}

fn main() -> ExitCode {
    conformance::main(&[&Node])
}

#[cfg(test)]
mod tests {
    use conformance::Status;

    use super::*;

    /// spec 021 FR25: one of the programs loads every module that the release has, so that the suite sees what stops a start with all of them, as each of Node's own tests makes it.
    #[test]
    fn one_program_loads_every_module() {
        let programs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/node/programs");
        let loads_all = |text: &str| {
            let names = text.contains("{ builtinModules } = require('node:module')");
            names && text.contains("for (const name of builtinModules)") && text.contains("require(name)")
        };
        let all = std::fs::read_dir(programs).unwrap().map(|entry| entry.unwrap().path());
        let found: Vec<PathBuf> =
            all.filter(|path| path.is_file() && loads_all(&std::fs::read_to_string(path).unwrap())).collect();
        assert!(!found.is_empty(), "no program loads every module");
    }

    /// spec 004 FR3: a run passes that ends and writes as the release does, and each other one says what is otherwise.
    #[test]
    fn a_process_is_held_to_the_release() {
        let expected = json!({ "exit": 1, "stdout": "a\nb\n", "stderr": [255] });
        let case = Case { id: "programs/a".to_string(), request: json!({}), expected: expected.clone() };
        let of = |change: &dyn Fn(&mut Value)| {
            let mut answer = expected.clone();
            answer["steps"] = json!(12);
            change(&mut answer);
            let Verdict { status, why } = Node.judge(&case, &answer);
            (status, why)
        };
        assert_eq!(of(&|_| ()).0, Status::Pass);
        let is = |change: &dyn Fn(&mut Value), says: &str| {
            let (status, why) = of(change);
            assert!(status == Status::Fail && why.contains(says), "{why}");
        };
        is(&|own| own["exit"] = json!(0), "it ends with 0, and the release with 1");
        is(&|own| own["stdout"] = json!("a\nc\n"), "line 2 is `c`, and the release has `b`");
        is(&|own| own["stdout"] = json!("a\n"), "line 2 is nothing, and the release has `b`");
        is(&|own| own["stdout"] = json!("a\nb"), "other ends");
        is(&|own| own["stderr"] = json!("x"), "stderr: other bytes");
        is(&|own| own["broken"] = json!("stuck"), "it has no end: stuck");
    }
}
