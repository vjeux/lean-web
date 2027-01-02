//! The suite as it is. Its tests are TypeScript, which Node makes JavaScript of (`emit.mjs`); everything else happens in a realm of our own, whose program is `lean-web-gpu`: the suite's modules load there,
//! and its tests call the WebGPU that our texts give. Before a case the realm has the suite's driver (`drive.mjs`) and the tests of the case's file, and the program keeps that state for the next case
//! of the same file.
//!
//! A case is one of the suite's: a test with its parameters. Most have many subcases, and a case passes if the suite says so of all of them.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, anyhow, ensure};
use conformance::{Case, Inputs, Limits, Outcome, Program, Status, Suite, Verdict, Worker, excerpt};
use serde_json::{Value, json};

/// The programs in JavaScript: what Node runs, the suite's driver, and a script that runs before everything. The page loads the driver and the suite from the directory in which they are.
const EMIT: (&str, &str) = ("emit.mjs", include_str!("emit.mjs"));
const DRIVE: (&str, &str) = ("drive.mjs", include_str!("drive.mjs"));
const PRELUDE: &str = include_str!("prelude.js");

/// How many directories this process has made.
static COUNT: AtomicUsize = AtomicUsize::new(0);

/// The suite in JavaScript, in a directory that is gone when nobody needs it any more, and its cases by their names with the file and the query of each.
struct Emitted {
    directory: PathBuf,
    cases: Vec<(String, String, String)>,
}

impl Drop for Emitted {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// The name of a case by its query, `webgpu:<files>:<test>:<parameters>`: the file, the test and the parameters, as `shaders/cts` has them.
fn name_of(query: &str) -> Option<String> {
    let mut parts = query.splitn(4, ':');
    let (_, files, tests, own) = (parts.next()?, parts.next()?, parts.next()?, parts.next()?);
    let path = format!("{files},{tests}").replace(',', "/");
    Some(if own.is_empty() { path } else { format!("{path}/{own}") })
}

impl Emitted {
    /// `input` says where each input of `external.toml` is.
    fn new(input: impl Fn(&str) -> Result<PathBuf>) -> Result<Emitted> {
        let release = input("node")?.join("release");
        let entries =
            std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))?;
        let mut programs = entries.filter_map(|entry| Some(entry.ok()?.path().join("bin/node")));
        let node = programs.find(|path| path.is_file());
        let node = node.with_context(|| format!("no Node in {}", release.display()))?;
        let name = format!("webgpu-cts-{}-{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed));
        let mut emitted = Emitted { directory: std::env::temp_dir().join(name), cases: Vec::new() };
        let directory = &emitted.directory;
        std::fs::create_dir(directory).with_context(|| format!("making {}", directory.display()))?;
        for (name, text) in [EMIT, DRIVE] {
            std::fs::write(directory.join(name), text)
                .with_context(|| format!("writing {}", directory.display()))?;
        }
        let mut command = Command::new(&node);
        command.arg("--no-warnings").arg(directory.join(EMIT.0));
        command.args([input("webgpu-cts")?, input("node-source")?]).arg(directory);
        let output = command.output().with_context(|| format!("running {}", node.display()))?;
        let said = String::from_utf8_lossy(&output.stderr);
        ensure!(output.status.success(), "the suite cannot be read: {}", excerpt(&said));
        let listed = String::from_utf8(output.stdout).context("the list of cases is not UTF-8")?;
        emitted.cases = listed
            .lines()
            .map(|line| {
                let (file, query) = line.split_once('\t').with_context(|| format!("`{line}` is no case"))?;
                let name = name_of(query).with_context(|| format!("`{query}` is no query"))?;
                Ok((name, file.to_string(), query.to_string()))
            })
            .collect::<Result<_>>()?;
        Ok(emitted)
    }

    /// What the program is asked for a case.
    fn request(&self, file: &str, query: &str) -> Result<Value> {
        let folder = self.directory.to_str().context("a path that is not UTF-8")?;
        let before =
            json!([PRELUDE, format!("import(\"/{}\");", DRIVE.0), format!("load({});", json!(file))]);
        Ok(json!({ "folder": folder, "before": before, "script": format!("runCase({});", json!(query)) }))
    }
}

/// What the suite says of a case: how it ends, and its logs, each with what kind it is.
fn said(answer: &Value) -> Result<(String, Vec<(String, String)>)> {
    let printed = answer["printed"].as_array().and_then(|lines| lines.last()).and_then(Value::as_str);
    let said: Value = serde_json::from_str(printed.context("the case has no end")?)?;
    let text = |value: &Value| value.as_str().unwrap_or_default().to_string();
    let logs = said["logs"].as_array().into_iter().flatten();
    Ok((text(&said["status"]), logs.map(|log| (text(&log[0]), text(&log[1]))).collect()))
}

/// A line with `…` for its numbers, so that those of other cases are the same.
fn without_numbers(line: &str) -> String {
    let mut out = String::new();
    let mut digits = false;
    for c in line.chars() {
        match (c.is_ascii_digit() || digits && c == '.', digits) {
            (true, false) => out.push('…'),
            (true, true) => {}
            (false, _) => out.push(c),
        }
        digits = c.is_ascii_digit() || digits && c == '.';
    }
    out
}

/// What some logs say, each once.
fn reasons<'a>(logs: impl Iterator<Item = &'a (String, String)>) -> String {
    let mut all: Vec<String> = Vec::new();
    for (name, message) in logs {
        let first = message.lines().find(|line| !line.trim().is_empty()).unwrap_or(name);
        let line = without_numbers(first.trim());
        if !all.contains(&line) {
            all.push(line);
        }
    }
    excerpt(&all.join("; "))
}

/// The suite judges: this is what it says at the end of a case.
fn verdict(answer: &Value) -> Verdict {
    let error = answer["error"].as_str();
    let (status, logs) = match said(answer) {
        Ok(said) => said,
        Err(why) => return Verdict::fail(excerpt(error.unwrap_or(&format!("{why:#}")))),
    };
    let skips = || logs.iter().filter(|(name, _)| name.ends_with("SKIP"));
    let bad =
        || logs.iter().filter(|(name, _)| !["SKIP", "DEBUG", "INFO"].iter().any(|end| name.ends_with(end)));
    match status.as_str() {
        // Something goes on behind the end of the case, and nobody takes what it throws.
        "pass" if error.is_some() => Verdict::fail(excerpt(error.unwrap_or_default())),
        // A case of which the suite passes over a part is no pass as a whole (spec 002 FR13).
        "pass" if skips().next().is_some() => Verdict {
            status: Status::Skip,
            why: excerpt(&format!("a part of a case that passes: {}", reasons(skips()))),
        },
        "pass" => Verdict::pass(),
        "skip" => Verdict { status: Status::Skip, why: reasons(skips()) },
        "fail" | "warn" => Verdict::fail(reasons(bad())),
        other => Verdict { status: Status::Crash, why: format!("the suite ends a case as `{other}`") },
    }
}

#[derive(Default)]
pub struct Cts(OnceLock<Emitted>);

impl Suite for Cts {
    fn name(&self) -> &str {
        "webgpu-cts"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let emitted = Emitted::new(|input| Ok(inputs.directory(input)?.canonicalize()?))?;
        let case = |(name, file, query): &(String, String, String)| {
            Ok(Case { id: name.clone(), request: emitted.request(file, query)?, expected: Value::Null })
        };
        let cases = emitted.cases.iter().map(case).collect::<Result<Vec<_>>>()?;
        self.0.set(emitted).map_err(|_| anyhow!("the cases are read twice"))?;
        Ok(cases)
    }

    fn judge(&self, _: &Case, answer: &Value) -> Verdict {
        verdict(answer)
    }

    /// The file of the case, whose tests are loaded in a minute, and run in a few seconds each.
    fn begins_with(&self, case: &Case) -> Option<String> {
        Some(case.request["before"].as_array()?.last()?.as_str()?.to_string())
    }
}

/// Run some cases, and print what the suite says of each in its own words: at the root of the repository, as `cargo xtask` starts a suite.
pub fn show(cases: &[&str]) -> Result<()> {
    let root = Path::new(".");
    let versions = versions::Versions::load(root)?;
    let set = versions.set(versions::DEFAULT_SET)?;
    let emitted = Emitted::new(|input| Ok(set.directory(input)?.canonicalize()?))?;
    let limits = Limits { steps: 0, time: std::time::Duration::from_secs(3_600), memory: 32_768 };
    let path = root.join(".lake/build/bin/lean-web-gpu");
    let mut program = Worker::new(Program { path, args: Vec::new() }, limits);
    for asked in cases {
        let found = emitted.cases.iter().find(|(name, _, query)| name == asked || query == asked);
        let (name, file, query) = found.with_context(|| format!("no case {asked}"))?;
        let begin = std::time::Instant::now();
        let outcome: Outcome<Value> = program.ask(&emitted.request(file, query)?)?;
        println!("== {name} after {:.1} s", begin.elapsed().as_secs_f64());
        match outcome {
            Outcome::Answer(answer) => {
                let (status, logs) = said(&answer).unwrap_or_default();
                println!("{status} {}", answer.get("steps").unwrap_or(&Value::Null));
                logs.iter().for_each(|(name, message)| println!("{name}: {message}"));
                let printed = answer["printed"].as_array().into_iter().flatten().filter_map(Value::as_str);
                printed.filter(|line| !line.starts_with("{\"status\"")).for_each(|line| println!("| {line}"));
                for other in ["error", "unsupported", "limit"] {
                    answer.get(other).into_iter().for_each(|what| println!("{other}: {what}"));
                }
            }
            Outcome::OutOfTime => println!("out of time"),
            Outcome::OutOfMemory(_) => println!("out of memory"),
            Outcome::Broken(why) => println!("the program broke: {why}"),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 026 FR17: a case passes when the suite says so, of all of it, and when nothing goes wrong behind its end.
    #[test]
    fn the_suite_says_how_a_case_ends() {
        let answer = |status: &str, logs: Value| json!({ "printed": [json!({ "status": status, "logs": logs }).to_string()], "steps": 1 });
        assert_eq!(verdict(&answer("pass", json!([]))), Verdict::pass());
        let part = verdict(&answer("pass", json!([["SKIP", "no feature 12.5 here"]])));
        assert_eq!(
            (part.status, part.why.as_str()),
            (Status::Skip, "a part of a case that passes: no feature … here")
        );
        let bad = json!([
            ["EXPECTATION FAILED", "4 is not 5\n at x"],
            ["EXPECTATION FAILED", "6 is not 7"],
            ["EXCEPTION", "gone"]
        ]);
        assert_eq!(verdict(&answer("fail", bad)), Verdict::fail("… is not …; gone"));
        assert_eq!(verdict(&answer("running", json!([]))).status, Status::Crash);
        let mut late = answer("pass", json!([]));
        late["error"] = json!("nothing catches TypeError: x");
        assert_eq!(verdict(&late), Verdict::fail("nothing catches TypeError: x"));
        assert_eq!(verdict(&json!({ "printed": [], "steps": 1 })), Verdict::fail("the case has no end"));
    }

    /// spec 026 FR17: a case has the name of its file, its test and its parameters, which a slice can begin with.
    #[test]
    fn cases_are_named_by_their_queries() {
        let name = |query: &str| name_of(query).unwrap();
        assert_eq!(name("webgpu:api,validation,a:b,c:"), "api/validation/a/b/c");
        assert_eq!(name("webgpu:api,a:b:x=\"c:d\";y=1"), "api/a/b/x=\"c:d\";y=1");
        assert!(name_of("webgpu:api").is_none());
    }
}
