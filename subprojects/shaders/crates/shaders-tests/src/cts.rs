//! WebGPU's conformance suite (github.com/gpuweb/cts), as it is. Its tests are programs in TypeScript, which run in the pinned Node (`cts/run.mjs`). The GPU that they speak to is
//! `cts/gpu.mjs`, and the shaders that they make on it are checked and run by the Lean program: whatever a test asks for goes to that one, and the test goes on with the answer.
//!
//! A case is one of the suite's: a test with its parameters. Most have many subcases, and a case passes if the suite says so of all of them.

mod script;

use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use conformance::{Asked, Case, Inputs, Limits, Outcome, Over, Program, Status, Suite, Verdict, Worker};
use serde_json::{Value, json};

use script::Script;
/// What of the suite is about shaders.
const DIRECTORY: &str = "shader";

/// What Node may take from one question of a test to the next one. The list of all cases takes 5 s.
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 4_096 };

#[derive(Default)]
pub struct Cts(OnceLock<Kit>);

/// The programs of the suite.
struct Kit {
    node: Program,
    /// What Node runs.
    _script: Script,
    /// Those that have nothing to do, each with the test that it has read last. There is one for each thread that asks.
    idle: Mutex<Vec<(String, Worker)>>,
}

impl Kit {
    /// `input` says where each input of `external.toml` is.
    fn new(input: impl Fn(&str) -> Result<PathBuf>) -> Result<Kit> {
        let release = input("node")?.join("release");
        let entries =
            std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))?;
        let mut programs = entries.filter_map(|entry| Some(entry.ok()?.path().join("bin/node")));
        let path = programs.find(|path| path.is_file());
        let text = |path: PathBuf| path.to_str().map(str::to_string).context("not UTF-8");
        let script = Script::write()?;
        let args = vec![
            "--no-warnings".to_string(),
            text(script.path())?,
            text(input("webgpu-cts")?)?,
            text(input("node-source")?)?,
        ];
        let node = Program { path: path.with_context(|| format!("no Node in {}", release.display()))?, args };
        Ok(Kit { node, _script: script, idle: Mutex::default() })
    }

    /// One that has read this test, if there is one: a test can have 36,000 cases, and Node makes all of them to find the first.
    fn take(&self, test: &str) -> Worker {
        let mut idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        let at = idle.iter().rposition(|(read, _)| read == test).or(idle.len().checked_sub(1));
        at.map_or_else(|| Worker::new(self.node.clone(), LIMITS), |at| idle.remove(at).1)
    }

    fn put_back(&self, test: &str, worker: Worker) {
        self.idle.lock().unwrap_or_else(PoisonError::into_inner).push((test.to_string(), worker));
    }
}

impl Suite for Cts {
    fn name(&self) -> &str {
        "cts"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let kit = Kit::new(|input| inputs.directory(input).map(Path::to_path_buf))?;
        let mut node = kit.take("");
        let cases = match node.ask(&json!({ "list": DIRECTORY }))? {
            Outcome::Answer(Value::Object(mut answer)) => answer.remove("cases").unwrap_or_default(),
            other => bail!("the suite has no list of its cases: {}", broken(&other)),
        };
        kit.put_back("", node);
        let Value::Array(names) = cases else { bail!("the list of cases is none") };
        ensure!(self.0.set(kit).is_ok(), "the cases are read twice");
        let case = |name: Value| match name {
            Value::String(id) => Ok(Case { id, request: Value::Null, expected: Value::Null }),
            other => Err(anyhow!("`{other}` is no name")),
        };
        names.into_iter().map(case).collect()
    }

    /// The suite judges: this is what it says at the end of a case.
    fn judge(&self, _: &Case, said: &Value) -> Verdict {
        let list = |name: &str| -> Vec<&str> {
            said[name].as_array().into_iter().flatten().filter_map(Value::as_str).collect()
        };
        // Something that the suite only warns of is no pass here: every shader that it runs has one right answer.
        match said["status"].as_str() {
            // A case of which the suite passes over a part is no pass as a whole (spec 002 FR13).
            Some("pass") => match list("skipped") {
                none if none.is_empty() => Verdict::pass(),
                some => Verdict {
                    status: Status::Skip,
                    why: format!("a part of a case that passes: {}", some.join("; ")),
                },
            },
            Some("fail" | "warn") => Verdict::fail(list("why").join("; ")),
            Some("skip") => Verdict { status: Status::Skip, why: list("skipped").join("; ") },
            _ => Verdict {
                status: Status::Crash,
                why: "the suite does not say how the case ended".to_string(),
            },
        }
    }

    /// The cases of a test with one format fill the same textures, and the Lean program keeps what its draws and dispatches gave (spec 067 DEC-11).
    fn begins_with(&self, case: &Case) -> Option<String> {
        with_the_same_textures(&case.id).map(str::to_string)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let kit = self.0.get().context("no cases are read")?;
        let test = test_of(&case.id);
        let mut node = kit.take(test);
        let mut over = None;
        let mut said: Outcome<Value> = node.ask(&json!({ "case": case.id }))?;
        loop {
            let question = match &said {
                Outcome::Answer(said) => said.get("ask"),
                // It is not kept, and the next case has another one.
                other => {
                    let why = format!("the suite's program: {}", broken(other));
                    return over.map_or(Ok(Verdict { status: Status::Crash, why }), Err);
                }
            };
            let Some(question) = question else { break };
            let answer = program.ask(question).unwrap_or_else(|ended| {
                over = Some(ended);
                json!({ "over": true })
            });
            said = node.ask(&answer)?;
        }
        kit.put_back(test, node);
        match (over, said) {
            (Some(over), _) => Err(over),
            (None, Outcome::Answer(said)) => Ok(self.judge(case, &said)),
            (None, _) => Err(anyhow!("the case has no end").into()),
        }
    }
}

/// The name of a case up to the format of its textures, which is among the first parameters. One without a format has no textures that take long to fill.
fn with_the_same_textures(name: &str) -> Option<&str> {
    const FORMAT: &str = "format=\"";
    let begin = name.find(FORMAT)? + FORMAT.len();
    Some(&name[..begin + name[begin..].find('"')?])
}

/// The name of a case without its parameters.
fn test_of(name: &str) -> &str {
    let Some((test, _)) = name.split_once('=') else { return name };
    test.rsplit_once('/').map_or(test, |(test, _)| test)
}

/// What is wrong with the suite's program.
fn broken(outcome: &Outcome<Value>) -> String {
    match outcome {
        Outcome::Answer(answer) => format!("it says {}", conformance::excerpt(&answer.to_string())),
        Outcome::OutOfTime => "out of time".to_string(),
        Outcome::OutOfMemory(_) => "out of memory".to_string(),
        Outcome::Broken(why) => why.clone(),
    }
}

/// Run a case, and print what it asks, each answer with how long it took, and what the suite says at the end in its own words: at the root of the repository, as `cargo xtask` starts a suite.
pub fn show(case: &str) -> Result<()> {
    let root = Path::new(".");
    let versions = versions::Versions::load(root)?;
    let set = versions.set(versions::DEFAULT_SET)?;
    // Node takes a path that does not begin with `/` from where its module is.
    let kit = Kit::new(|input| Ok(set.directory(input)?.canonicalize()?))?;
    let mut node = kit.take("");
    let path = root.join(".lake/build/bin/lean-web-shaders");
    let mut lean = Worker::new(Program { path, args: Vec::new() }, LIMITS);
    let mut said: Outcome<Value> = node.ask(&json!({ "case": case, "words": true }))?;
    println!("== {case}");
    while let Outcome::Answer(answer) = &said
        && let Some(question) = answer.get("ask")
    {
        let mut rest = question.clone();
        let code = rest.as_object_mut().and_then(|object| object.remove("code"));
        println!("-> {rest}");
        if let Some(code) = code.as_ref().and_then(Value::as_str) {
            code.lines().for_each(|line| println!("   | {line}"));
        }
        let begin = std::time::Instant::now();
        let answer = match lean.ask::<Value>(question)? {
            Outcome::Answer(answer) => answer,
            other => json!({ "over": broken(&other) }),
        };
        println!("<- {answer} after {:.3} s", begin.elapsed().as_secs_f64());
        said = node.ask(&answer)?;
    }
    match said {
        Outcome::Answer(said) => {
            println!("{}: {}", said["status"], said["why"]);
            let words = said["words"].as_array().into_iter().flatten().filter_map(Value::as_str);
            words.for_each(|words| println!("{words}"));
        }
        other => println!("the suite's program: {}", broken(&other)),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR15, spec 004 FR2: the cases of one test with textures of one format begin with the same, and no others.
    #[test]
    fn cases_stay_with_their_textures() {
        let of = with_the_same_textures;
        let sampled = "a/textureGather/b/stage=\"c\";format=\"bc1-rgba-unorm\"";
        assert_eq!(of(&format!("{sampled};filt=\"linear\"")), Some(sampled.trim_end_matches('"')));
        assert_eq!(of(&format!("{sampled};filt=\"nearest\"")), Some(sampled.trim_end_matches('"')));
        assert_eq!((of("a/memory/b/type=\"x\";flags=\"a/b\""), of("a/memory/c")), (None, None));
    }

    /// spec 067 FR15: a case ends as the suite says. What it only warns of is no pass, a skip keeps its reason, and an end without a word is a crash.
    #[test]
    fn the_suite_has_the_last_word() {
        let case =
            Case { id: "shader/validation/a".to_string(), request: Value::Null, expected: Value::Null };
        let judged = |said: Value| Cts::default().judge(&case, &said);
        assert_eq!(judged(json!({ "status": "pass", "why": [], "skipped": [] })), Verdict::pass());
        let half = judged(json!({ "status": "pass", "why": [], "skipped": ["3 times no such use"] }));
        assert_eq!(
            (half.status, half.why.as_str()),
            (Status::Skip, "a part of a case that passes: 3 times no such use")
        );
        let why = ["2 times refused: Rejection.x", "other contents of a buffer"];
        let failed = Verdict::fail("2 times refused: Rejection.x; other contents of a buffer");
        assert_eq!(judged(json!({ "status": "fail", "why": why })), failed);
        assert_eq!(judged(json!({ "status": "warn", "why": why })), failed);
        let skipped = judged(json!({ "status": "skip", "why": [], "skipped": ["no such format"] }));
        assert_eq!((skipped.status, skipped.why.as_str()), (Status::Skip, "no such format"));
        assert_eq!(judged(json!({ "why": [] })).status, Status::Crash);
        assert_eq!(judged(json!({ "status": "running" })).status, Status::Crash);
    }
}
