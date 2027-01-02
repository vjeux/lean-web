//! Programs of JavaScript that nobody wrote, on the semantics and on V8, SpiderMonkey and JavaScriptCore at once (spec 016 FR8). Each runs in a realm of its own behind a prelude, whose `lines` have what it says: the two comparisons here
//! differ in the programs, in the prelude and in how they compare the lines.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use conformance::{Limits, Program, Worker};
use serde_json::{Value, json};

use super::search::{Compared, Comparing, Difference, Search, again};
use super::sides::ask;
use crate::binary::Random;
use crate::engines::{Engine, JAVASCRIPTCORE, SPIDERMONKEY, V8};

/// The engines whose answers are compared with ours, each in one shell for all programs.
pub const ALL: [&Engine; 3] = [&V8, &SPIDERMONKEY, &JAVASCRIPTCORE];

/// What one answer may take, of an engine and of the Lean program.
const LIMITS: Limits = Limits { steps: 0, time: std::time::Duration::from_secs(120), memory: 4_096 };

/// What the Lean program may take for a script or a task, in steps.
const STEPS: u64 = 40_000_000;

/// A comparison of this kind.
pub trait Kind: Copy + Sync {
    /// The script in front of every program.
    fn prelude(self) -> String;

    /// A program, in lines.
    fn program(self, random: &mut Random) -> Vec<String>;

    /// How what an engine says differs from what is said here, if it does, with the program.
    fn compared(self, engine: &Engine, program: &[&str], ours: &Value, theirs: &Value) -> Vec<Compared>;

    /// The rows of the disagreements that no program touches.
    fn left_out(self) -> &'static [&'static str] {
        &[]
    }
}

struct Sides<K> {
    kind: K,
    ours: Worker,
    theirs: Vec<(&'static Engine, Worker)>,
    prelude: PathBuf,
}

impl<K: Kind> Comparing for Sides<K> {
    fn case(&self, random: &mut Random) -> Value {
        json!({ "kind": "program", "lines": self.kind.program(random) })
    }

    fn compare(&mut self, case: &Value) -> Result<Vec<Compared>> {
        let lines: Vec<&str> =
            case["lines"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
        let program = lines.join("\n");
        let request = json!({ "program": program });
        let asked = json!({ "global": "ShellGlobalScope", "features": "threads legacy-exceptions", "begin": [self.prelude], "texts": [program], "expression": "JSON.stringify({ says: lines })", "steps": STEPS });
        let ours = match ask(&mut self.ours, &asked)? {
            Ok(answer) => match answer["gives"].as_str().map(serde_json::from_str::<String>) {
                Some(Ok(text)) => {
                    Ok(serde_json::from_str::<Value>(&text).context("reading what the program says")?)
                }
                _ if answer.get("limit").is_some() => Err(format!("here: {answer}")),
                _ => Ok(answer),
            },
            Err(why) => Err(format!("here: {why}")),
        };
        let mut out = vec![];
        for (engine, worker) in &mut self.theirs {
            let theirs = ask(worker, &request)?.map_err(|why| format!("{}: {why}", engine.says));
            out.extend(match (&ours, &theirs) {
                (Err(why), _) | (_, Err(why)) => vec![Compared::NoAnswer(why.clone())],
                (Ok(ours), Ok(theirs)) => self.kind.compared(engine, &lines, ours, theirs),
            });
        }
        Ok(out)
    }
}

/// A difference of the two answers that is about no part of them.
pub fn no_answer(engine: &Engine, ours: &Value, theirs: &Value) -> Vec<Compared> {
    let what = format!("no answer, of us or of {}", engine.says);
    vec![Compared::Different(Difference { what, ours: ours.clone(), theirs: theirs.clone() })]
}

/// The comparison, as `cargo xtask differential` calls it.
pub fn run(
    kind: impl Kind,
    runner: &Program,
    inputs: &BTreeMap<String, PathBuf>,
    found: &Path,
    (seed, seconds): (u64, u64),
    cases: &[PathBuf],
) -> Result<bool> {
    let text = serde_json::to_string(&kind.prelude())?;
    let script = include_str!("programs.js").replace("\"PRELUDE\"", &text);
    let mut theirs = vec![];
    for engine in ALL {
        let directory =
            inputs.get(engine.name).with_context(|| format!("no --input {}=<directory>", engine.name))?;
        theirs.push((engine, engine.program_of(directory, &script)?));
    }
    std::fs::create_dir_all(found).with_context(|| format!("making {}", found.display()))?;
    let prelude = found.join("prelude.js");
    std::fs::write(&prelude, kind.prelude()).with_context(|| format!("writing {}", prelude.display()))?;
    let prelude = std::path::absolute(&prelude)?;
    let sides = || {
        let worker =
            |(engine, program): &(&'static Engine, Program)| (*engine, Worker::new(program.clone(), LIMITS));
        let theirs = theirs.iter().map(worker).collect();
        Sides { kind, ours: Worker::new(runner.clone(), LIMITS), theirs, prelude: prelude.clone() }
    };
    if !cases.is_empty() {
        return again(&mut sides(), cases);
    }
    Search { seed, seconds, found, field: "lines" }.run(sides, kind.left_out())
}
