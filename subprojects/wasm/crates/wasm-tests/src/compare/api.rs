//! Programs for the JavaScript API that nobody wrote, on the semantics and on V8, SpiderMonkey and JavaScriptCore at once (spec 016 FR8): `wasm/js-api`. What each call gives, throws and asks of its operands has to be the same.
//! Where one engine is alone it may be one of the things that are known of it (`docs/disagreements.md`), and where all three are against us we are wrong, or the text is.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use anyhow::{Context as _, Result};
use conformance::{Limits, Program, Worker};
use serde_json::{Value, json};

use super::search::{Compared, Comparing, Difference, Search, again};
use super::sides::ask;
use crate::binary::Random;
use crate::engines::{Engine, JAVASCRIPTCORE, SPIDERMONKEY, V8};

mod known;
mod modules;
mod programs;

/// The engines whose answers are compared with ours, each in one shell for all programs.
const ALL: [&Engine; 3] = [&V8, &SPIDERMONKEY, &JAVASCRIPTCORE];

/// What one answer may take, of an engine and of the Lean program.
const LIMITS: Limits = Limits { steps: 0, time: std::time::Duration::from_secs(120), memory: 4_096 };

/// What the Lean program may take for a script or a task, in steps.
const STEPS: u64 = 40_000_000;

pub struct Api {
    ours: Worker,
    theirs: Vec<(&'static Engine, Worker)>,
    prelude: PathBuf,
}

/// The script in front of every program.
fn prelude() -> String {
    let digits: String = modules::objects().iter().map(|byte| format!("{byte:02x}")).collect();
    programs::PRELUDE.replace("OBJECTS", &digits)
}

impl Api {
    fn new(runner: &Program, theirs: &[(&'static Engine, Program)], prelude: PathBuf) -> Api {
        let theirs = theirs.iter().map(|(engine, program)| (*engine, Worker::new(program.clone(), LIMITS)));
        Api { ours: Worker::new(runner.clone(), LIMITS), theirs: theirs.collect(), prelude }
    }
}

impl Comparing for Api {
    fn case(&self, random: &mut Random) -> Value {
        json!({ "kind": "program", "lines": programs::program(random) })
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
                (Ok(ours), Ok(theirs)) => compared(engine, &lines, ours, theirs),
            });
        }
        Ok(out)
    }
}

/// What each call says, in the answer of a side: the calls of the program in their order.
fn says(answer: &Value) -> Option<Vec<Vec<String>>> {
    serde_json::from_value(answer.get("says")?.clone()).ok()
}

/// How what an engine says differs from what is said here, if it does. What is known of the engine is left behind, as long as both go on with the same objects.
fn compared(engine: &Engine, program: &[&str], ours: &Value, theirs: &Value) -> Vec<Compared> {
    let (Some(own), Some(other)) = (says(ours), says(theirs)) else {
        let what = format!("no answer, of us or of {}", engine.says);
        return vec![Compared::Different(Difference { what, ours: ours.clone(), theirs: theirs.clone() })];
    };
    let calls: Vec<&str> = program.iter().copied().filter(|line| line.contains("say(")).collect();
    let mut rows = BTreeSet::new();
    for (i, call) in calls.iter().enumerate() {
        let (Some(own), Some(other)) = (own.get(i), other.get(i)) else { break };
        if own == other {
            continue;
        }
        let Some(known) = known::rows(engine, &known::Call { program, line: call }, own, other) else {
            let what = format!("{}: {}, and here {}", engine.says, kind(other), kind(own));
            let (ours, theirs) = (json!([call, own]), json!(other));
            return vec![Compared::Different(Difference { what, ours, theirs })];
        };
        let goes_on = own.last() == other.last() || known.iter().all(|row| known::GOES_ON.contains(row));
        rows.extend(known);
        if !goes_on {
            break;
        }
    }
    if own.len() != other.len() {
        let what = format!("another number of calls in {}", engine.says);
        return vec![Compared::Different(Difference {
            what,
            ours: json!(own.len()),
            theirs: json!(other.len()),
        })];
    }
    if !rows.is_empty() {
        return rows.into_iter().map(Compared::Known).collect();
    }
    let throws =
        own.iter().filter(|says| says.last().is_some_and(|last| last.starts_with("throws "))).count();
    vec![Compared::Alike(format!("{} of 10 calls throw", 10 * throws / own.len().max(1)))]
}

/// The end of a call without what belongs to this program alone: the error, or what the value is.
fn kind(says: &[String]) -> String {
    let last = says.last().map_or("", String::as_str);
    let words: Vec<&str> = last.split(' ').take(2).collect();
    match words[..] {
        [name, kind] if name.starts_with('#') => kind.to_string(),
        ["throws", ..] => words.join(" "),
        _ => "a value".to_string(),
    }
}

/// The comparison, as `cargo xtask differential wasm/js-api` calls it.
pub fn run(
    runner: &Program,
    inputs: &BTreeMap<String, PathBuf>,
    found: &std::path::Path,
    (seed, seconds): (u64, u64),
    cases: &[PathBuf],
) -> Result<bool> {
    let text = serde_json::to_string(&prelude())?;
    let script = programs::ENGINE.replace("\"PRELUDE\"", &text);
    let mut theirs = vec![];
    for engine in ALL {
        let directory =
            inputs.get(engine.name).with_context(|| format!("no --input {}=<directory>", engine.name))?;
        theirs.push((engine, engine.program_of(directory, &script)?));
    }
    std::fs::create_dir_all(found).with_context(|| format!("making {}", found.display()))?;
    let prelude_file = found.join("prelude.js");
    std::fs::write(&prelude_file, prelude())
        .with_context(|| format!("writing {}", prelude_file.display()))?;
    let prelude_file = std::path::absolute(&prelude_file)?;
    let sides = || Api::new(runner, &theirs, prelude_file.clone());
    if !cases.is_empty() {
        return again(&mut sides(), cases);
    }
    Search { seed, seconds, found, field: "lines" }.run(sides, known::LEFT_OUT)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR8: what a call gives, throws and asks has to be the same in the same order, for each call of a program. A difference is known only of the engine and for the calls that a row is about, and only when nothing else
    /// differs.
    #[test]
    fn other_lines_are_differences() {
        let answer = |says: &[&[&str]]| json!({ "says": says });
        let call = "say(() => i1?.exports.f0(told('i', 3)));";
        let ends = |engine: &Engine, program: &[&str], ours: &Value, theirs: &Value| -> Vec<String> {
            let of = |compared| match compared {
                Compared::Alike(_) => "alike".to_string(),
                Compared::Known(row) => row.to_string(),
                Compared::NoAnswer(why) => why,
                Compared::Different(_) => "different".to_string(),
            };
            compared(engine, program, ours, theirs).into_iter().map(of).collect()
        };
        let good = answer(&[&["i is asked for its value", "5"]]);
        assert_eq!(ends(&V8, &[call], &good, &good), ["alike"]);
        for other in [
            answer(&[&["i is asked for its value", "6"]]),
            answer(&[&["i is asked for its value", "5n"]]),
            answer(&[&["i is asked for its value", "throws TypeError"]]),
            answer(&[&["5"]]),
            answer(&[&["5", "i is asked for its value"]]),
            answer(&[&[]]),
            answer(&[]),
            answer(&[&["i is asked for its value", "5"], &["5"]]),
            json!({ "stopped": "SyntaxError" }),
            json!({ "crashed": "the shell ended" }),
        ] {
            for engine in ALL {
                assert_eq!(ends(engine, &[call], &good, &other), ["different"], "{other}");
                assert_eq!(ends(engine, &[call], &other, &good), ["different"], "{other}");
            }
        }
        // A row is about an engine, and about a call.
        let options = "say(() => WebAssembly.validate(bytes('00'), noticed('o', { builtins: [] })));";
        let (ours, theirs) = (
            answer(&[&["o.builtins", "o.importedStringConstants", "true"]]),
            answer(&[&["o.importedStringConstants", "o.builtins", "true"]]),
        );
        assert_eq!(ends(&JAVASCRIPTCORE, &[options], &ours, &theirs), ["wasm/order-of-the-options"]);
        assert_eq!(ends(&JAVASCRIPTCORE, &[call], &ours, &theirs), ["different"]);
        assert_eq!(
            ends(
                &JAVASCRIPTCORE,
                &[options],
                &ours,
                &answer(&[&["o.importedStringConstants", "o.builtins", "false"]])
            ),
            ["different"]
        );
        let exception = "var x2 = say(() => new WebAssembly.Exception(a1, [1, 2])); // a long payload";
        let (ours, theirs) =
            (answer(&[&["throws TypeError"]]), answer(&[&["#1.1 Exception.prototype {  }"]]));
        assert_eq!(ends(&SPIDERMONKEY, &[exception], &ours, &theirs), ["wasm/payloads-that-are-too-long"]);
        assert_eq!(ends(&V8, &[exception], &ours, &theirs), ["different"]);
        // Behind a call that both end in the same way the comparison goes on, and it stops where the two go on with other objects.
        let program = [options, call];
        let (ours, theirs) = (
            answer(&[&["o.builtins", "o.importedStringConstants", "true"], &["1"]]),
            answer(&[&["o.importedStringConstants", "o.builtins", "true"], &["2"]]),
        );
        assert_eq!(ends(&SPIDERMONKEY, &program, &ours, &theirs), ["different"]);
        let (ours, theirs) =
            (answer(&[&["throws TypeError"], &["1"]]), answer(&[&["#1.1 Exception.prototype {  }"], &["2"]]));
        assert_eq!(
            ends(&SPIDERMONKEY, &[exception, call], &ours, &theirs),
            ["wasm/payloads-that-are-too-long"]
        );
    }

    /// spec 016 FR8: a program makes modules and calls what they export, and nothing that it writes is the same for every seed.
    #[test]
    fn programs_call_what_modules_export() {
        let programs: Vec<Vec<String>> =
            (0..400).map(|seed| programs::program(&mut Random::new(seed))).collect();
        let others: BTreeSet<&Vec<String>> = programs.iter().collect();
        assert!(others.len() > 390, "{}", others.len());
        let calls = [
            "new WebAssembly.Module(",
            "new WebAssembly.Instance(",
            "new WebAssembly.Memory(",
            "new WebAssembly.Table(",
            "new WebAssembly.Global(",
            "new WebAssembly.Tag(",
            "new WebAssembly.Exception(",
            "Module.exports(",
            "Module.imports(",
            "Module.customSections(",
            "WebAssembly.validate(",
            ".get(",
            ".set(",
            ".grow(",
            ".value",
            ".getArg(",
            ".is(",
            "exports.f0(",
            "builtins: ['js-string']",
            ".buffer",
        ];
        for call in calls {
            let count =
                programs.iter().filter(|program| program.iter().any(|line| line.contains(call))).count();
            assert!(count >= 8, "{call}: {count} of 400");
        }
    }
}
