//! Programs for the JavaScript API that nobody wrote, on the semantics and on V8, SpiderMonkey and JavaScriptCore at once (spec 016 FR8): `wasm/js-api`. What each call gives, throws and asks of its operands has to be the same.
//! Where one engine is alone it may be one of the things that are known of it (`docs/disagreements.md`), and where all three are against us we are wrong, or the text is.

use std::collections::BTreeSet;

use serde_json::{Value, json};

use super::programs::{Kind, no_answer};
use super::search::{Compared, Difference};
use crate::binary::Random;
use crate::engines::Engine;

mod known;
mod modules;
mod programs;

#[derive(Clone, Copy)]
pub struct Api;

impl Kind for Api {
    fn prelude(self) -> String {
        let digits: String = modules::objects().iter().map(|byte| format!("{byte:02x}")).collect();
        programs::PRELUDE.replace("OBJECTS", &digits)
    }

    fn program(self, random: &mut Random) -> Vec<String> {
        programs::program(random)
    }

    fn compared(self, engine: &Engine, program: &[&str], ours: &Value, theirs: &Value) -> Vec<Compared> {
        compared(engine, program, ours, theirs)
    }

    fn left_out(self) -> &'static [&'static str] {
        known::LEFT_OUT
    }
}

/// What each call says, in the answer of a side: the calls of the program in their order.
fn says(answer: &Value) -> Option<Vec<Vec<String>>> {
    serde_json::from_value(answer.get("says")?.clone()).ok()
}

/// How what an engine says differs from what is said here, if it does. What is known of the engine is left behind, as long as both go on with the same objects.
fn compared(engine: &Engine, program: &[&str], ours: &Value, theirs: &Value) -> Vec<Compared> {
    let (Some(own), Some(other)) = (says(ours), says(theirs)) else {
        return no_answer(engine, ours, theirs);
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

#[cfg(test)]
mod tests {
    use super::super::programs::ALL;
    use super::*;
    use crate::engines::{JAVASCRIPTCORE, SPIDERMONKEY, V8};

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
