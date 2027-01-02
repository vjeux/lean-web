//! Programs for WebAssembly that waits for promises, on the semantics and on V8, SpiderMonkey and JavaScriptCore at once (spec 016 FR8, FR5): `wasm/js-promise-integration`. Modules call imports that wait, several calls are under way
//! at once, and what happens, in its order and in its turn of the job queue, has to be the same.

use serde_json::{Value, json};

use super::programs::{Kind, no_answer};
use super::search::{Compared, Difference};
use crate::binary::Random;
use crate::engines::Engine;

mod known;
mod modules;
mod programs;

#[derive(Clone, Copy)]
pub struct Promises;

impl Kind for Promises {
    fn prelude(self) -> String {
        programs::PRELUDE.to_string()
    }

    fn program(self, random: &mut Random) -> Vec<String> {
        programs::program(random)
    }

    fn compared(self, engine: &Engine, program: &[&str], ours: &Value, theirs: &Value) -> Vec<Compared> {
        let says = |answer: &Value| serde_json::from_value::<Vec<String>>(answer.get("says")?.clone()).ok();
        let (Some(own), Some(other)) = (says(ours), says(theirs)) else {
            return no_answer(engine, ours, theirs);
        };
        if own == other {
            let waits = own.iter().filter(|line| line.contains(" goes on")).count();
            return vec![Compared::Alike(format!("{waits} calls that return a promise"))];
        }
        if let Some(row) = known::row(engine, program, &own, &other) {
            return vec![Compared::Known(row)];
        }
        let at = own
            .iter()
            .zip(&other)
            .position(|(own, other)| own != other)
            .unwrap_or(own.len().min(other.len()));
        let line = |lines: &[String]| lines.get(at).map_or("nothing".to_string(), |line| kind(line));
        let what = format!("{}: {}, and here {}", engine.says, line(&other), line(&own));
        let from = at.saturating_sub(2);
        let (ours, theirs) = (json!(own[from..]), json!(other[from..]));
        vec![Compared::Different(Difference { what, ours, theirs })]
    }
}

/// A line without the turn in which it is written, and without numbers.
fn kind(line: &str) -> String {
    let line = line.split_once(": ").map_or(line, |(_, line)| line);
    line.chars().filter(|c| !c.is_ascii_digit()).collect()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::super::programs::ALL;
    use super::*;
    use crate::engines::{JAVASCRIPTCORE, SPIDERMONKEY, V8};

    /// spec 016 FR8: what happens has to be the same, in the same order and in the same turn of the job queue. A difference is known only of the engine that a row is about, and only for a program that says it has what the row is about.
    #[test]
    fn another_order_is_a_difference() {
        let answer = |says: &[&str]| json!({ "says": says });
        let end = |engine: &Engine, program: &[&str], ours: &Value, theirs: &Value| -> String {
            match Promises.compared(engine, program, ours, theirs).remove(0) {
                Compared::Alike(_) => "alike".to_string(),
                Compared::Known(row) => row.to_string(),
                Compared::NoAnswer(why) => why,
                Compared::Different(_) => "different".to_string(),
            }
        };
        let good = answer(&["0: call 0", "0: i0.f0(1)", "0: 0 goes on", "2: 0 is fulfilled with 1"]);
        let others = [
            answer(&["0: call 0", "0: i0.f0(1)", "0: 0 goes on", "3: 0 is fulfilled with 1"]),
            answer(&["0: call 0", "0: 0 goes on", "0: i0.f0(1)", "2: 0 is fulfilled with 1"]),
            answer(&["0: call 0", "0: i0.f0(1)", "0: 0 goes on", "2: 0 is rejected with 1"]),
            answer(&["0: call 0", "0: i0.f0(1)", "0: 0 goes on"]),
            answer(&["0: call 0", "0: i0.f0(1)", "0: 0 goes on", "2: 0 is fulfilled with 1", "2: note 1"]),
            json!({ "stopped": "TypeError" }),
        ];
        for engine in ALL {
            assert_eq!(end(engine, &["start(); // "], &good, &good), "alike");
            for other in &others {
                assert_eq!(end(engine, &["start(); // "], &good, other), "different", "{other}");
                assert_eq!(end(engine, &["start(); // "], other, &good), "different", "{other}");
            }
        }
        // V8 throws what it refuses, where the promise is rejected with it.
        let refused = format!("start(); // {}", programs::REFUSED);
        let (ours, theirs) = (
            answer(&["0: 0 goes on", "1: 0 is rejected with TypeError"]),
            answer(&["0: 0 throws TypeError"]),
        );
        assert_eq!(end(&V8, &[&refused], &ours, &theirs), "wasm/waiting-for-a-promise");
        assert_eq!(end(&V8, &["start(); // "], &ours, &theirs), "different");
        assert_eq!(end(&SPIDERMONKEY, &[&refused], &ours, &theirs), "different");
        // All three ask a promise fewer times, and nothing else may differ with that.
        let noticed = format!("start(); // {}", programs::NOTICED);
        let ours = answer(&["0: constructor", "0: constructor", "2: 0 is fulfilled with 1"]);
        assert_eq!(
            end(&JAVASCRIPTCORE, &[&noticed], &ours, &answer(&["2: 0 is fulfilled with 1"])),
            "wasm/waiting-for-a-promise"
        );
        assert_eq!(
            end(&JAVASCRIPTCORE, &[&noticed], &ours, &answer(&["3: 0 is fulfilled with 1"])),
            "different"
        );
    }

    /// spec 016 FR8: the programs have all that can differ: imports that answer at once, later and with an error, calls back into the module, and every kind of handler, loop and call in their modules. Half of them have nothing for which
    /// an engine is known.
    #[test]
    fn programs_wait_in_many_ways() {
        let programs: Vec<Vec<String>> =
            (0..400).map(|seed| programs::program(&mut Random::new(seed))).collect();
        assert!(programs.iter().collect::<BTreeSet<_>>().len() > 390);
        let has = |text: &str| {
            programs.iter().filter(|program| program.iter().any(|line| line.contains(text))).count()
        };
        let things = [
            "new WebAssembly.Suspending(",
            "return later(",
            "return Promise.resolve(",
            "throw new WebAssembly.Exception(own",
            "throw new RangeError",
            "return p0.g",
            "follow('c'",
            "new Promise(() => {})",
            "thenable('t'",
            "() => i0.g",
            "a start function",
            "make(1,",
            programs::REFUSED,
            programs::NOTICED,
            programs::BETWEEN,
            programs::AS_VALUES,
            programs::MARKED,
        ];
        for thing in things {
            assert!(has(thing) >= 8, "{thing}: {} of 400", has(thing));
        }
        assert!(programs.iter().filter(|program| program[0] == "start(); // ").count() > 150);
        // The instructions by which a module calls, catches and goes round.
        let modules: Vec<Vec<u8>> =
            (0..400).map(|seed| modules::module(&mut Random::new(seed)).bytes).collect();
        for code in [0x03, 0x04, 0x08, 0x0A, 0x10, 0x11, 0x12, 0x14, 0x1F] {
            assert!(modules.iter().filter(|bytes| bytes.contains(&code)).count() > 100, "{code:#x}");
        }
    }
}
