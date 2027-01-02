//! What is known of an engine, by the case of `tests/profiles/wasm/` that shows it: which programs it is about, by what they say that they have, and what is left of an answer without that. Two answers that are the same without it are
//! explained.

use super::programs::{AS_VALUES, BETWEEN, MARKED, NOTICED, REFUSED};
use crate::engines::{Engine, JAVASCRIPTCORE, SPIDERMONKEY, V8};

struct Row {
    case: &'static str,
    engines: &'static [&'static Engine],
    feature: &'static str,
    /// What is left of both answers.
    rest: fn(&[String], &[String]) -> [Vec<String>; 2],
}

/// Up to the first difference both are the same by what a difference is, and behind it each goes on in its own way.
fn nothing(_: &[String], _: &[String]) -> [Vec<String>; 2] {
    [vec![], vec![]]
}

/// A promise that is waited for is asked another number of times.
fn without_questions(ours: &[String], theirs: &[String]) -> [Vec<String>; 2] {
    [ours, theirs].map(|says| says.iter().filter(|line| !line.ends_with(": constructor")).cloned().collect())
}

const ROWS: &[Row] = &[
    Row {
        case: "wasm/waiting-for-a-promise",
        engines: &[&V8, &SPIDERMONKEY, &JAVASCRIPTCORE],
        feature: NOTICED,
        rest: without_questions,
    },
    Row { case: "wasm/waiting-for-a-promise", engines: &[&V8], feature: REFUSED, rest: nothing },
    Row { case: "wasm/waiting-for-a-promise", engines: &[&V8], feature: AS_VALUES, rest: nothing },
    Row { case: "wasm/waiting-for-a-promise", engines: &[&JAVASCRIPTCORE], feature: BETWEEN, rest: nothing },
    Row { case: "wasm/promising-and-suspending", engines: &[&V8], feature: MARKED, rest: nothing },
];

/// The row that explains why an engine says something else, if one does.
pub fn row(engine: &Engine, program: &[&str], ours: &[String], theirs: &[String]) -> Option<&'static str> {
    let has = |feature| program.first().is_some_and(|line| line.contains(feature));
    let is_about = |row: &&Row| row.engines.iter().any(|own| own.name == engine.name) && has(row.feature);
    let explains = |row: &&Row| {
        let [ours, theirs] = (row.rest)(ours, theirs);
        ours == theirs
    };
    ROWS.iter().filter(is_about).find(explains).map(|row| row.case)
}
