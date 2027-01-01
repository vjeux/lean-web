//! What both sides answer to a case, whether that is the same, and a smaller case where it is not.

use std::collections::BTreeMap;
use std::time::Instant;

use anyhow::Result;
use conformance::{Outcome, Program, Worker};
use serde_json::{Value, json};

use super::{LIMITS, SMALLER, case};
use crate::binary::Random;
use crate::engines::{Engine, LIMIT};
use crate::operators;

/// What came of a case.
pub enum Compared {
    /// Both ended like this.
    Alike(String),
    /// The engine does otherwise, as this row of the disagreements says.
    Known(&'static str),
    /// One of them took too long or too much memory, so there is nothing to compare.
    NoAnswer(String),
    Different(Difference),
}

pub struct Difference {
    /// What differs: while a case is made smaller, this stays.
    what: String,
    ours: Value,
    theirs: Value,
}

impl std::fmt::Display for Difference {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let short = |value: &Value| value.to_string().chars().take(500).collect::<String>();
        write!(f, "{}\n  here  {}\n  there {}", self.what, short(&self.ours), short(&self.theirs))
    }
}

/// An answer, or why there is none.
pub fn ask(side: &mut Worker, request: &Value) -> Result<Result<Value, String>> {
    Ok(match side.ask(request)? {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => Err("too slow".to_string()),
        Outcome::OutOfMemory(_) => Err("too much memory".to_string()),
        Outcome::Broken(why) => Ok(json!({ "crashed": why })),
    })
}

pub struct Sides {
    engine: &'static Engine,
    pub ours: Worker,
    pub theirs: Worker,
}

impl Sides {
    pub fn new(engine: &'static Engine, runner: &Program, theirs: &Program) -> Sides {
        Sides {
            engine,
            ours: Worker::new(runner.clone(), LIMITS),
            theirs: Worker::new(theirs.clone(), LIMITS),
        }
    }

    pub fn compare(&mut self, case: &Value) -> Result<Compared> {
        let theirs = match ask(&mut self.theirs, case)? {
            Ok(theirs) => theirs,
            Err(why) => return Ok(Compared::NoAnswer(format!("{}: {why}", self.engine.says))),
        };
        let Some(choices) = operators::choices(case["kind"].as_str().unwrap_or_default()) else {
            return Ok(match ask(&mut self.ours, case)? {
                Ok(ours) => compared(self.engine, case, ours, theirs),
                Err(why) => Compared::NoAnswer(format!("here: {why}")),
            });
        };
        let mut ours = Vec::new();
        for choice in 0..choices {
            let mut both = [Value::Null, Value::Null];
            for (answer, is_last) in both.iter_mut().zip([false, true]) {
                let mut request = case.clone();
                request["relaxed"] = json!(choice);
                request["last"] = json!(is_last);
                match ask(&mut self.ours, &request)? {
                    Ok(given) => *answer = given,
                    Err(why) => return Ok(Compared::NoAnswer(format!("here: {why}"))),
                }
            }
            ours.push(both);
        }
        Ok(match operators::is_allowed(self.engine, case, &ours, &theirs) {
            Ok(None) => Compared::Alike("allowed".into()),
            Ok(Some(row)) => Compared::Known(row),
            Err(what) => Compared::Different(Difference { what, ours: json!(ours), theirs }),
        })
    }

    /// The same difference with fewer choices, or with smaller ones.
    pub fn smaller(
        &mut self,
        tape: Vec<u64>,
        first: Value,
        difference: Difference,
    ) -> Result<(Value, Difference)> {
        let (mut tape, mut best) = (tape, (first, difference));
        let end = Instant::now() + SMALLER;
        let mut size = tape.len();
        while size > 0 {
            let mut at = 0;
            while at < tape.len() {
                if Instant::now() >= end {
                    return Ok(best);
                }
                let to = (at + size).min(tape.len());
                let without = [&tape[..at], &tape[to..]].concat();
                let zeros = [&tape[..at], &vec![0; to - at][..], &tape[to..]].concat();
                let mut is_shorter = false;
                for next in [without, zeros] {
                    if next == tape {
                        continue;
                    }
                    let case = case(&mut Random::again(next.clone()), self.engine);
                    if let Compared::Different(difference) = self.compare(&case)?
                        && difference.what == best.1.what
                    {
                        is_shorter = next.len() < tape.len();
                        (tape, best) = (next, (case, difference));
                        break;
                    }
                }
                if !is_shorter {
                    at = to;
                }
            }
            size /= 2;
        }
        Ok(best)
    }
}

/// How two answers differ, if they do.
fn compared(engine: &Engine, case: &Value, mut ours: Value, theirs: Value) -> Compared {
    // The answer here says it of a valid module, and the engine doesn't.
    let odd_labels = ours.as_object_mut().and_then(|answer| answer.remove("labels")).is_some();
    let different = |what: String, ours: &Value, theirs: &Value| {
        Compared::Different(Difference { what, ours: ours.clone(), theirs: theirs.clone() })
    };
    let first = |answer: &Value| {
        answer.as_object().and_then(|object| object.keys().next().cloned()).unwrap_or_default()
    };
    let sides = [("here", &ours), (engine.says, &theirs)];
    if let Some(side) = sides.iter().find(|(_, answer)| answer.get("crashed").is_some()) {
        return different(format!("a crash of {}", side.0), &ours, &theirs);
    }
    let kinds = ["malformed", "invalid", "needs", "limit"];
    let here = kinds.into_iter().find(|kind| ours.get(kind).is_some());
    let is_changed = case["kind"] == "changed";
    match (here, theirs["refused"].as_str()) {
        // A generator that writes what is not valid is a mistake of its own.
        (Some(_), Some(_)) if !is_changed => {
            return different("a program that is not valid".into(), &ours, &theirs);
        }
        // `validate` has an answer for any bytes.
        (_, Some(why)) if why.starts_with("validate throws") => match engine.refuses_for(why, odd_labels) {
            Some(known) => return explained(known),
            None => return different(format!("`validate` of {} throws", engine.says), &ours, &theirs),
        },
        (Some(kind), Some(_)) => return Compared::Alike(kind.into()),
        (Some(kind), None) => {
            if let Some(row) = engine.row(&ours, &bytes(&case["modules"][0])) {
                return Compared::Known(row);
            }
            let name = ours[kind].as_str().and_then(|why| why.split(' ').next()).unwrap_or_default();
            return different(format!("{kind}: {name}, and {} takes it", engine.says), &ours, &theirs);
        }
        (None, Some(why)) => match engine.refuses_for(why, odd_labels) {
            Some(known) => return explained(known),
            None => return different(format!("{} refuses it", engine.says), &ours, &theirs),
        },
        (None, None) if is_changed => return Compared::Alike("valid".into()),
        (None, None) => {}
    }
    let end = |own: &Value, other: &Value| match (own["trap"].as_str(), other["trap"].as_str()) {
        (Some(own), Some(other)) if engine.is_called(own, other) => {
            Some(own.split(' ').next().unwrap_or_default().to_string())
        }
        (None, None) if own == other && own.get("broken").is_none() => Some(first(own)),
        _ => None,
    };
    if let (Some(own), Some(other)) = (ours.get("start"), theirs.get("start")) {
        return match end(own, other) {
            Some(end) => Compared::Alike(format!("no instance, {end}")),
            None => different(format!("the start: {} here, {} there", first(own), first(other)), own, other),
        };
    }
    let (Some(own), Some(other)) = (ours["calls"].as_array(), theirs["calls"].as_array()) else {
        let what = format!("no calls: {} here, {} there", first(&ours), first(&theirs));
        return different(what, &ours, &theirs);
    };
    if own.len() != other.len() {
        return different(format!("{} calls here, {} there", own.len(), other.len()), &ours, &theirs);
    }
    let mut ends = BTreeMap::new();
    for (i, (own, other)) in own.iter().zip(other).enumerate() {
        if own.get("limit").is_some() {
            return Compared::NoAnswer("here: too many steps".into());
        }
        let Some(end) = end(own, other) else {
            let what = format!("a call: {} here, {} there", first(own), first(other));
            return different(what, &json!([i, case["calls"][i], own]), other);
        };
        *ends.entry(end).or_insert(0) += 1;
    }
    for part in ["memories", "tables"] {
        if ours[part] != theirs[part] {
            return different(format!("the {part}"), &ours[part], &theirs[part]);
        }
    }
    // An end that is no value says most about a program.
    let end = ends.into_iter().min_by_key(|(name, count)| (name == "values", *count));
    Compared::Alike(end.map_or_else(|| "no calls".to_string(), |(name, _)| name))
}

/// What a refusal of a valid module is by its reason: known by a row of the disagreements, or right, since the JavaScript Interface has the limit itself.
fn explained(why: &'static str) -> Compared {
    match why {
        LIMIT => Compared::Alike(LIMIT.into()),
        row => Compared::Known(row),
    }
}

/// The bytes that are written in hexadecimal digits.
fn bytes(digits: &Value) -> Vec<u8> {
    let digits = digits.as_str().unwrap_or_default();
    (0..digits.len() / 2).filter_map(|i| u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).ok()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::{JAVASCRIPTCORE, SPIDERMONKEY, V8};

    /// spec 016 FR8: only the same end, the same values and the same memories and tables are alike, and a module is refused by both or by none.
    #[test]
    fn other_answers_are_differences() {
        let program = json!({ "kind": "program", "calls": [{ "name": "f" }] });
        let answer = |call: Value| json!({ "calls": [call], "memories": [[1, 2]], "tables": [["null"]] });
        let good = answer(json!({ "values": ["i32:1"] }));
        let is_alike = |case: &Value, ours: &Value, theirs: &Value| {
            matches!(compared(&V8, case, ours.clone(), theirs.clone()), Compared::Alike(_))
        };
        assert!(is_alike(&program, &good, &good));
        assert!(is_alike(
            &program,
            &answer(json!({ "trap": "cast" })),
            &answer(json!({ "trap": "illegal cast" }))
        ));
        let start = |end: Value| json!({ "start": end });
        assert!(is_alike(
            &program,
            &start(json!({ "exception": true })),
            &start(json!({ "exception": true }))
        ));
        assert!(!is_alike(
            &program,
            &start(json!({ "exception": true })),
            &start(json!({ "exhausted": "frames" }))
        ));
        let mut other_memory = good.clone();
        other_memory["memories"] = json!([[1, 3]]);
        let mut other_table = good.clone();
        other_table["tables"] = json!([["f1"]]);
        // An answer that is one call short, or one too long, is another one, whatever the calls give that both have.
        let mut longer = good.clone();
        longer["calls"] = json!([{ "values": ["i32:1"] }, { "values": ["i32:1"] }]);
        assert!(!is_alike(&program, &longer, &good));
        for other in [
            answer(json!({ "values": ["i32:2"] })),
            answer(json!({ "values": [] })),
            answer(json!({ "trap": "unreachable" })),
            answer(json!({ "exhausted": "frames" })),
            answer(json!({ "broken": "TypeError" })),
            longer,
            other_memory,
            other_table,
            json!({ "refused": "x" }),
            json!({ "crashed": "x" }),
            json!({ "unlinkable": "x" }),
            start(json!({ "trap": "unreachable" })),
        ] {
            assert!(!is_alike(&program, &good, &other), "{other}");
        }
        // The JavaScript Interface has a limit for that, so it is right.
        let limit = "initial table size (10000001 elements) is larger than implementation limit (10000000 elements) @+13";
        assert!(is_alike(&program, &good, &json!({ "refused": limit })));
        let changed = json!({ "kind": "changed", "modules": ["00"] });
        let (done, refused) = (json!({ "done": true }), json!({ "refused": "x" }));
        let malformed = json!({ "malformed": "utf8", "place": 0 });
        assert!(is_alike(&changed, &done, &done) && is_alike(&changed, &malformed, &refused));
        assert!(!is_alike(&changed, &done, &refused) && !is_alike(&changed, &malformed, &done));
        // What a generator writes for itself has to be valid.
        assert!(!is_alike(&program, &malformed, &refused));
        // `validate` says no, and does not throw. One engine throws for some bytes that are no module, which is known of it.
        let throws = json!({ "refused": "validate throws out of memory" });
        let is_known = |engine: &Engine, ours: &Value| {
            matches!(compared(engine, &changed, ours.clone(), throws.clone()), Compared::Known(_))
        };
        assert!(!is_alike(&changed, &malformed, &throws));
        assert!(is_known(&SPIDERMONKEY, &malformed) && !is_known(&V8, &malformed));
        // Labels that JavaScriptCore does not take, in a module that has them.
        let label = json!({ "refused": "delegate target isn't a try block, in function at index 0" });
        for (ours, is_so) in [(json!({ "done": true, "labels": true }), true), (done.clone(), false)] {
            let known = compared(&JAVASCRIPTCORE, &changed, ours, label.clone());
            assert_eq!(matches!(known, Compared::Known(_)), is_so);
        }
        assert!(is_alike(&changed, &json!({ "done": true, "labels": true }), &done));
    }
}
