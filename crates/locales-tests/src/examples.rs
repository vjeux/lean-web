//! The suite `intl-examples`: what the sentences of this part's texts ask for, written down before the Lean (spec 006 FR17), `spec-data/<text>/<version>/examples.txt`. The texts are those that `Cargo.toml` names.
//!
//! An example of UTS #35 brings the locale data that it is about, so that it says all that its answer rests on, and no release changes it. `"data"` has for each document its elements by their paths, as
//! `cldr::data::small` reads them, and what stands in braces under a path goes on with it:
//!
//! ```text
//! {"ask":"pattern","locale":"en","data":{"main/en":{"calendar[gregorian]/dateFormatItem":{"[yMMMd]":"d MMM y","[yM]":"M/y"}}},"skeletons":["yMMMMd"]}
//!   text {"patterns":["d MMMM y"]}
//! ```
//!
//! What can be asked is said in `Run.LocaleData` and `Run.Locales`. The data are read as the text says, and not as ICU does.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use cldr::data;
use conformance::{Case, Inputs, Status, Suite, Verdict, examples, excerpt};
use serde_json::{Value, json};

use crate::released::plain;

pub struct Examples;

/// The elements of a document by their paths: what is under a name goes on with it.
fn elements(above: &str, value: &Value, found: &mut BTreeMap<String, String>) -> Result<()> {
    match value {
        Value::String(text) => {
            ensure!(found.insert(above.to_string(), text.clone()).is_none(), "`{above}` is there twice");
        }
        Value::Object(own) => {
            own.iter().try_for_each(|(name, value)| elements(&format!("{above}{name}"), value, found))?;
        }
        _ => bail!("`{above}` has neither a text nor elements"),
    }
    Ok(())
}

/// The data of an example in the form in which the program reads a release.
fn release(version: &str, directory: &std::path::Path, of: &Value) -> Result<String> {
    let own = of.as_object().context("`data` has documents by their paths")?;
    let mut documents = BTreeMap::new();
    for (name, value) in own {
        let mut found = BTreeMap::new();
        elements("", value, &mut found)?;
        documents.insert(name.clone(), found);
    }
    data::write(version, &data::small(directory, &documents)?)
}

impl Suite for Examples {
    fn name(&self) -> &str {
        "intl-examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (version, directory) = *inputs.versions("cldr")?.first().context("the version set has one")?;
        let mut cases = examples::of_texts(&inputs.own().join("../spec-data"), inputs.texts())?;
        // What is wrong with the data of one says nothing of the others, and whoever writes many wants to know all of it.
        let mut wrong = Vec::new();
        for Case { id, request, .. } in &mut cases {
            // What an RFC says of a tag rests on no data, and the program wants some to read: the root alone.
            let none = json!({ "main/root": { "calendar[gregorian]/dateFormatItem[y]": "y" } });
            if let Some(own) = request.as_object_mut().map(|own| own.remove("data").unwrap_or(none)) {
                match release(version, directory, &own) {
                    Ok(release) => request["release"] = json!(release),
                    Err(why) => wrong.push(format!("{id}: {why:#}")),
                }
                request["by"] = json!("the text");
            }
        }
        ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
        Ok(cases)
    }

    /// An answer is the same to the last character, but for the quotation marks of a pattern, which can stand in several places. That something is refused is all that an example says of it, and why is ours.
    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let as_said = |of: &Value| {
            let mut of = of.clone();
            let all = of.get_mut("patterns").and_then(Value::as_array_mut);
            for pattern in all.into_iter().flatten() {
                if let Some(own) = pattern.as_str().map(plain) {
                    *pattern = json!(own);
                }
            }
            if let Some(why) = of.get_mut("refused") {
                *why = json!(true);
            }
            of
        };
        match as_said(answer) {
            ours if ours == as_said(&case.expected) => Verdict::pass(),
            ours if ours.is_object() => {
                Verdict::fail(excerpt(&format!("{answer}, and the text has {}", case.expected)))
            }
            _ => {
                Verdict { status: Status::Crash, why: format!("no answer: {}", excerpt(&answer.to_string())) }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17: what is under a name goes on with it, and nothing else is a text.
    #[test]
    fn an_example_says_its_data_by_paths() {
        let read = |value: Value| {
            let mut found = BTreeMap::new();
            elements("", &value, &mut found).map(|()| found.into_iter().collect::<Vec<_>>())
        };
        let found = read(json!({ "a[b]/c": { "[d]": "1", "[e]/f": "2" }, "g": "" })).unwrap();
        let expected = [("a[b]/c[d]", "1"), ("a[b]/c[e]/f", "2"), ("g", "")];
        assert_eq!(found, expected.map(|(path, text)| (path.to_string(), text.to_string())));
        assert!(read(json!({ "a": 1 })).is_err() && read(json!({ "a": { "b": "" }, "ab": "" })).is_err());
    }

    /// spec 006 FR17: a pattern is the same wherever its quotation marks stand, and anything else to the last character.
    #[test]
    fn answers_are_held_to_the_text() {
        let status = |expected: Value, answer: Value| {
            let case = Case { id: "a/b/1".into(), request: Value::Null, expected };
            Examples.judge(&case, &answer).status
        };
        assert_eq!(
            status(json!({ "patterns": ["d 'de' M"] }), json!({ "patterns": ["d' de 'M"] })),
            Status::Pass
        );
        assert_eq!(
            status(json!({ "patterns": ["d de M"] }), json!({ "patterns": ["d' de 'M"] })),
            Status::Fail
        );
        assert_eq!(status(json!({ "text": "a" }), json!({ "text": "a" })), Status::Pass);
        assert_eq!(status(json!({ "text": "a" }), json!({ "text": "a " })), Status::Fail);
        assert_eq!(status(json!({ "text": null }), json!({ "text": "a" })), Status::Fail);
        assert_eq!(status(json!({ "text": "a" }), json!(null)), Status::Crash);
    }
}
