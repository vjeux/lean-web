//! `unicode-examples`: what the sentences of the annexes ask for, written down before the Lean (spec 006 FR17), `spec-data/<text>/<version>/examples.txt`. The texts are those that `Cargo.toml` names.
//!
//! An example without a `"version"` is about the version of the standard that the version set has. A `"text"` is written as its characters, or as the numbers of these where JSON has no character, as for half of a surrogate pair.

use anyhow::{Context as _, Result};
use conformance::{Case, Inputs, Suite, Verdict, examples, excerpt};
use serde_json::{Value, json};

use crate::clusters;

pub struct Examples;

/// The request that the program reads: a text by its numbers, with a version.
fn request(version: &str, asked: &Value) -> Result<Value> {
    let mut request = asked.clone();
    if let Some(text) = asked["text"].as_str() {
        request["text"] = text.chars().map(u32::from).collect();
    }
    request.as_object_mut().context("a request is an object")?.entry("version").or_insert(json!(version));
    Ok(request)
}

impl Suite for Examples {
    fn name(&self) -> &str {
        "unicode-examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (version, _) = *inputs.versions("unicode")?.first().context("the version set has one")?;
        let mut cases = examples::of_texts(&inputs.own().join("../../../spec-data"), inputs.texts())?;
        for case in &mut cases {
            case.request = request(version, &case.request).with_context(|| case.id.clone())?;
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match answer {
            _ if case.expected["texts"].is_array() => clusters::judge(case, answer),
            own if *own == case.expected => Verdict::pass(),
            own => Verdict::fail(excerpt(&format!("{own}, and the text has {}", case.expected))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17: a text is given to the program by its numbers, and one that is written so stays as it is; so does a version that an example names.
    #[test]
    fn a_text_is_given_by_its_numbers() {
        let asked = json!({ "ask": "breaks", "of": "lines", "text": "a😀" });
        let expected =
            json!({ "ask": "breaks", "of": "lines", "text": [0x61, 0x1F600], "version": "18.0.0" });
        assert_eq!(request("18.0.0", &asked).unwrap(), expected);
        let asked = json!({ "ask": "breaks", "text": [0xD800], "version": "17.0.0" });
        assert_eq!(request("18.0.0", &asked).unwrap(), asked);
        assert!(request("1", &json!("breaks")).is_err());
    }
}
