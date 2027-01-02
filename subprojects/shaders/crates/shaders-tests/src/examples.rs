//! `shaders/examples`: the examples of the texts of shaders, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17, spec 067 FR4).

use anyhow::Result;
use conformance::examples::{self, is_same};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::Value;

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    /// Where there is no result, any reason for that is right: a program says it in its own words. What the text leaves open the Lean has to say itself; a browser gives a number there, and is right.
    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let says_what_is_open =
            answer.get("error").is_some() || case.expected.get("open") == answer.get("open");
        if is_same(&case.expected, answer) && says_what_is_open {
            Verdict::pass()
        } else {
            Verdict::fail(format!("{answer} instead of {}", case.expected))
        }
    }
}
