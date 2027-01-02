//! `c-cpp/examples`: the examples of both texts, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17). Each is a program with every way in which it can end, as `programs` has them.

use anyhow::Result;
use conformance::examples;
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::Value;

use crate::programs;

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        programs::as_expected(&case.expected["ends"], answer)
    }
}
