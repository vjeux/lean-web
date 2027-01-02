//! The examples of texts (spec 006 FR17), each in the way that it is written: what browsers were asked, the program here is asked too.

use anyhow::Result;
use conformance::examples::{self, is_same};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde_json::Value;

use crate::{cookies, websocket};

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let ours = match case.request.get("cookies") {
            Some(_) => cookies::ours::answer(&mut |request| program.ask(request), &case.request)?,
            None => websocket::ours::answer(&mut |request| program.ask(request), &case.request)?,
        };
        Ok(match is_same(&case.expected, &ours) {
            true => Verdict::pass(),
            false => Verdict::fail(format!("{ours} instead of {}", case.expected)),
        })
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        unreachable!("a case is judged where it is asked")
    }
}
