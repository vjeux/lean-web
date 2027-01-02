//! The examples of texts (spec 006 FR17), each in the way that it is written: what browsers were asked, the program here is asked too.

use anyhow::Result;
use conformance::examples::{self, is_same};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde_json::Value;

use crate::{cookies, http3, websocket};

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let is_of = |name: &str| case.request.get(name).is_some();
        let ask = &mut |request: &Value| program.ask(request);
        let ours = if is_of("cookies") {
            cookies::ours::answer(ask, &case.request)?
        } else if is_of("http3") {
            http3::ours::answer(ask, &case.request)?
        } else if is_of("ask") {
            // A question to the program itself, which only the text has answered. Bytes stand there with blanks between their parts.
            let mut request = case.request.clone();
            if let Some(Value::String(bytes)) = request.get_mut("bytes") {
                bytes.retain(|own| own != ' ');
            }
            serde_json::json!({ "said": ask(&request)? })
        } else {
            websocket::ours::answer(ask, &case.request)?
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
