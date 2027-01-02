//! `images/examples`: the examples of texts, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17), and Firefox, which `cargo xtask examples <text> --ask` asks for their answers. What is
//! asked is a file, and what is said how it's shown: how large an element is, and how bright the picture is in its four corners, the two above first and the left one first. That tells
//! which way up it is.

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Browser, Kind, Site};
use conformance::examples::{self, Asks, is_same};
use conformance::{Asked, Case, Inputs, Limits, Outcome, Over, Suite, Verdict};
use serde_json::{Value, json};

use crate::answers::{Ours, Pixels};
use crate::picture::Picture;

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let to = Pixels::of(case);
        let mut request = case.request.clone();
        request["to"] = json!(to.0);
        let answer = program.ask(&request)?;
        let ours = Ours::of(&answer, &std::fs::read(&to.0).unwrap_or_default());
        Ok(match ours.map(|ours| seen(ours.pictures.first(), ours.element)) {
            Err(why) => Verdict::fail(format!("no answer: {why:#}")),
            Ok(ours) if is_same(&case.expected, &ours) => Verdict::pass(),
            Ok(ours) => Verdict::fail(format!("{ours} instead of {}", case.expected)),
        })
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        unreachable!("a case is judged where it is asked")
    }
}

/// How an element shows a picture, in the words of `examples.js`.
fn seen(picture: Option<&Picture>, size: [usize; 2]) -> Value {
    let Some(own) = picture else { return json!({ "error": "no picture" }) };
    let bright = |x: usize, y: usize| own.samples[4 * (y * own.width + x)] / 257;
    let (right, bottom) = (own.width - 1, own.height - 1);
    json!({ "size": size, "corners": [bright(0, 0), bright(right, 0), bright(0, bottom), bright(right, bottom)] })
}

const PAGE: &str = include_str!("examples.js");

/// Firefox with a page that shows one file after the other.
pub struct Firefox {
    browser: Browser,
    version: String,
}

impl Firefox {
    /// From the directory of its input.
    pub fn of(input: &Path) -> Result<Firefox> {
        let about = input.join("firefox/firefox/application.ini");
        let text = std::fs::read_to_string(&about).with_context(|| format!("reading {}", about.display()))?;
        let version = text.lines().find_map(|line| line.strip_prefix("Version="));
        let version = version.with_context(|| format!("no version in {}", about.display()))?.to_string();
        let limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };
        Ok(Firefox { browser: Browser::new(Kind::Firefox, input, Site::new(PAGE), limits), version })
    }
}

impl Asks for Firefox {
    fn name(&self) -> &str {
        "firefox"
    }

    fn version(&mut self) -> Result<String> {
        Ok(self.version.clone())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        match self.browser.ask::<Value>(request)? {
            Outcome::Answer(answer) => {
                ensure!(answer.is_object(), "Firefox answers {answer}");
                Ok(Some(answer))
            }
            other => bail!("Firefox gives no answer to {request}: {other:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17: our program's picture is told as the page tells what it sees, each corner at its place.
    #[test]
    fn corners_have_their_places() {
        let bytes: Vec<u8> = [1, 2, 3, 4, 5, 6].iter().flat_map(|own| [*own, 0, 0, 255]).collect();
        let picture = Picture::of_bytes(3, 2, 8, &bytes).unwrap();
        assert_eq!(seen(Some(&picture), [6, 4]), json!({ "size": [6, 4], "corners": [1, 3, 4, 6] }));
        assert!(is_same(&seen(None, [0, 0]), &json!({ "error": "another reason" })));
    }
}
