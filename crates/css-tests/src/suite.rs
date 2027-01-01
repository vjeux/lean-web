//! A page of `tests/profiles/css/` asks a browser many questions, and its answers lie beside it, one file of JSON for each browser with a value for each question. A case is one of these questions,
//! `cascade/12`, in the order of their words, and says its question when it is wrong.
//!
//! **When a case is wrong.** The steps give something else than all browsers. Where the browsers differ it is enough that one of them gives the same, and what the others do is a line of
//! `docs/disagreements.md`.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Status, Suite, Verdict, excerpt};
use serde_json::{Value, json};

/// Where the pages are, from the project's `tests/`.
const PAGES: &str = "profiles/css";

/// The pages whose questions `lean-web-css` can answer.
const ASKED: [&str; 1] = ["cascade"];

const BROWSERS: [&str; 3] = ["chromium", "firefox", "webkit"];

pub struct Css;

/// What a browser answered: the file of this name in the page's directory, whose version is part of its name.
fn answers_of(page: &Path, browser: &str) -> Result<BTreeMap<String, Value>> {
    let begins = format!("{browser}-");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(page).with_context(|| format!("reading {}", page.display()))? {
        let path = entry?.path();
        let name = path.file_name().and_then(|name| name.to_str()).unwrap_or_default();
        if name.starts_with(&begins) && name.ends_with(".json") {
            found.push(path);
        }
    }
    ensure!(
        found.len() == 1,
        "{} has {} files with the answers of {browser}, and not one",
        page.display(),
        found.len()
    );
    let text = std::fs::read_to_string(&found[0])?;
    serde_json::from_str(&text).with_context(|| format!("in {}", found[0].display()))
}

/// The cases of a page. Each browser has to have an answer to each question.
fn cases_of(pages: &Path, name: &str) -> Result<Vec<Case>> {
    let page = pages.join(name);
    let of_each = BROWSERS.iter().map(|browser| answers_of(&page, browser)).collect::<Result<Vec<_>>>()?;
    let mut all = Vec::new();
    for (i, question) in of_each[0].keys().enumerate() {
        let shown = of_each
            .iter()
            .zip(BROWSERS)
            .map(|(answers, browser)| {
                answers
                    .get(question)
                    .cloned()
                    .with_context(|| format!("{browser} has no answer to “{question}” of {name}"))
            })
            .collect::<Result<Vec<Value>>>()?;
        all.push(Case {
            id: format!("{name}/{}", i + 1),
            request: json!({ "page": name, "question": question }),
            expected: json!({ "question": question, "shown": shown }),
        });
    }
    ensure!(
        of_each.iter().all(|answers| answers.len() == all.len()),
        "the browsers did not answer the same questions of {name}"
    );
    Ok(all)
}

fn judge(expected: &Value, answer: &Value) -> Verdict {
    let question = expected["question"].as_str().unwrap_or_default();
    let said = |status, why: String| Verdict { status, why: excerpt(&format!("“{question}” {why}")) };
    let Some(ours) = answer.get("gives") else {
        let why = answer["stopped"].as_str().unwrap_or("no answer that can be read");
        return said(Status::Crash, format!("stops: {why}"));
    };
    let shown = expected["shown"].as_array().cloned().unwrap_or_default();
    if shown.contains(ours) {
        return Verdict::pass();
    }
    let theirs: Vec<String> =
        shown.iter().zip(BROWSERS).map(|(value, browser)| format!("{value} ({browser})")).collect();
    said(Status::Fail, format!("gives {ours} and not {}", theirs.join(", ")))
}

impl Suite for Css {
    fn name(&self) -> &str {
        "css"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let pages = inputs.own().join(PAGES);
        let mut all = Vec::new();
        for name in ASKED {
            all.extend(cases_of(&pages, name)?);
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 022 FR5: it is enough to give what one browser gives, and an answer that is none is no pass.
    #[test]
    fn a_case_is_held_to_the_browsers() {
        let expected = json!({ "question": "a { b: c }", "shown": ["1px", "1px", "2px"] });
        let said = |answer: Value| {
            let verdict = judge(&expected, &answer);
            format!("{} {}", verdict.status.name(), verdict.why)
        };
        assert_eq!(said(json!({ "gives": "1px" })), "pass ");
        assert_eq!(said(json!({ "gives": "2px" })), "pass ");
        assert_eq!(
            said(json!({ "gives": "3px" })),
            "fail “a { b: c }” gives \"3px\" and not \"1px\" (chromium), \"1px\" (firefox), \"2px\" (webkit)"
        );
        assert_eq!(said(json!({ "stopped": "stuck" })), "crash “a { b: c }” stops: stuck");
        assert_eq!(said(json!({})), "crash “a { b: c }” stops: no answer that can be read");
    }
}
