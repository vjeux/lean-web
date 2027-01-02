//! The examples of the web's texts, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17): what a page prints, as a sentence says it or as three browsers do it, and what `lean-web-page` makes of the same page.
//!
//! An example is a page by the HTML of its body and a script, `{"html": "<input id=i>", "script": "i.focus(); …"}`, and its answer what the script prints, `{"printed": ["…"]}`. The script is a module's
//! body: it can wait. Beside what a page has it knows
//!
//! - `print(…)`, a line of the answer;
//! - `act(["down", "a"], …)`, what somebody before the browser does: keys, the mouse, fingers, an input method (`crates/browsers/src/user.rs`). It goes on when the browser has dealt with it;
//! - `heard("keydown", "click", …)`, which writes down each event of these types from then on, and `told()`, which gives what was written down since the last time, as one line: an event by its type and
//!   its target (its `id`, or its name), with what `tell` has for the type;
//! - `later()`, a promise that is fulfilled when the tasks that are queued have run.
//!
//! A page that throws something has `{"throws": "TypeError"}`.

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use browsers::{Browser, Kind, Site};
use conformance::examples::{self, Asks};
use conformance::{Case, Inputs, Limits, Outcome, Status, Suite, Verdict, excerpt};
use serde_json::{Value, json};

/// What the script of an example knows besides what a page has, for the browsers and for our page.
pub const KNOWN: &str = include_str!("example.js");

/// How a browser is asked: the page is in the document of the question itself, since somebody is before that one. What is left of it goes when it has said what it prints.
const ASKED: &str = r#"
async function answer({ html, script }) {
  const printed = [], before = new Set(document.body.childNodes);
  const place = document.createElement("div");
  place.innerHTML = html;
  const own = [...place.childNodes];
  document.body.append(...own);
  const print = (...all) => { printed.push(all.map((one) => `${one}`).join(" ")); };
  try {
    await Object.getPrototypeOf(async () => {}).constructor("print", "act", "heard", "told", "later", "tell", script)(print, act, heard, told, later, tell);
  } catch (error) {
    // What nobody can do with this browser is no answer of its page.
    if (error.message?.includes("has no way")) throw error;
    return { throws: error.name ?? String(error) };
  } finally {
    unheard();
    for (const one of [...document.body.childNodes]) if (!before.has(one)) one.remove();
    document.activeElement?.blur?.();
    await later();
  }
  return { printed };
}
"#;

pub struct Examples;

/// A page for `lean-web-page`: the same script in a page of its own.
fn page(example: &Value) -> Result<String> {
    let of =
        |name: &str| example[name].as_str().with_context(|| format!("an example of a page has `{name}`"));
    let (html, script) = (of("html")?, of("script")?);
    if script.contains("</script") {
        bail!("the script of an example can not have `</script`");
    }
    Ok(format!(
        "<!DOCTYPE html><body>{html}<script>{KNOWN}\n(async () => {{\n{script}\n}})().catch((error) => {{ print('throws ' + (error.name ?? error)); }});</script>"
    ))
}

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = examples::of_texts(&inputs.own().join("../spec-data"), inputs.texts())?;
        for case in &mut all {
            let html = page(&case.request).with_context(|| case.id.clone())?;
            case.request = json!({ "files": [["index.html", "text/html; charset=utf-8", html]] });
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }
}

/// What our page shows beside what is right.
fn judge(expected: &Value, answer: &Value) -> Verdict {
    let Some(printed) = answer["printed"].as_array() else {
        let why = answer["stopped"]
            .as_str()
            .or(answer["unsupported"].as_str())
            .unwrap_or("no answer that can be read");
        return Verdict { status: Status::Crash, why: excerpt(why) };
    };
    let ours: Vec<&str> = printed.iter().filter_map(Value::as_str).collect();
    if let Some(thrown) = expected["throws"].as_str() {
        let said = format!("throws {thrown}");
        return match ours.last() == Some(&&*said) {
            true => Verdict::pass(),
            false => {
                Verdict::fail(excerpt(&format!("it does not throw {thrown}, and prints {}", json!(ours))))
            }
        };
    }
    let right: Vec<&str> =
        expected["printed"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if ours == right && answer["errors"].as_array().is_none_or(Vec::is_empty) {
        return Verdict::pass();
    }
    Verdict::fail(excerpt(&format!(
        "prints {}, and {} is right; uncaught: {}",
        json!(ours),
        json!(right),
        answer["errors"]
    )))
}

/// A browser with somebody before it.
pub struct Asked {
    kind: Kind,
    version: String,
    browser: Browser,
}

impl Asked {
    /// From the directory of its input, `…/chromium/159.0.8154.112`.
    pub fn of(directory: &Path) -> Result<Asked> {
        let part = |path: &Path| path.file_name().and_then(|name| name.to_str()).map(str::to_string);
        let version = part(directory).context("a version")?;
        let kind = Kind::named(&directory.parent().and_then(part).context("the name of an input")?)?;
        let limits = Limits { steps: 0, time: Duration::from_secs(30), memory: 8_192 };
        let site = Site::new(format!("{KNOWN}\n{ASKED}"));
        Ok(Asked { kind, version, browser: Browser::new(kind, directory, site, limits).with_a_user() })
    }
}

impl Asks for Asked {
    fn name(&self) -> &str {
        match self.kind {
            Kind::Chromium => "chromium",
            Kind::Firefox => "firefox",
            Kind::Webkit => "webkit",
        }
    }

    fn version(&mut self) -> Result<String> {
        Ok(self.version.clone())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        Ok(match self.browser.ask(request)? {
            Outcome::Answer(said) => Some(said),
            // WebKit's build has no way for an input method, and says so.
            Outcome::Broken(why) if why.contains("has no way") => None,
            other => bail!("{} gives no answer to {request}: {other:?}", self.name()),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17: a page prints what is right or it is wrong, and one that stops or that throws something else is no pass.
    #[test]
    fn an_example_is_held_to_what_is_right() {
        let of = |expected: Value, answer: Value| judge(&expected, &answer).status;
        let right = json!({ "printed": ["a", "b"] });
        assert_eq!(of(right.clone(), json!({ "printed": ["a", "b"], "errors": [] })), Status::Pass);
        assert_eq!(of(right.clone(), json!({ "printed": ["b", "a"], "errors": [] })), Status::Fail);
        assert_eq!(of(right.clone(), json!({ "printed": ["a", "b"], "errors": ["Error"] })), Status::Fail);
        assert_eq!(of(right, json!({ "unsupported": "a step" })), Status::Crash);
        let throws = json!({ "throws": "TypeError" });
        assert_eq!(of(throws.clone(), json!({ "printed": ["a", "throws TypeError"] })), Status::Pass);
        assert_eq!(of(throws, json!({ "printed": ["throws RangeError"] })), Status::Fail);
        let page = page(&json!({ "html": "<input>", "script": "print(1)" })).unwrap();
        assert!(page.starts_with("<!DOCTYPE html><body><input><script>") && page.contains("print(1)"));
        assert!(super::page(&json!({ "html": "", "script": "'</script>'" })).is_err());
        assert!(super::page(&json!({ "html": "" })).is_err());
    }
}
