//! The suite `webgpu-calls`, the cases of `tests/profiles/webgpu-calls/` (spec 004 FR20, spec 026 FR15): what a browser does otherwise than WebGPU's text. The input is a program as `calls.rs` has them, on one line, and
//! a profile gives the answer to its last call.
//!
//! Browsers were asked for these when the cases were written, and the comments of each say which and when. The suite holds our page to the files, and `cargo xtask differential webgpu` holds each browser to what
//! they say of it, before it looks for anything else. `webgpu-tests compare webgpu … --ask <case>` prints a case with what the two browsers and our page give for it.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::calls::Program;
use crate::compare::{question, said};

pub struct Calls;

/// Where the cases are, from the root of the repository.
const FOLDER: &str = "tests/profiles/webgpu-calls";

/// What the rows of `docs/disagreements.md` call them.
pub fn row(name: &str) -> String {
    format!("webgpu-calls/{name}")
}

pub fn program(given: &Given) -> Result<Program> {
    serde_json::from_str(&given.input).context("the input is no program")
}

/// The cases by their names, in their order.
pub fn all(root: &Path) -> Result<Vec<(String, Given)>> {
    let folder = root.join(FOLDER);
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
        ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
        let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.to_string())?;
        program(&given).with_context(|| name.to_string())?;
        found.push((name.to_string(), given));
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

/// What a file has of the answers to a program: the one to its last call.
pub fn last(answers: &[Value]) -> Result<Vec<String>> {
    Ok(vec![answers.last().context("a program has a call")?.to_string()])
}

/// Hold a browser to what the files say of it. How many cases that were.
pub fn held(
    root: &Path,
    browser: &str,
    mut ask: impl FnMut(&Program) -> Result<Vec<Value>>,
) -> Result<usize> {
    let mut count = 0;
    for (name, given) in all(root)? {
        let Some(gives) = given.gives.get(browser) else { continue };
        let theirs = last(&ask(&program(&given)?).with_context(|| name.clone())?)?;
        if theirs != *gives {
            let (theirs, gives) = (theirs.join(", "), gives.join(", "));
            bail!("{browser} gives `{theirs}` for {name}, and the case says `{gives}`");
        }
        count += 1;
    }
    ensure!(count > 0, "no case says what {browser} does");
    Ok(count)
}

impl Suite for Calls {
    fn name(&self) -> &str {
        "webgpu-calls"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (name, given) in all(&inputs.own().join(".."))? {
            let request = question(&program(&given)?)?;
            cases.extend(given.gives.iter().map(|(profile, gives)| Case {
                id: format!("{name}/{profile}"),
                request: request.clone(),
                expected: json!({ "gives": gives, "notYet": given.not_yet.contains(profile) }),
            }));
        }
        Ok(cases)
    }

    /// Our page gives what the file says of a profile, or something else where it says `not yet`.
    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ours = match said(answer) {
            Ok(Ok(answers)) => last(&answers),
            Ok(Err(why)) => return Verdict::fail(why),
            Err(why) => Err(why),
        };
        let ours = match ours {
            Ok(ours) => ours,
            Err(why) => return Verdict::fail(format!("gives nothing that a file can have: {why:#}")),
        };
        match (json!(ours) == case.expected["gives"], case.expected["notYet"] == true) {
            (true, false) | (false, true) => Verdict::pass(),
            (true, true) => Verdict::fail("does so by now, and the file says `not yet`"),
            (false, false) => Verdict::fail(format!("gives {}", ours.join(", "))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 026 FR15, spec 004 FR20: our page has to give what a file says of a profile, and something else where the file says `not yet`.
    #[test]
    fn calls_of_a_profile_are_held_to_their_file() {
        let case = |gives: &str, is_not_yet: bool| Case {
            id: "one/firefox".into(),
            request: json!(null),
            expected: json!({ "gives": [gives], "notYet": is_not_yet }),
        };
        let answer = json!({ "printed": [r#"[{"gives":1},{"throws":"TypeError"}]"#] });
        let throws = r#"{"throws":"TypeError"}"#;
        assert_eq!(Calls.judge(&case(throws, false), &answer), Verdict::pass());
        assert_ne!(Calls.judge(&case(r#"{"gives":1}"#, false), &answer), Verdict::pass());
        assert_eq!(Calls.judge(&case(r#"{"gives":1}"#, true), &answer), Verdict::pass());
        assert_ne!(Calls.judge(&case(throws, true), &answer), Verdict::pass());
        assert_ne!(Calls.judge(&case(throws, false), &json!({ "printed": [] })), Verdict::pass());
    }

    /// spec 026 FR15, spec 004 FR20: a browser that gives something else than a file says of it is told, and one of which no file says anything.
    #[test]
    fn browsers_are_held_to_the_files_of_calls() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let of = |program_: &Program| -> Vec<Value> {
            let is_it = |(_, given): &(String, Given)| program(given).is_ok_and(|own| own == *program_);
            let (_, given) = all(&root).unwrap().into_iter().find(is_it).unwrap();
            vec![serde_json::from_str(&given.gives["firefox"][0]).unwrap()]
        };
        assert!(held(&root, "firefox", |program| Ok(of(program))).unwrap() > 3);
        assert!(held(&root, "firefox", |_| Ok(vec![json!({ "gives": "something else" })])).is_err());
        assert!(held(&root, "nobody", |_| Ok(Vec::new())).is_err());
    }
}
