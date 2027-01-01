//! Files of test vectors in JSON, as Project Wycheproof and NIST's newer system write them: groups of tests with numbers.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::Case;
use serde_json::Value;

/// What a test and its group ask, each with what it is called besides the test's number, the request, and what is
/// expected.
pub type Asked<Name = &'static str> = Vec<(Name, Value, Value)>;

/// The cases of a file, which are called by a name and the test's number.
pub fn cases<Name: AsRef<str>>(
    path: &Path,
    name: &str,
    ask: impl Fn(&Value, &Value) -> Result<Asked<Name>>,
) -> Result<Vec<Case>> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let whole: Value = serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))?;
    let mut cases = Vec::new();
    for group in list(&whole, "testGroups")? {
        for test in list(group, "tests")? {
            let number = test["tcId"].as_u64().context("a test without a number")?;
            let id = format!("{name}/{number}");
            for (part, request, expected) in ask(group, test).with_context(|| format!("in {id}"))? {
                let part = part.as_ref();
                let id = if part.is_empty() { id.clone() } else { format!("{id}/{part}") };
                cases.push(Case { id, request, expected });
            }
        }
    }
    ensure!(!cases.is_empty(), "nothing in {}", path.display());
    Ok(cases)
}

pub fn list<'a>(value: &'a Value, name: &str) -> Result<&'a Vec<Value>> {
    value[name].as_array().with_context(|| format!("no list `{name}`"))
}

pub fn number(value: &Value, name: &str) -> Result<u64> {
    value[name].as_u64().with_context(|| format!("no number `{name}`"))
}

pub fn text<'a>(value: &'a Value, name: &str) -> Result<&'a str> {
    value[name].as_str().with_context(|| format!("no text `{name}`"))
}
