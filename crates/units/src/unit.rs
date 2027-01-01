//! A unit of a text, as `cargo xtask coverage` reads it (spec 004 FR25).

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail};
use serde::Serialize;

/// How the name of a unit begins that is an operation which steps call and nothing defines, `operations:Keep`. Whoever defines it writes a unit of its own, and
/// this one is gone.
pub const UNDEFINED: &str = "operations:";

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Algorithm,
    #[default]
    Definition,
    Requirement,
    Table,
    Production,
    Structure,
    /// Examples and test vectors.
    Data,
    /// Prose in which no word says that it asks for something, and that nobody has looked at. It can still define something.
    Prose,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Unit {
    /// The name of its text in `external.toml`.
    pub text: String,
    /// Its name in the text: `5.1.7`, `A.2`, `erratum 5930`.
    pub unit: String,
    pub kind: Kind,
    /// What has to be there before it is transcribed, with the same words for the same construct everywhere. Nothing when
    /// it is.
    pub waits: Vec<String>,
    /// The units that it refers to: those of its own text by their names, others as `rfc5280:4.2.1.3`.
    pub uses: Vec<String>,
    /// The decision that gives it up by name: `spec 063 DEC-3`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub excluded: Option<String>,
}

impl Unit {
    /// The line of JSON that a reader prints for it.
    pub fn line(&self) -> Result<String> {
        serde_json::to_string(self).context("a unit as JSON")
    }
}

/// Texts by the names of their inputs, each with its directory.
pub type Inputs = Vec<(String, PathBuf)>;

/// The line in which a reader says which files of a text it has read, by their paths in it, each with how many units are from it.
pub fn read_line(text: &str, files: &BTreeMap<String, usize>) -> String {
    serde_json::json!({"text": text, "read": files}).to_string()
}

/// The line in which a reader says which comments name each unit of a text, `<path>:<line>`, where nobody else can tell that from the comments: they have a number for a sentence, `0x89eb6e57`, and only the text says which one that is;
/// or a name for one of its files, `#5176`, which the text, `cff`, has not.
pub fn cited_line(text: &str, cited: &BTreeMap<String, Vec<String>>) -> String {
    serde_json::json!({"text": text, "cited": cited}).to_string()
}

/// The line in which a reader says what is wrong with how the repository names what a text says.
pub fn wrong_line(text: &str, wrong: &[String]) -> String {
    serde_json::json!({"text": text, "wrong": wrong}).to_string()
}

/// The inputs of a command, `--input rfc8032=<directory>` each, and its other arguments.
pub fn inputs(arguments: &[String]) -> Result<(Inputs, Vec<String>)> {
    let (mut inputs, mut others) = (Vec::new(), Vec::new());
    let mut arguments = arguments.iter();
    while let Some(argument) = arguments.next() {
        if argument != "--input" {
            others.push(argument.clone());
            continue;
        }
        match arguments.next().and_then(|input| input.split_once('=')) {
            Some((name, directory)) => inputs.push((name.to_string(), PathBuf::from(directory))),
            None => {
                bail!("`--input` needs the name of a text and its directory: `--input rfc8032=<directory>`")
            }
        }
    }
    Ok((inputs, others))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: a unit is a line of JSON, with the decision that gives it up only where there is one.
    #[test]
    fn a_unit_is_a_line() {
        let mut unit = Unit {
            text: "rfc8032".into(),
            unit: "5.1.7".into(),
            kind: Kind::Algorithm,
            waits: vec![],
            uses: vec!["5.1.3".into(), "fips180-4:6.4".into()],
            excluded: None,
        };
        let line = r#"{"text":"rfc8032","unit":"5.1.7","kind":"algorithm","waits":[],"uses":["5.1.3","fips180-4:6.4"]}"#;
        assert_eq!(unit.line().unwrap(), line);
        unit.excluded = Some("spec 063 DEC-3".into());
        assert!(unit.line().unwrap().ends_with(r#","excluded":"spec 063 DEC-3"}"#));
    }

    /// spec 004 FR25: a reader gets the directory of every text by its name.
    #[test]
    fn inputs_are_read() {
        let read = |words: &str| inputs(&words.split(' ').map(str::to_string).collect::<Vec<_>>());
        let (all, others) = read("coverage --input a=x/y --all --input b=z=w").unwrap();
        assert_eq!(all, [("a".to_string(), PathBuf::from("x/y")), ("b".to_string(), PathBuf::from("z=w"))]);
        assert_eq!(others, ["coverage", "--all"]);
        assert!(read("--input").is_err() && read("--input rfc8032").is_err());
    }
}
