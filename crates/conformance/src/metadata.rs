//! What a test262 file says about itself: the YAML between `/*---` and `---*/`, as test262's
//! INTERPRETING.md defines it. Only the keys that change how a test runs are read, in the forms the
//! suite uses; any other form of them is an error, never a guess.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Metadata {
    /// The clause of the standard that the test is about, by its id.
    pub esid: Option<String>,
    /// Files of `harness/` to run before the test, after the ones every test gets.
    pub includes: Vec<String>,
    pub flags: BTreeSet<Flag>,
    pub features: Vec<String>,
    /// The test must end with an error.
    pub negative: Option<Negative>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Flag {
    OnlyStrict,
    NoStrict,
    Module,
    Raw,
    Async,
    CanBlockIsFalse,
    CanBlockIsTrue,
    /// Changes nothing.
    Generated,
    /// Changes nothing.
    NonDeterministic,
}

/// The error a negative test expects: when, and the name of its constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Negative {
    pub phase: Phase,
    pub type_: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// While the test is parsed or checked for early errors.
    Parse,
    /// While its modules are resolved.
    Resolution,
    Runtime,
}

impl std::fmt::Display for Phase {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Phase::Parse => "parse",
            Phase::Resolution => "resolution",
            Phase::Runtime => "runtime",
        })
    }
}

impl Metadata {
    /// Read the metadata of a test's source.
    pub fn read(source: &str) -> Result<Metadata> {
        let (_, after) = source.split_once("/*---").context("no metadata")?;
        let (yaml, _) = after.split_once("---*/").context("the metadata is not closed")?;
        let yaml = yaml.replace("\r\n", "\n").replace('\r', "\n");
        let mut metadata = Metadata::default();
        let mut seen = BTreeSet::new();
        let mut lines = yaml.lines().peekable();
        while let Some(line) = lines.next() {
            // Everything that is not a key at the start of a line belongs to the key before it.
            let Some((key, value)) = line.split_once(':').filter(|(key, _)| is_key(key)) else { continue };
            let mut below = Vec::new();
            while let Some(more) = lines.next_if(|l| l.trim().is_empty() || l.starts_with([' ', '\t', '-'])) {
                below.push(more.trim());
            }
            below.retain(|l| !l.is_empty());
            let read = |what: &str| format!("reading `{what}`");
            match key {
                "esid" => metadata.esid = Some(plain(value.trim()).with_context(|| read(key))?),
                "includes" => metadata.includes = list(value, &below).with_context(|| read(key))?,
                "features" => metadata.features = list(value, &below).with_context(|| read(key))?,
                "flags" => {
                    let names = list(value, &below).with_context(|| read(key))?;
                    metadata.flags = names.iter().map(|n| flag(n)).collect::<Result<_>>()?;
                }
                "negative" => metadata.negative = Some(negative(value, &below).with_context(|| read(key))?),
                _ => continue,
            }
            ensure!(seen.insert(key), "`{key}` twice");
        }
        Ok(metadata)
    }

    pub fn has(&self, flag: Flag) -> bool {
        self.flags.contains(&flag)
    }
}

fn is_key(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

/// `[a, b]` on the line of the key, or `- a` on the lines below it.
fn list(value: &str, below: &[&str]) -> Result<Vec<String>> {
    let value = value.trim();
    let items: Vec<&str> = match value.strip_prefix('[').map(|v| v.strip_suffix(']')) {
        Some(Some(inside)) => {
            ensure!(below.is_empty(), "text after a list: `{}`", below[0]);
            inside.split(',').map(str::trim).filter(|i| !i.is_empty()).collect()
        }
        None if value.is_empty() => {
            let items: Option<Vec<&str>> =
                below.iter().map(|l| l.strip_prefix("- ").map(str::trim)).collect();
            items.with_context(|| format!("`{}` is not a list", below.join(" ")))?
        }
        _ => bail!("`{value}` is not a list"),
    };
    items.into_iter().map(plain).collect()
}

/// A scalar without quotes or anything else YAML gives a meaning to.
fn plain(text: &str) -> Result<String> {
    let odd = |c: char| {
        c.is_whitespace() || matches!(c, '"' | '\'' | '#' | '&' | '*' | '{' | '}' | '[' | ']' | ':')
    };
    ensure!(!text.is_empty() && !text.contains(odd), "`{text}` is not a plain word");
    Ok(text.to_string())
}

fn flag(name: &str) -> Result<Flag> {
    Ok(match name {
        "onlyStrict" => Flag::OnlyStrict,
        "noStrict" => Flag::NoStrict,
        "module" => Flag::Module,
        "raw" => Flag::Raw,
        "async" => Flag::Async,
        "CanBlockIsFalse" => Flag::CanBlockIsFalse,
        "CanBlockIsTrue" => Flag::CanBlockIsTrue,
        "generated" => Flag::Generated,
        "non-deterministic" => Flag::NonDeterministic,
        _ => bail!("unknown flag `{name}`"),
    })
}

fn negative(value: &str, below: &[&str]) -> Result<Negative> {
    ensure!(value.trim().is_empty(), "`{}` is not a phase and a type", value.trim());
    let (mut phase, mut type_) = (None, None);
    for line in below {
        match line.split_once(':').map(|(key, value)| (key, value.trim())) {
            Some(("phase", "parse")) => phase = Some(Phase::Parse),
            Some(("phase", "resolution")) => phase = Some(Phase::Resolution),
            Some(("phase", "runtime")) => phase = Some(Phase::Runtime),
            Some(("type", name)) => type_ = Some(plain(name)?),
            _ => bail!("`{line}` is not a phase or a type"),
        }
    }
    Ok(Negative { phase: phase.context("no phase")?, type_: type_.context("no type")? })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(yaml: &str) -> Result<Metadata> {
        Metadata::read(&format!("// Copyright\n/*---\n{yaml}\n---*/\nassert(true);\n"))
    }

    /// spec 004 FR1: the keys that change how a test runs are read in every form the suite uses.
    #[test]
    fn metadata_is_read() {
        let m = read(
            "esid: sec-if\ndescription: >\n  flags: [raw] is text here\ninfo: |\n  1. Let x be: y.\n\n  2. Return.\n\
            includes: [propertyHelper.js, compareArray.js]\nflags:\n  - async\n  - noStrict\nfeatures: []\n\
            negative:\n  phase: parse\n  type: SyntaxError\nlocale: [en]",
        )
        .unwrap();
        assert_eq!(m.esid.as_deref(), Some("sec-if"));
        assert_eq!(m.includes, ["propertyHelper.js", "compareArray.js"]);
        assert_eq!(m.flags, BTreeSet::from([Flag::Async, Flag::NoStrict]));
        assert_eq!(m.features, Vec::<String>::new());
        assert_eq!(m.negative, Some(Negative { phase: Phase::Parse, type_: "SyntaxError".into() }));
        assert_eq!(read("description: nothing special").unwrap(), Metadata::default());
        assert_eq!(read("flags: [module]\rfeatures:\r  - let\r").unwrap().features, ["let"]);
    }

    /// spec 004 FR1: a form that is not understood is an error, never ignored.
    #[test]
    fn unknown_metadata_is_an_error() {
        for yaml in [
            "flags: [onlyStrct]",
            "flags: onlyStrict",
            "flags: [raw",
            "includes: ['a.js']",
            "features:\n  let",
            "negative: SyntaxError",
            "negative:\n  phase: early\n  type: SyntaxError",
            "negative:\n  phase: parse",
            "flags: [raw]\nflags: [async]",
        ] {
            assert!(read(yaml).is_err(), "`{yaml}` was accepted");
        }
        assert!(Metadata::read("assert(true);").is_err());
    }
}
