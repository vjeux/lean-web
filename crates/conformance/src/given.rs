//! A case for the references of a sub-project (spec 004 FR20): `tests/profiles/<text>/<name>.case` has an input and what each profile gives
//! for it. Its comments begin with `#`, and can say `not yet` and `open since`; an empty line ends them, the next line is the input, and
//! after another empty line comes what the profiles give. The profiles are those that it names, and the sub-project knows them:
//!
//! ```text
//! # A tree whose longest code has 12 bits, and the text allows 11 (§4.2.1).
//! # not yet: webkit
//!
//! zstd 28b52ffd00006500001200028bcba9876543210300
//!
//! standard:
//! error
//! chromium, firefox, node:
//! done 00
//! ```

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

/// What such a file is called: `<name>.case`.
pub const GIVEN: &str = "case";

/// The profile that does as the text says, which comes first.
const STANDARD: &str = "standard";

pub const NOT_YET: &str = "not yet: ";
pub const OPEN_SINCE: &str = "open since: ";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    pub not_yet: Vec<String>,
    pub open_since: Option<String>,
    /// The comments that say what it is about, each with its `# `.
    pub comments: String,
    pub input: String,
    /// The lines that each profile gives.
    pub gives: BTreeMap<String, Vec<String>>,
}

impl Given {
    pub fn read(text: &str) -> Result<Given> {
        let (top, rest) = text.split_once("\n\n").context("no empty line after the comments")?;
        let (input, blocks) = rest.split_once("\n\n").context("no empty line after the input")?;
        ensure!(!input.contains('\n') && !input.trim().is_empty(), "`{input}` is not one line");
        let mut given = Given {
            not_yet: Vec::new(),
            open_since: None,
            comments: String::new(),
            input: input.to_string(),
            gives: BTreeMap::new(),
        };
        for line in top.lines() {
            let said = line.strip_prefix("# ").with_context(|| format!("`{line}` is no comment"))?;
            if let Some(names) = said.strip_prefix(NOT_YET) {
                given.not_yet = names.split(", ").map(str::to_string).collect();
            } else if let Some(date) = said.strip_prefix(OPEN_SINCE) {
                given.open_since = Some(date.to_string());
            } else {
                given.comments += &format!("{line}\n");
            }
        }
        ensure!(!given.comments.is_empty(), "it does not say what it is about");
        let mut names: Vec<&str> = Vec::new();
        for line in blocks.lines() {
            if let Some(own) = names_of(line) {
                names = own;
                for name in &names {
                    let is_new = given.gives.insert(name.to_string(), Vec::new()).is_none();
                    ensure!(is_new, "it says twice what `{name}` gives");
                }
                continue;
            }
            ensure!(!names.is_empty(), "nobody is said to give `{line}`");
            for name in &names {
                given.gives.get_mut(*name).context("a name has its lines")?.push(line.to_string());
            }
        }
        ensure!(!given.gives.is_empty(), "nobody gives anything");
        ensure!(given.gives.values().all(|lines| !lines.is_empty()), "somebody gives nothing");
        for name in &given.not_yet {
            ensure!(given.gives.contains_key(name), "it does not say what `{name}` gives");
        }
        Ok(given)
    }

    /// The same case with what each implementation gives now, where our program gives `ours` with the profile of each. What the text gives stays as whoever wrote the case has said it, and our program is held to that: whoever takes it from what our
    /// program gives has read no text (spec 006 FR17, DEC-27).
    pub fn with_answers(
        mut self,
        theirs: BTreeMap<String, Vec<String>>,
        ours: &BTreeMap<String, Vec<String>>,
    ) -> Result<Given> {
        let of_the_text = self.gives.remove(STANDARD).with_context(|| {
            format!("it does not say what the text gives, under `{STANDARD}:`. Write that down first, and then our program is asked (spec 006 FR17, DEC-27)")
        })?;
        self.gives = theirs;
        self.gives.insert(STANDARD.to_string(), of_the_text);
        let is_not_yet = |(who, lines): &(&String, &Vec<String>)| ours.get(*who) != Some(lines);
        self.not_yet = self.gives.iter().filter(is_not_yet).map(|(who, _)| who.clone()).collect();
        Ok(self)
    }

    /// The file. Who gives the same is said together: the text first, and then the others by their names.
    pub fn write(&self) -> String {
        let mut text = String::new();
        if !self.not_yet.is_empty() {
            text += &format!("# {NOT_YET}{}\n", self.not_yet.join(", "));
        }
        if let Some(date) = &self.open_since {
            text += &format!("# {OPEN_SINCE}{date}\n");
        }
        text += &format!("{}\n{}\n\n", self.comments, self.input);
        let mut names: Vec<&String> = self.gives.keys().collect();
        names.sort_by_key(|name| *name != STANDARD);
        let mut groups: Vec<(Vec<&str>, &Vec<String>)> = Vec::new();
        for name in names {
            let lines = &self.gives[name];
            match groups.iter_mut().find(|(_, said)| *said == lines) {
                Some((names, _)) => names.push(name),
                None => groups.push((vec![name], lines)),
            }
        }
        for (names, lines) in groups {
            text += &format!("{}:\n", names.join(", "));
            lines.iter().for_each(|line| text += &format!("{line}\n"));
        }
        text
    }
}

/// The profiles that a line names, if it does: `chromium, firefox:`.
fn names_of(line: &str) -> Option<Vec<&str>> {
    let is_name = |name: &&str| {
        let is_sign = |b: u8| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-';
        !name.is_empty() && name.bytes().all(is_sign)
    };
    let names: Vec<&str> = line.strip_suffix(':')?.split(", ").collect();
    names.iter().all(is_name).then_some(names)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17, DEC-27, spec 004 FR20: whoever asks the implementations again writes down what they give, and never what our program gives for what the text asks for. A case that doesn't say that is refused.
    #[test]
    fn what_the_text_gives_is_never_taken_from_our_program() {
        let given = |text: &str| Given::read(&format!("# Why (§4.2.1).\n\nzstd 28b5\n\n{text}")).unwrap();
        let all = |all: &[(&str, &str)]| -> BTreeMap<String, Vec<String>> {
            all.iter().map(|(who, line)| (who.to_string(), vec![line.to_string()])).collect()
        };
        let before = given("standard:\nerror\nnode:\ndone 00\n");
        let theirs = || all(&[("node", "done 01"), ("chromium", "error")]);
        let ours =
            |of_the_text: &str| all(&[("standard", of_the_text), ("node", "done 01"), ("chromium", "done")]);
        let after = before.clone().with_answers(theirs(), &ours("done 00")).unwrap();
        assert_eq!(after.gives, all(&[("standard", "error"), ("node", "done 01"), ("chromium", "error")]));
        assert_eq!(after.not_yet, ["chromium", "standard"]);
        assert_eq!(before.with_answers(theirs(), &ours("error")).unwrap().not_yet, ["chromium"]);
        let why = given("node:\ndone 00\n").with_answers(theirs(), &ours("error")).unwrap_err();
        assert!(why.to_string().contains("Write that down first"), "{why}");
    }

    /// spec 004 FR20: an input says what each reference of a sub-project gives, and is written as it was read, the text first.
    #[test]
    fn inputs_round_trip() {
        let text = "# not yet: node\n# open since: 2026-12-29\n# Why (§4.2.1).\n# And more.\n\nzstd 28b5 2ffd\n\nstandard:\nerror\nchromium, \
                    node:\ndone 00\nand 1:\n";
        let given = Given::read(text).unwrap();
        assert_eq!(
            (&given.not_yet[..], given.open_since.as_deref()),
            (&["node".into()][..], Some("2026-12-29"))
        );
        assert_eq!(
            (given.comments.as_str(), given.input.as_str()),
            ("# Why (§4.2.1).\n# And more.\n", "zstd 28b5 2ffd")
        );
        assert_eq!(
            (&given.gives["node"][..], &given.gives["standard"][..]),
            (&["done 00".into(), "and 1:".into()][..], &["error".into()][..])
        );
        assert_eq!(given.write(), text);
        let other = text
            .replace("standard:\nerror\nchromium, node:", "node, chromium:")
            .replace("and 1:\n", "standard:\nerror\n");
        assert_eq!(Given::read(&other).unwrap().write(), text.replace("and 1:\n", ""));
        for (from, to) in [
            ("not yet: node", "not yet: webkit"),
            ("# Why (§4.2.1).\n# And more.\n", ""),
            ("# And more.", "And more."),
            ("28b5 2ffd\n", "28b5\n2ffd\n"),
            ("28b5 2ffd\n\n", "28b5 2ffd\n"),
            ("standard:", "Standard:"),
            ("standard:", "node:"),
            ("error\n", ""),
            ("standard:\nerror\nchromium, node:\ndone 00\nand 1:\n", ""),
        ] {
            assert!(Given::read(&text.replacen(from, to, 1)).is_err(), "{to}");
        }
        assert_eq!(names_of("chromium, node-20:"), Some(vec!["chromium", "node-20"]));
        assert!(names_of("done 00:").is_none() && names_of(":").is_none() && names_of("node").is_none());
    }
}
