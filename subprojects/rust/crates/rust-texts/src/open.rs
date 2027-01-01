//! What the texts leave open, by names (spec 073 FR3, FR4, FR5). `spec-data/<text>/<version>/open.txt` has a line for each sentence that says that something is
//! undefined, undecided, unspecified or the target's, with the names of what it is about, and for each that only has such a word in it, with why.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::text::Text;

/// The name of the file beside the license of a text.
pub const FILE: &str = "open.txt";

/// The page of the FLS that tells what has changed from release to release.
const CHANGES: &str = "changelog.";

/// The ways in which a text leaves something open. The fifth kind, what a compiler has to refuse, leaves nothing open.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum How {
    Undefined,
    Undecided,
    Unspecified,
    ByTarget,
}

pub const ALL: [How; 4] = [How::Undefined, How::Undecided, How::Unspecified, How::ByTarget];

impl How {
    /// The word of a line.
    fn word(self) -> &'static str {
        match self {
            How::Undefined => "undefined",
            How::Undecided => "undecided",
            How::Unspecified => "unspecified",
            How::ByTarget => "target",
        }
    }
}

/// The names of each kind, in the order in which the Reference comes to them and then the FLS, and the places that say each, by the text.
#[derive(Debug, Default)]
pub struct Names {
    pub order: BTreeMap<How, Vec<String>>,
    pub places: BTreeMap<String, Vec<(&'static str, String)>>,
}

/// The words by which a sentence can say that something is left open.
const WORDS: [&str; 20] = [
    "undefined",
    "safety invariant",
    "validity invariant",
    "undecided",
    "not decided",
    "not determined",
    "open question",
    "debate",
    "not exhaustive",
    "unspecified",
    "not specified",
    "guarantee",
    "a hint",
    "may or may not",
    "discretion",
    "implementation defined",
    "platform-specific",
    "target-specific",
    "target platform",
    "subject to change",
];

fn is_asked_about(words: &str) -> bool {
    let low = words.to_lowercase();
    let is_short = |own: &str| own.trim_matches(|c: char| !c.is_alphanumeric()) == "UB";
    WORDS.iter().any(|word| low.contains(word)) || words.split_whitespace().any(is_short)
}

impl Names {
    /// Add what the file of a text says. Every sentence that has the words needs a line, and every line a sentence.
    pub fn add(&mut self, text: &Text, file: &str) -> Result<()> {
        let sentences = text.sentences();
        let all: BTreeMap<&str, &str> = sentences
            .iter()
            .filter_map(|(key, words)| Some((key.split_once(':')?.1, words.as_str())))
            .collect();
        let mut wrong = Vec::new();
        let mut seen = BTreeSet::new();
        for (i, line) in
            file.lines().enumerate().filter(|(_, line)| !line.is_empty() && !line.starts_with('#'))
        {
            let of = || format!("line {}: `{line}`", i + 1);
            let (place, rest) = line.split_once(' ').with_context(of)?;
            if !all.contains_key(place) {
                wrong.push(format!("line {}: the text has no sentence {place}", i + 1));
            }
            ensure!(seen.insert(place), "line {}: {place} is there twice", i + 1);
            let (word, rest) = rest.split_once(' ').with_context(of)?;
            if word == "-" {
                ensure!(!rest.is_empty(), "line {}: no reason", i + 1);
                continue;
            }
            let how = ALL.into_iter().find(|how| how.word() == word).with_context(of)?;
            for name in rest.split(", ") {
                let is_name = name.starts_with(|c: char| c.is_ascii_lowercase())
                    && name.chars().all(|c| c.is_ascii_alphanumeric());
                ensure!(is_name, "line {}: `{name}` is no name", i + 1);
                let own = self.order.entry(how).or_default();
                if !own.iter().any(|known| known == name) {
                    own.push(name.to_string());
                }
                self.places.entry(name.to_string()).or_default().push((text.name, place.to_string()));
            }
        }
        let open = all.iter().filter(|(place, words)| {
            !seen.contains(*place) && !place.starts_with(CHANGES) && is_asked_about(words)
        });
        wrong.extend(open.map(|(place, words)| format!("no line for {place}: {words}")));
        ensure!(wrong.is_empty(), "{FILE} of {}:\n{}", text.name, wrong.join("\n"));
        Ok(())
    }

    /// That no name is of two kinds.
    pub fn check(&self) -> Result<()> {
        let mut seen = BTreeMap::new();
        for (how, name) in
            self.order.iter().flat_map(|(how, names)| names.iter().map(move |name| (how, name)))
        {
            let other = seen.insert(name, how);
            ensure!(other.is_none(), "{name} is {} and {}", other.map_or("", |how| how.word()), how.word());
        }
        Ok(())
    }

    /// That each that nobody has decided has a row in `docs/open-points.md`.
    pub fn have_rows(&self, points: &str) -> Result<()> {
        for name in self.order.get(&How::Undecided).into_iter().flatten() {
            let row = format!("`Undecided.{name}`");
            ensure!(points.contains(&row), "docs/open-points.md has no row for {row}");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{fls, reference};

    fn text(page: &str) -> Text {
        reference::of(&[("src/a.md".to_string(), page.to_string())]).unwrap()
    }

    /// spec 073 FR5: every sentence that says "undefined" has a line with a name or a reason, and every line a sentence, in both texts.
    #[test]
    fn undefined_behavior_is_the_texts() {
        let text = text(
            "r[undefined.race]\n* Data races are undefined behavior. They are bad.\n\nr[undefined.value]\nA register has an undefined value.\n\nr[a.bool]\nAnything else is UB.\n",
        );
        let other = ":dp:`fls_a`\nIt is a :t:`validity invariant` that it is a bit.\n\nA :dt:`validity invariant` is one.\n";
        let other = fls::of(&[("src/values.rst".to_string(), other.to_string())]).unwrap();
        let said = "# What it says.\nundefined.race/1 undefined race\nundefined.value/1 unspecified registerValue\na.bool/1 undefined invalidBool, race\n";
        let mut names = Names::default();
        names.add(&text, said).unwrap();
        names.add(&other, "values.fls_a/1 undefined invalidBool\nvalues/1 - what it means\n").unwrap();
        assert_eq!(names.order[&How::Undefined], ["race", "invalidBool"]);
        assert_eq!(names.order[&How::Unspecified], ["registerValue"]);
        let places: Vec<&str> = names.places["invalidBool"].iter().map(|(_, place)| place.as_str()).collect();
        assert_eq!(places, ["a.bool/1", "values.fls_a/1"]);
        for (from, to, why) in [
            ("a.bool/1 undefined invalidBool, race\n", "", "no line for a.bool/1: Anything else is UB."),
            ("undefined.race/1", "undefined.race/3", "line 2: the text has no sentence undefined.race/3"),
            ("unspecified registerValue", "- ", "line 3: no reason"),
            ("unspecified registerValue", "unspecified", "line 3: `undefined.value/1 unspecified`"),
            ("invalidBool, race", "Invalid", "line 4: `Invalid` is no name"),
            ("a.bool/1", "undefined.value/1", "line 4: undefined.value/1 is there twice"),
        ] {
            let found = format!("{:#}", Names::default().add(&text, &said.replace(from, to)).unwrap_err());
            assert!(found.contains(why), "{found}");
        }
    }

    /// spec 073 FR3, FR4: a name is of one kind alone, and what nobody has decided has its row among the open points.
    #[test]
    fn undecided_points_have_rows() {
        let text = text("r[a]\nIt is not decided yet. It is unspecified.\n");
        let mut names = Names::default();
        names.add(&text, "a/1 undecided one\na/2 unspecified two\n").unwrap();
        names.check().unwrap();
        names.have_rows("| `Undecided.one` | a |").unwrap();
        let why = names.have_rows("| `Undecided.two` | a |").unwrap_err().to_string();
        assert!(why.contains("no row for `Undecided.one`"), "{why}");
        let mut names = Names::default();
        names.add(&text, "a/1 undecided one\na/2 unspecified one\n").unwrap();
        let why = names.check().unwrap_err().to_string();
        assert_eq!(why, "one is undecided and unspecified");
    }
}
