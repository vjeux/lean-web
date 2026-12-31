//! `notation coverage --input <name>=<directory> …`: the units of the texts, and what each waits for (spec 004 FR25).
//!
//! A unit is a list of steps, a definition, a paragraph outside a list that says what must be, a table, a production, or a block of
//! IDL. They are counted from the text itself, and nothing is counted that the text says is not to be done: notes, examples and
//! informative sections. Each is a line of JSON:
//!
//! ```text
//! {"text":"dom","unit":"concept-node-append","kind":"algorithm","waits":[],"uses":["dom:concept-node-pre-insert"]}
//! ```
//!
//! `waits` has the constructs that hold it back, with names taken out, so that equal ones add up over all texts. A unit that is read
//! and that nobody else has looked at waits for `a second reader`; one without anything there is transcribed. `uses` names what it
//! calls, so that `cargo xtask coverage` can say what is closed. `excluded` has the reason why a list of steps is no algorithm. A line for
//! each text says which of its files were read, and how many units are from each: `{"text":"dom","read":{"spec.html":893}}`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use notation::library::{self, in_parallel};
use serde_json::{Value, json};
use units::marks::is_second;
use versions::Versions;

use crate::web;

use crate::clauses::{Before, Units};
use crate::edition::{self, Edition};
use crate::layers;

/// What a unit waits for that somebody has read once.
pub use units::marks::SECOND;

/// What a unit waits for whose words the reader can take, in a text of which nothing is transcribed: there is no Lean that a second reader could read.
pub const UNWRITTEN: &str = "the transcription of its text";

/// What a paragraph outside a list waits for.
pub const SENTENCE: &str = "a sentence outside a list";

/// What a definition waits for that says how something is computed, and has no steps here.
pub const READING: &str = "a definition's reading";

/// What a paragraph waits for that asks for nothing in so many words: it can define something, or only tell.
pub const PROSE: &str = "somebody to look at it";

/// What words of a page wait for that are in no list of steps and in nothing outside of the lists: the reader does not take them, and does not say so.
pub const LOST: &str = "a reader of these words";

/// Why a block of code is not to be done.
pub const CODE: &str = "it is code for the reader";

/// Why a definition is no unit that only names what another text defines: its words are a link there.
pub const ELSEWHERE: &str = "another text defines it, and this one only names it";

/// A unit.
pub struct Unit {
    pub text: String,
    pub unit: String,
    pub kind: &'static str,
    pub waits: BTreeSet<String>,
    pub uses: BTreeSet<String>,
    pub excluded: Option<&'static str>,
    /// The ids of the headings that it is under, the outer ones first, where its name does not say in which section it is.
    pub under: Vec<String>,
    pub subsystem: Option<&'static str>,
    /// The file that it is in.
    pub page: PathBuf,
    /// Its text, and what is said about it in the layout, for who looks at it.
    pub says: String,
    pub mark: Option<String>,
}

impl Unit {
    /// Whether somebody has written or marked it, and nobody else has read that yet.
    pub fn is_unread(&self) -> bool {
        self.waits.iter().any(|what| is_second(what))
    }

    fn line(&self) -> Value {
        let mut out = json!({"text": self.text, "unit": self.unit, "kind": self.kind, "waits": self.waits, "uses": self.uses});
        if let Some(why) = self.excluded {
            out = json!({"text": self.text, "unit": self.unit, "kind": self.kind, "excluded": why});
        }
        if !self.under.is_empty() {
            out["under"] = json!(self.under);
        }
        if let Some(subsystem) = self.subsystem {
            out["subsystem"] = json!(subsystem);
        }
        out
    }
}

pub use notation::prose::asks;

/// Print the units of the inputs that this crate reads: ECMA-262, and the texts of the web.
pub fn print(versions: &Versions, inputs: &[&str]) -> Result<bool> {
    let set = versions.set(versions::DEFAULT_SET)?;
    let mut wanted: BTreeMap<&str, PathBuf> = BTreeMap::new();
    for input in inputs {
        let (name, directory) =
            input.split_once('=').with_context(|| format!("`{input}` is no <name>=<directory>"))?;
        wanted.insert(name, PathBuf::from(directory));
    }
    let same =
        |a: &Path, b: &Path| a.canonicalize().ok().zip(b.canonicalize().ok()).is_some_and(|(a, b)| a == b);
    for (name, directory) in &wanted {
        let ours = set.directory(name)?;
        ensure!(
            same(directory, &ours),
            "{name} is read at {}, and {} was asked for",
            ours.display(),
            directory.display()
        );
    }
    let mut out = Vec::new();
    // The files of each text that are read, by their paths in it, each with how many units are from it.
    let mut read: BTreeMap<String, BTreeMap<PathBuf, usize>> = BTreeMap::new();
    // The edition of ECMA-262, and the texts that add to it.
    let edition = Edition::new(set.version("ecma262")?, &set.directory("ecma262")?);
    let later = layers::there(&edition, &layers::layers(&edition)?, versions, false)?.1;
    // That of JSON is a standard by itself. In a state of the repository that has nothing of it yet, it is a page that nobody reads.
    let json = wanted.contains_key(edition::JSON).then(|| Edition::json(versions)).transpose()?;
    let json = json.filter(|json| json.data.join("phrasebook.txt").is_file());
    let ours: Vec<Edition> = [edition].into_iter().chain(later).chain(json).collect();
    let is_ours = |name: &str| ours.iter().any(|text| text.input == name);
    let names: BTreeSet<&str> = wanted.keys().copied().filter(|name| !is_ours(name)).collect();
    let asked: Vec<&Edition> = ours.iter().filter(|text| wanted.contains_key(text.input.as_str())).collect();
    // Side by side, and beside the web's: they wait for each other's definitions, one text for the one that it is after, and keep few processors busy.
    let (of_each, of_the_web) = std::thread::scope(|scope| {
        let of_the_web = scope.spawn(|| web::units(versions, &names));
        let of_each = || {
            let (project, before) = (crate::clauses::project(versions)?, Before::default());
            let units =
                |text: &&Edition| own_units(Units::with(&project, text, &before)?.all()?, text, &ours);
            anyhow::Ok(in_parallel(&asked, units))
        };
        (of_each(), of_the_web.join().expect("no thread ends early"))
    });
    let (of_each, of_the_web) = (of_each?, of_the_web?);
    for (text, units) in asked.into_iter().zip(of_each) {
        out.extend(units?);
        let spec = text.text()?;
        let files = spec.imports.iter().map(String::as_str).chain([crate::spec::MAIN]);
        read.entry(text.input.clone()).or_default().extend(files.map(|name| (text.page(name), 0)));
    }
    out.extend(of_the_web);
    for text in library::pinned(versions, &set)?.into_iter().filter(|text| names.contains(&text.name[..])) {
        let directory = set.directory(&text.name)?;
        let own = text.pages.iter().map(|page| Ok((page.strip_prefix(&directory)?.to_path_buf(), 0)));
        read.insert(text.name, own.collect::<Result<_>>()?);
    }
    for unit in &out {
        let files = read.get_mut(&unit.text).with_context(|| format!("nothing is read of {}", unit.text))?;
        let count = files.iter_mut().find(|(file, _)| unit.page.ends_with(file));
        *count.with_context(|| format!("{} of {} is from no file", unit.unit, unit.text))?.1 += 1;
    }
    let mut text = String::new();
    for (name, files) in read {
        text.push_str(&format!("{}\n", json!({"text": name, "read": files})));
    }
    for unit in &out {
        text.push_str(&unit.line().to_string());
        text.push('\n');
    }
    print!("{text}");
    Ok(true)
}

/// The units of a text without those of a file in it that is a text of its own: a chapter of Temporal amends ECMA-402, and is counted as that. Whoever writes
/// ECMA-402 writes that chapter, too. Two texts can also share a file, each with some of its chapters (“Intl era and monthCode”): then a chapter that one of
/// them leaves out is counted with the other.
pub fn own_units(units: Vec<Unit>, text: &Edition, all: &[Edition]) -> Result<Vec<Unit>> {
    let others = || all.iter().filter(|other| other.input == text.input && other.name != text.name);
    let files: Vec<&Path> =
        others().filter(|other| other.file != text.file).map(|other| Path::new(&other.file)).collect();
    let beside: Vec<&Edition> = others().filter(|other| other.file == text.file).collect();
    // The chapters of another text, each with the ids of what is in it.
    let mut theirs: BTreeSet<String> = BTreeSet::new();
    if !beside.is_empty() {
        for top in text.text()?.clauses.iter().filter(|top| text.leaves_out(&top.id)) {
            ensure!(
                beside.iter().any(|other| !other.leaves_out(&top.id)),
                "no text has the chapter {} of {}",
                top.id,
                text.input
            );
            let mut inside = Vec::new();
            top.walk(&mut inside);
            theirs.extend(inside.into_iter().map(|clause| clause.id.clone()));
        }
    }
    let is_own = |unit: &Unit| {
        let clause = unit.unit.split('/').next().unwrap_or_default();
        !files.contains(&unit.page.as_path()) && !theirs.contains(clause)
    };
    let own = units.into_iter().filter(is_own);
    Ok(own
        .map(|unit| {
            let is_of_402 = unit.text == "tc39-temporal" && unit.page.ends_with(AMENDS_402);
            Unit { subsystem: is_of_402.then_some("Intl").or(unit.subsystem), ..unit }
        })
        .collect())
}

/// The chapter of Temporal that amends ECMA-402.
const AMENDS_402: &str = "spec/intl.html";

/// What holds a sentence back, from where its readings end: the words there, with names, values and numbers taken out. A sentence whose
/// readings get to its end without being one is told by how it begins.
pub fn construct(sentence: &str, stuck: &str) -> String {
    if sentence.trim().is_empty() {
        return "cases with nothing in front of them".to_string();
    }
    let stuck = stuck.split('⟨').next().unwrap_or(stuck);
    let rest = general(stuck);
    // One word at the end says less than how the sentence begins.
    let rest = if rest.split_whitespace().nth(1).is_none() { general(sentence) } else { rest };
    let words: Vec<&str> = rest.split_whitespace().take(4).collect();
    words.join(" ")
}

/// A text whose names, code, values and numbers are `_x_`, `` `c` ``, `"s"` and `0`.
fn general(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '_' | '`' | '"' => {
                // What is inside of the mark, with the character that closes it.
                chars.by_ref().find(|next| *next == c);
                out.push_str(match c {
                    '_' => "_x_",
                    '`' => "`c`",
                    _ => "\"s\"",
                });
            }
            '*' => {}
            c if c.is_ascii_digit() => {
                while chars.peek().is_some_and(|c| c.is_ascii_digit() || *c == '.') {
                    chars.next();
                }
                out.push('0');
            }
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: equal constructs have the same words, whatever they are about.
    #[test]
    fn constructs_have_no_names() {
        let same =
            [("Set _a_ to 1.", "`b` attribute of _a_."), ("Set _c_ to 25.", "`long name` attribute of _d_.")];
        for (sentence, stuck) in same {
            assert_eq!(construct(sentence, stuck), "`c` attribute of _x_.");
        }
        assert_eq!(construct("Let _a_ be the first of 25.", "."), "Let _x_ be the");
        assert_eq!(construct("Return _a_ .", "⟨dom#x: member⟩"), "Return _x_ .");
        assert_eq!(construct("Return `a`.", "`a`."), "Return `c`.");
    }
}
