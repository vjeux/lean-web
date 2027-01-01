//! What a text says, by its units: a rule of the Reference, a statement of the FLS, or what stands under a title without a name of its own (spec 073 FR2).

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use units::marked::EXAMPLES;
use units::sentences::{Form, Passage};
use units::{Counted, Kind, Said};

use crate::notation::Production;

/// What a part of a unit is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Is {
    Prose,
    /// A production of the grammar, by its name.
    Production(String),
    /// Signs of the language that stand in a list of their own.
    Signs,
    Table,
    /// A program in Rust.
    Example(Example),
    /// Something else that is shown, by its language: what a tool prints, a command.
    Shown(String),
}

/// A program of a text with what the text says of it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Example {
    /// `compile_fail`, `E0716`, `edition2018`.
    pub marks: Vec<String>,
    /// Why nobody tries it, or only whether it compiles: `ignore: requires extern crate`.
    pub why: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub is: Is,
    /// What stands around it: `NOTE`, `WARNING`, `EXAMPLE`, `EDITION-2018`, `FOOTNOTE`, and which of them it is on its page.
    pub note: Option<(String, usize)>,
    /// What somebody reads; of a production or a program its lines.
    pub words: String,
    /// The names that its links lead to, as `uses` of a unit has them.
    pub uses: Vec<String>,
}

/// What stands under one name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Unit {
    /// `items.fn.params.varargs`, `expressions.fls_pwut2jbmk66k`, `influences`.
    pub name: String,
    /// The file that it is in.
    pub file: String,
    /// The titles that it is under, from the outside in.
    pub under: Vec<String>,
    /// What kind of statement the text says it is: a rubric of the FLS.
    pub rubric: Option<String>,
    /// Whether the text gives it this name.
    pub is_named: bool,
    pub parts: Vec<Part>,
}

/// A text with all that it says.
#[derive(Clone, Debug, Default)]
pub struct Text {
    /// Its name in `external.toml`.
    pub name: &'static str,
    pub files: Vec<String>,
    pub units: Vec<Unit>,
    /// Each production with the part of the language that it is of, and the unit that it is in.
    pub productions: Vec<(String, Production, String)>,
    /// The names of a grammar that are defined in words, each with the unit and these words.
    pub in_words: Vec<(String, String, String)>,
    /// The table of precedence, from strong to weak: each row with the signs that it shows, the names that they lead to, and how it associates.
    pub precedence: Vec<Row>,
}

/// A row of the table of precedence.
pub type Row = (Vec<(String, String)>, String);

impl Text {
    /// That no two units have one name, and no two productions.
    pub fn check(&self) -> Result<()> {
        let mut names = BTreeMap::new();
        for unit in &self.units {
            let other = names.insert(&unit.name, &unit.file);
            ensure!(
                other.is_none(),
                "{} is in {} and in {}",
                unit.name,
                unit.file,
                other.map_or("", String::as_str)
            );
        }
        let mut names = BTreeMap::new();
        let in_words = self.in_words.iter().map(|(name, unit, _)| (name, unit));
        for (name, unit) in self.productions.iter().map(|(_, own, unit)| (&own.name, unit)).chain(in_words) {
            let other = names.insert(name, unit);
            ensure!(
                other.is_none(),
                "the production {name} is in {unit} and in {}",
                other.map_or("", String::as_str)
            );
        }
        Ok(())
    }

    /// The same for `units::run`: a page each, and what every part waits for until something accounts for it.
    pub fn counted(&self) -> Vec<Counted> {
        self.files
            .iter()
            .map(|file| Counted {
                text: self.name.to_string(),
                cited: self.name.to_string(),
                file: file.clone(),
                units: self
                    .units
                    .iter()
                    .filter(|unit| unit.file == *file && !unit.parts.is_empty())
                    .map(|unit| self.said(unit))
                    .collect(),
            })
            .collect()
    }

    /// Every sentence of its prose and every table, by the text, the unit and its place there: `fls:values.fls_6lg0oaaopc26/1`.
    pub fn sentences(&self) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for unit in self.units.iter().filter(|unit| !unit.parts.is_empty()) {
            let said = self.said(unit);
            for (i, (form, words)) in said.passage.parts().into_iter().enumerate() {
                if form != Form::Code {
                    out.push((format!("{}:{}/{}", self.name, unit.name, i + 1), words.to_string()));
                }
            }
        }
        out
    }

    fn said(&self, unit: &Unit) -> Said {
        let mut passage = Passage::default();
        let mut uses = Vec::new();
        let mut note = None;
        for part in &unit.parts {
            let before = passage.parts().len();
            // What a note says first has its kind in front of it, so that whoever reads a list of sentences sees what each is.
            let is_first = part.note.is_some() && part.note != note;
            let words = match (&part.note, &part.is) {
                (Some((own, _)), Is::Prose) if is_first => format!("{}: {}", title(own), part.words),
                _ => part.words.clone(),
            };
            note.clone_from(&part.note);
            let (form, construct) = match &part.is {
                Is::Prose => (Form::Prose, None),
                Is::Production(_) => {
                    (Form::Notation, Some((Kind::Production, "a parser that runs the grammar")))
                }
                Is::Signs => (Form::Notation, Some((Kind::Production, "signs of the language"))),
                Is::Table => (Form::Notation, Some((Kind::Table, "a table"))),
                Is::Example(_) | Is::Shown(_) => (Form::Code, Some((Kind::Data, EXAMPLES))),
            };
            passage.push(&words, form);
            if let Some((kind, waits)) = construct {
                passage.is_of(kind, waits);
            }
            let after = passage.parts().len();
            uses.extend((before..after).map(|_| part.uses.iter().cloned().collect()));
        }
        let all = unit.parts.iter().flat_map(|part| part.uses.iter().cloned());
        let all: std::collections::BTreeSet<String> = all.filter(|name| *name != unit.name).collect();
        Said {
            unit: units::Unit {
                text: self.name.to_string(),
                unit: unit.name.clone(),
                uses: all.into_iter().collect(),
                ..units::Unit::default()
            },
            section: unit.name.clone(),
            passage,
            uses,
            ..Said::default()
        }
    }
}

/// `EDITION-2018` as somebody reads it: `Edition 2018`.
fn title(kind: &str) -> String {
    let own = kind.replace('-', " ").to_lowercase();
    let mut letters = own.chars();
    letters.next().map(|first| first.to_uppercase().chain(letters).collect()).unwrap_or_default()
}

/// A title as a part of a name: `Integer overflow` is `integer-overflow`.
pub fn slug(title: &str) -> String {
    let own: String = title.chars().filter(|c| c.is_alphanumeric() || " -_.".contains(*c)).collect();
    own.trim().to_lowercase().replace(' ', "-")
}

/// The files in a part of a directory and below it whose names end so, in their order, by their paths from the directory.
pub fn files(directory: &Path, part: &str, end: &str) -> Result<Vec<String>> {
    let (mut found, mut open) = (Vec::new(), vec![part.trim_end_matches('/').to_string()]);
    while let Some(inside) = open.pop() {
        let folder = directory.join(&inside);
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let entry = entry?;
            let name = entry.file_name().to_string_lossy().to_string();
            let path = format!("{inside}/{name}");
            if entry.file_type()?.is_dir() {
                open.push(path);
            } else if path.ends_with(end) {
                found.push(path);
            }
        }
    }
    found.sort_unstable();
    Ok(found)
}

/// These files with what is in them.
pub fn loaded(directory: &Path, files: Vec<String>) -> Result<Vec<(String, String)>> {
    let load = |file: String| {
        let path = directory.join(&file);
        let words = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        Ok((file, words))
    };
    files.into_iter().map(load).collect()
}

/// What an item of a list begins with in front of its words: `1)` for `1.`, whose full stop would be the end of a sentence.
pub fn of_mark(mark: &str) -> String {
    format!("{} ", mark.replace('.', ")"))
}
