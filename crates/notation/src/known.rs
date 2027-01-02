//! What the marks of a text can name, and whether it is there (spec 010 FR12): the project's Lean, the clauses and tables of the text, its
//! phrasebook, the other inputs, the rows of `docs/open-points.md` and the pages of `docs/spec-issues/`. `units::marks` has the marks.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use ::versions::{self, Versions};
use anyhow::{Context, Result, ensure};
use notation::whatwg::names_of_headings;
use units::marks::{Declarations, Mark, Sentence, number_of};

use crate::phrase::Phrasebook;
use crate::spec::{self, Spec};

/// The page of what the texts leave open, and the directory of the pages about texts.
const POINTS: &str = "docs/open-points.md";
const PAGES: &str = "docs/spec-issues";

/// What the phrases of a phrasebook mean, by their words.
fn words_of(book: &Phrasebook) -> BTreeMap<String, Vec<String>> {
    let mut words: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for phrase in &book.phrases {
        words.entry(phrase.text.clone()).or_default().push(format!("{}: {:?}", phrase.text, phrase.pattern));
    }
    words
}

/// An input of the project, as far as a mark can name it: the title of the text, and where it is.
pub struct Input {
    title: String,
    at: PathBuf,
}

/// The inputs of the project, by their names.
pub fn inputs(versions: &Versions) -> Result<BTreeMap<String, Input>> {
    let set = versions.set(versions::DEFAULT_SET)?;
    let place = |(name, input): (&str, &versions::Input)| {
        let at = versions.directory(name, set.version(name)?);
        Ok((name.to_string(), Input { title: input.title.clone(), at }))
    };
    versions.inputs().map(place).collect()
}

/// Everything that marks can name.
#[derive(Default)]
pub struct Known {
    lean: Arc<Declarations>,
    /// The clauses and tables of the text, by their ids, with the number of the clause.
    ids: BTreeMap<String, String>,
    inputs: Arc<BTreeMap<String, Input>>,
    /// What `docs/open-points.md` has rows for: under each of its headings the sections of the texts.
    points: Arc<BTreeMap<String, BTreeSet<String>>>,
    /// Those that are sections of this text.
    choices: BTreeSet<String>,
    /// The pages of `docs/spec-issues/`.
    issues: Arc<BTreeSet<String>>,
    /// What the phrases of the phrasebook mean, by their words.
    words: BTreeMap<String, Vec<String>>,
}

impl Known {
    /// What the marks of a text in ecmarkup can name: those of ECMA-262, or of a later text, whose open points stand under its title.
    pub fn of_a_text(&self, spec: &Spec, book: &Phrasebook, title: Option<&str>) -> Known {
        let mut ids = BTreeMap::new();
        for clause in spec.all() {
            ids.insert(clause.id.clone(), clause.number.clone());
            for line in &spec.lines[clause.start..clause.end] {
                let tag = line.trim_start();
                if let Some(id) = spec::attribute(tag, "id").filter(|_| tag.starts_with("<emu-table")) {
                    ids.insert(id.to_string(), clause.number.clone());
                }
            }
        }
        // What stands under the title of another text is about that one.
        let is_ours = |heading: &str| match title {
            Some(title) => heading == title,
            None => !self.inputs.values().any(|input| input.title == heading),
        };
        self.with(ids, book, is_ours)
    }

    /// What every text can name: the project's Lean and that of its sub-projects, its inputs, the open points and the pages about texts.
    pub fn of_the_project(root: &Path, inputs: BTreeMap<String, Input>) -> Result<Known> {
        let mut issues = BTreeSet::new();
        // Which of them a mark names is asked for there.
        for page in asked::known::entries(root.join(PAGES)).with_context(|| format!("reading {PAGES}"))? {
            let name = page.file_name().unwrap_or_default().to_string_lossy().into_owned();
            issues.extend(name.strip_suffix(".md").map(str::to_string));
        }
        let mut lean = Declarations::of(&root.join("lean"))?;
        for part in asked::known::entries(root.join("subprojects")).unwrap_or_default() {
            let own = part.join("lean");
            if asked::known::is_dir(&own) {
                lean.read(&own)?;
                // The main project's own transcriptions have other names for what they make of a text, its steps and data.
                lean.read_generated(&own)?;
            }
        }
        Ok(Known {
            lean: Arc::new(lean),
            ids: BTreeMap::new(),
            inputs: Arc::new(inputs),
            points: Arc::new(points(
                &asked::read(root.join(POINTS)).with_context(|| format!("reading {POINTS}"))?,
            )),
            choices: BTreeSet::new(),
            issues: Arc::new(issues),
            words: BTreeMap::new(),
        })
    }

    /// The same for a text whose clauses, tables and headings have these ids, with the number of the section. What it leaves open stands
    /// in `docs/open-points.md` under the headings that are about it: its title, for a text of the web.
    pub fn with(
        &self,
        ids: BTreeMap<String, String>,
        book: &Phrasebook,
        is_about_it: impl Fn(&str) -> bool,
    ) -> Known {
        let of_text = self.points.iter().filter(|(heading, _)| is_about_it(heading));
        Known {
            lean: self.lean.clone(),
            ids,
            inputs: self.inputs.clone(),
            points: self.points.clone(),
            choices: of_text.flat_map(|(_, sections)| sections).cloned().collect(),
            issues: self.issues.clone(),
            words: words_of(book),
        }
    }

    /// Fail unless the marks of a sentence in a clause name what there is.
    pub fn check(&self, marks: &[Mark], clause: &str) -> Result<()> {
        marks.iter().try_for_each(|mark| self.check_one(mark, clause))
    }

    /// The number of the clause that a unit is in.
    pub fn number_of(&self, unit: &str) -> Option<&str> {
        self.ids.get(unit.split('/').next()?).map(String::as_str)
    }

    fn check_one(&self, mark: &Mark, clause: &str) -> Result<()> {
        for id in mark.ids() {
            ensure!(self.ids.contains_key(id), "the text has no `{id}`");
        }
        match mark {
            Mark::Lean(names) => {
                for name in names {
                    ensure!(self.lean.said(name).is_some(), "no Lean is called `{name}`");
                }
            }
            Mark::Words(words) => {
                ensure!(self.words.contains_key(words), "the phrasebook has no words `{words}`");
            }
            Mark::Text(section) => {
                let (name, id) =
                    section.split_once('#').with_context(|| format!("no section of a text: `{section}`"))?;
                let input = self.inputs.get(name).with_context(|| format!("no input is called `{name}`"))?;
                let version = input.at.file_name().unwrap_or_default().to_string_lossy();
                asked::note(&format!("input {name} {version}"));
                ensure!(has_section(&input.at, id)?, "{name} has no section `{id}`");
            }
            Mark::Issue(pages) => {
                for page in pages {
                    asked::note(&format!("there {PAGES}/{page}.md"));
                    ensure!(self.issues.contains(page), "docs/spec-issues has no page `{page}`");
                }
            }
            Mark::Choice(ids) => {
                let own = [clause.to_string()];
                for id in if ids.is_empty() { &own[..] } else { ids } {
                    let number = self.ids.get(id).with_context(|| format!("the text has no `{id}`"))?;
                    let is_open = self.choices.contains(number) || self.choices.contains(id);
                    ensure!(is_open, "docs/open-points.md says nothing about §{number}, `{id}`");
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Whether something besides its marks holds their Lean to a sentence (`Declarations::hold`).
    pub fn hold(&self, marks: &[Mark], says: &str, unit: &str) -> bool {
        self.lean.hold(marks, &Sentence::of_itself(says, unit, !unit.contains("/table-")))
    }

    /// A number for the words of a sentence, its mark and the Lean that it names.
    pub fn number(&self, says: &str, text: &str, marks: &[Mark]) -> u64 {
        let mut all = format!("{says}\n{text}");
        self.lean_of(marks).iter().for_each(|said| all += &format!("\n{said}"));
        number_of(&all)
    }

    /// The Lean that marks name, and the meaning of the words.
    pub fn lean_of(&self, marks: &[Mark]) -> Vec<&str> {
        let of = |mark: &Mark| -> Vec<&str> {
            match mark {
                Mark::Lean(names) => names.iter().filter_map(|name| self.lean.said(name)).collect(),
                Mark::Words(words) => {
                    self.words.get(words).into_iter().flatten().map(String::as_str).collect()
                }
                _ => vec![],
            }
        };
        marks.iter().flat_map(of).collect()
    }
}

/// The rows of `docs/open-points.md` under each of its headings, by the sections that they name. Those for the texts of a sub-project are
/// for no other text, and the words under their heading name it: “Where the texts that `subprojects/fonts/` follows leave a choice”.
fn points(text: &str) -> BTreeMap<String, BTreeSet<String>> {
    let sections = text.split("\n## ").skip(1).filter_map(|section| section.split_once('\n'));
    let is_of_a_sub_project =
        |rows: &str| rows.lines().any(|line| !line.starts_with('|') && line.contains("`subprojects/"));
    let sections = sections.filter(|(_, rows)| !is_of_a_sub_project(rows));
    sections.map(|(title, rows)| (title.trim().to_string(), sections_of_rows(rows))).collect()
}

/// The sections in the first cells of some rows: `| §6.1.6.1.3 Number::exponentiate, §21.3.2.27 Math.pow |`, `| Annex B.3.6 [[IsHTMLDDA]] |`,
/// `| Longest String, in code units (§6.1.4) |`. A text whose numbers change from day to day has the ids of its clauses instead: ``| `sec-utc-t` |``.
fn sections_of_rows(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in text.lines() {
        let Some(cell) = line.strip_prefix("| ").and_then(|line| line.split(" |").next()) else { continue };
        for (at, start) in cell.match_indices('§').chain(cell.match_indices("Annex ")) {
            let rest = &cell[at + start.len()..];
            let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '.').unwrap_or(rest.len());
            out.insert(rest[..end].trim_end_matches('.').to_string());
        }
        // A proposal calls a clause that takes the place of another text's `sup-`.
        let is_id = |id: &&str| id.starts_with("sec-") || id.starts_with("sup-");
        out.extend(cell.split('`').filter(is_id).map(str::to_string));
        // A text whose sections have no numbers has their anchors: `#Unit_Syntax`.
        out.extend(cell.split('`').filter_map(|id| id.strip_prefix('#')).map(str::to_string));
    }
    out
}

/// Whether one of the pages of an input has an element with this id, or a heading without one that its units call so.
fn has_section(input: &Path, id: &str) -> Result<bool> {
    let quoted = [format!("id=\"{id}\""), format!("id={id} "), format!("id={id}>")];
    let mut open = vec![input.to_path_buf()];
    while let Some(path) = open.pop() {
        if path.is_dir() {
            for entry in std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))? {
                open.push(entry?.path());
            }
        } else if path.extension().is_some_and(|end| end == "html" || end == "emu") {
            // A proposal can have its whole text in `spec.emu`.
            let text = notation::library::text_of(&path)?;
            if quoted.iter().any(|id| text.contains(id)) {
                return Ok(true);
            }
            if path.extension().is_some_and(|end| end == "html") && names_of_headings(&text)?.contains(id) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use units::marks::marks;

    use super::*;

    /// spec 010 FR12: a mark can name the Lean of the project and that of each sub-project, and what a program has made of a text there. The main project's generated Lean is called by its steps and data.
    #[test]
    fn marks_name_the_lean_of_a_sub_project() {
        let root = std::env::temp_dir().join(format!("notation-libraries-{}", std::process::id()));
        let write = |path: &str, text: &str| {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().expect("it has one")).expect("it is made");
            std::fs::write(path, text).expect("it is written");
        };
        write("lean/A/Ops.lean", "namespace A\ndef one := 1\nend A\n");
        write("lean/A/Gen/Data.lean", "namespace A\ndef four := 4\nend A\n");
        write("subprojects/b/lean/B/Ops.lean", "namespace B\ndef two := 2\nend B\n");
        write("subprojects/b/lean/B/Gen/Data.lean", "namespace B\ndef three := 3\nend B\n");
        write("subprojects/c/README.md", "# C\n");
        write("docs/open-points.md", "# Points\n");
        write("docs/spec-issues/a-page.md", "# A page\n");
        let known = Known::of_the_project(&root, BTreeMap::new());
        std::fs::remove_dir_all(&root).expect("it was made");
        let known = known.expect("it reads");
        let is_there = |mark: &str| known.check(&marks(mark).expect("a mark"), "sec-a").is_ok();
        assert_eq!(["A.one", "B.two", "B.three", "A.four"].map(is_there), [true, true, true, false]);
    }

    /// spec 010 FR12: what a mark names has to be there: Lean, a clause or a table, an entry of the open points, a page about the text, an
    /// input, words of the phrasebook. Its number changes with the words, the mark and the Lean.
    #[test]
    fn marks_name_what_there_is() {
        let other = std::env::temp_dir().join(format!("notation-marks-{}", std::process::id()));
        std::fs::create_dir_all(other.join("spec")).expect("a directory for a page");
        // The second heading has no id, and an old page isn't in UTF-8.
        let mut old = b"<h1 id=\"sec-x\">X</h1><h2>2.1 Caf".to_vec();
        old.extend(b"\xe9</h2>");
        std::fs::write(other.join("spec/page.html"), old).expect("it is written");
        // A section of another text is none of this one, whatever its row begins with, and neither is one in another column.
        let page = "# Points\n\n## Limits\n\n| §4.1.2 Something | see §4.1 |\n| Longest (§4.3) | … |\n\n## Fonts\n\nThose of `subprojects/fonts/`.\n\n\
                    | §4.1 A thing | … |\n| #5177 §4.1, `random` | … |\n\n## Dates\n\n| Annex B.2 A date | … |\n| `sec-a`, for `x` | `sec-b` |\n| `sup-a` | … |\n| `#Unit_Syntax`, on `per` | `#Other` |\n\n\
                    ## Other Standard\n\n| Section | |\n|---|---|\n| §4.1 A | … |\n";
        let points = Arc::new(points(page));
        assert_eq!(points.keys().collect::<Vec<_>>(), ["Dates", "Limits", "Other Standard"]);
        let known = |lean_text: &str| {
            let mut lean = Declarations::default();
            lean.add(lean_text);
            let ids = [("sec-a", "4.1"), ("sec-b", "4.1.2"), ("table-c", "4.1")];
            Known {
                lean: Arc::new(lean),
                ids: ids.map(|(id, number)| (id.to_string(), number.to_string())).into(),
                inputs: Arc::new(BTreeMap::from([(
                    "other".to_string(),
                    Input { title: "Other Standard".to_string(), at: other.clone() },
                )])),
                points: points.clone(),
                choices: [&points["Limits"], &points["Dates"]].into_iter().flatten().cloned().collect(),
                issues: Arc::new(BTreeSet::from(["a-page".to_string()])),
                words: BTreeMap::from([("the thing".to_string(), vec!["$x".to_string()])]),
            }
        };
        let first = known("theorem a : 1 = 1 := rfl\ndef A.b := 2\n");
        let says = |text: &str| first.check(&marks(text).expect("it is a mark"), "sec-a").is_ok();
        for text in [
            "A.b",
            "steps sec-b",
            "data table-c",
            "words the thing",
            "text other#sec-x",
            "text other#2.1",
            "choice sec-b",
            "choice",
            "steps; issue a-page",
            "reader",
        ] {
            assert!(says(text), "{text}");
        }
        for text in [
            "A.c",
            "A.b, A.c",
            "steps sec-c",
            "data table-d",
            "words a thing",
            "text another#sec-x",
            "text other#sec-y",
            "text other#2.2",
            "choice sec-c",
            "issue another-page",
            "steps; A.c",
        ] {
            assert!(!says(text), "{text}");
        }
        assert_eq!(
            first.choices,
            BTreeSet::from(["4.1.2", "4.3", "B.2", "Unit_Syntax", "sec-a", "sup-a"].map(str::to_string))
        );
        // What stands under the title of a text is about that text only.
        let of_other =
            first.with(first.ids.clone(), &Phrasebook::default(), |heading| heading == "Other Standard");
        assert!(of_other.check(&[Mark::Choice(vec![])], "sec-a").is_ok());
        assert!(of_other.check(&[Mark::Choice(vec![])], "sec-b").is_err());
        std::fs::remove_dir_all(&other).expect("it is there");
        let number = |known: &Known, says: &str, text: &str| {
            known.number(says, text, &marks(text).expect("it is a mark"))
        };
        let same = number(&first, "It is so.", "A.b");
        assert_eq!(same, number(&known("def A.b := 2\ndef c := 3\n"), "It is so.", "A.b"));
        assert_ne!(same, number(&known("def A.b := 3\n"), "It is so.", "A.b"));
        assert_ne!(same, number(&first, "It is not so.", "A.b"));
        assert_ne!(same, number(&first, "It is so.", "steps"));
    }
}
