//! What makes a sentence or a formula of the document true here that the source does not have (spec 016 FR1, spec 010 FR12).
//!
//! `marks.txt` beside the corrections has a line for each: the unit of `coverage.rs`, with `_` for each space, and its mark. The marks are
//! those of the project (`units::marks`), of which the document needs these:
//!
//! | Mark | What it says |
//! |---|---|
//! | `Wasm.Document.iadd_, Wasm.Spec.iadd_` | These definitions and theorems of our Lean, the generated ones too, are what it says. |
//! | `issue wasm-nan-order` | The text says something else elsewhere, and that page of `docs/spec-issues/` has it. |
//! | `choice` | It leaves something open, and `docs/open-points.md` says what is chosen there. |
//! | `reader` | It tells the reader something: it asks for nothing and defines nothing that is used. |
//! | `head` | It introduces what stands under it, which has its own unit. |
//! | `out <reason>` | It is not to be done, for a reason of the project's list. |
//!
//! A mark has to say all of its sentence. It counts when a second agent has read it, which `readings.txt` keeps with a number for the words,
//! the mark and the Lean: when one of them changes, it has to be read again.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use units::marks::{
    Declarations, Mark, Once, Readings, Sentence, Signed, is_second, marks, nothing, number_of, second,
};

use crate::coverage::Unit;

/// The words at the top of `readings.txt`.
const HEAD: &str = "\
# The units of the document whose mark (`marks.txt`) a second agent has read: the unit, the number of the words, the mark and the Lean that
# it named then, and the lane of the reader. `wasm-gen read --by <lane> <unit> …` writes it. When the number of a unit changes, it has to be
# read again.
";

/// A unit as the files name it.
fn name_of(unit: &str) -> String {
    unit.replace(' ', "_")
}

pub struct Marked {
    directory: PathBuf,
    by_unit: BTreeMap<String, String>,
    readings: Readings,
    lean: Declarations,
    /// The pages of `docs/spec-issues/`.
    pages: PathBuf,
}

impl Marked {
    /// The marks in the directory of a version, for the project in `root`, with the text of the generated modules.
    pub fn read(directory: &Path, root: &Path, generated: &[(String, String)]) -> Result<Marked> {
        let mut lean = Declarations::of(&root.join("subprojects/wasm/lean"))?;
        generated.iter().for_each(|(_, text)| lean.add_generated(text));
        let path = directory.join("marks.txt");
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        Ok(Marked {
            directory: directory.to_path_buf(),
            by_unit: parse(&text)?,
            readings: Readings::at(directory)?,
            lean,
            pages: root.join("docs/spec-issues"),
        })
    }

    /// Say of each unit with a mark that it is done, or waits for a second reader: also as one that is written, where the Lean is held to its very words (`Declarations::hold`). Every mark has to name a unit and what there is.
    pub fn apply(&self, units: &mut [Unit]) -> Result<()> {
        let mut left: BTreeSet<&String> = self.by_unit.keys().collect();
        for unit in units {
            let name = name_of(&unit.name);
            let Some(mark) = self.by_unit.get(&name) else { continue };
            left.remove(&name);
            ensure!(!unit.says.is_empty(), "{}: a definition of the source has no mark", unit.name);
            let number = self.number(unit, mark).with_context(|| format!("the mark of {}", unit.name))?;
            let own = marks(mark)?;
            (unit.waits, unit.excluded) = match self.readings.has(&name, number) {
                true => (None, nothing(&own)),
                false => {
                    let is_held = self.readings.had(&name, number)
                        || self.lean.hold(&own, &Sentence::of_itself(&unit.says, &name, true));
                    (Some(second(&own, is_held)), None)
                }
            };
        }
        ensure!(left.is_empty(), "marks.txt has units that are not there: {left:?}");
        let gone = self.readings.gone(&self.by_unit.keys().cloned().collect());
        ensure!(gone.is_empty(), "readings.txt has units without a mark: {gone:?}");
        Ok(())
    }

    /// A number for what a reader reads: another one when the words, the mark or the Lean are.
    fn number(&self, unit: &Unit, mark: &str) -> Result<u64> {
        let mut text = format!("{}\n{mark}", unit.says);
        self.lean_of(mark)?.iter().for_each(|said| text += &format!("\n{said}"));
        Ok(number_of(&text))
    }

    /// What the Lean says that a mark names.
    fn lean_of(&self, mark: &str) -> Result<Vec<&str>> {
        let mut out = Vec::new();
        for mark in marks(mark)? {
            match mark {
                Mark::Lean(names) => {
                    for name in names {
                        out.push(
                            self.lean.said(&name).with_context(|| format!("no `{name}` in the library"))?,
                        );
                    }
                }
                Mark::Issue(pages) => {
                    for page in pages {
                        let is_there = self.pages.join(format!("{page}.md")).is_file();
                        ensure!(is_there, "no page {page} in docs/spec-issues/");
                    }
                }
                Mark::Choice(names) if names.is_empty() => {}
                Mark::Reader | Mark::Head | Mark::Out(_) => {}
                _ => bail!("the document has no such marks: {mark:?}"),
            }
        }
        Ok(out)
    }

    /// Print units with their marks: those that are asked for, or all of the document's that wait. With `lean`, what the mark names.
    pub fn print(&self, units: &[Unit], names: &[&str], lean: bool) -> Result<()> {
        let is_named = named(units);
        let mut once = Once::default();
        for unit in units.iter().filter(|unit| !unit.says.is_empty()) {
            let name = name_of(&unit.name);
            let is_asked = names.iter().any(|asked| is_named(&name, asked));
            if !is_asked && (!names.is_empty() || unit.waits.is_none()) {
                continue;
            }
            let mark = self.by_unit.get(&name).map_or("-", String::as_str);
            println!("{name}\t{}\t{}\t{mark}", unit.kind, unit.waits.or(unit.excluded).unwrap_or("done"));
            unit.says.lines().for_each(|line| println!("    {line}"));
            if lean && mark != "-" {
                for said in self.lean_of(mark)? {
                    once.show(said).lines().for_each(|line| println!("      | {line}"));
                }
            }
        }
        Ok(())
    }

    /// Say that a lane has read the marks of the units that are asked for.
    pub fn second(&mut self, units: &[Unit], lane: &str, words: &[&str]) -> Result<String> {
        let signed = Signed::of(words)?;
        ensure!(!signed.names.is_empty(), "which units: `read --by <lane> <unit> …`");
        let marked = || {
            units
                .iter()
                .map(|unit| (unit, name_of(&unit.name)))
                .filter(|(_, name)| self.by_unit.contains_key(name))
        };
        let is_named = named(units);
        for asked in &signed.names {
            ensure!(
                marked().any(|(_, name)| is_named(&name, asked)),
                "no unit with a mark has the name `{asked}` or one that starts so"
            );
        }
        let is_asked = |name: &str| signed.names.iter().any(|asked| is_named(name, asked));
        let mut waiting = Vec::new();
        let is_open = |unit: &Unit| unit.waits.is_some_and(is_second);
        for (unit, name) in marked().filter(|(unit, name)| is_open(unit) && is_asked(name)) {
            let number = self.number(unit, &self.by_unit[&name])?;
            waiting.push((name.clone(), (name, number)));
        }
        let (readings, left) = signed.of_waiting(&waiting, is_named)?;
        self.readings.sign(readings, lane);
        self.readings.write_with(&self.directory, HEAD)?;
        Ok(format!("{} read, and {left} are left as they were", waiting.len() - left))
    }
}

/// Whether a unit is asked for by a name: the one that is called so, or else each whose name starts so. The first paragraph of a page is not the
/// tenth as well.
fn named(units: &[Unit]) -> impl Fn(&str, &str) -> bool + use<> {
    let all: BTreeSet<String> = units.iter().map(|unit| name_of(&unit.name)).collect();
    move |name, asked| name == asked || !all.contains(asked) && name.starts_with(asked)
}

/// The lines of `marks.txt`, without its comments.
fn parse(text: &str) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (unit, mark) = line.split_once(' ').with_context(|| format!("no mark: `{line}`"))?;
        marks(mark).with_context(|| format!("the mark of {unit}"))?;
        ensure!(out.insert(unit.to_string(), mark.to_string()).is_none(), "{unit} has two marks");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use units::marks::{MARKED, SECOND, SECOND_OF_NOTHING};

    fn unit(says: &str) -> Unit {
        Unit {
            name: "exec/x: A, b".into(),
            kind: "prose",
            waits: Some("reading"),
            excluded: None,
            uses: vec![],
            says: says.into(),
        }
    }

    fn marked(marks: &str, lean: &str) -> Marked {
        let mut declarations = Declarations::default();
        declarations.add(lean);
        Marked {
            directory: PathBuf::new(),
            by_unit: parse(marks).unwrap(),
            readings: Readings::default(),
            lean: declarations,
            pages: PathBuf::new(),
        }
    }

    /// spec 016 FR1, spec 010 FR12: a unit of the document with a mark waits for a second reader until one has read it, and again when its
    /// words or the Lean that the mark names are other ones.
    #[test]
    fn marks_count_when_somebody_has_read_them() {
        let waits = |marked: &Marked, says: &str| {
            let mut units = [unit(says)];
            marked.apply(&mut units).unwrap();
            units[0].waits
        };
        let mark = "# About them.\nexec/x:_A,_b Wasm.f\n";
        // By itself a mark says no more than who wrote it does; what quotes the sentence holds its Lean to it (spec 006 DEC-26).
        let alone = marked(mark, "namespace Wasm\ndef f := 1\nend Wasm\n");
        assert_eq!(waits(&alone, "Its value is always 1."), Some(MARKED));
        let mut first =
            marked(mark, "namespace Wasm\n/-- \"Its value is always 1.\" -/\ndef f := 1\nend Wasm\n");
        assert_eq!(waits(&first, "Its value is always 1."), Some(SECOND));
        let number = first.number(&unit("Its value is always 1."), "Wasm.f").unwrap();
        first.readings.add("exec/x:_A,_b", number, "crypto");
        assert_eq!(waits(&first, "Its value is always 1."), None);
        assert_eq!(waits(&first, "Its value is always 2."), Some(SECOND));
        // What a mark says to ask for nothing is not written: it waits for somebody who says so too, and is left out then.
        let mut nothing = marked("exec/x:_A,_b reader\n", "");
        assert_eq!(waits(&nothing, "Its value is always 1."), Some(SECOND_OF_NOTHING));
        let number = nothing.number(&unit("Its value is always 1."), "reader").unwrap();
        nothing.readings.add("exec/x:_A,_b", number, "crypto");
        let state = |marked: &Marked| {
            let mut units = [unit("Its value is always 1.")];
            marked.apply(&mut units).unwrap();
            (units[0].waits, units[0].excluded.is_some())
        };
        assert_eq!((state(&nothing), state(&first)), ((None, true), (None, false)));
        let other = marked(mark, "namespace Wasm\ndef f := 2\nend Wasm\n");
        let other = Marked { readings: first.readings, ..other };
        assert_eq!(waits(&other, "Its value is always 1."), Some(SECOND));
    }

    /// spec 016 FR1, spec 010 FR12: who signs a unit by its name signs no other one, and who signs a page signs all of it.
    #[test]
    fn a_whole_name_asks_for_one_unit() {
        let units = ["exec/x: paragraph 1", "exec/x: paragraph 10", "exec/y: paragraph 1"]
            .map(|name| Unit { name: name.into(), ..unit("It.") });
        let is_named = named(&units);
        let asked = |by: &str| {
            units.iter().map(|unit| name_of(&unit.name)).filter(|name| is_named(name, by)).collect::<Vec<_>>()
        };
        assert_eq!(asked("exec/x:_paragraph_1"), ["exec/x:_paragraph_1"]);
        assert_eq!(asked("exec/x"), ["exec/x:_paragraph_1", "exec/x:_paragraph_10"]);
        assert!(asked("exec/x:_paragraph_2").is_empty());
    }

    /// spec 016 FR1, spec 010 FR12: a mark names a unit and Lean that there are, and says it in the words of the project.
    #[test]
    fn marks_of_the_document_name_what_there_is() {
        let error = |marks: &str, says: &str| {
            let error =
                marked(marks, "namespace Wasm\ndef f := 1\nend Wasm\n").apply(&mut [unit(says)]).unwrap_err();
            format!("{error:#}")
        };
        assert!(error("exec/x:_A,_b Wasm.g\n", "It.").contains("no `Wasm.g` in the library"));
        assert!(error("exec/x:_A,_c Wasm.f\n", "It.").contains("units that are not there"));
        assert!(error("exec/x:_A,_b issue no-such-page\n", "It.").contains("no page no-such-page"));
        assert!(error("exec/x:_A,_b steps\n", "It.").contains("no such marks"));
        assert!(error("exec/x:_A,_b Wasm.f\n", "").contains("a definition of the source"));
        assert!(parse("exec/x:_A,_b Wasm.f\nexec/x:_A,_b reader\n").is_err());
        assert!(parse("exec/x:_A,_b out because\n").is_err());
    }
}
