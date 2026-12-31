//! What makes true here what a clause says that asks for nothing by its words, what a figure or a small table without a caption shows, and a
//! sentence or a correction whose Lean is not beside its number (spec 070 FR3, spec 004 FR25).
//!
//! `marks.txt` has a line for each: the name of the unit, of the figure (`Figure 12`) or the number of the sentence, with `_` for a space, and its
//! mark. The marks are those of the project (`units::marks`), of which this text needs these:
//!
//! | Mark | What it says |
//! |---|---|
//! | `Pdf.Gen.LinkAnnotation, Pdf.Object` | These definitions and theorems of our Lean, the generated ones too, are what it says. |
//! | `issue pdf-…` | The text says something else elsewhere, and that page of `docs/spec-issues/` has it. |
//! | `choice` | It leaves something open, and `docs/open-points.md` says what is chosen there. |
//! | `reader` | It tells the reader something: it asks for nothing and defines nothing that is used. |
//! | `head` | It introduces what stands under it or in other clauses, which have their own units. |
//! | `out <reason>` | It is not to be done, for a reason of the project's list. |
//!
//! A mark counts when a second agent has read it, which `readings.txt` keeps with a number for the words, the mark and the Lean: when one of them
//! changes, it has to be read again. The same goes for a sentence or a figure that a comment names, with the Lean beside that (`coverage::Cited`). `read marks` prints them with their words and their Lean, and
//! `sign --by <lane>` says that they are right: all, those whose names start so, or those of a clause with all below it, but for those behind
//! `--but`. `read waiting` says how many wait in each clause, and `read waiting 7.5` prints these.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use units::beside::Accounted;
use units::marks::{
    Declarations, Mark, Readings, SECOND, SECOND_OF_NOTHING, Signed, Waiting, marks, nothing, number_of,
};

use crate::Text;
use crate::coverage::{Cited, is_below, marked_things, places};

/// Where the marks and the readings are, in the tree that is counted: its marks name its own Lean, and another commit has others.
const DIRECTORY: &str = "subprojects/pdf/crates/pdf-tables/src";
const MARKS: &str = "marks.txt";

/// The libraries whose Lean a mark can name.
const LIBRARIES: [&str; 2] = ["subprojects/pdf/lean", "subprojects/raster/lean"];

/// The words at the top of `readings.txt`.
const HEAD: &str = "\
# The units, figures and sentences of ISO 32000-2 that a second agent has read, with their mark (`marks.txt`) or beside the comments that name them: the
# name, the number of the words, the mark and the Lean there, and the lane of the reader. `pdf-tables sign --by <lane> <name> …` writes it. When the
# number of one changes, it has to be read again.
";

/// A thing as the files name it.
fn name_of(thing: &str) -> String {
    thing.replace(' ', "_")
}

/// Who has read what, a mark or the Lean beside the comments that name a sentence.
pub fn readings() -> Result<Readings> {
    Readings::at(&PathBuf::from(DIRECTORY))
}

/// All that comments account for and that has no mark, each with its words: what a second agent reads beside the marks.
fn accounted(text: &Text, cited: &Cited, whole: &Whole) -> Result<Vec<Accounted>> {
    cited.accounted(text, &whole.marks.keys().cloned().collect())
}

#[derive(Default)]
pub struct Marked {
    by_name: BTreeMap<String, String>,
    /// Those that a second agent has read as they are.
    read: BTreeSet<String>,
    /// Why there is nothing to do for those whose mark says so.
    nothing: BTreeMap<String, &'static str>,
}

/// The marks with all that a second agent reads: the words, and what the Lean says.
struct Whole {
    marks: BTreeMap<String, String>,
    /// By its name in the files, the words of a thing.
    things: BTreeMap<String, String>,
    lean: Declarations,
    readings: Readings,
}

impl Whole {
    fn read(text: &Text) -> Result<Whole> {
        let mut lean = Declarations::default();
        LIBRARIES.iter().try_for_each(|library| lean.read(Path::new(library)))?;
        text.made()?.iter().for_each(|(_, module)| lean.add(module));
        let things = marked_things(text)?.into_iter().map(|(name, words)| (name_of(&name), words)).collect();
        let path = Path::new(DIRECTORY).join(MARKS);
        let marks = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let readings = Readings::at(&PathBuf::from(DIRECTORY))?;
        let whole = Whole { marks: parse(&marks)?, things, lean, readings };
        let known: BTreeSet<&String> = whole.things.keys().collect();
        let strangers: Vec<&String> = whole.marks.keys().filter(|name| !known.contains(name)).collect();
        ensure!(strangers.is_empty(), "marks.txt has what is not in the text: {strangers:?}");
        let gone = whole.readings.gone(&whole.things.keys().cloned().collect());
        ensure!(gone.is_empty(), "readings.txt has what is not in the text: {gone:?}");
        Ok(whole)
    }

    /// A number for what a reader reads: another one when the words, the mark or the Lean are.
    fn number(&self, name: &str) -> Result<u64> {
        let mark = &self.marks[name];
        let mut said = format!("{}\n{mark}", self.things[name]);
        self.lean_of(mark).with_context(|| format!("the mark of {name}"))?.iter().for_each(|lean| {
            said += &format!("\n{lean}");
        });
        Ok(number_of(&said))
    }

    /// What the Lean says that a mark names.
    fn lean_of(&self, mark: &str) -> Result<Vec<&str>> {
        let mut out = Vec::new();
        for mark in marks(mark)? {
            match mark {
                Mark::Lean(names) => {
                    for name in names {
                        let said = self.lean.said(&name);
                        out.push(said.with_context(|| format!("no `{name}` in the library"))?);
                    }
                }
                Mark::Issue(pages) => {
                    for page in pages {
                        let path = Path::new("docs/spec-issues").join(format!("{page}.md"));
                        ensure!(path.is_file(), "no page {page} in docs/spec-issues/");
                    }
                }
                Mark::Choice(names) if names.is_empty() => {}
                Mark::Reader | Mark::Head | Mark::Out(_) => {}
                _ => bail!("this text has no such marks: {mark:?}"),
            }
        }
        Ok(out)
    }

    /// What waits for a second reader, each with its number: a mark, and what comments name.
    fn waiting(&self, cited: &Cited, all: &[Accounted]) -> Result<Vec<(String, u64)>> {
        let mut waits = Vec::new();
        for name in self.marks.keys() {
            let number = self.number(name)?;
            if !self.readings.has(name, number) {
                waits.push((name.clone(), number));
            }
        }
        let unread = cited.beside.unread(&self.readings, all)?.into_iter();
        waits.extend(unread.map(|(own, number)| (name_of(&own.name), number)));
        Ok(waits)
    }
}

/// Which things somebody means by a clause, or by how their names start.
struct Places {
    /// By their names in the files, the clauses in which things stand.
    clauses: BTreeMap<String, BTreeSet<String>>,
}

impl Places {
    fn read(text: &Text) -> Result<Places> {
        let own = places(text)?.into_iter().map(|(name, clauses)| (name_of(&name), clauses));
        Ok(Places { clauses: own.collect() })
    }

    /// Whether a thing is meant: by its clause where the word is one, and `F` is an annex and no figure; and otherwise by its name.
    fn is_meant(&self, name: &str, asked: &str) -> bool {
        let is_in = |clauses: &BTreeSet<String>| clauses.iter().any(|clause| is_below(clause, asked));
        match self.clauses.values().any(is_in) {
            true => self.clauses.get(name).is_some_and(is_in),
            false => name.starts_with(asked),
        }
    }

    fn is_one_of(&self, name: &str, asked: &[&str]) -> bool {
        asked.iter().any(|one| self.is_meant(name, one))
    }
}

impl Marked {
    pub fn read(text: &Text) -> Result<Marked> {
        let whole = Whole::read(text)?;
        let (mut read, mut without) = (BTreeSet::new(), BTreeMap::new());
        for (name, mark) in &whole.marks {
            let number = whole.number(name)?;
            if whole.readings.has(name, number) {
                read.insert(name.clone());
            }
            without.extend(nothing(&marks(mark)?).map(|why| (name.clone(), why)));
        }
        Ok(Marked { by_name: whole.marks, read, nothing: without })
    }

    pub fn has(&self, thing: &str) -> bool {
        self.by_name.contains_key(&name_of(thing))
    }

    /// What a thing waits for that waits for something without a mark.
    pub fn waits(&self, thing: &str, without: &'static str) -> Option<&'static str> {
        let name = name_of(thing);
        if !self.by_name.contains_key(&name) {
            Some(without)
        } else if self.read.contains(&name) {
            None
        } else {
            Some(if self.nothing.contains_key(&name) { SECOND_OF_NOTHING } else { SECOND })
        }
    }

    /// Why there is nothing to do for a thing, where its mark says so and a second agent has read that.
    pub fn nothing(&self, thing: &str) -> Option<&'static str> {
        let name = name_of(thing);
        self.nothing.get(&name).copied().filter(|_| self.read.contains(&name))
    }
}

/// Print the marks that are meant (`Places`), or all, with their words and what their Lean says; and behind them the sentences and figures that comments name, those that wait for a second agent, or
/// all that are meant.
pub fn show(text: &Text, asked: &[&str]) -> Result<()> {
    let whole = Whole::read(text)?;
    let places = Places::read(text)?;
    let is_asked = |name: &str| asked.is_empty() || places.is_one_of(name, asked);
    print(whole, text, &is_asked, asked.is_empty())
}

/// The same for all that waits in these clauses; and without any how many wait in each clause of the first two levels, where a sentence that stands in several counts in the first one.
pub fn show_waiting(text: &Text, asked: &[&str]) -> Result<()> {
    let whole = Whole::read(text)?;
    let places = Places::read(text)?;
    let cited = Cited::read()?;
    let waits = whole.waiting(&cited, &accounted(text, &cited, &whole)?)?;
    let waits: BTreeSet<String> = waits.into_iter().map(|(name, _)| name).collect();
    if !asked.is_empty() {
        return print(whole, text, &|name| waits.contains(name) && places.is_one_of(name, asked), false);
    }
    let mut counts: BTreeMap<(u32, String), usize> = BTreeMap::new();
    for name in &waits {
        let clause =
            places.clauses.get(name).and_then(BTreeSet::first).map_or("in no clause", String::as_str);
        let clause = clause.split('.').take(2).collect::<Vec<_>>().join(".");
        // Clauses by their numbers, and behind them the annexes.
        let first = clause.split('.').next().and_then(|first| first.parse().ok()).unwrap_or(u32::MAX);
        *counts.entry((first, clause)).or_default() += 1;
    }
    for ((_, clause), count) in &counts {
        println!("{count:>6}  {clause}");
    }
    println!("{:>6}  wait for a second reader", waits.len());
    Ok(())
}

fn print(whole: Whole, text: &Text, is_asked: &dyn Fn(&str) -> bool, is_all: bool) -> Result<()> {
    for name in whole.marks.keys().filter(|name| is_asked(name)) {
        let is_read = whole.readings.has(name, whole.number(name)?);
        println!("== {name}: {}{}", whole.marks[name], if is_read { " (read)" } else { "" });
        println!("{}", whole.things[name]);
        for said in whole.lean_of(&whole.marks[name])? {
            said.lines().for_each(|line| println!("  | {line}"));
        }
    }
    let cited = Cited::read()?;
    let all = accounted(text, &cited, &whole)?;
    let is_asked = |own: &&Accounted| !is_all && is_asked(&name_of(&own.name));
    let names: Vec<&str> = all.iter().filter(is_asked).map(|own| own.name.as_str()).collect();
    if is_all || !names.is_empty() {
        print!("{}", cited.beside.answer(whole.readings, &all, &[&["show"], &names[..]].concat())?);
    }
    Ok(())
}

/// Say that a lane has read the marks and the sentences and figures that comments name, those that are meant (`Places`), or all; but for those that are meant behind `--but`.
pub fn sign(text: &Text, lane: &str, asked: &[&str]) -> Result<usize> {
    let mut whole = Whole::read(text)?;
    let signed = Signed::of(asked)?;
    let places = Places::read(text)?;
    let cited = Cited::read()?;
    let all = accounted(text, &cited, &whole)?;
    let waits = whole.waiting(&cited, &all)?.into_iter();
    let mut waits: Vec<Waiting> = waits.map(|(name, number)| (name.clone(), (name, number))).collect();
    let is_named = |name: &str, asked: &str| places.is_meant(name, asked);
    waits.retain(|(name, _)| signed.names.is_empty() || places.is_one_of(name, &signed.names));
    ensure!(
        !waits.is_empty(),
        "nothing that waits for a second reader stands there or has a name that starts so"
    );
    let (read, _) = signed.of_waiting(&waits, is_named)?;
    let count = read.len();
    whole.readings.sign(read, lane);
    // What nobody accounts for any more has a reading of nothing.
    let there = whole.marks.keys().cloned().chain(all.iter().map(|own| name_of(&own.name))).collect();
    whole.readings.keep(&there);
    whole.readings.write_with(Path::new(DIRECTORY), HEAD)?;
    Ok(count)
}

/// The lines of `marks.txt`, without its comments.
fn parse(text: &str) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (name, mark) = line.split_once(' ').with_context(|| format!("no mark: `{line}`"))?;
        marks(mark).with_context(|| format!("the mark of {name}"))?;
        ensure!(out.insert(name.to_string(), mark.to_string()).is_none(), "{name} has two marks");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: what has a mark waits for a second reader until one has read it as it is, and everything else for what it waited for.
    #[test]
    fn marks_wait_for_a_second_reader() {
        let marked = Marked {
            by_name: parse("# About them.\n7.1 head\n7.2 choice\nFigure_5 reader\n").unwrap(),
            read: BTreeSet::from(["Figure_5".to_string()]),
            nothing: BTreeMap::from([("7.1".to_string(), "a head"), ("Figure_5".to_string(), "a remark")]),
        };
        let waits = |name: &str| marked.waits(name, "a figure");
        assert_eq!(
            (waits("7.1"), waits("7.2"), waits("Figure 5"), waits("Figure 6")),
            (Some(SECOND_OF_NOTHING), Some(SECOND), None, Some("a figure"))
        );
        assert_eq!((marked.nothing("7.1"), marked.nothing("Figure 5")), (None, Some("a remark")));
        assert!(parse("7.1 head\n7.1 reader\n").is_err() && parse("7.1 no mark\n").is_err());
    }

    /// spec 006 FR15: a reader asks for a clause with all below it, and an annex is no figure.
    #[test]
    fn a_clause_has_what_stands_below_it() {
        let of = |name: &str, clauses: &[&str]| {
            (name.to_string(), clauses.iter().map(|clause| clause.to_string()).collect::<BTreeSet<_>>())
        };
        let clauses = [
            of("0x00000001", &["7.5.4", "8.1"]),
            of("0x00000002", &["7.50"]),
            of("Figure_5", &["7.5"]),
            of("0x00000003", &["F.3"]),
        ];
        let places = Places { clauses: clauses.into_iter().collect() };
        let meant = |asked: &str| {
            let own = places.clauses.keys().filter(|name| places.is_meant(name, asked));
            own.map(String::as_str).collect::<Vec<_>>()
        };
        assert_eq!(meant("7.5"), ["0x00000001", "Figure_5"]);
        assert_eq!((meant("8"), meant("F")), (vec!["0x00000001"], vec!["0x00000003"]));
        assert_eq!(
            (meant("Figure"), meant("0x")),
            (vec!["Figure_5"], vec!["0x00000001", "0x00000002", "0x00000003"])
        );
    }

    /// spec 004 FR25: every mark of the list has a form that the project knows.
    #[test]
    fn the_marks_of_pdf_are_read() {
        assert!(!parse(include_str!("marks.txt")).unwrap().is_empty());
    }
}
