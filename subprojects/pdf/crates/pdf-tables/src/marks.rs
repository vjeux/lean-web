//! What makes true here what a clause says that asks for nothing by its words, what a figure or a small table without a caption shows, and a
//! sentence or a correction whose Lean is not beside its number (spec 070 FR3, spec 004 FR25).
//!
//! `marks.txt` has a line for each: the name of the unit with `_` for a space, `7.1`, `Figure_12` or `7.5.4/3`, for a sentence the number of its words, and its mark, which
//! `pdf-tables mark <file>` puts there. That of a clause or a table is for its sentences in which no word binds. The marks are those of the project (`units::marks`), of which
//! this text needs these:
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
//! changes, it has to be read again. The same goes for a sentence or a figure that a comment names, with the Lean beside that (`coverage::Cited`).
//! Who reads them asks as for any other text: `cargo xtask coverage --show iso32000-2 7.5` prints all of a clause and of those below it (`Shown`), and
//! `--sign iso32000-2 --by <lane> 7.5 --but 7.5.4/3` says that they are right, but for that one. `read waiting` says how many wait in each clause.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use units::beside::Accounted;
use units::marks::{
    Declarations, MARKED, Mark, Readings, SECOND, SECOND_OF_NOTHING, Sentence, Signed, Waiting, marks,
    nothing, number_of,
};

use crate::Text;
use crate::coverage::{Cited, Placed, clauses, is_below, marked_things, placed, places};
use crate::entries::said;

/// Where the marks and the readings are, in the tree that is counted: its marks name its own Lean, and another commit has others.
const DIRECTORY: &str = "subprojects/pdf/spec-data/iso32000-2/2020-ec3";
const MARKS: &str = "marks.txt";

/// The libraries whose Lean a mark can name.
const LIBRARIES: [&str; 2] = ["subprojects/pdf/lean", "subprojects/raster/lean"];

/// The words at the top of `marks.txt`.
const HEAD_OF_MARKS: &str = "\
# What makes true here what ISO 32000-2 says, where no comment of the library names it: a line for each clause or table (for its sentences in which no word binds), sentence,
# figure or correction, with a number for the words of a sentence, and its mark (`marks.rs` of `pdf-tables` has what there is). `cargo xtask coverage --show iso32000-2 <clause>`
# prints each with its words, from the copy of whoever has the text, and with the Lean that it names; `pdf-tables mark <file>` writes this file.
";

/// The words at the top of `readings.txt`.
const HEAD: &str = "\
# The units, figures and sentences of ISO 32000-2 that a second agent has read, with their mark (`marks.txt`) or beside the comments that name them: the
# name, the number of the words, the mark and the Lean there, and the lane of the reader. `cargo xtask coverage --sign iso32000-2 --by <lane> <clause> …` writes it. When the
# number of one changes, it has to be read again.
";

/// Where they were until Dec 31 2026. The landing check counts main by this reader, too, and puts an empty file at their new place there, as for any text that has got its first
/// marks: so the old place goes before the new one. When main has them at the new one, this can go, and so can its directory in `sees` of the manifest.
const BEFORE: &str = "subprojects/pdf/crates/pdf-tables/src";

fn directory() -> &'static Path {
    Path::new(if Path::new(BEFORE).join(MARKS).is_file() { BEFORE } else { DIRECTORY })
}

/// A thing as the files name it.
fn name_of(thing: &str) -> String {
    thing.replace(' ', "_")
}

/// Who has read what, a mark or the Lean beside the comments that name a sentence.
pub fn readings() -> Result<Readings> {
    Readings::at(directory())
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
    /// Those whose Lean is held to their very words (`units::marks::Declarations::hold`), and those whose Lean a program has made of the text.
    held: BTreeSet<String>,
    made: BTreeSet<String>,
    /// Why there is nothing to do for those whose mark says so.
    nothing: BTreeMap<String, &'static str>,
}

/// The marks with all that a second agent reads: the words, and what the Lean says.
pub struct Whole {
    pub marks: BTreeMap<String, String>,
    /// By its name in the files, the words of a thing.
    things: BTreeMap<String, String>,
    lean: Declarations,
    readings: Readings,
}

impl Whole {
    /// These marks and this Lean for a text, as a test has them.
    #[cfg(test)]
    pub fn of(text: &Text, marks: &str, module: &str) -> Result<Whole> {
        let mut lean = Declarations::default();
        lean.add(module);
        let things = marked_things(text)?.into_iter().map(|(name, words)| (name_of(&name), words)).collect();
        Ok(Whole { marks: parse(marks)?.0, things, lean, readings: Readings::default() })
    }

    pub fn read(text: &Text) -> Result<Whole> {
        let mut lean = Declarations::default();
        LIBRARIES.iter().try_for_each(|library| lean.read(Path::new(library)))?;
        text.made()?.iter().for_each(|(_, module)| lean.add_generated(module));
        let things = marked_things(text)?.into_iter().map(|(name, words)| (name_of(&name), words)).collect();
        let path = directory().join(MARKS);
        let marks = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let readings = readings()?;
        let (marks, places) = parse(&marks)?;
        let whole = Whole { marks, things, lean, readings };
        // A place is for whoever reads the file, and for the programs that know the units only by it.
        let there: BTreeMap<String, String> =
            placed(text)?.iter().map(|own| (name_of(&own.unit), said(&own.words))).collect();
        let moved = places.iter().filter(|(place, name)| there.get(*place) != Some(name));
        let moved: Vec<&String> = moved.map(|(place, _)| place).collect();
        ensure!(moved.is_empty(), "other sentences stand now where marks.txt has these: {moved:?}");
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
        self.lean_of(mark).with_context(|| format!("the mark of {name}"))?.iter().for_each(|(_, lean)| {
            said += &format!("\n{lean}");
        });
        Ok(number_of(&said))
    }

    /// The Lean that a mark names, each declaration with what it says.
    pub fn lean_of(&self, mark: &str) -> Result<Vec<(String, &str)>> {
        let mut out = Vec::new();
        for mark in marks(mark)? {
            match mark {
                Mark::Lean(names) => {
                    for name in names {
                        let said = self.lean.said(&name);
                        let said = said.with_context(|| format!("no `{name}` in the library"))?;
                        out.push((name, said));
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

    /// How far each mark is.
    pub fn marked(&self) -> Result<Marked> {
        let mut all = Marked { by_name: self.marks.clone(), ..Marked::default() };
        for (name, mark) in &self.marks {
            let number = self.number(name)?;
            if self.readings.has(name, number) {
                all.read.insert(name.clone());
            }
            let own = marks(mark)?;
            let was_read = self.readings.had(name, number);
            // A sentence is called by its number, `0x89eb6e57`, which no other one has; a figure and a table by their names.
            let thing = name.replace('_', " ");
            let sentence = Sentence::of_itself(&self.things[name], &thing, name.starts_with("0x"));
            if was_read || self.lean.hold(&own, &sentence) {
                all.held.insert(name.clone());
            }
            if was_read || self.lean.hold(&own, &Sentence::default()) {
                all.made.insert(name.clone());
            }
            all.nothing.extend(nothing(&own).map(|why| (name.clone(), why)));
        }
        Ok(all)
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

/// Whether a name begins with another one, or with a word that several do: `Figure_5` does with `Figure`, and `Figure_52` does not with `Figure_5`.
pub fn begins_with(name: &str, asked: &str) -> bool {
    let is_digit = |c: char| c.is_ascii_digit();
    name.strip_prefix(asked).is_some_and(|rest| !(asked.ends_with(is_digit) && rest.starts_with(is_digit)))
}

/// Which things somebody means by a clause, or by how their names start.
struct Places {
    /// By their names in the files, the clauses in which things stand.
    clauses: BTreeMap<String, BTreeSet<String>>,
}

impl Places {
    fn read(text: &Text) -> Result<Places> {
        let in_words = |clauses: BTreeSet<String>| clauses.iter().map(|clause| name_of(clause)).collect();
        let own = places(text)?.into_iter().map(|(name, clauses)| (name_of(&name), in_words(clauses)));
        Ok(Places { clauses: own.collect() })
    }

    /// What somebody means by a word. All clauses are looked at to know whether it is one, so this is asked once for each word, and not for each thing that it could mean.
    fn asked<'a>(&self, word: &'a str) -> Asked<'a> {
        let is_clause =
            self.clauses.values().any(|clauses| clauses.iter().any(|clause| is_below(clause, word)));
        Asked { word, is_clause }
    }

    /// Whether a thing is meant.
    fn is_meant(&self, name: &str, asked: &Asked) -> bool {
        let is_in = |clauses: &BTreeSet<String>| clauses.iter().any(|clause| is_below(clause, asked.word));
        match asked.is_clause {
            true => self.clauses.get(name).is_some_and(is_in),
            false => begins_with(name, asked.word),
        }
    }
}

/// A word that somebody names things with: a clause with all that stands in it, and `F` is an annex and no figure; or the beginning of their names.
struct Asked<'a> {
    word: &'a str,
    is_clause: bool,
}

impl Marked {
    /// These marks, of which those with these names are read, as a test has them.
    #[cfg(test)]
    pub fn of(marks_: &str, read: &[&str]) -> Marked {
        let (by_name, _) = parse(marks_).unwrap();
        let why = |(name, mark): (&String, &String)| Some((name.clone(), nothing(&marks(mark).unwrap())?));
        let nothing = by_name.iter().filter_map(why).collect();
        let read = read.iter().map(|name| name.to_string()).collect();
        Marked { read, nothing, held: by_name.keys().cloned().collect(), by_name, ..Marked::default() }
    }

    pub fn read(text: &Text) -> Result<Marked> {
        Whole::read(text)?.marked()
    }

    pub fn has(&self, thing: &str) -> bool {
        self.by_name.contains_key(&name_of(thing))
    }

    /// What a thing waits for that waits for something without a mark.
    pub fn waits(&self, thing: &str, without: &'static str) -> Option<&'static str> {
        self.waits_by(thing, without, &self.held)
    }

    /// The same for a sentence that has only the mark of its whole clause or table: that is for each of them, and about none (spec 006 DEC-26), so nobody has held this one to it, unless a program has read the whole of a table.
    pub fn waits_within(&self, whole: &str, without: &'static str) -> Option<&'static str> {
        self.waits_by(whole, without, &self.made)
    }

    fn waits_by(&self, thing: &str, without: &'static str, held: &BTreeSet<String>) -> Option<&'static str> {
        let name = name_of(thing);
        match () {
            () if !self.by_name.contains_key(&name) => Some(without),
            () if self.read.contains(&name) => None,
            () if self.nothing.contains_key(&name) => Some(SECOND_OF_NOTHING),
            () if held.contains(&name) => Some(SECOND),
            () => Some(MARKED),
        }
    }

    /// Why there is nothing to do for a thing, where its mark says so and a second agent has read that.
    pub fn nothing(&self, thing: &str) -> Option<&'static str> {
        let name = name_of(thing);
        self.nothing.get(&name).copied().filter(|_| self.read.contains(&name))
    }
}

/// How many things wait for a second agent in each clause of the first two levels, where a sentence that stands in several counts in the first one.
pub fn show_waiting(text: &Text) -> Result<()> {
    let whole = Whole::read(text)?;
    let places = Places::read(text)?;
    let cited = Cited::read()?;
    let waits = whole.waiting(&cited, &accounted(text, &cited, &whole)?)?;
    let waits: BTreeSet<String> = waits.into_iter().map(|(name, _)| name).collect();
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

/// The file of the readings when a lane has read the marks and the sentences and figures that comments name, those that are meant (`Places`), or all; but for those that are
/// meant behind `--but`.
pub fn sign(text: &Text, lane: &str, asked: &[&str]) -> Result<String> {
    let mut whole = Whole::read(text)?;
    let asked: Vec<String> = asked.iter().map(|name| name_of(name)).collect();
    let asked: Vec<&str> = asked.iter().map(String::as_str).collect();
    let signed = Signed::of(&asked)?;
    let places = Places::read(text)?;
    let cited = Cited::read()?;
    let all = accounted(text, &cited, &whole)?;
    let waits = whole.waiting(&cited, &all)?.into_iter();
    let mut waits: Vec<Waiting> = waits.map(|(name, number)| (name.clone(), (name, number))).collect();
    let words: BTreeMap<&str, Asked> = asked.iter().map(|word| (*word, places.asked(word))).collect();
    let is_named = |name: &str, asked: &str| places.is_meant(name, &words[asked]);
    let is_one_of = |name: &str| signed.names.iter().any(|asked| is_named(name, asked));
    waits.retain(|(name, _)| signed.names.is_empty() || is_one_of(name));
    ensure!(
        !waits.is_empty(),
        "nothing that waits for a second reader stands there or has a name that starts so"
    );
    let (read, _) = signed.of_waiting(&waits, is_named)?;
    whole.readings.sign(read, lane);
    // What nobody accounts for any more has a reading of nothing.
    let there = whole.marks.keys().cloned().chain(all.iter().map(|own| name_of(&own.name))).collect();
    whole.readings.keep(&there);
    Ok(whole.readings.show(HEAD))
}

/// The marks of `marks.txt` by the names of what they are for, `0x1a2b3c4d` for a sentence, and the places that the file says of the sentences: a line has the unit, for a
/// sentence that counts the number of its words behind that, and the mark. One that stands at several places has the same mark at all of them.
fn parse(text: &str) -> Result<(BTreeMap<String, String>, BTreeMap<String, String>)> {
    let (mut out, mut places) = (BTreeMap::<String, String>::new(), BTreeMap::new());
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (unit, rest) = line.split_once(' ').with_context(|| format!("no mark: `{line}`"))?;
        let number = rest.split_once(' ').filter(|(number, _)| {
            number.len() == 8 && number.bytes().all(|byte| byte.is_ascii_hexdigit()) && unit.contains('/')
        });
        let (name, mark) = match number {
            Some((number, mark)) => (format!("0x{number}"), mark),
            None => (unit.to_string(), rest),
        };
        marks(mark).with_context(|| format!("the mark of {unit}"))?;
        if number.is_some() {
            ensure!(places.insert(unit.to_string(), name.clone()).is_none(), "{unit} has two marks");
        }
        let before = out.insert(name, mark.to_string());
        let is_same = before.as_ref().is_none_or(|before| number.is_some() && before == mark);
        ensure!(is_same, "{unit} has two marks");
    }
    Ok((out, places))
}

/// `marks.txt` with the lines of a file that somebody has written: `7.5.4/3 reader`, `7.5.4/3-9,12 Pdf.Foo` or `table_29/1-4 Pdf.Bar` for the sentences at these places as
/// `read open` has them, or the name of something else that can have a mark; `-` in place of a mark takes one away. It is written in the order of the text.
///
/// Sentences with the same words have one mark, wherever they stand. So whoever marks one of them names all of their places, and all with the same mark: `Left-justified` is
/// for three entries, and what makes it true of one of them need not make it true of the others.
pub fn mark(text: &Text, given: &str) -> Result<usize> {
    let path = Path::new(DIRECTORY).join(MARKS);
    let (mut marks_, _) = parse(&std::fs::read_to_string(&path)?)?;
    let placed = placed(text)?;
    let units: BTreeMap<String, String> =
        placed.iter().map(|own| (name_of(&own.unit), said(&own.words))).collect();
    let things: BTreeSet<String> = marked_things(text)?.keys().map(|name| name_of(name)).collect();
    let mut count = 0;
    let mut at_places: BTreeMap<String, &str> = BTreeMap::new();
    for line in given.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (what, mark) = line.split_once(' ').with_context(|| format!("no mark: `{line}`"))?;
        for name in named(what)? {
            if units.contains_key(&name) {
                at_places.insert(name.clone(), mark);
            }
            let name = units.get(&name).cloned().unwrap_or(name);
            ensure!(things.contains(&name), "the text has no {name}: `{line}`");
            count += 1;
            if mark == "-" {
                marks_.remove(&name);
            } else {
                marks(mark).with_context(|| format!("`{line}`"))?;
                marks_.insert(name, mark.to_string());
            }
        }
    }
    agree(&units, &at_places)?;
    std::fs::write(&path, shown(text, &placed, &marks_)?)?;
    Ok(count)
}

/// Whether the places with the same words, of which `units` has the names, all have the same mark among those that somebody gives.
fn agree(units: &BTreeMap<String, String>, given: &BTreeMap<String, &str>) -> Result<()> {
    let mut by_words: BTreeMap<&String, Vec<&String>> = BTreeMap::new();
    for (place, words) in units {
        by_words.entry(words).or_default().push(place);
    }
    let mut wrong = Vec::new();
    for places in by_words.values() {
        let marks: Vec<Option<&&str>> = places.iter().map(|place| given.get(*place)).collect();
        if marks.iter().any(Option::is_some) && marks.iter().any(|mark| *mark != marks[0]) {
            let own = places.iter().zip(&marks);
            let shown = own.map(|(place, mark)| format!("{place} {}", mark.map_or("(no mark)", |mark| mark)));
            wrong.push(shown.collect::<Vec<_>>().join("; "));
        }
    }
    ensure!(
        wrong.is_empty(),
        "the same words have one mark, and it is for all of their places:\n{}",
        wrong.join("\n")
    );
    Ok(())
}

/// The names that somebody means by `7.5.4/3-9,12`; by anything else itself.
fn named(what: &str) -> Result<Vec<String>> {
    let Some((unit, places)) = what.rsplit_once('/') else { return Ok(vec![what.to_string()]) };
    let mut found = Vec::new();
    for own in places.split(',') {
        let (first, last) = own.split_once('-').unwrap_or((own, own));
        let number = |at: &str| at.parse::<usize>().with_context(|| format!("`{what}` has no places"));
        let (first, last) = (number(first)?, number(last)?);
        ensure!(first <= last, "`{what}` ends before it begins");
        found.extend((first..=last).map(|at| format!("{unit}/{at}")));
    }
    Ok(found)
}

/// The file of these marks: those of each clause with its sentences and figures, then the tables, and what is in neither.
fn shown(text: &Text, placed: &[Placed], marks: &BTreeMap<String, String>) -> Result<String> {
    let mut out = HEAD_OF_MARKS.to_string();
    let mut left: BTreeSet<&String> = marks.keys().collect();
    let mut first = String::new();
    let mut show = |name: String, place: Option<&Placed>| {
        let Some(mark) = marks.get(&name) else { return };
        // A figure can have its caption twice, there and on a page of corrections. A sentence has a line for each place.
        if !left.remove(&name) && place.is_none() {
            return;
        }
        let unit = place.map_or(name.clone(), |place| name_of(&place.unit));
        let group = match unit.split_once(['.', '/', '_']) {
            Some((group, _)) if group.len() < 3 => group.to_string(),
            _ if unit.starts_with("table_") => "Tables".to_string(),
            _ => first.clone(),
        };
        if group != first {
            out += &format!("\n# {group}\n");
            first = group;
        }
        let number = place.map_or(String::new(), |own| format!("{} ", &said(&own.words)[2..]));
        out += &format!("{unit} {number}{mark}\n");
    };
    let mut by_unit: BTreeMap<&str, Vec<&Placed>> = BTreeMap::new();
    for own in placed {
        by_unit.entry(own.unit.rsplit_once('/').map_or("", |(unit, _)| unit)).or_default().push(own);
    }
    let sentences =
        |unit: &str| by_unit.get(unit).into_iter().flatten().map(|own| (said(&own.words), Some(*own)));
    for (clause, figures) in clauses(text) {
        show(name_of(&clause), None);
        sentences(&clause).for_each(|(name, own)| show(name, own));
        figures.into_iter().for_each(|figure| show(name_of(&figure), None));
    }
    for table in &text.whole.tables {
        let unit = format!("table {}", table.number);
        show(name_of(&unit), None);
        sentences(&unit).for_each(|(name, own)| show(name, own));
    }
    if !left.is_empty() {
        out += "\n# What counts in neither\n";
        left.into_iter().for_each(|name| out += &format!("{name} {}\n", marks[name]));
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
            by_name: parse("# About them.\n7.1 head\n7.2 choice\n7.3 Pdf.a\nFigure_5 reader\n").unwrap().0,
            read: BTreeSet::from(["Figure_5".to_string()]),
            held: BTreeSet::from(["7.3".to_string()]),
            made: BTreeSet::new(),
            nothing: BTreeMap::from([("7.1".to_string(), "a head"), ("Figure_5".to_string(), "a remark")]),
        };
        let waits = |name: &str| marked.waits(name, "a figure");
        assert_eq!(
            (waits("7.1"), waits("7.2"), waits("Figure 5"), waits("Figure 6")),
            (Some(SECOND_OF_NOTHING), Some(MARKED), None, Some("a figure"))
        );
        // What holds the Lean to a clause as a whole holds it to none of its sentences (spec 006 DEC-26).
        assert_eq!((waits("7.3"), marked.waits_within("7.3", "a figure")), (Some(SECOND), Some(MARKED)));
        assert_eq!(marked.waits_within("7.1", "a figure"), Some(SECOND_OF_NOTHING));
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
            let asked = places.asked(asked);
            let own = places.clauses.keys().filter(|name| places.is_meant(name, &asked));
            own.map(String::as_str).collect::<Vec<_>>()
        };
        assert_eq!(meant("7.5"), ["0x00000001", "Figure_5"]);
        assert_eq!((meant("8"), meant("F")), (vec!["0x00000001"], vec!["0x00000003"]));
        assert_eq!(
            (meant("Figure"), meant("0x")),
            (vec!["Figure_5"], vec!["0x00000001", "0x00000002", "0x00000003"])
        );
    }

    /// spec 006 FR15: the first sentence of a table is not the tenth, and the first letters of a word are as good as all.
    #[test]
    fn a_number_in_a_name_is_read_to_its_end() {
        assert!(begins_with("table_93/1", "table_93/1") && begins_with("table_93/1", "table_93"));
        assert!(!begins_with("table_93/10", "table_93/1") && !begins_with("table_93/1", "table_9"));
    }

    #[test]
    fn the_same_words_have_one_mark() {
        let units: BTreeMap<String, String> = [("table_1/1", "0xa"), ("table_2/3", "0xa"), ("7.1/1", "0xb")]
            .map(|(at, words)| (at.into(), words.into()))
            .into();
        let of = |given: &[(&str, &'static str)]| {
            agree(&units, &given.iter().map(|(at, mark)| (at.to_string(), *mark)).collect())
                .map_err(|own| own.to_string())
        };
        assert!(
            of(&[("7.1/1", "reader")]).is_ok()
                && of(&[("table_1/1", "Pdf.A"), ("table_2/3", "Pdf.A")]).is_ok()
        );
        assert!(
            of(&[("table_1/1", "Pdf.A")]).unwrap_err().ends_with("\ntable_1/1 Pdf.A; table_2/3 (no mark)")
        );
        assert!(
            of(&[("table_1/1", "Pdf.A"), ("table_2/3", "Pdf.B")]).unwrap_err().contains("table_2/3 Pdf.B")
        );
    }

    /// spec 004 FR25: every mark of the list has a form that the project knows.
    #[test]
    fn the_marks_of_pdf_are_read() {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").join(DIRECTORY).join(MARKS);
        assert!(!parse(&std::fs::read_to_string(file).unwrap()).unwrap().0.is_empty());
    }

    /// spec 004 FR25: a sentence has its place and the number of its words, one that stands at several places has one mark, and several are marked with a line.
    #[test]
    fn sentences_are_marked_by_their_places() {
        let (marks, places) =
            parse("7.1/2 0000000a reader\n7.3/1 0000000a reader\ntable_C.1-1 head\n").unwrap();
        let names = |all: &BTreeMap<String, String>| all.keys().cloned().collect::<Vec<_>>();
        assert_eq!(
            (names(&marks), names(&places)),
            (vec!["0x0000000a".into(), "table_C.1-1".into()], vec!["7.1/2".into(), "7.3/1".into()])
        );
        assert!(parse("7.1/2 0000000a reader\n7.3/1 0000000a head\n").is_err());
        assert!(parse("7.1/2 0000000a reader\n7.1/2 0000000b reader\n").is_err());
        assert_eq!(
            named("table_29/1-3,7").unwrap(),
            ["table_29/1", "table_29/2", "table_29/3", "table_29/7"]
        );
        assert_eq!(named("Figure_5").unwrap(), ["Figure_5"]);
        assert!(named("7.1/3-2").is_err() && named("7.1/x").is_err());
    }
}
