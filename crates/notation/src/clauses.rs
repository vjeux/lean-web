//! The units of ECMA-262 (spec 004 FR25): the algorithms, productions, tables, definitions and requirements of each clause, what each
//! waits for, and what it calls.
//!
//! What the transcription has is a hole in the layout, and `gen --check` compares it with the text byte for byte. So a part of a clause
//! is data when the layout has a hole there, and what stands in the hole says what the part calls. What its words mean is in the text's
//! definitions: a part uses those of the terms that it has, too.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use anyhow::{Context, Result, bail, ensure};
use notation::library::in_parallel;
use units::marks::{Mark, Readings, marks, nothing, second};
use versions::Versions;

use crate::calls::{self, Defined, Families, Name, Sort, named, of_algorithm};
use crate::coverage::{PROSE, SENTENCE, Unit, asks};
use crate::edition::{Edition, Transcribed};
use crate::file::{Clause, Item, Kind};
use crate::known::{self, Known};
use crate::layout::{Filler, Held, MARK, all_steps, without_mark};
use crate::phrase::Phrasebook;
use crate::spec::{self, Spec};
use crate::term::Term;
use crate::terms::{Terms, without_tags};
use crate::texts::Read;

/// Why a part of the text is not to be done.
const INFORMATIVE: &str = "the text says that the section is not normative";
const AS_BEFORE: &str = "the clause that this one takes the place of says it in the same words";

/// The lines of a clause that are in no clause inside it, each with its place in the file.
pub type Own = Vec<(usize, String)>;

/// A part of a clause.
struct Part {
    kind: &'static str,
    /// The place of its first line in the file.
    first: usize,
    text: String,
    /// Whether it is data in the layout, and the numbers of the holes that are there for it (`numbered`).
    is_data: bool,
    holes: Vec<usize>,
    /// Whether it says something beside its data: “a built-in function object _F_ (when the method is present)” (§10.3.2).
    says_more: bool,
    mark: Option<String>,
    /// The cells of a table.
    cells: Vec<Cell>,
}

/// A cell of a table. One with words of its own, in a table that is data, is a unit like a paragraph: “This field must not change after the
/// module is parsed” (§16.2.1.6) is in none of the holes beside it.
#[derive(Default)]
struct Cell {
    /// The place of its tag in the file.
    first: usize,
    /// Its row, counted from 1 without the headings, and its place in it.
    row: usize,
    column: usize,
    /// What it says, without notes.
    text: String,
    is_data: bool,
    says_more: bool,
    mark: Option<String>,
}

/// The tags that start a part, what the part is, and what ends it.
const STARTS: &[(&str, &str, &str)] = &[
    ("<emu-alg", "algorithm", "</emu-alg>"),
    ("<emu-grammar type=\"definition\"", "production", "</emu-grammar>"),
    ("<emu-table", "table", "</emu-table>"),
    ("<p>", "requirement", "</p>"),
    ("<li>", "requirement", "</li>"),
    // `<li oldids="sec-function.length">`
    ("<li ", "requirement", "</li>"),
    ("<dt", "requirement", "</dt>"),
    ("<dd>", "requirement", "</dd>"),
    ("<emu-eqn", "definition", "</emu-eqn>"),
    // The two forms that a finite Number has (§6.1.6.1), and the elements and forms of the Date Time String Format (§21.4.1.32).
    ("<div class=\"math-display\"", "requirement", "</div>"),
    ("<figure", "table", "</figure>"),
    ("<pre", "requirement", "</pre>"),
];

/// What is no part, and where it ends: the name of something, and what is only for the reader.
const NO_PARTS: &[(&str, &str)] = &[("<h1", "</h1>"), ("<h2", "</h2>"), ("<emu-note", "</emu-note>")];

/// The parts of a clause's own lines, in order, without notes and examples.
fn parts(lines: &Own) -> Vec<Part> {
    parts_and_rest(lines).0
}

/// The parts of a clause's own lines, and the words that are in none of them, no name, no note and no example.
fn parts_and_rest(lines: &Own) -> (Vec<Part>, Vec<String>) {
    let mut out: Vec<Part> = Vec::new();
    let mut rest = Vec::new();
    // What ends that which is no part.
    let mut skipped: Option<&str> = None;
    // The part that is open, and the tag that ends it.
    let mut open: Option<(Part, &'static str)> = None;
    let mut cells = Cells::default();
    for (place, line) in lines {
        let (line, mark) = without_mark(line);
        let tag = line.trim();
        // A note in a table is a part of its cell.
        if open.is_none() && skipped.is_none() {
            // `<emu-alg example>`; a paragraph can have the word.
            let is_example = tag.split('>').next().is_some_and(|tag| spec::has_flag(tag, "example"));
            let examples = [("<emu-alg", "</emu-alg>"), ("<emu-grammar", "</emu-grammar>")];
            let examples = examples.iter().filter(|_| is_example);
            let none = NO_PARTS.iter().chain(examples).find(|(start, _)| tag.starts_with(start));
            skipped = none.map(|(_, end)| *end);
        }
        if let Some(end) = skipped {
            skipped = skipped.filter(|_| !tag.contains(end));
            continue;
        }
        if open.is_none() {
            let Some((_, kind, end)) = STARTS.iter().find(|(start, ..)| tag.starts_with(start)) else {
                rest.extend(says_words(tag).then(|| tag.to_string()));
                continue;
            };
            let part = Part {
                kind,
                first: *place,
                text: String::new(),
                is_data: false,
                holes: vec![],
                says_more: false,
                mark: None,
                cells: vec![],
            };
            open = Some((part, end));
        }
        let Some((part, end)) = &mut open else { continue };
        part.is_data |= tag.contains("{{");
        part.holes.extend(number_of_hole(tag));
        part.says_more |= says_words(tag);
        let is_of_cell = part.kind == "table" && cells.line(*place, tag, mark);
        part.mark = part.mark.take().or(mark.filter(|_| !is_of_cell).map(str::to_string));
        part.text.push_str(tag);
        part.text.push('\n');
        if tag.contains(*end) || *end == "</li>" && tag.starts_with("<ul") {
            // `<dd></dd>`: a description that has no words says nothing.
            let part = open.take().map(|(part, _)| Part { cells: std::mem::take(&mut cells).done, ..part });
            out.extend(part.filter(|part| part.is_data || !is_empty(part)));
        }
    }
    (out, rest)
}

/// Whether a line of a layout says something that is no data: it has letters outside of its tags and its holes. How data is written says
/// nothing: `&lt;{{key}}>`, and the 𝔽 of a Number, `*{{key}}*<sub>𝔽</sub>`.
fn says_words(line: &str) -> bool {
    let mut rest = line.to_string();
    for (start, end) in [("{{", "}}"), ("<sub>", "</sub>"), ("<", ">"), ("&", ";")] {
        while let Some((before, (_, after))) =
            rest.split_once(start).and_then(|(before, rest)| Some((before, rest.split_once(end)?)))
        {
            rest = format!("{before}{after}");
        }
    }
    rest.contains(char::is_alphanumeric)
}

impl Part {
    /// Whether it says something that its data doesn't. What a table says beside it is in its cells.
    fn says_more_than_data(&self) -> bool {
        self.says_more && self.kind != "table"
    }
}

/// Whether nothing stands between the tags of a paragraph, an item or a label.
fn is_empty(part: &Part) -> bool {
    matches!(part.kind, "requirement") && words(&part.text).is_empty()
}

/// The cells of a table, while its lines are read.
#[derive(Default)]
struct Cells {
    done: Vec<Cell>,
    open: Option<Cell>,
    is_in_note: bool,
    /// Whether the row has a cell already.
    has_cell: bool,
}

impl Cells {
    /// Take a line of the table; the answer is whether it is of a cell. Each cell starts and ends on lines of its own.
    fn line(&mut self, place: usize, tag: &str, mark: Option<&str>) -> bool {
        if tag.starts_with("<tr") {
            self.has_cell = false;
        }
        if tag.starts_with("<td") {
            let (row, column) = self.done.last().map_or((0, 0), |last| (last.row, last.column));
            let (row, column) = if self.has_cell { (row, column + 1) } else { (row + 1, 1) };
            self.has_cell = true;
            self.open = Some(Cell { first: place, row, column, ..Cell::default() });
        }
        let Some(cell) = &mut self.open else { return false };
        let said =
            if tag.starts_with("<td") { tag.split_once('>').map_or("", |(_, said)| said) } else { tag };
        self.is_in_note |= said.starts_with("<emu-note");
        if !self.is_in_note {
            cell.text.push_str(said.strip_suffix("</td>").unwrap_or(said));
            cell.text.push('\n');
        }
        cell.says_more |= !self.is_in_note && says_words(said);
        self.is_in_note &= !tag.contains("</emu-note>");
        cell.is_data |= tag.contains("{{");
        cell.mark = cell.mark.take().or(mark.map(str::to_string));
        if tag.contains("</td>") {
            self.done
                .extend(self.open.take().map(|cell| Cell { text: cell.text.trim().to_string(), ..cell }));
        }
        true
    }
}

/// The lines of the layouts with a number in the place of what each hole is, in the order of what stands in them.
fn numbered(transcribed: &[Transcribed]) -> Vec<String> {
    let mut n = 0;
    let mut out = Vec::new();
    for line in transcribed.iter().flat_map(|part| part.layout.lines()) {
        // A mark is no data, and data can stand behind one.
        let mark = line.find(MARK).and_then(|at| Some(at + line[at..].find("}}")? + 2));
        let (marked, line) = line.split_at(mark.unwrap_or(0));
        let hole = line.split_once("{{");
        out.push(match hole.and_then(|(before, rest)| Some((before, rest.split_once("}}")?))) {
            Some((before, (inside, after))) if !inside.starts_with("clause ") => {
                n += 1;
                format!("{marked}{before}{{{{{}}}}}{after}", n - 1)
            }
            _ => format!("{marked}{line}"),
        });
    }
    out
}

fn number_of_hole(line: &str) -> Option<usize> {
    line.split_once("{{")?.1.split_once("}}")?.0.parse().ok()
}

/// How many productions a block of grammar defines: `Name[Yield] :`, `Name ::`, `Name :::`.
fn productions(text: &str) -> usize {
    let is_name = |word: &str| {
        word.starts_with(|c: char| c.is_ascii_uppercase())
            && word.chars().all(|c| c.is_ascii_alphanumeric() || "[],?~+_".contains(c))
    };
    let words: Vec<&str> = text.split_whitespace().collect();
    // `Name[Yield, Await] :` has its parameters in several words.
    let starts = words.iter().enumerate().filter(|(i, word)| {
        matches!(**word, ":" | "::" | ":::") && *i > 0 && {
            let before = words[..*i].iter().rev().take(6).copied().collect::<Vec<_>>();
            is_name(before[0]) || before[0].ends_with(']')
        }
    });
    starts.count().max(1)
}

/// The sentence of the phrasebook that a part is, with its mark.
pub fn general_of<'a>(book: &'a Phrasebook, says: &str) -> Option<&'a (String, String)> {
    let said = words(says).replace('\n', " ");
    book.sentences.iter().find(|(_, words)| is_sentence(&said, words))
}

/// What `readings.txt` calls a sentence of the phrasebook: its words, in one.
pub fn name_of_sentence(words: &str) -> String {
    words.replace(' ', "_")
}

/// Whether a text is what a sentence of the phrasebook says: `{x}` is a reference, and `…` any text without a tag.
fn is_sentence(text: &str, pattern: &str) -> bool {
    if let Some(rest) = pattern.strip_prefix("{x}") {
        // To a clause, or to everything that defines a method.
        let to = |start: &str, end: &str| text.strip_prefix(start).and_then(|text| text.split_once(end));
        let reference = to("<emu-xref href=\"#", "></emu-xref>")
            .or_else(|| to("<emu-concrete-method-dfns for=\"", "></emu-concrete-method-dfns>"));
        return reference.is_some_and(|(_, after)| is_sentence(after, rest));
    }
    if let Some(rest) = pattern.strip_prefix('…') {
        let end = text.find('<').unwrap_or(text.len());
        let places = text.char_indices().map(|(i, _)| i).chain([text.len()]);
        return places.take_while(|i| *i <= end).any(|i| is_sentence(&text[i..], rest));
    }
    match (pattern.chars().next(), text.chars().next()) {
        (None, None) => true,
        (Some(p), Some(t)) if p == t => is_sentence(&text[t.len_utf8()..], &pattern[p.len_utf8()..]),
        _ => false,
    }
}

/// The words of a part without the tags around them.
fn words(text: &str) -> &str {
    let mut text = text.trim();
    for tag in ["li", "p", "dt", "dd", "p"] {
        if let Some(inner) = text.strip_prefix(&format!("<{tag}>")) {
            let inner = inner.trim_start();
            text = inner.strip_suffix(&format!("</{tag}>")).unwrap_or(inner).trim_end();
        }
    }
    text.strip_suffix("<ul>").unwrap_or(text).trim_end()
}

/// Fail unless what a sentence introduces stands under it: another part of its clause, or a clause inside it (`has_more`). Where it says
/// "the following steps", that has to be an algorithm, and one that is data.
fn introduces(text: &[Part], i: usize, data: &[Part], has_more: bool) -> Result<()> {
    let next = text.get(i + 1);
    match text[i].text.contains("the following steps") {
        true => ensure!(
            next.is_some_and(|next| next.kind == "algorithm")
                && data.get(i + 1).is_some_and(|next| next.is_data),
            "no steps come after `{}`",
            words(&text[i].text)
        ),
        false => ensure!(next.is_some() || has_more, "nothing comes after `{}`", words(&text[i].text)),
    }
    Ok(())
}

/// What a mark of a text can name: the steps and the data of its own clauses, and those of the texts before it when it is read for some of its clauses
/// only.
struct There<'a> {
    clauses: &'a BTreeMap<&'a str, &'a Clause>,
    spec: &'a Spec,
    before: &'a [Arc<Defined>],
}

impl There<'_> {
    /// Fail when a mark says that steps or data do something, and there are none: steps are no data. A mark without ids is about the sentence's own
    /// clause.
    fn has(&self, mark: &Mark, own: &spec::Clause) -> Result<()> {
        // Steps say what an operation does, and are no data.
        let is_data = |item: &Item| match item {
            Item::Algorithm(header, _) => !header.facts.is_empty(),
            Item::Rules(..) | Item::Rule(..) | Item::Errors(..) => false,
            _ => true,
        };
        let (what, ids, is_it): (_, _, &dyn Fn(&Item) -> bool) = match mark {
            Mark::Steps(ids) => ("steps", ids, &are_steps),
            Mark::Data(ids) => ("data", ids, &is_data),
            _ => return Ok(()),
        };
        let is_before = |id: &String| {
            self.before.iter().any(|text| match mark {
                Mark::Steps(_) => text.with_steps.contains(id),
                _ => text.data_of.contains_key(id),
            })
        };
        let own = [own.id.clone()];
        for id in if ids.is_empty() { &own[..] } else { ids } {
            // The id of a table is that of its clause's data.
            let clause = self.clauses.get(id.as_str()).copied().or_else(|| {
                let is_it =
                    |line: &String| line.contains("<emu-table") && spec::attribute(line, "id") == Some(id);
                let at = self.spec.lines.iter().rposition(is_it)?;
                // The innermost one around it, which is the last of those that begin before it.
                let holder =
                    self.spec.all().into_iter().rfind(|clause| (clause.start..clause.end).contains(&at))?;
                self.clauses.get(holder.id.as_str()).copied()
            });
            let found = clause.is_some_and(|clause| clause.items.iter().any(is_it));
            ensure!(found || !ids.is_empty() && is_before(id), "`{id}` has no {what} here");
        }
        Ok(())
    }
}

/// What `docs`, the Lean and the inputs have that a mark can name, and who has read which.
pub struct Library {
    pub known: Known,
    pub readings: Readings,
}

/// A text with everything that is asked to say what its units are, and what each waits for.
pub struct Units {
    pub read: Read,
    pub library: Library,
    /// What the texts define that it is after, the last of them first.
    before: Vec<Arc<Defined>>,
}

/// What every text of the project can name in its marks.
pub fn project(versions: &Versions) -> Result<Known> {
    Known::of_the_project(Path::new("."), known::inputs(versions)?)
}

/// What texts define that others are after, for who asks for many texts: each is read once, though all that come after it ask for it, and they for each other's. By the names of a text and of those that
/// it is after, and the directory of what is written of it; whoever asks for one that is being read waits for that.
#[derive(Default)]
pub struct Before(Mutex<BTreeMap<(Vec<String>, PathBuf), OfOne>>);

/// What one of them defines, when somebody has read it.
type OfOne = Arc<Mutex<Option<Arc<Defined>>>>;

impl Before {
    pub fn of(&self, project: &Known, text: &Edition) -> Result<Arc<Defined>> {
        let all = || self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let names = [text].into_iter().chain(&text.after).map(|text| text.name.clone()).collect();
        let own = all().entry((names, text.data.clone())).or_default().clone();
        // Nobody waits here for who waits for them: a text asks only for those that it is after.
        let mut own = own.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(defined) = &*own {
            return Ok(defined.clone());
        }
        let defined = Arc::new(Units::with(project, text, self)?.with_what_they_define()?.1);
        Ok(own.insert(defined).clone())
    }
}

impl Units {
    pub fn new(project: &Known, edition: &Edition) -> Result<Units> {
        Units::with(project, edition, &Before::default())
    }

    /// The same for one of many texts that are asked for together.
    pub fn with(project: &Known, edition: &Edition, texts: &Before) -> Result<Units> {
        let before = edition.after.iter().rev().map(|text| texts.of(project, text)).collect::<Result<_>>()?;
        let read = Read::new(edition)?;
        let is_of_262 = edition.input == "ecma262";
        let title = (!is_of_262).then_some(edition.title.as_str());
        let known = project.of_a_text(&edition.whole_text()?, &read.book, title);
        Ok(Units { read, library: Library { known, readings: Readings::at(&edition.data)? }, before })
    }

    /// All of them, in the order of the text.
    pub fn all(&self) -> Result<Vec<Unit>> {
        Ok(self.with_what_they_define()?.0)
    }

    fn with_what_they_define(&self) -> Result<(Vec<Unit>, Defined)> {
        units(&self.read, &self.library, &self.before)
    }
}

/// What somebody said of a sentence.
struct Marked<'a> {
    marks: Vec<Mark>,
    /// How the marks are written, with the reference of the sentence in the place of `{x}`.
    text: String,
    /// When it is what the phrasebook says of such a sentence wherever it stands: that mark, and the words there.
    general: Option<(&'a str, &'a str)>,
}

impl<'a> Marked<'a> {
    /// The mark of its own that a sentence has, or the one that it has wherever it stands.
    fn of(
        own: Option<&str>,
        book: &'a Phrasebook,
        says: &str,
        may_be_general: bool,
    ) -> Result<Option<Marked<'a>>> {
        if let Some(text) = own {
            return Ok(Some(Marked { marks: marks(text)?, text: text.to_string(), general: None }));
        }
        let Some((mark, words)) = general_of(book, says).filter(|_| may_be_general) else { return Ok(None) };
        let text = with_reference(mark, says);
        Ok(Some(Marked { marks: marks(&text)?, text, general: Some((mark, words)) }))
    }

    /// Somebody else has to read what a mark says: that of the sentence here, or once that of the phrasebook.
    fn waits(&self, library: &Library, unit: &str, says: &str) -> Option<&'static str> {
        let (name, says, text) = match self.general {
            None => (unit.to_string(), says.trim(), self.text.as_str()),
            Some((mark, words)) => (name_of_sentence(words), words, mark),
        };
        let number = library.known.number(says, text, &self.marks);
        let is_held = || library.readings.had(&name, number) || library.known.hold(&self.marks, says, unit);
        (!library.readings.has(&name, number)).then(|| second(&self.marks, is_held()))
    }

    /// Fail unless what the marks name is there, and say of a unit what they say. `introduces` is for one that says that it introduces
    /// something.
    fn tell(
        &self,
        new: &mut Unit,
        library: &Library,
        clause: &spec::Clause,
        there: &There,
        introduces: impl Fn() -> Result<()>,
    ) -> Result<()> {
        let known = library.known.check(&self.marks, &clause.id);
        let there = known.and_then(|()| self.marks.iter().try_for_each(|mark| there.has(mark, clause)));
        let there = there.and_then(|()| if self.marks[0] == Mark::Head { introduces() } else { Ok(()) });
        there.with_context(|| format!("the mark of {}", new.unit))?;
        // It is only left out when somebody else says so, too.
        new.excluded = nothing(&self.marks).filter(|_| new.waits.is_empty());
        // Somebody has looked at it.
        if new.kind == "prose" && new.excluded.is_none() {
            new.kind = "requirement";
        }
        for mark in &self.marks {
            // What is open uses nothing. Steps and data without a name are those of the clause.
            let own = [clause.id.clone()];
            let ids = match mark {
                Mark::Steps(ids) | Mark::Data(ids) if ids.is_empty() => &own[..],
                Mark::Steps(ids) | Mark::Data(ids) => ids,
                _ => &[],
            };
            new.uses.extend(ids.iter().map(|id| format!("#{id}")));
            if let Mark::Text(section) = mark {
                new.uses.insert(section.replacen('#', ":", 1));
            }
        }
        new.mark = Some(self.text.clone());
        Ok(())
    }
}

/// The mark of a sentence of the phrasebook, with the id that the sentence refers to in the place of `{x}`: `data {x}`.
pub fn with_reference(mark: &str, says: &str) -> String {
    let reference = says.split_once("href=\"#").and_then(|(_, rest)| rest.split_once('"'));
    reference.map_or(mark.to_string(), |(id, _)| mark.replace("{x}", id))
}

/// The cells of a table that are units of their own, each with its mark: those with words of their own, in a table that is data. The name of a
/// code point that stands beside its number is a part of the number: `<U+0008 BACKSPACE>`.
fn cells_of<'a>(text: &'a Part, data: Option<&'a Part>, holes: &[&Held]) -> Vec<(&'a Cell, Option<&'a str>)> {
    let Some(data) = data.filter(|_| !holes.is_empty()) else { return vec![] };
    let is_name = |said: &str| {
        let terms = holes.iter().flat_map(|hole| &hole.terms);
        terms
            .into_iter()
            .any(|term| matches!(term, Term::Node("codepoint", parts) if parts[1].text() == said))
    };
    let own = text.cells.iter().zip(&data.cells).filter(|(cell, of)| {
        let said = without_tags(&cell.text);
        (!of.is_data || of.says_more) && !said.trim().is_empty() && !is_name(said.trim())
    });
    own.map(|(cell, of)| (cell, of.mark.as_deref())).collect()
}

/// Whether an item says what an operation does.
fn are_steps(item: &Item) -> bool {
    match item {
        Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => !steps.is_empty(),
        Item::Errors(..) => true,
        _ => false,
    }
}

/// The units that are data of each clause, and by the id of each table in it as well.
fn with_tables(
    spec: &Spec,
    mut data_of: BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    for clause in spec.all() {
        let Some(units) = data_of.get(&clause.id).cloned() else { continue };
        let tables = spec.lines[clause.start..clause.end].iter().filter(|line| line.contains("<emu-table"));
        for id in tables.filter_map(|line| spec::attribute(line, "id")) {
            data_of.entry(id.to_string()).or_insert_with(|| units.clone());
        }
    }
    data_of
}

/// Which units define what the texts of the web call of an edition.
pub fn defined(versions: &Versions, edition: &Edition) -> Result<Defined> {
    Ok(Units::new(&project(versions)?, edition)?.with_what_they_define()?.1)
}

/// The words of a sentence, without the tags around them and without the marks that a later edition puts around a name: the draft writes
/// `` `Array` `` where ES2026 has the word alone.
fn same_words(text: &str) -> String {
    without_tags(text).replace(['`', '*', '"'], "").split_whitespace().collect::<Vec<_>>().join(" ")
}

/// For a later text: what the clauses of the texts before it say that its own ones take the place of, sentence by sentence, and their headings.
fn said_before(edition: &Edition, own: &BTreeMap<String, Own>) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if !edition.is_later() {
        return Ok(out);
    }
    for (_, spec) in edition.before()? {
        for (id, lines) in
            own_lines(spec.lines.iter().cloned()).into_iter().filter(|(id, _)| own.contains_key(id))
        {
            let says = parts(&lines).into_iter().flat_map(|part| {
                part.cells.into_iter().map(|cell| cell.text).chain([part.text]).collect::<Vec<_>>()
            });
            let says = says.chain(heading_of(&spec, &id)).map(|text| same_words(&text));
            out.entry(id).or_default().extend(says);
        }
    }
    Ok(out)
}

/// The heading of a clause, on one line.
fn heading_of(spec: &Spec, id: &str) -> Option<String> {
    let clause = spec.all().into_iter().find(|clause| clause.id == id)?;
    let lines = &spec.lines[clause.start..clause.end];
    let first = lines.iter().position(|line| line.contains("<h1>"))?;
    let last = lines.iter().position(|line| line.contains("</h1>"))?;
    Some(lines[first..=last].join(" "))
}

/// The units of a text, and what they define. `before` is what the texts define that it is after.
fn units(read: &Read, library: &Library, before: &[Arc<Defined>]) -> Result<(Vec<Unit>, Defined)> {
    let Read { edition, book, transcribed, .. } = read;
    let one = |unit: String, kind, waits| Unit {
        text: edition.input.clone(),
        page: edition.file.clone().into(),
        ..one(unit, kind, waits)
    };
    let spec = edition.text()?;
    let held = in_parallel(transcribed, |part| {
        Filler { book, words: &part.words }
            .held(&part.clauses, &part.layout)
            .with_context(|| format!("in {}", part.id))
    });
    let held: Vec<Held> = held.into_iter().collect::<Result<Vec<_>>>()?.concat();
    let clauses: BTreeMap<&str, &Clause> = transcribed
        .iter()
        .flat_map(|part| &part.clauses)
        .map(|clause| (clause.id.as_str(), clause))
        .collect();
    let own = own_lines(spec.lines.iter().cloned());
    let layout = own_lines(numbered(transcribed).into_iter());
    let missing: BTreeMap<String, usize> = crate::check::missing(&spec, transcribed).into_iter().collect();
    let informative = informative(&spec);
    // A text that is read for some of its clauses can name what those before it have.
    let theirs = if edition.chosen()?.is_empty() { &[] } else { before };
    let there = There { clauses: &clauses, spec: &spec, before: theirs };
    let as_before = said_before(edition, &own)?;
    // A text that shows whole clauses says in its marks what of them asks for something new. One that is read for some of its clauses is an edition by itself.
    let is_marked: BTreeSet<String> = match edition.chosen()?.is_empty() {
        true => crate::texts::marks_of(&edition.marks()?)?.into_keys().collect(),
        false => BTreeSet::new(),
    };
    // Nothing is said yet of the chapters that amend another standard, not even what a sentence means wherever it stands.
    let left_out: Vec<&spec::Clause> =
        spec.clauses.iter().filter(|top| edition.leaves_out(&top.id)).collect();
    let mut out: Vec<Unit> = Vec::new();
    // What every unit calls, and which units define what.
    let mut calls: Vec<BTreeSet<Name>> = Vec::new();
    let mut defined: BTreeMap<Name, BTreeSet<String>> = BTreeMap::new();
    // The text of each unit, for the terms in it, and which units define those.
    let mut texts: Vec<String> = Vec::new();
    let mut terms = Terms::default();
    // The units of a clause that are data.
    let mut data_of: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let all = spec.all();
    for clause in all.iter().copied() {
        let (parts_of, others) = own.get(&clause.id).map(parts_and_rest).unwrap_or_default();
        let has_more = all.iter().any(|inner| inner.start > clause.start && inner.end < clause.end);
        // A clause without a layout has nothing that is data.
        let (data, others) = layout.get(&clause.id).map_or((vec![], others), parts_and_rest);
        ensure!(
            others.is_empty() || informative.contains(&clause.id),
            "no unit has these words of {}: {}",
            clause.id,
            others.join(" ")
        );
        let names_of_parts = names_of(&clause.id, &parts_of, &data)?;
        let is_left_out = left_out.iter().any(|top| (top.start..top.end).contains(&clause.start));
        let first = out.len();
        let theirs = as_before.get(&clause.id);
        let is_repeated = |says: &str| theirs.is_some_and(|theirs| theirs.contains(&same_words(says)));
        for (i, part) in parts_of.iter().enumerate() {
            let own: Vec<_> = names_of_parts.iter().filter(|(.., of)| *of == i).collect();
            let kind = own[0].1;
            let holes: Vec<&Held> =
                data.get(i).into_iter().flat_map(|part| &part.holes).map(|&n| &held[n]).collect();
            let own_mark = data.get(i).and_then(|part| part.mark.as_deref());
            let is_whole = !holes.is_empty() && !data[i].says_more_than_data();
            let is_asked = !is_whole && !is_left_out && !is_repeated(&part.text);
            let marked = Marked::of(own_mark, book, &part.text, is_asked)?;
            let waits = match kind {
                _ if is_whole => None,
                "algorithm" => Some("an algorithm that is no data yet"),
                "production" => Some("a production that is no data yet"),
                "table" => Some("a table"),
                "prose" => Some(PROSE),
                _ => Some(SENTENCE),
            };
            // A block of grammar has a unit for each of its productions.
            let grammar: Vec<&notation::grammar::Production> = holes
                .iter()
                .filter(|hole| hole.defines)
                .filter_map(|hole| match &clauses.get(clause.id.as_str())?.items[hole.item] {
                    Item::Grammar(productions) | Item::Extension(_, productions) => Some(productions),
                    _ => None,
                })
                .flatten()
                .collect();
            ensure!(
                grammar.is_empty() || grammar.len() == own.len(),
                "{} productions of {} are counted as {}",
                grammar.len(),
                clause.id,
                own.len()
            );
            for (j, (unit, ..)) in own.iter().enumerate() {
                let unit = unit.clone();
                let waits = marked.as_ref().map_or(waits, |marked| marked.waits(library, &unit, &part.text));
                let mut called = BTreeSet::new();
                match grammar.get(j) {
                    Some(production) => {
                        let name = (Sort::Production, production.name.clone());
                        defined.entry(name).or_default().insert(unit.clone());
                        symbols(production, &mut called);
                    }
                    None => {
                        for hole in &holes {
                            let clause = clauses[hole.clause.as_str()];
                            for name in if hole.defines { names(clause, hole)? } else { vec![] } {
                                defined.entry(name).or_default().insert(unit.clone());
                            }
                            hole.terms.iter().for_each(|term| names_in(term, &mut called));
                        }
                    }
                }
                // What a cell says that is a unit of its own is not the table's.
                let cells = cells_of(part, data.get(i), &holes);
                let text = cells.iter().fold(part.text.clone(), |text, (cell, _)| {
                    cell.text.lines().fold(text, |text, line| text.replacen(line, "", 1))
                });
                if !informative.contains(&clause.id) {
                    terms.define(&text, &unit);
                }
                calls.push(called);
                texts.push(if kind == "production" { String::new() } else { text });
                if !holes.is_empty() {
                    data_of.entry(clause.id.clone()).or_default().insert(unit.clone());
                }
                let mut new = Unit {
                    says: part.text.trim().to_string(),
                    page: page_of(&spec, edition, part.first),
                    ..one(unit, kind, waits)
                };
                if let Some(marked) = &marked {
                    marked.tell(&mut new, library, clause, &there, || {
                        introduces(&parts_of, i, &data, has_more)
                    })?;
                    // What it says beside its data can be only for the reader; the data is not.
                    new.excluded = new.excluded.filter(|_| holes.is_empty());
                }
                let table = new.unit.clone();
                out.push(new);
                for (cell, own_mark) in cells {
                    let unit = format!("{table}/cell-{}-{}", cell.row, cell.column);
                    let marked = Marked::of(own_mark, book, &cell.text, !is_repeated(&cell.text))?;
                    let kind = kind_of_words(&cell.text);
                    let waits = marked
                        .as_ref()
                        .map_or(Some(if kind == "prose" { PROSE } else { SENTENCE }), |marked| {
                            marked.waits(library, &unit, &cell.text)
                        });
                    if !informative.contains(&clause.id) {
                        terms.define(&cell.text, &unit);
                    }
                    calls.push(BTreeSet::new());
                    texts.push(cell.text.clone());
                    let mut new = Unit {
                        says: cell.text.clone(),
                        page: page_of(&spec, edition, cell.first),
                        ..one(unit, kind, waits)
                    };
                    if let Some(marked) = &marked {
                        marked.tell(&mut new, library, clause, &there, || {
                            bail!("nothing stands under a cell")
                        })?;
                    }
                    out.push(new);
                }
            }
        }
        // A function that the text has only sentences about, such as `Set.prototype.keys`, which is another function.
        let is_function = !parts_of.iter().any(|part| part.kind == "algorithm")
            && spec.lines[clause.start].contains(" type=\"");
        if is_function {
            let waits = missing.contains_key(&clause.id).then_some("a function that sentences define");
            calls.push(BTreeSet::new());
            texts.push(String::new());
            out.push(Unit {
                page: page_of(&spec, edition, clause.start),
                ..one(clause.id.clone(), "algorithm", waits)
            });
        }
        // An operation without steps, which the host has, and a function without any here: the clause is about it.
        for item in clauses.get(clause.id.as_str()).into_iter().flat_map(|clause| &clause.items) {
            if let Item::Algorithm(header, _) = item
                && header.kind != Kind::Sdo
                && let own = defined.entry(named(header.kind, &header.name)).or_default()
                && !own.iter().any(|unit| out[first..].iter().any(|own| own.unit == *unit))
            {
                let unit = out[first..].iter().find(|unit| unit.unit == clause.id);
                let unit = unit.with_context(|| format!("no unit defines {}", header.name))?;
                own.insert(unit.unit.clone());
            }
        }
        if let Some(why) = informative.contains(&clause.id).then_some(INFORMATIVE) {
            out[first..].iter_mut().for_each(|unit| unit.excluded = Some(why));
        }
        // What a clause says as the one of the edition does, whose place it takes, is a unit there: its data, and the marks of its sentences.
        if let Some(theirs) = as_before.get(&clause.id) {
            // A function of which only the heading is there, for what stands inside of its clause.
            let is_shown_alone = is_function
                && heading_of(&spec, &clause.id)
                    .is_some_and(|heading| theirs.contains(&same_words(&heading)));
            let as_theirs = |unit: &&mut Unit| match unit.kind {
                "algorithm" => is_shown_alone,
                "production" | "table" => false,
                _ => theirs.contains(&same_words(&unit.says)) && !is_marked.contains(&unit.unit),
            };
            for unit in out[first..].iter_mut().filter(as_theirs) {
                (unit.excluded, unit.waits) = (Some(AS_BEFORE), BTreeSet::new());
            }
        }
    }
    // What calls one of these calls the edition's: none of them defines anything here.
    let as_before: BTreeSet<&str> =
        out.iter().filter(|unit| unit.excluded == Some(AS_BEFORE)).map(|unit| unit.unit.as_str()).collect();
    for units in defined.values_mut().chain(data_of.values_mut()) {
        units.retain(|unit| !as_before.contains(unit.as_str()));
    }
    defined.retain(|_, units| !units.is_empty());
    data_of.retain(|_, units| !units.is_empty());
    terms.forget(&as_before);
    let is_called = |sort: &Sort| matches!(sort, Sort::Operation | Sort::Directed | Sort::Method);
    for ((_, name), units) in defined.iter().filter(|((sort, _), _)| is_called(sort)) {
        terms.define_operation(name, units);
    }
    for (unit, text) in out.iter_mut().zip(&texts) {
        // What a mark names is an id of the text.
        for id in unit.uses.iter().filter(|used| used.starts_with('#')).cloned().collect::<Vec<_>>() {
            unit.uses.remove(&id);
            let of_clause = data_of.get(&id[1..]).cloned();
            let ours = of_clause.or_else(|| Some(BTreeSet::from([terms.with_id(&id[1..])?.clone()])));
            let named = |text: &str, units: BTreeSet<String>| {
                units.into_iter().map(|named| format!("{text}:{named}")).collect::<Vec<_>>()
            };
            let units = match ours {
                Some(ours) => {
                    named(&edition.input, ours.into_iter().filter(|named| *named != unit.unit).collect())
                }
                None => theirs
                    .iter()
                    .find_map(|text| Some(named(&text.text, text.data_of.get(&id[1..])?.clone())))
                    .with_context(|| format!("no unit has `{id}`, which {} names", unit.unit))?,
            };
            unit.uses.extend(units);
        }
        let used = terms.used(text).into_iter().filter(|used| *used != unit.unit);
        unit.uses.extend(used.map(|used| format!("{}:{used}", edition.input)));
        for of in before {
            unit.uses.extend(of.terms.used(text).into_iter().map(|used| format!("{}:{used}", of.text)));
        }
    }
    let has_steps = |clause: &&Clause| clause.items.iter().any(are_steps);
    let with_steps = transcribed.iter().flat_map(|part| &part.clauses).filter(has_steps);
    let defined = Defined {
        ids: links(&spec, &all, &terms, &out),
        with_steps: with_steps.map(|clause| clause.id.clone()).collect(),
        data_of: with_tables(&spec, data_of),
        ..with_ours(edition, book, transcribed, defined, terms)?
    };
    // The steps that a text shows as an older edition had them can call what no text has any more, and an abstract method can be one that only the Records of other texts have.
    let older = if edition.is_later() { edition.clauses_that("older")? } else { BTreeSet::new() };
    let is_known = |unit: &str, name: &str| {
        let is_older = unit.split('/').next().is_some_and(|clause| older.contains(clause));
        is_older || book.without.iter().any(|(_, method)| method == name)
    };
    uses(&defined, before, &calls, &mut out, &is_known)?;
    // What `gen --check` says is missing (`missing.txt`) has a unit here that waits.
    // One that is shown for what stands inside of it lacks nothing.
    let waiting: BTreeSet<&str> = out
        .iter()
        .filter(|unit| !unit.waits.is_empty() || unit.kind == "algorithm" && unit.excluded == Some(AS_BEFORE))
        .filter_map(|unit| unit.unit.split('/').next())
        .collect();
    let unseen: Vec<Unit> = missing
        .keys()
        .filter(|id| !waiting.contains(id.as_str()))
        .map(|id| {
            let page = all
                .iter()
                .find(|clause| clause.id == *id)
                .map(|clause| page_of(&spec, edition, clause.start));
            let unit =
                one(format!("{id}/part-1"), "requirement", Some("a part of a clause that is no data yet"));
            Unit { page: page.unwrap_or(unit.page.clone()), ..unit }
        })
        .collect();
    out.extend(unseen);
    Ok((out, defined))
}

/// The file that a line is from.
fn page_of(spec: &Spec, edition: &Edition, line: usize) -> PathBuf {
    edition.page(spec.file_of(line))
}

fn one(unit: String, kind: &'static str, waits: Option<&str>) -> Unit {
    Unit {
        text: "ecma262".to_string(),
        page: crate::spec::MAIN.into(),
        unit,
        kind,
        waits: waits.into_iter().map(str::to_string).collect(),
        uses: BTreeSet::new(),
        excluded: None,
        under: Vec::new(),
        subsystem: None,
        says: String::new(),
        mark: None,
    }
}

/// What a part is. What it says is data in the transcription when the layout has a hole in it.
fn kind_of(part: &Part, is_data: bool) -> &'static str {
    match (part.kind, kind_of_words(&part.text)) {
        ("requirement", "definition") => "definition",
        ("requirement", _) if is_data => "requirement",
        ("requirement", kind) => kind,
        (kind, _) => kind,
    }
}

/// What a sentence is that is no data.
fn kind_of_words(text: &str) -> &'static str {
    match text {
        _ if text.contains("<dfn") => "definition",
        _ if asks(&without_tags(text)) || text.contains("Syntax Error") => "requirement",
        _ => "prose",
    }
}

/// A new layout with the marks that the old one has at the same lines. What a line is, is told by the lines after it, too: many are
/// nothing but `<li>`.
pub fn keep_marks(old: &str, new: &str) -> String {
    let named = |lines: &[String], i: usize| {
        let own = &lines[i];
        let is_whole = own.trim_end().ends_with('>') && own.matches('<').count() < 2;
        let next = lines.get(i + 1).filter(|_| is_whole).map_or("", String::as_str);
        format!("{own}\n{next}")
    };
    let mut marks: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    let (plain, found): (Vec<String>, Vec<Option<&str>>) = old.lines().map(without_mark).unzip();
    for (i, mark) in found.iter().enumerate().rev() {
        marks.entry(named(&plain, i)).or_default().extend(mark);
    }
    let lines: Vec<String> = new.lines().map(str::to_string).collect();
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        let mark = marks.get_mut(&named(&lines, i)).and_then(Vec::pop);
        match (mark, line.find('>')) {
            (Some(mark), Some(at)) => {
                out += &format!("{}{MARK}{mark}}}}}{}\n", &line[..=at], &line[at + 1..]);
            }
            _ => out += &format!("{line}\n"),
        }
    }
    out
}

/// The lines of a text by its clauses.
pub fn lines_of(spec: &Spec) -> BTreeMap<String, Own> {
    own_lines(spec.lines.iter().cloned())
}

/// A layout with the marks of the units that are named, instead of those that it has for them; what it takes is no longer in `wanted`. `texts`
/// has the lines of the text.
pub fn with_marks(
    texts: &BTreeMap<String, Own>,
    layout: &str,
    wanted: &mut BTreeMap<String, String>,
) -> Result<String> {
    let mut lines: Vec<String> = layout.lines().map(str::to_string).collect();
    for (clause, own) in own_lines(layout.lines().map(str::to_string)) {
        let (text, data) =
            (parts(texts.get(&clause).with_context(|| format!("no clause {clause}"))?), parts(&own));
        for (unit, _, i) in names_of(&clause, &text, &data)? {
            let is_whole = data[i].is_data && !data[i].says_more_than_data();
            let own = wanted.remove(&unit).map(|mark| (unit.clone(), mark, is_whole, data[i].first));
            let of_cell = |cell: &Cell| {
                let unit = format!("{unit}/cell-{}-{}", cell.row, cell.column);
                let is_whole = cell.is_data && !cell.says_more;
                wanted.remove(&unit).map(|mark| (unit, mark, is_whole, cell.first))
            };
            let of_cells: Vec<_> = data[i].cells.iter().filter_map(of_cell).collect();
            for (unit, mark, is_whole, place) in own.into_iter().chain(of_cells) {
                ensure!(!is_whole, "{unit} is data and needs no mark");
                let line = &mut lines[place];
                *line = without_mark(line).0;
                let at = line.find('>').with_context(|| format!("{unit} starts without a tag"))? + 1;
                line.insert_str(at, &format!("{MARK}{mark}}}}}"));
            }
        }
    }
    Ok(lines.iter().map(|line| format!("{line}\n")).collect())
}

/// The units that the parts of a clause are, by its text and its layout, in order: the name of each, its kind, and which part it is of. A
/// block of grammar has one for each of its productions. A clause without a layout has nothing that is data.
fn names_of(clause: &str, text: &[Part], data: &[Part]) -> Result<Vec<(String, &'static str, usize)>> {
    let kinds = |parts: &[Part]| parts.iter().map(|part| part.kind).collect::<Vec<_>>();
    ensure!(
        data.is_empty() || kinds(text) == kinds(data),
        "the layout of {clause} has other parts than its text"
    );
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for (i, part) in text.iter().enumerate() {
        let kind = kind_of(part, data.get(i).is_some_and(|part| part.is_data));
        let several = if kind == "production" { productions(&part.text) } else { 1 };
        for _ in 0..several {
            let n = count.entry(kind).or_default();
            *n += 1;
            let name = if (kind, *n) == ("algorithm", 1) {
                clause.to_string()
            } else {
                format!("{clause}/{kind}-{n}")
            };
            out.push((name, kind, i));
        }
    }
    Ok(out)
}

/// The units that a link from another text leads to, by its id: the unit that has it, or all that the clause says and that is to be done, and
/// where that is nothing, what the clauses in it say. An id that the text had before is that of what has it now.
fn links(
    spec: &Spec,
    all: &[&spec::Clause],
    terms: &Terms,
    units: &[Unit],
) -> BTreeMap<String, BTreeSet<String>> {
    let is_to_do: BTreeMap<&str, bool> =
        units.iter().map(|unit| (unit.unit.as_str(), unit.excluded.is_none())).collect();
    let mut of_clause: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for unit in units.iter().filter(|unit| unit.excluded.is_none()) {
        let clause = unit.unit.split('/').next().unwrap_or_default();
        of_clause.entry(clause).or_default().insert(unit.unit.clone());
    }
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for clause in all {
        let within = |other: &&&spec::Clause| other.start > clause.start && other.end < clause.end;
        let own = of_clause.get(clause.id.as_str()).cloned();
        let units = own.unwrap_or_else(|| {
            let inner = all.iter().filter(within).filter_map(|inner| of_clause.get(inner.id.as_str()));
            inner.flatten().cloned().collect()
        });
        out.insert(clause.id.clone(), units);
    }
    for (id, unit) in terms.ids() {
        let unit = is_to_do.get(unit.as_str()).is_some_and(|is| *is).then(|| unit.clone());
        out.insert(id.clone(), unit.into_iter().collect());
    }
    for line in &spec.lines {
        for (at, _) in line.match_indices(" oldids=\"") {
            let tag = &line[line[..at].rfind('<').unwrap_or(0)..];
            let now = spec::attribute(tag, "id").and_then(|id| out.get(id).cloned());
            for (id, units) in
                spec::old_ids(tag).zip(std::iter::repeat(now)).filter_map(|(id, units)| Some((id, units?)))
            {
                out.entry(id.to_string()).or_insert(units);
            }
        }
    }
    out
}

/// What the units define, with the operations that the text asks of the host in passing (`[host]` of the phrasebook) and what our own
/// operations call (`[operations]`).
fn with_ours(
    edition: &Edition,
    book: &Phrasebook,
    transcribed: &[Transcribed],
    units: BTreeMap<Name, BTreeSet<String>>,
    terms: Terms,
) -> Result<Defined> {
    let mut ours: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
    for item in book.operations.iter().flat_map(|clause| &clause.items) {
        if let Item::Algorithm(header, steps) = item {
            let mut terms = Vec::new();
            all_steps(steps, &mut terms);
            let mut called = BTreeSet::new();
            terms.iter().for_each(|term| names_in(term, &mut called));
            ours.insert(named(header.kind, &header.name), called);
        }
    }
    for (_, line) in &book.host {
        let header = crate::file::header(line)?;
        ours.insert(named(header.kind, &header.name), BTreeSet::new());
    }
    let (text, families) = (edition.input.clone(), families(transcribed));
    Ok(Defined { text, units, ours, families, terms, ..Defined::default() })
}

/// Say of each unit which others it calls. A name that nothing defines is an error. `before` is what the texts define that it is after.
/// `is_known` says of a unit and a name that nothing has to define it.
fn uses(
    own: &Defined,
    before: &[Arc<Defined>],
    calls: &[BTreeSet<Name>],
    out: &mut [Unit],
    is_known: &dyn Fn(&str, &str) -> bool,
) -> Result<()> {
    let all: Vec<&Defined> = [own].into_iter().chain(before.iter().map(Arc::as_ref)).collect();
    let mut unknown = BTreeSet::new();
    for (unit, called) in out.iter_mut().zip(calls) {
        let (units, more) = calls::units_of(&all, called);
        let itself = format!("{}:{}", unit.text, unit.unit);
        unit.uses.extend(units.into_iter().filter(|used| *used != itself));
        let more = more.iter().filter(|(_, name)| !is_known(&unit.unit, name));
        unknown.extend(more.map(|name| format!("{} calls {name:?}", unit.unit)));
    }
    let unknown: Vec<String> = unknown.into_iter().collect();
    ensure!(unknown.is_empty(), "what no unit defines:\n{}", unknown.join("\n"));
    Ok(())
}

/// The native errors and the constructors of TypedArrays, which the text describes once for all of them.
fn families(transcribed: &[Transcribed]) -> Families {
    let mut errors = BTreeSet::new();
    let mut arrays = BTreeSet::new();
    for item in transcribed.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        match item {
            Item::Object(name, facts) if facts.iter().any(|f| f.parts()[0].text() == "nativeError") => {
                errors.insert(name.clone());
            }
            Item::Table(table) if table.id == "table-the-typedarray-constructors" => {
                arrays.extend(table.rows.iter().map(|row| row.parts()[0].parts()[0].text().to_string()));
            }
            _ => {}
        }
    }
    vec![("_NativeError_", errors), ("_TypedArray_", arrays)]
}

/// What a hole that defines something defines.
fn names(clause: &Clause, hole: &Held) -> Result<Vec<Name>> {
    let intrinsic =
        |term: &Term| term.is("intrinsic").then(|| (Sort::Intrinsic, term.parts()[0].text().to_string()));
    Ok(match &clause.items[hole.item] {
        // Its steps for each type are in the cells of a table.
        Item::Algorithm(_, steps) if hole.is_case => {
            let table = steps.iter().find(|line| line.step.is("bytype")).map(|line| &line.step.parts()[1]);
            table.map(|table| (Sort::Table, table.parts()[0].text().to_string())).into_iter().collect()
        }
        Item::Algorithm(header, _) => vec![named(header.kind, &header.name)],
        Item::Rule(..) => {
            let mut before = clause.items[..hole.item].iter().rev();
            let operation = before.find_map(|item| match item {
                Item::Rules(name, _) => Some(name),
                Item::Algorithm(header, _) if header.kind == Kind::Sdo => Some(&header.name),
                _ => None,
            });
            vec![(Sort::Directed, operation.context("a rule of no operation")?.clone())]
        }
        Item::Table(table) => {
            let rows = table.rows.iter().filter_map(|row| intrinsic(&row.parts()[0]));
            [(Sort::Table, table.id.clone())].into_iter().chain(rows).collect()
        }
        Item::Members(members) => members.table.iter().map(|table| (Sort::Table, table.id.clone())).collect(),
        Item::Object(name, _) | Item::Property(name, ..) => vec![(Sort::Intrinsic, name.replace('%', ""))],
        Item::Constants(_) => {
            let constants = hole.terms.iter().flat_map(|fact| fact.parts()[1].parts().first());
            constants.map(|c| (Sort::Constant, c.parts()[0].text().to_string())).collect()
        }
        _ => vec![],
    })
}

/// The nonterminals that a production has in its alternatives.
fn symbols(production: &notation::grammar::Production, out: &mut BTreeSet<Name>) {
    use notation::grammar::{Lookahead, Symbol};
    fn one(symbol: &Symbol, out: &mut BTreeSet<Name>) {
        match symbol {
            Symbol::Nonterminal(name, _) | Symbol::Lookahead(_, Lookahead::Nonterminal(name)) => {
                out.insert((Sort::Production, name.clone()));
            }
            Symbol::Optional(inner) => one(inner, out),
            Symbol::ButNot(inner, not, _) => {
                one(inner, out);
                not.iter().for_each(|symbol| one(symbol, out));
            }
            Symbol::Lookahead(_, Lookahead::Sequence(symbols)) => symbols.iter().for_each(|s| one(s, out)),
            Symbol::Lookahead(_, Lookahead::Set(all)) => all.iter().flatten().for_each(|s| one(s, out)),
            _ => {}
        }
    }
    production.each().iter().flat_map(|alternative| &alternative.symbols).for_each(|s| one(s, out));
}

/// The nonterminal of an alternative: `ArrowFunction[In] : …`.
fn left_side(alternative: &str) -> String {
    alternative.split([' ', '[']).next().unwrap_or_default().to_string()
}

/// What a term calls or refers to.
pub fn names_in(term: &Term, out: &mut BTreeSet<Name>) {
    let parts = term.parts();
    let text = |i: usize| parts.get(i).map_or("", Term::text).to_string();
    let first = |i: usize| parts.get(i).and_then(|part| part.parts().first()).map(|part| part.parts());
    let mut add = |sort: Sort, name: String| {
        out.insert((sort, name));
    };
    if let Term::Node(head, _) = term {
        match *head {
            "call" | "expand" => add(Sort::Operation, text(0)),
            "algorithm" => {
                let (sort, name) = of_algorithm(&text(0));
                add(sort, name);
            }
            "sdo" => add(Sort::Directed, text(0)),
            "method" => add(Sort::Method, text(1)),
            "internal" | "hasmethod" => add(Sort::Internal, text(1)),
            "constant" => add(Sort::Constant, text(0)),
            "intrinsic" => add(Sort::Intrinsic, text(0)),
            "symbol" | "child" | "thisnode" | "tnode" => add(Sort::Production, left_side(&text(0))),
            "mustcover" => add(Sort::Production, left_side(&text(1))),
            "alternative" | "rulesof" => add(Sort::Production, left_side(&text(0))),
            "derives" => {
                let all = parts.get(1).map(Term::parts).unwrap_or_default();
                all.iter().for_each(|alternative| add(Sort::Production, left_side(alternative.text())));
            }
            "prim" if matches!(text(0).as_str(), "tableValue" | "isInTable") => {
                if let Some([Term::Word(id)]) = first(1) {
                    add(Sort::Table, id.clone());
                }
            }
            "bytype" => {
                if let Some(Term::Word(id)) = parts.get(1).and_then(|table| table.parts().first()) {
                    add(Sort::Table, id.clone());
                }
            }
            _ => {}
        }
    }
    parts.iter().for_each(|part| names_in(part, out));
}

/// The clauses that the text itself calls informative: the annexes that are not marked as normative, and the sections that say so in
/// their first sentence, each with what is in it.
pub fn informative(spec: &Spec) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut open: Vec<bool> = Vec::new();
    for clause in spec.all() {
        let tag = spec.lines[clause.start].trim();
        let depth = clause.number.split('.').count();
        open.truncate(depth - 1);
        let is_inside = open.last().is_some_and(|is_informative| *is_informative);
        let is_annex = depth == 1 && tag.starts_with("<emu-annex") && !spec::has_flag(tag, "normative");
        let says = spec.lines[clause.start + 1..clause.end]
            .iter()
            .map(|line| line.trim())
            .skip_while(|line| !line.contains("</h1>") && *line != ")")
            .find(|line| line.starts_with("<p") || line.starts_with("<em>"))
            .is_some_and(|line| {
                ["This section is non-normative.", "This non-normative section "]
                    .iter()
                    .any(|says| line.contains(says))
            });
        open.push(is_inside || is_annex || says);
        if is_inside || is_annex || says {
            out.insert(clause.id.clone());
        }
    }
    out
}

/// The lines of each clause that are in no clause inside it.
fn own_lines(lines: impl Iterator<Item = String>) -> BTreeMap<String, Own> {
    let mut out: BTreeMap<String, Own> = BTreeMap::new();
    let mut open: Vec<String> = Vec::new();
    for (place, line) in lines.enumerate() {
        let tag = line.trim_start();
        if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
            open.push(crate::spec::attribute(tag, "id").unwrap_or_default().to_string());
            continue;
        }
        if matches!(tag, "</emu-clause>" | "</emu-annex>") {
            open.pop();
            continue;
        }
        if let Some(id) = open.last() {
            out.entry(id.clone()).or_default().push((place, line));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: the units of a clause are its algorithms, productions, tables, and the paragraphs that ask for something, without
    /// notes; one that is data in the layout is another one than one that is there as it was.
    #[test]
    fn coverage_counts_units_of_a_clause() {
        let lines = |text: &str| text.lines().map(str::to_string).enumerate().collect::<Vec<_>>();
        let found = parts(&lines(
            "<p>It must be so.</p>\n<p>It is so, for example here.</p>\n<emu-note>\n<p>It must not.</p>\n</emu-note>\n<emu-alg>\n1. Return.\n</emu-alg>\n\
             <emu-grammar type=\"definition\">\nA[Yield, Await] :\n`a`\nB ::\n`b`\n</emu-grammar>\n<emu-alg example>\n1. No.\n</emu-alg>\n<emu-alg>\n{{7}}\n</emu-alg>",
        ));
        let shown: Vec<(&str, &[usize])> = found.iter().map(|part| (part.kind, &part.holes[..])).collect();
        assert_eq!(
            shown,
            [
                ("requirement", &[][..]),
                ("requirement", &[]),
                ("algorithm", &[]),
                ("production", &[]),
                ("algorithm", &[7])
            ]
        );
        assert_eq!(productions(&found[3].text), 2);
        assert!(asks(&found[0].text) && !asks(&found[1].text));
    }

    /// spec 010 FR12: a new draft of a clause has the marks of the old one, each on its own line, and none on a line that is new.
    #[test]
    fn marks_stay_when_a_clause_is_drafted_again() {
        let old = "<p>{{= reader}}One.</p>\n<p>Two.</p>\n<li>{{= steps}}Same.</li>\n<li>{{= head}}Same.</li>\n<p>{{= data}}Gone.</p>\n";
        let new = "<p>One.</p>\n<p>New.</p>\n<p>Two.</p>\n<li>Same.</li>\n<li>Same.</li>\n<li>Same.</li>\n";
        let kept = "<p>{{= reader}}One.</p>\n<p>New.</p>\n<p>Two.</p>\n<li>{{= steps}}Same.</li>\n<li>{{= head}}Same.</li>\n<li>Same.</li>\n";
        assert_eq!(keep_marks(old, new), kept);
        // A tag that has its line for itself is told by what comes after it.
        let old = "<li>\n  One.\n</li>\n<li>{{= steps}}\n  Two.\n</li>\n";
        assert_eq!(keep_marks(old, &old.replace("{{= steps}}", "")), old);
        assert_eq!(keep_marks(old, "<li>\n  {{data}}\n</li>\n"), "<li>\n  {{data}}\n</li>\n");
    }

    /// spec 004 FR25, spec 010 FR12: what a table says beside its data is counted by its cells, each with a mark of its own. The name of a code
    /// point is a part of the data, and notes and headings ask for nothing.
    #[test]
    fn words_of_a_table_are_units_of_their_own() {
        let own = |text: &str| parts(&text.lines().map(str::to_string).enumerate().collect());
        let table = "<emu-table id=\"table-a\">\n<table>\n<tr>\n<th>\nField\n</th>\n<th>\nMeaning\n</th>\n</tr>\n<tr>\n<td>\n[[A]]\n</td>\n\
                     <td>\n<p>It must not change.</p>\n<emu-note>\nNo.\n</emu-note>\n</td>\n</tr>\n<tr>\n<td>U+0008</td>\n<td>BACKSPACE</td>\n\
                     <td></td>\n</tr>\n</table>\n</emu-table>\n<p>After it.</p>";
        let layout = table.replace("[[A]]", "{{0}}").replace("U+0008", "{{1}}");
        let layout = layout.replace("<td>\n<p>It", "<td>{{= steps}}\n<p>It");
        let point = Term::node("codepoint", vec![Term::word("U+0008"), Term::word("BACKSPACE")]);
        let held = |terms| Held { clause: String::new(), item: 0, defines: true, is_case: false, terms };
        let holes = [held(vec![]), held(vec![point])];
        let (text, data) = (own(table), own(&layout));
        assert_eq!((text.len(), text[0].cells.len(), data[0].holes.len()), (2, 5, 2));
        let holes: Vec<&Held> = holes.iter().collect();
        let found = |holes: &[&Held]| {
            let cells = cells_of(&text[0], Some(&data[0]), holes);
            let shown = |(cell, mark): &(&Cell, Option<&str>)| {
                (cell.row, cell.column, cell.text.clone(), mark.unwrap_or("-").to_string())
            };
            cells.iter().map(shown).collect::<Vec<_>>()
        };
        let says = |text: &str, mark: &str, place: (usize, usize)| {
            (place.0, place.1, text.to_string(), mark.to_string())
        };
        assert_eq!(found(&holes), [says("<p>It must not change.</p>", "steps", (1, 2))]);
        // Without the number beside it, a name is a text like others. A table that is no data is one unit that waits.
        assert_eq!(found(&holes[..1])[1..], [says("BACKSPACE", "-", (2, 2))]);
        assert!(found(&[]).is_empty());
        // The mark of a cell is not the table's, and what a sentence of the phrasebook refers to stands in its mark.
        assert_eq!(data[0].mark, None);
        assert_eq!(with_reference("data {x}", "The A (<emu-xref href=\"#sec-a\"></emu-xref>)"), "data sec-a");
        // Marks are written into cells as well.
        let spec = format!("<emu-clause id=\"sec-a\">\n<h1>A</h1>\n{table}\n</emu-clause>\n");
        let layout = spec.replace("[[A]]", "{{0}}");
        let mut wanted = BTreeMap::from([("sec-a/table-1/cell-1-2".to_string(), "reader".to_string())]);
        let spec = Spec::parse(&spec).expect("it has a clause");
        let marked = with_marks(&lines_of(&spec), &layout, &mut wanted).expect("there is such a cell");
        assert!(wanted.is_empty() && marked.contains("<td>{{= reader}}\n<p>It must not change.</p>"));
        let mut wanted = BTreeMap::from([("sec-a/table-1/cell-1-1".to_string(), "reader".to_string())]);
        assert!(with_marks(&lines_of(&spec), &layout, &mut wanted).is_err());
    }

    /// spec 004 FR25, spec 010 FR12: every word of a clause is in a part, or in a heading, a note or an example. What is in none is told.
    #[test]
    fn every_word_is_in_a_unit() {
        let own = |text: &str| parts_and_rest(&text.lines().map(str::to_string).enumerate().collect());
        let kinds = |text: &str| own(text).0.iter().map(|part| part.kind).collect::<Vec<_>>();
        assert_eq!(kinds("<li oldids=\"sec-a.length\">has a length.</li>\n<ul>\n</ul>"), ["requirement"]);
        assert_eq!(
            kinds("<div class=\"math-display\">\n_s_ × _m_\n</div>\n<pre>\nYYYY\n</pre>"),
            ["requirement"; 2]
        );
        assert_eq!(
            kinds("<figure>\n<table>\n<tr>\n<td>`Z`</td>\n</tr>\n</table>\n</figure>\n<p>So.</p>"),
            ["table", "requirement"]
        );
        let rest = |text: &str| own(text).1;
        let named = "<h1>A</h1>\n<h2>\nSyntax\n</h2>\n<emu-note>\n<p>It is.</p>\n</emu-note>\n<emu-grammar example>\nA : `a`\n</emu-grammar>\n\
                     <emu-alg example>\n1. Return.\n</emu-alg>\n<ul>\n</ul>\n<emu-grammar>{{0}}</emu-grammar>";
        assert!(rest(named).is_empty());
        assert_eq!(rest("<p>It is.</p>\nIt must be.\n<h1>A</h1>"), ["It must be."]);
        // The grammar over a rule of steps is data in a layout. In a clause without one, it isn't.
        assert_eq!(rest("<emu-grammar>A : `a`</emu-grammar>"), ["<emu-grammar>A : `a`</emu-grammar>"]);
    }

    /// spec 010 FR12: words beside data need a mark, and it stands in front of the data. How data is written says nothing.
    #[test]
    fn words_beside_data_are_told() {
        let own = |text: &str| parts(&text.lines().map(str::to_string).enumerate().collect());
        let says_more = |text: &str| own(text)[0].says_more_than_data();
        assert!(says_more("<dd>{{0}} (when the method is present)</dd>"));
        assert!(!says_more("<dd>{{0}}</dd>") && !says_more("<p>&lt;{{0}}><sub>𝔽</sub>: *{{1}}*</p>"));
        let spec =
            "<emu-clause id=\"sec-a\">\n<h1>A</h1>\n<dd>a function (when it is there)</dd>\n</emu-clause>\n";
        let layout = spec.replace("a function", "{{for}}");
        let mut wanted = BTreeMap::from([("sec-a/requirement-1".to_string(), "Ecma.A".to_string())]);
        let spec = Spec::parse(spec).expect("it has a clause");
        let marked = with_marks(&lines_of(&spec), &layout, &mut wanted).expect("there is such a unit");
        assert!(marked.contains("<dd>{{= Ecma.A}}{{for}} (when it is there)</dd>"));
        let part = Transcribed {
            id: "sec-a".to_string(),
            top: "sec-a".to_string(),
            clauses: vec![],
            layout: marked,
            words: crate::layout::Words::default(),
        };
        // The hole is counted, the mark is none, and what the text says is the same without it.
        let lines = own_lines(numbered(&[part]).into_iter());
        let found = parts(&lines["sec-a"]);
        assert_eq!((found[0].holes.clone(), found[0].mark.as_deref()), (vec![0], Some("Ecma.A")));
    }

    /// spec 004 FR25: a description without words is no unit, and one with words is.
    #[test]
    fn a_label_without_words_is_no_unit() {
        let own = |text: &str| parts(&text.lines().map(str::to_string).enumerate().collect());
        let kinds =
            |text: &str| own(text).iter().map(|part| part.text.trim().to_string()).collect::<Vec<_>>();
        assert_eq!(kinds("<dt>description</dt>\n<dd></dd>"), ["<dt>description</dt>"]);
        assert_eq!(kinds("<dd>It adds.</dd>\n<p></p>\n<li>\n</li>"), ["<dd>It adds.</dd>"]);
        // Data can have a hole for its words.
        assert_eq!(kinds("<dd>{{0}}</dd>"), ["<dd>{{0}}</dd>"]);
    }

    /// spec 010 FR12: a sentence that is said to introduce something has it under it, and steps that are data when it says so.
    #[test]
    fn what_a_sentence_introduces_is_there() {
        let own = |text: &str| parts(&text.lines().map(str::to_string).enumerate().collect());
        let says = |text: &str, layout: &str, has_more: bool| {
            introduces(&own(text), 0, &own(layout), has_more).is_ok()
        };
        let steps = "<p>It performs the following steps when called:</p>\n<emu-alg>\n1. Return.\n</emu-alg>";
        assert!(says(steps, &steps.replace("1. Return.", "{{0}}"), false));
        assert!(!says(steps, steps, true));
        assert!(!says("<p>It performs the following steps when called:</p>\n<p>None.</p>", "", true));
        assert!(says("<li>has the following properties:</li>", "", true));
        assert!(says("<p>It has:</p>\n<li>One.</li>", "", false));
        assert!(!says("<li>has the following properties:</li>", "", false));
    }

    /// spec 010 FR12: steps and data that a mark names have to be there, those of its own clause as well.
    #[test]
    fn steps_and_data_of_a_mark_are_there() {
        let spec = Spec::parse(
            "<emu-clause id=\"sec-a\">\n<h1>A</h1>\n<emu-table id=\"table-a\">\n</emu-table>\n</emu-clause>\n\
             <emu-clause id=\"sec-b\">\n<h1>B</h1>\n</emu-clause>\n",
        );
        let spec = spec.expect("it has clauses");
        let read = crate::file::parse("clause sec-a\n\n  fields A Record\n    [[B]]: String\n");
        let read = read.expect("it is notation");
        let clauses: BTreeMap<&str, &Clause> =
            read.iter().map(|clause| (clause.id.as_str(), clause)).collect();
        let there = There { clauses: &clauses, spec: &spec, before: &[] };
        let is_there = |text: &str, own: usize| {
            marks(text).expect("it is a mark").iter().all(|mark| there.has(mark, &spec.clauses[own]).is_ok())
        };
        assert!(is_there("data", 0) && is_there("data table-a", 1) && is_there("data sec-a", 1));
        assert!(!is_there("steps", 0) && !is_there("data", 1) && !is_there("data sec-b", 0));
        assert!(!is_there("steps sec-a", 1));
        // Steps are no data.
        let read = crate::file::parse("clause sec-b\n\n  operation A(): anything\n    return 1\n");
        let read = read.expect("it is notation");
        let clauses = BTreeMap::from([("sec-b", &read[0])]);
        let there = There { clauses: &clauses, spec: &spec, before: &[] };
        let is_there = |text: &str| {
            marks(text).expect("it is a mark").iter().all(|mark| there.has(mark, &spec.clauses[1]).is_ok())
        };
        assert!(is_there("steps") && !is_there("data"));
        // A text that is read for some of its clauses can name those of the texts before it beside its own.
        let mut other = Defined::default();
        other.with_steps.insert("sec-c".to_string());
        other.data_of.insert("sec-d".to_string(), BTreeSet::new());
        let before = [Arc::new(other)];
        let there = There { before: &before, ..there };
        let has = |text: &str| there.has(&marks(text).expect("it is a mark")[0], &spec.clauses[1]).is_ok();
        assert!(has("steps sec-b, sec-c") && has("data sec-d") && has("steps sec-c"));
        assert!(!has("steps sec-d") && !has("data sec-c, sec-d") && !has("data") && !is_there("steps sec-c"));
    }

    /// spec 010 FR12: a sentence of the phrasebook is a whole sentence of the text, with a reference for `{x}` and any words for `…`.
    #[test]
    fn sentences_of_the_phrasebook_are_whole() {
        let says = |text: &str, pattern: &str| is_sentence(text, pattern);
        assert!(says("It has them.", "It has them."));
        assert!(!says("It has them. It must.", "It has them."));
        assert!(says("See <emu-xref href=\"#a\"></emu-xref>.", "See {x}."));
        assert!(says("The `a b` prototype object:", "The … prototype object:"));
        assert!(!says("The <dfn>a</dfn> prototype object:", "The … prototype object:"));
        assert_eq!(words("<li>\n<p>It has them.</p>\n</li>"), "It has them.");
        assert_eq!(words("<li>It has: <ul>"), "It has:");
    }

    /// spec 004 FR25: a unit uses every operation, method, table, constant, intrinsic and production that its steps name, wherever they
    /// stand in them.
    #[test]
    fn coverage_says_what_steps_call() {
        let text = "clause sec-a\n\n  operation A(x: language value): anything\n\
                    \x20   let y = ? B(C(x), @msPerDay)\n\
                    \x20   if x.[[Get]](%Array.prototype%) is y then return Evaluation of |Statement|\n\
                    \x20   for each z in all a in y satisfying (IsStrict(a) is true)\n\
                    \x20     perform z.HasBinding(#tableValue(~table-x~, y))\n\
                    \x20   return algorithm \"D\"\n";
        let clauses = crate::file::parse(text).expect("it is notation");
        let Item::Algorithm(_, steps) = &clauses[0].items[0] else { panic!("an operation") };
        let (mut terms, mut found) = (vec![], BTreeSet::new());
        all_steps(steps, &mut terms);
        terms.iter().for_each(|term| names_in(term, &mut found));
        let expected = [
            (Sort::Operation, "B"),
            (Sort::Operation, "C"),
            (Sort::Operation, "D"),
            (Sort::Operation, "IsStrict"),
            (Sort::Directed, "Evaluation"),
            (Sort::Method, "HasBinding"),
            (Sort::Internal, "Get"),
            (Sort::Table, "table-x"),
            (Sort::Constant, "msPerDay"),
            (Sort::Intrinsic, "Array.prototype"),
            (Sort::Production, "Statement"),
        ];
        assert_eq!(found, expected.map(|(sort, name)| (sort, name.to_string())).into());
    }

    /// spec 004 FR25: a production uses the nonterminals of its alternatives, also those that it only looks ahead for or excludes.
    #[test]
    fn coverage_says_what_productions_use() {
        let lines = ["A[Yield] :", "  `a` B[?Yield]? [lookahead != C]", "  D but not one of E or F"];
        let [production] = &notation::grammar::productions(&lines).expect("a grammar")[..] else {
            panic!("one production")
        };
        let mut found = BTreeSet::new();
        symbols(production, &mut found);
        let names: Vec<&str> = found.iter().map(|(_, name)| name.as_str()).collect();
        assert_eq!(names, ["B", "C", "D", "E", "F"]);
    }

    /// spec 004 FR25: a clause is not to be done when the text calls it informative, with everything in it; an annex is, unless it is
    /// marked as normative.
    #[test]
    fn coverage_leaves_out_what_the_text_calls_informative() {
        let spec = Spec::parse(
            "<emu-clause id=\"one\">\n<h1>One</h1>\n<p>It must be so.</p>\n<emu-clause id=\"two\">\n<h1>Two</h1>\n\
             <em>This section is non-normative.</em>\n<emu-clause id=\"three\">\n<h1>Three</h1>\n</emu-clause>\n</emu-clause>\n\
             <emu-clause id=\"four\">\n<h1>Four</h1>\n</emu-clause>\n</emu-clause>\n\
             <emu-annex id=\"five\">\n<h1>Five</h1>\n<emu-annex id=\"six\">\n<h1>Six</h1>\n</emu-annex>\n</emu-annex>\n\
             <emu-annex id=\"seven\" normative>\n<h1>Seven</h1>\n<emu-annex id=\"eight\">\n<h1>Eight</h1>\n</emu-annex>\n</emu-annex>",
        )
        .expect("a text");
        assert_eq!(informative(&spec), ["two", "three", "five", "six"].map(str::to_string).into());
    }
}
