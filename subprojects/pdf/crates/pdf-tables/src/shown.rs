//! `pdf-tables show iso32000-2 [<name> …]`, which `cargo xtask coverage --show` asks: a part of the text for a second agent, who holds what is written to it (spec 006 FR15).
//!
//! It goes in the order of the text, so that whoever reads it sees what stands between two sentences, too. Each sentence has its place, `7.5.4/3`, what it waits for, and below
//! it what makes it true: its mark with the Lean that this names, or the Lean beside the comments that name it. A declaration stands once, under the first sentence that it is
//! for. In the Lean the places stand for the numbers of sentences. What counts for nothing, a note or code, has a `~` and is cut short. Behind the sentences of a clause stand its
//! tables: a row as the text has it, with `…` for the sentences that follow it, and the term that is made of it.
//!
//! A name is a clause with all below it, a sentence, a table, a figure or a page of corrections: `7.5`, `7.5.4/3`, `table_29`, `table_29/2`, `Figure_5`, `issue_#133`, or the
//! number of a sentence. Without one all that waits for a second agent is shown.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Result, ensure};
use units::beside::Piece;
use units::marks::in_one_word;

use crate::Text;
use crate::coverage::{By, Cited, Part, Placed, clauses, counted, is_below, name_of, parts, placed};
use crate::entries::{Entry, of_a_cell, said};
use crate::lean;
use crate::marks::{Marked, Whole, begins_with};
use crate::rows::{Row, Term};
use crate::text::{Cell, Section, Table};
use crate::words::{Word, number, print, words};

/// How many characters of a note are shown.
const MOST: usize = 160;

pub fn show(text: &Text, names: &[&str]) -> Result<String> {
    let whole = Whole::read(text)?;
    Shown::of(text, &whole, &Cited::read()?, names)?.all()
}

pub struct Shown<'a> {
    text: &'a Text,
    whole: &'a Whole,
    cited: &'a Cited,
    marked: Marked,
    /// The sentences by their places, and the places of each number.
    placed: BTreeMap<String, Placed>,
    places: BTreeMap<u32, Vec<String>>,
    /// What is asked for, each with whether it is a clause: then `F` is an annex and no figure.
    names: Vec<(String, bool)>,
    /// Those of them that there is something of.
    found: BTreeSet<String>,
    /// The Lean that stands there already.
    shown: BTreeSet<Piece>,
    /// The heading of what comes next, until something does.
    heading: Option<String>,
    out: String,
}

impl<'a> Shown<'a> {
    pub fn of(text: &'a Text, whole: &'a Whole, cited: &'a Cited, names: &[&str]) -> Result<Shown<'a>> {
        let (mut all, mut places) = (BTreeMap::new(), BTreeMap::<u32, Vec<String>>::new());
        for own in placed(text)? {
            places.entry(number(&own.words)).or_default().push(own.unit.clone());
            all.insert(own.unit.clone(), own);
        }
        let there: Vec<String> = clauses(text).into_iter().map(|(clause, _)| in_one_word(&clause)).collect();
        let is_clause = |name: &str| there.iter().any(|clause| is_below(clause, name));
        let names = names.iter().map(|name| in_one_word(name)).map(|name| (name.clone(), is_clause(&name)));
        Ok(Shown {
            text,
            whole,
            cited,
            marked: whole.marked()?,
            placed: all,
            places,
            names: names.collect(),
            found: BTreeSet::new(),
            shown: BTreeSet::new(),
            heading: None,
            out: String::new(),
        })
    }

    pub fn all(mut self) -> Result<String> {
        let (of_entries, of_rows) = (self.text.of_entries()?, self.text.of_rows()?);
        let tables = Tables {
            entries: of_entries.iter().map(|(table, own)| (table.number.as_str(), &own[..])).collect(),
            rows: of_rows.iter().map(|(form, own)| (form.number, &own[..])).collect(),
        };
        let mut left: Vec<&Table> =
            self.text.whole.tables.iter().filter(|table| !table.number.is_empty()).collect();
        for section in counted(self.text) {
            self.section(section)?;
            let is_own = |table: &&&Table| !section.clause.is_empty() && table.clause == section.clause;
            for table in left.iter().filter(is_own).copied().collect::<Vec<_>>() {
                self.table(table, &tables)?;
            }
            left.retain(|table| section.clause.is_empty() || table.clause != section.clause);
        }
        self.heading = Some("tables of no clause that counts".to_string());
        for table in left {
            self.table(table, &tables)?;
        }
        self.heading = Some("what corrections put into the text".to_string());
        for (object, says) in &self.text.remarks.sentences {
            let name = format!("remark {object}");
            if self.is_asked(&name, "", None, self.marked.waits(&name, "a correction")) {
                self.say(&name, self.marked.waits(&name, "a correction"), "", says)?;
                self.mark(&in_one_word(&name), self.marked.waits(&name, "").is_none())?;
            }
        }
        let missing: Vec<&String> =
            self.names.iter().map(|(name, _)| name).filter(|name| !self.found.contains(*name)).collect();
        ensure!(missing.is_empty(), "iso32000-2 has no unit {missing:?}");
        Ok(self.out)
    }

    /// Whether a unit is asked for: by its clause, by its own name or by that of its sentence; or without any name since it waits for a second agent.
    fn is_asked(
        &mut self,
        unit: &str,
        clause: &str,
        sentence: Option<&str>,
        waits: Option<&'static str>,
    ) -> bool {
        if self.names.is_empty() {
            return waits.is_some_and(units::marks::is_second);
        }
        let (unit, clause) = (in_one_word(unit), in_one_word(clause));
        let is_meant = |(name, is_clause): &&(String, bool)| {
            is_below(&clause, name)
                || is_below(&unit, name)
                || sentence == Some(name)
                || !is_clause && !name.starts_with("0x") && begins_with(&unit, name)
        };
        let own: Vec<String> = self.names.iter().filter(is_meant).map(|(name, _)| name.clone()).collect();
        let is_one = !own.is_empty();
        self.found.extend(own);
        is_one
    }

    /// Whether all that stands below a heading is asked for, and so are the remarks between its sentences.
    fn is_whole(&self, clause: &str) -> bool {
        self.names.iter().any(|(name, _)| is_below(&in_one_word(clause), name))
    }

    /// A unit with what it waits for and its words.
    fn say(&mut self, unit: &str, waits: Option<&str>, entry: &str, words: &str) -> Result<()> {
        if let Some(heading) = self.heading.take() {
            writeln!(self.out, "\n== {heading}")?;
        }
        let state = waits.map_or("done".to_string(), |waits| format!("waits for {waits}"));
        writeln!(self.out, "{} ({state}) {entry}{words}", in_one_word(unit))?;
        Ok(())
    }

    fn section(&mut self, section: &Section) -> Result<()> {
        let clause = name_of(section);
        self.heading = Some(print(&words(&section.title)));
        if self.marked.has(&clause) {
            let waits = self.marked.waits(&clause, "");
            if self.is_asked(&clause, &clause, None, waits) {
                self.say(&clause, waits, "", "what has nothing of its own here and no word that binds:")?;
                self.mark(&in_one_word(&clause), waits.is_none())?;
            }
        }
        let mut at = 0;
        for part in parts(section) {
            match part {
                Part::Sentence(words) => {
                    at += 1;
                    let unit = format!("{clause}/{at}");
                    // The number of an item is no unit.
                    if !self.placed.contains_key(&unit) && self.is_whole(&clause) {
                        self.beside(&words)?;
                    }
                    self.sentence(&unit)?;
                }
                Part::Figure(name, words) => self.figure(&name, &clause, &words)?,
                Part::Beside(words) if self.is_whole(&clause) => self.beside(&words)?,
                Part::Beside(_) => {}
            }
        }
        Ok(())
    }

    /// What counts for nothing.
    fn beside(&mut self, words: &[Word]) -> Result<()> {
        if let Some(heading) = self.heading.take() {
            writeln!(self.out, "\n== {heading}")?;
        }
        writeln!(self.out, "  ~ {}", cut(&print(words)))?;
        Ok(())
    }

    /// The sentence at a place, if it counts and is asked for.
    fn sentence(&mut self, unit: &str) -> Result<()> {
        let Some(own) = self.placed.remove(unit) else { return Ok(()) };
        let waits = self.cited.state(&own, &self.marked).0;
        let name = said(&own.words);
        if self.is_asked(unit, &own.clause, Some(&name), waits) {
            let entry = own.entry.as_deref().map_or(String::new(), |entry| format!("[{}] ", key(entry)));
            self.say(unit, waits, &entry, &print(&own.words))?;
            let others = self.places[&number(&own.words)].iter().filter(|other| *other != unit);
            let others: Vec<String> = others.map(|other| in_one_word(other)).collect();
            if !others.is_empty() {
                writeln!(self.out, "    the same words: {}", others.join(", "))?;
            }
            match self.cited.accounts(&own, &self.marked) {
                By::Mark(name) => self.mark(&name, waits.is_none())?,
                By::Comments(by) => self.comments(by, waits.is_none())?,
                By::Whole(name) => writeln!(self.out, "    = as {}", in_one_word(name))?,
                By::Nothing(_) => {}
            }
        }
        Ok(())
    }

    fn figure(&mut self, name: &str, clause: &str, words: &[Word]) -> Result<()> {
        let waits = self.cited.waits_for(name, &print(words), &self.marked);
        if self.is_asked(name, clause, None, waits) {
            self.say(name, waits, "", &print(words))?;
            match self.cited.of_a_figure(name).filter(|_| !self.marked.has(name)) {
                Some(by) => self.comments(by, waits.is_none())?,
                None => self.mark(&in_one_word(name), waits.is_none())?,
            }
        }
        Ok(())
    }

    /// A mark with the Lean that it names, which whoever has read it need not see again.
    fn mark(&mut self, name: &str, is_read: bool) -> Result<()> {
        let Some(mark) = self.whole.marks.get(name) else { return Ok(()) };
        writeln!(self.out, "    = {mark}")?;
        if !is_read {
            for (name, says) in self.whole.lean_of(mark)? {
                self.lean((name, says.to_string()))?;
            }
        }
        Ok(())
    }

    /// The Lean beside the comments that are about least. Of the comment at the head of a module or a part of one only its own words are shown, for it is about all below it.
    fn comments(&mut self, by: &BTreeSet<String>, is_read: bool) -> Result<()> {
        for at in self.cited.beside.closest(by.iter().map(String::as_str))? {
            let mut pieces = self.cited.beside.at(at)?;
            let is_head =
                pieces.first().is_some_and(|(name, says)| name.is_empty() && says.starts_with("/-!"));
            let below = if is_head { pieces.drain(1..).count() } else { 0 };
            let about = match &pieces[..] {
                _ if is_head => format!(", and the {below} declarations below it"),
                [(name, _)] if !name.is_empty() => format!(", {name}"),
                _ => String::new(),
            };
            let module = at.rsplit_once("/lean/").map_or(at, |(_, module)| module);
            writeln!(self.out, "    @ {module}{about}")?;
            if !is_read {
                for piece in pieces {
                    self.lean(piece)?;
                }
            }
        }
        Ok(())
    }

    fn lean(&mut self, piece: Piece) -> Result<()> {
        let says = with_places(&piece.1, &self.places);
        if self.shown.insert(piece) {
            for line in says.lines() {
                writeln!(self.out, "    | {line}")?;
            }
        }
        Ok(())
    }

    /// A table: its rows with their terms where all of it is asked for, and its sentences.
    fn table(&mut self, table: &Table, tables: &Tables<'_>) -> Result<()> {
        let name = format!("table {}", table.number);
        let is_whole = self.is_whole(&table.clause) || self.is_whole(&name);
        let waits = self.marked.has(&name).then(|| self.marked.waits(&name, "a table")).flatten();
        if self.is_asked(&name, &table.clause, None, waits) {
            self.say(&name, waits, "", &table.caption)?;
            self.mark(&in_one_word(&name), waits.is_none())?;
        }
        let mut at = 0;
        let mut sentences = |shown: &mut Shown<'_>, count: usize| -> Result<()> {
            for _ in 0..count {
                at += 1;
                shown.sentence(&format!("{name}/{at}"))?;
            }
            Ok(())
        };
        let number = table.number.as_str();
        // Each row with its term and the sentences that the term leaves over.
        let mut read: Vec<Read<'_>> = Vec::new();
        if let Some(entries) = tables.entries.get(number) {
            read.extend(entries.iter().map(|own| (lean::in_a_line(own), &own.prose[..], &own.notes[..])));
        } else if let Some(rows) = tables.rows.get(number) {
            read.extend(rows.iter().map(|own| (in_a_line(own), &own.prose[..], &[][..])));
        }
        let rows: Vec<&Vec<Cell>> = table.rows.iter().collect();
        let of_cells = tables.entries.contains_key(number);
        let rows: Vec<&Vec<Cell>> = rows.into_iter().filter(|row| !of_cells || row.len() > 1).collect();
        // Some tables have several terms in a row, or a row that goes on.
        let is_beside = rows.len() == read.len();
        if is_whole && !is_beside {
            let prose: Vec<Vec<Word>> = read.iter().flat_map(|(_, prose, _)| prose.to_vec()).collect();
            for row in std::iter::once(&table.head).chain(rows.iter().copied()) {
                writeln!(self.out, "  {}", cells(row, &prose, &[]))?;
            }
        }
        for (i, (term, prose, notes)) in read.iter().enumerate() {
            if is_whole {
                if is_beside {
                    writeln!(self.out, "  {}", cells(rows[i], prose, notes))?;
                }
                writeln!(self.out, "    := {term}")?;
            }
            sentences(self, prose.len())?;
        }
        // What stands below it, and the sentences of other rows.
        let left: Vec<String> = self.placed.keys().filter(|unit| is_below(unit, &name)).cloned().collect();
        let place = |unit: &String| unit.rsplit_once('/').and_then(|(_, at)| at.parse::<usize>().ok());
        let mut left: Vec<String> = left;
        left.sort_by_key(place);
        left.iter().try_for_each(|unit| self.sentence(unit))
    }
}

/// What is read of a row: its term, the sentences that this leaves over, and the notes.
type Read<'a> = (String, &'a [Vec<Word>], &'a [Vec<Word>]);

/// The tables whose rows are read, by their numbers.
struct Tables<'a> {
    entries: BTreeMap<&'a str, &'a [Entry]>,
    rows: BTreeMap<&'a str, &'a [Row]>,
}

/// The key of an entry as the text has it, out of its term: `Length` for `.name "Length"`.
fn key(term: &str) -> &str {
    term.split_once('"').and_then(|(_, rest)| rest.rsplit_once('"')).map_or(term, |(name, _)| name)
}

/// The cells of a row in one line, with `…` for the sentences that stand by themselves, and `~` for notes.
pub fn cells(row: &[Cell], sentences: &[Vec<Word>], notes: &[Vec<Word>]) -> String {
    let of = |cell: &Cell| of_a_cell(cell).iter().map(|own| print(own)).collect::<Vec<_>>().join(" ¶ ");
    let mut line = row.iter().map(of).collect::<Vec<_>>().join(" | ");
    let apart = notes.iter().map(|note| (note, "~")).chain(sentences.iter().map(|own| (own, "…")));
    for (words, sign) in apart {
        let words = print(words);
        if let Some(at) = line.find(&words).filter(|_| !words.is_empty()) {
            line.replace_range(at..at + words.len(), sign);
        }
    }
    line
}

/// A row as a term in one line, without the numbers of its sentences.
fn in_a_line(row: &Row) -> String {
    let fields = row.terms().into_iter().filter(|(name, _)| name != "prose").map(|(name, term)| match term {
        Term::One(term) => format!("{name} := {term}"),
        Term::List(items) => format!("{name} := [{}]", items.join(", ")),
    });
    fields.collect::<Vec<_>>().join(", ")
}

fn cut(words: &str) -> String {
    match words.char_indices().nth(MOST) {
        Some((at, _)) => format!("{}…", &words[..at]),
        None => words.to_string(),
    }
}

/// Lean with the places of sentences for their numbers, the first place of each and how many more there are.
fn with_places(lean: &str, places: &BTreeMap<u32, Vec<String>>) -> String {
    let mut out = String::new();
    let mut rest = lean;
    while let Some(at) = rest.find("0x") {
        let (before, own) = rest.split_at(at);
        out.push_str(before);
        let digits = own[2..].chars().take_while(char::is_ascii_hexdigit).count();
        let known = u32::from_str_radix(&own[2..2 + digits], 16).ok().filter(|_| digits == 8);
        match known.and_then(|number| places.get(&number)).map(Vec::as_slice) {
            Some([one]) => out.push_str(&in_one_word(one)),
            Some([one, others @ ..]) => {
                let _ = write!(out, "{}+{}", in_one_word(one), others.len());
            }
            _ => out.push_str(&own[..2 + digits]),
        }
        rest = &own[2 + digits..];
    }
    out + rest
}
