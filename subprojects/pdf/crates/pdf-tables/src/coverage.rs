//! `pdf-tables coverage --input iso32000-2=<directory> …`: the units of ISO 32000-2, a line of JSON for each (spec 004 FR25): its tables, its
//! clauses that have paragraphs of their own, the pages of corrections behind it, and the remarks that put something into it.
//!
//! A table is there as terms, but for its sentences, and a few wait to be read with their clauses. A sentence that binds is done when a
//! comment of the library has its number, `0x1a2b3c4d`, for its words are not to be here (spec 003 FR14), and a figure when one has its name,
//! `Figure 5`. A clause that asks for nothing by its words, a figure and a sentence can have a mark instead (`marks.rs`).
//!
//! A comment says no more than that the Lean beside it does what the sentence asks for: a second agent reads the two (`units::beside`), and `readings.txt` keeps that by the number of the sentence. What a
//! generated module cites is read with its generator.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use units::beside::{Accounted, Beside};
use units::marks::{Readings, SECOND, SECOND_OF_NOTHING};
use units::sentences::{Binding, Form as Prose, Passage};
use units::{Kind, Unit, lean};

use crate::entries::{Entry, Reference, below, of_a_cell, references, said, sentences};
use crate::marks::{Marked, readings};
use crate::rows::{self, Row};
use crate::text::{Form, Paragraph, Section};
use crate::words::{Word, number, print, words};
use crate::{Text, listed};

pub const TEXT: &str = "iso32000-2";

/// Whose comments name sentences.
const LIBRARY: &str = "subprojects/pdf/lean";

pub const FILE: &str = "iso32000-2.pdf";

/// What a unit waits for, in the words that all readers of texts have for it.
const PROSE: &str = "somebody to look at it";
const TABLE: &str = "a table";
const FIGURE: &str = "a figure";
const CORRECTION: &str = "a correction";

pub fn print_units(arguments: &[String]) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others.is_empty(), "no option {}", others.join(" "));
    let inputs: BTreeMap<String, PathBuf> = inputs.into_iter().collect();
    let directory = |name: &str| inputs.get(name).cloned().with_context(|| format!("no `--input {name}=…`"));
    let text = Text::with(directory, listed)?;
    let marked = Marked::read(&text)?;
    let found = units(&text, &Cited::read()?, &marked)?;
    let mut out = std::io::stdout().lock();
    let read = BTreeMap::from([(FILE.to_string(), found.len())]);
    writeln!(out, "{}", units::read_line(TEXT, &read))?;
    for unit in found {
        writeln!(out, "{}", unit.line()?)?;
    }
    Ok(())
}

/// The sentences of a clause and of those below it that ask for something and that nobody cites, for whoever writes what they say; those of the
/// whole text for `all`, and with `every` all other sentences too.
pub fn show_open(text: &Text, clause: &str) -> Result<()> {
    let cited = Cited::read()?;
    let marked = Marked::read(text)?;
    let is_below = |own: &str| ["all", "every"].contains(&clause) || is_below(own, clause);
    let is_open = |sentence: &[Word]| {
        clause == "every" || binds(sentence).is_some() && !cited.has(sentence) && !marked.has(&said(sentence))
    };
    let sections = text.whole.sections.iter().chain(&text.whole.corrections);
    for section in sections.filter(|section| is_below(&section.clause) || is_below(&name_of(section))) {
        let paragraphs = section.paragraphs.iter();
        let paragraphs = paragraphs.filter(|own| own.form != Form::Figure && !is_beside(own));
        for words in paragraphs.map(|paragraph| words(&paragraph.letters)) {
            for sentence in sentences(&words).into_iter().filter(|sentence| is_open(sentence)) {
                println!("{} {} {}", name_of(section), said(sentence), print(sentence));
            }
        }
    }
    let entries = text.of_entries()?;
    let entries = entries.iter().filter(|(table, _)| is_below(&table.clause));
    for (table, entries) in entries {
        for (entry, sentence) in
            entries.iter().flat_map(|entry| entry.prose.iter().map(move |one| (entry, one)))
        {
            if is_open(sentence) {
                println!("table {}, {} {} {}", table.number, entry.key, said(sentence), print(sentence));
            }
        }
    }
    for (form, rows) in text.of_rows()? {
        let table =
            text.whole.tables.iter().find(|table| table.number == form.number && is_below(&table.clause));
        for sentence in table.iter().flat_map(|_| &rows).flat_map(|row| &row.prose).filter(|one| is_open(one))
        {
            println!("table {} {} {}", form.number, said(sentence), print(sentence));
        }
    }
    Ok(())
}

/// The clauses that wait for somebody to look at them, each with its number and all of its paragraphs, and the names of the figures that
/// nobody names, for whoever writes `marks.txt`. With `is_all`, every clause with what it says.
pub fn show_unseen(text: &Text, is_all: bool) -> Result<()> {
    let cited = Cited::read()?;
    let marked = Marked::read(text)?;
    let of_pdf = |section: &&Section| !section.clause.is_empty() && !section.clause.starts_with("0.");
    for section in text.whole.sections.iter().filter(of_pdf).chain(&text.whole.corrections) {
        let unit = of_a_section(name_of(section), section, &cited, &Marked::default());
        let is_unseen = unit.is_some_and(|unit| unit.waits.iter().any(|what| what == PROSE));
        let title = print(&words(&section.title));
        let is_unseen = is_all || is_unseen && !marked.has(&name_of(section));
        if is_unseen {
            println!("== {title}");
        }
        for paragraph in section.paragraphs.iter().filter(|paragraph| paragraph.form != Form::Figure) {
            let words = words(&paragraph.letters);
            if is_unseen {
                println!("{}{}", if is_beside(paragraph) { "  (beside) " } else { "" }, print(&words));
            }
        }
    }
    Ok(())
}

/// The name of the unit that a section is: its clause, or the title of a page of corrections.
fn name_of(section: &Section) -> String {
    let title = || print(&words(&section.title)).to_lowercase();
    if section.clause.is_empty() { title() } else { section.clause.clone() }
}

/// The clauses in which each thing stands that a mark can stand for, by its name: a sentence can be in several, and a remark that puts something into the text is in none.
pub fn places(text: &Text) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut add = |name: String, clause: &str| {
        found.entry(name).or_default().insert(clause.to_string());
    };
    let whole = &text.whole;
    for section in whole.sections.iter().chain(&whole.corrections) {
        let clause = name_of(section);
        add(clause.clone(), &clause);
        for paragraph in section.paragraphs.iter().filter(|own| own.form != Form::Figure) {
            let words = words(&paragraph.letters);
            figure(&words).into_iter().for_each(|name| add(name, &clause));
            sentences(&words).into_iter().for_each(|sentence| add(said(sentence), &clause));
        }
    }
    let clause_of = |number: &str| {
        let table = whole.tables.iter().find(|table| table.number == number);
        table.map_or(String::new(), |table| table.clause.clone())
    };
    for table in &whole.tables {
        add(format!("table {}", table.number), &table.clause);
        below(table).iter().for_each(|sentence| add(said(sentence), &table.clause));
    }
    for (table, entries) in text.of_entries()? {
        let prose = entries.iter().flat_map(|entry| &entry.prose);
        prose.for_each(|sentence| add(said(sentence), &table.clause));
    }
    for (form, rows) in text.of_rows()? {
        let clause = clause_of(form.number);
        rows.iter().flat_map(|row| &row.prose).for_each(|sentence| add(said(sentence), &clause));
    }
    Ok(found)
}

/// Whether a clause is another one or stands below it.
pub fn is_below(clause: &str, above: &str) -> bool {
    clause.strip_prefix(above).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// All that a mark can stand for, by its name, with its words: a clause, a figure, and a sentence by its number.
pub fn marked_things(text: &Text) -> Result<BTreeMap<String, String>> {
    let mut found = BTreeMap::new();
    let whole = &text.whole;
    for section in whole.sections.iter().chain(&whole.corrections) {
        let prose = section.paragraphs.iter().filter(|own| own.form != Form::Figure);
        let all: Vec<Vec<Word>> = prose.map(|paragraph| words(&paragraph.letters)).collect();
        for words in &all {
            if let Some(name) = figure(words) {
                found.insert(name, print(words));
            }
        }
        let own = section.paragraphs.iter().filter(|own| own.form != Form::Figure && !is_beside(own));
        let own: Vec<String> = own.map(|paragraph| print(&words(&paragraph.letters))).collect();
        found.insert(name_of(section), own.join("\n"));
        for paragraph in &all {
            for sentence in sentences(paragraph) {
                found.insert(said(sentence), print(sentence));
            }
        }
    }
    let forms = rows::forms()?;
    for form in forms.iter().filter(|form| form.is_open) {
        let table = whole.tables.iter().find(|table| table.number == form.number);
        let rows = table.into_iter().flat_map(|table| std::iter::once(&table.head).chain(&table.rows));
        let rows = rows.map(|row| row.iter().map(|cell| cell.text()).collect::<Vec<_>>().join(" | "));
        found.insert(format!("table {}", form.number), rows.collect::<Vec<_>>().join("\n"));
    }
    let corrections = text.remarks.sentences.iter();
    found.extend(corrections.map(|(object, says)| (format!("remark {object}"), says.clone())));
    let of_entries = text.of_entries()?;
    let of_entries = of_entries.iter().flat_map(|(_, entries)| entries).flat_map(|entry| &entry.prose);
    let of_rows = text.of_rows()?;
    let of_rows = of_rows.iter().flat_map(|(_, rows)| rows).flat_map(|row| &row.prose);
    for sentence in of_entries.chain(of_rows) {
        found.insert(said(sentence), print(sentence));
    }
    for table in &whole.tables {
        for sentence in below(table) {
            found.insert(said(&sentence), print(&sentence));
        }
    }
    Ok(found)
}

/// What the comments of the library name, each with where these stand, `<path>:<line>`. A generated module has the numbers of sentences as data, and in no comment.
#[derive(Default)]
pub struct Cited {
    sentences: BTreeMap<u32, BTreeSet<String>>,
    /// `Figure 5`
    figures: BTreeMap<String, BTreeSet<String>>,
    /// The Lean beside the comments, and who has read what of it.
    pub beside: Beside,
    readings: Readings,
}

impl Cited {
    /// Those of the repository, from its root.
    pub fn read() -> Result<Cited> {
        let mut found =
            Cited { beside: Beside::of(Path::new(".")), readings: readings()?, ..Cited::default() };
        found.add_modules(Path::new(LIBRARY))?;
        Ok(found)
    }

    /// The sentences and figures of the text that comments by hand cite and that have no mark, each with its words: a second agent reads these beside the Lean there.
    pub fn accounted(&self, text: &Text, marks: &BTreeSet<String>) -> Result<Vec<Accounted>> {
        let things = marked_things(text)?;
        let sentences = self.sentences.iter().map(|(number, by)| (format!("{number:#010x}"), by));
        let figures = self.figures.iter().map(|(name, by)| (name.clone(), by));
        let own = sentences.chain(figures).filter_map(|(name, by)| {
            let words = things.get(&name)?.clone();
            let is_one = !marks.contains(&name.replace(' ', "_")) && !is_of_a_program(by);
            is_one.then(|| Accounted { name, words, by: by.clone() })
        });
        Ok(own.collect())
    }

    /// Whether a second agent has read what comments cite of this.
    fn is_read(&self, name: &str, words: &str, by: &BTreeSet<String>) -> bool {
        is_of_a_program(by) || self.beside.is_read(&self.readings, name, words, by.iter().map(String::as_str))
    }

    fn add_modules(&mut self, directory: &Path) -> Result<()> {
        let entries = std::fs::read_dir(directory);
        for entry in entries.with_context(|| format!("reading {}", directory.display()))? {
            let path = entry?.path();
            if path.is_dir() {
                self.add_modules(&path)?;
            } else if path.extension().is_some_and(|extension| extension == "lean") {
                let source = std::fs::read_to_string(&path)?;
                for comment in lean::split(&source).comments {
                    self.add(&comment.text, &format!("{}:{}", path.display(), comment.line));
                }
            }
        }
        Ok(())
    }

    fn add(&mut self, comment: &str, place: &str) {
        let all: Vec<&str> = comment.split(|c: char| !(c.is_ascii_alphanumeric() || c == '.')).collect();
        for (at, word) in all.iter().enumerate() {
            let digits = word.strip_prefix("0x").map(|digits| digits.trim_end_matches('.'));
            let sentence =
                digits.filter(|digits| digits.len() == 8).map(|digits| u32::from_str_radix(digits, 16));
            if let Some(Ok(sentence)) = sentence {
                self.sentences.entry(sentence).or_default().insert(place.to_string());
            }
            if *word == "Figure"
                && let Some(number) = all.get(at + 1)
            {
                let name = format!("Figure {}", number.trim_end_matches('.'));
                self.figures.entry(name).or_default().insert(place.to_string());
            }
        }
    }

    fn has(&self, sentence: &[Word]) -> bool {
        self.sentences.contains_key(&number(sentence))
    }

    /// What the sentences that bind and that nobody cites are waiting for; and those that a comment cites or that have a mark for a second reader, if nobody has read that.
    fn open(&self, all: &[Vec<Word>], marked: &Marked) -> BTreeSet<&'static str> {
        let of = |sentence: &Vec<Word>| -> Option<&'static str> {
            let (waits, name) = (binds(sentence)?, said(sentence));
            match self.sentences.get(&number(sentence)).filter(|_| !marked.has(&name)) {
                Some(by) => (!self.is_read(&name, &print(sentence), by)).then_some(SECOND),
                None => marked.waits(&name, waits).filter(|_| marked.has(&name) || !self.has(sentence)),
            }
        };
        all.iter().filter_map(of).collect()
    }

    /// The same for a figure.
    fn waits_for(&self, figure: &str, words: &str, marked: &Marked) -> Option<&'static str> {
        match self.figures.get(figure).filter(|_| !marked.has(figure)) {
            Some(by) => (!self.is_read(figure, words, by)).then_some(SECOND),
            None => marked.waits(figure, FIGURE),
        }
    }
}

/// Whether a generated module cites something: what is made of it is read with the generator.
fn is_of_a_program(by: &BTreeSet<String>) -> bool {
    by.iter().any(|at| at.contains("/Gen/"))
}

/// A unit, which is left out with a reason where that is all that somebody wrote about it, and nobody waits for more.
fn unit(
    unit: String,
    kind: Kind,
    waits: &BTreeSet<&str>,
    uses: BTreeSet<String>,
    nothing: Option<&'static str>,
) -> Unit {
    let excluded = nothing.filter(|_| waits.is_empty()).map(str::to_string);
    let waits = waits.iter().map(|what| (*what).to_string()).collect();
    Unit { text: TEXT.to_string(), unit, kind, waits, uses: uses.into_iter().collect(), excluded }
}

fn units(text: &Text, cited: &Cited, marked: &Marked) -> Result<Vec<Unit>> {
    let of_entries: BTreeMap<&str, Vec<Entry>> =
        text.of_entries()?.into_iter().map(|(table, entries)| (table.number.as_str(), entries)).collect();
    let of_rows: BTreeMap<&str, Vec<Row>> =
        text.of_rows()?.into_iter().map(|(form, rows)| (form.number, rows)).collect();
    // A comment that names a sentence which is not there has a slip, or the text is another one now.
    let whole = &text.whole;
    let paragraphs = whole.sections.iter().chain(&whole.corrections).flat_map(|section| &section.paragraphs);
    let paragraphs = paragraphs.map(|paragraph| words(&paragraph.letters));
    let cells = whole.tables.iter().flat_map(|table| &table.rows).flatten().flat_map(of_a_cell);
    let passages: Vec<Vec<Word>> =
        paragraphs.chain(cells).chain(whole.tables.iter().flat_map(below)).collect();
    let of_cells = of_entries.values().flatten().flat_map(|entry| &entry.prose);
    let of_cells = of_cells.chain(of_rows.values().flatten().flat_map(|row| &row.prose));
    let known = passages.iter().flat_map(|words| sentences(words)).chain(of_cells.map(Vec::as_slice));
    let known: BTreeSet<u32> = known.map(number).collect();
    let strangers = cited.sentences.keys().filter(|one| !known.contains(one));
    let strangers = strangers.map(|one| format!("{one:#010x}")).collect::<Vec<_>>().join(" ");
    ensure!(strangers.is_empty(), "comments name sentences that the text has not: {strangers}");
    // Those that wait for their clauses. What is in none of the three only shows something.
    let forms = rows::forms()?;
    let is_open = |number: &str| forms.iter().any(|form| form.number == number && form.is_open);
    let mut found = Vec::new();
    for table in text.whole.tables.iter().filter(|table| !table.number.is_empty()) {
        let name = format!("table {}", table.number);
        let number = table.number.as_str();
        let (waits, refers) = if let Some(entries) = of_entries.get(number) {
            let all = entries.iter().flat_map(|entry| entry.prose.clone()).chain(below(table));
            let refers = entries.iter().flat_map(|entry| entry.refers.clone()).collect();
            (cited.open(&all.collect::<Vec<_>>(), marked), refers)
        } else if let Some(rows) = of_rows.get(number) {
            let all: Vec<Vec<Word>> = rows.iter().flat_map(|row| row.prose.clone()).collect();
            (cited.open(&all, marked), rows.iter().flat_map(|row| row.refers.clone()).collect())
        } else if is_open(number) {
            (marked.waits(&name, TABLE).into_iter().collect(), Vec::new())
        } else {
            (BTreeSet::new(), Vec::new())
        };
        // Its rows are there as terms, unless it is one that waits for its clauses.
        let nothing = marked.nothing(&name).filter(|_| is_open(number));
        found.push(unit(name.clone(), Kind::Table, &waits, uses(&refers, &name), nothing));
    }
    // What is in front of clause 1 is about the text and not about PDF, and so is what has no number.
    let of_pdf = |clause: &str| !clause.is_empty() && !clause.starts_with("0.");
    let sections = text.whole.sections.iter().filter(|section| of_pdf(&section.clause));
    found.extend(sections.filter_map(|section| of_a_section(name_of(section), section, cited, marked)));
    let corrections = text.whole.corrections.iter();
    found.extend(corrections.filter_map(|section| of_a_section(name_of(section), section, cited, marked)));
    let remark = |object: &u32, kind, waits: &BTreeSet<&str>| {
        let name = format!("remark {object}");
        let nothing = marked.nothing(&name);
        unit(name, kind, waits, BTreeSet::new(), nothing)
    };
    let sentences = text.remarks.sentences.iter();
    found.extend(sentences.map(|(object, _)| {
        let waits = marked.waits(&format!("remark {object}"), CORRECTION).into_iter().collect();
        remark(object, Kind::Requirement, &waits)
    }));
    // A grammar is there as a term, whatever reads by it.
    let grammars = text.remarks.grammars.iter();
    found.extend(grammars.map(|(object, _)| remark(object, Kind::Production, &BTreeSet::new())));
    let clauses: BTreeSet<&str> = text.whole.sections.iter().map(|section| section.clause.as_str()).collect();
    let names: BTreeSet<String> = found.iter().map(|unit| unit.unit.clone()).collect();
    for unit in &mut found {
        // A clause that has no paragraph of its own is no unit, and one that is not there is a slip of the text.
        unit.uses.retain(|name| names.contains(name) || !clauses.contains(name.as_str()));
        for name in unit.uses.iter_mut().filter(|name| !names.contains(*name)) {
            *name = format!("[?]:{name}");
        }
    }
    let mut twice = BTreeSet::new();
    let twice: Vec<&String> =
        found.iter().map(|unit| &unit.unit).filter(|name| !twice.insert(*name)).collect();
    ensure!(twice.is_empty(), "two units have one name: {twice:?}");
    Ok(found)
}

/// The names of the units that something refers to, but its own.
fn uses(refers: &[Reference], own: &str) -> BTreeSet<String> {
    let name = |reference: &Reference| match reference {
        Reference::Table(number) => format!("table {number}"),
        Reference::Clause(number) => number.clone(),
    };
    refers.iter().map(name).filter(|name| name != own).collect()
}

/// The unit of what stands below a heading; none where nothing does.
fn of_a_section(name: String, section: &Section, cited: &Cited, marked: &Marked) -> Option<Unit> {
    let of = |paragraph: &Paragraph| {
        let words = words(&paragraph.letters);
        sentences(&words).into_iter().map(<[Word]>::to_vec).collect::<Vec<_>>()
    };
    let prose = section.paragraphs.iter().filter(|paragraph| paragraph.form != Form::Figure);
    let all: Vec<Vec<Word>> = prose.clone().filter(|paragraph| !is_beside(paragraph)).flat_map(of).collect();
    let figures = prose.map(|paragraph| words(&paragraph.letters));
    let figures: Vec<(String, String)> =
        figures.filter_map(|words| Some((figure(&words)?, print(&words)))).collect();
    if all.is_empty() && figures.is_empty() {
        return None;
    }
    let mut waits = cited.open(&all, marked);
    waits.extend(figures.iter().filter_map(|(figure, words)| cited.waits_for(figure, words, marked)));
    let is_binding = all.iter().any(|sentence| binds(sentence).is_some());
    let is_cited = all.iter().any(|sentence| cited.has(sentence));
    if !is_binding && !is_cited {
        waits = match marked.waits(&name, PROSE) {
            // Its figures are parts of what somebody has looked at.
            Some(second @ (SECOND | SECOND_OF_NOTHING)) => BTreeSet::from([second]),
            Some(other) => BTreeSet::from([other]),
            None => waits,
        };
    }
    // One in which something binds asks for nothing when all of that and its figures are said to.
    let nothing = if is_binding {
        let asks = all.iter().filter(|sentence| binds(sentence).is_some()).map(|sentence| said(sentence));
        let figures = figures.into_iter().map(|(figure, _)| figure);
        let why: Option<Vec<_>> = asks.chain(figures).map(|thing| marked.nothing(&thing)).collect();
        why.and_then(|why| why.first().copied())
    } else {
        marked.nothing(&name)
    };
    let refers: Vec<Reference> = all.iter().flat_map(|sentence| references(sentence)).collect();
    let kind = if is_binding { Kind::Requirement } else { Kind::Prose };
    let uses = uses(&refers, &name);
    Some(unit(name, kind, &waits, uses, nothing.filter(|_| !is_cited)))
}

/// `Figure 5 — …`: the name of a figure, of the paragraph that is its caption.
fn figure(all: &[Word]) -> Option<String> {
    let [first, number, dash, ..] = all else { return None };
    let is_one = first.text == "Figure" && matches!(dash.text.as_str(), "—" | "–" | "-");
    is_one.then(|| format!("Figure {}", number.text))
}

/// What is no part of what a clause asks for: notes and examples, which are often code, and captions.
fn is_beside(paragraph: &Paragraph) -> bool {
    let words = words(&paragraph.letters);
    let first = words.first().map(|word| word.text.as_str()).unwrap_or_default();
    let fixed = paragraph.letters.iter().filter(|letter| letter.is_fixed).count();
    // `NOTE7`, once.
    let label = first.trim_end_matches(|c: char| c.is_ascii_digit());
    matches!(label, "NOTE" | "EXAMPLE") || figure(&words).is_some() || 2 * fixed > paragraph.letters.len()
}

/// How a sentence binds, by the strongest of its words.
pub fn binds(sentence: &[Word]) -> Option<&'static str> {
    let mut passage = Passage::default();
    passage.push(&print(sentence), Prose::Prose);
    passage.sentences().into_iter().map(|(binding, _)| binding).min().map(Binding::waits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::words::tests::letters;

    fn paragraph(text: &str) -> Paragraph {
        Paragraph { letters: letters(text), form: Form::Text }
    }

    /// spec 004 FR25: a sentence is done when a comment has its number, and a figure when one has its name.
    #[test]
    fn sentences_are_cited_by_numbers() {
        let sentence = words(&letters("A key shall have a name."));
        let other = words(&letters("A key has a name."));
        let mut cited = Cited::default();
        let comment =
            format!("Table 9, `Ab` ({:#010x}, 0x12, 0x1234567g), as in Figure 5.", number(&sentence));
        cited.add(&comment, "lean/Pdf/A.lean:1");
        assert_eq!((cited.sentences.len(), cited.figures.len()), (1, 1));
        let none = Marked::default();
        let both = [sentence.clone(), other.clone()];
        assert_eq!(cited.open(&both, &none), BTreeSet::from([SECOND]));
        let must = BTreeSet::from(["a sentence that says what must be"]);
        assert_eq!(Cited::default().open(&both, &none), must);
        // What a generated module cites is read with its generator.
        let mut made = Cited::default();
        made.add(&comment, "lean/Pdf/Gen/A.lean:1");
        assert!(made.open(&both, &none).is_empty());
    }

    /// spec 006 FR15, spec 004 FR25: a second agent reads a sentence that a comment names beside the Lean there, and again when that is another one.
    #[test]
    fn what_comments_name_is_read_too() {
        let root = std::env::temp_dir().join(format!("lean-web-pdf-beside-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let sentence = words(&letters("A key shall have a name."));
        let module = format!("/-- A name ({:#010x}). -/\ndef name := 1\n", number(&sentence));
        let of = |module: &str, readings: &Readings| {
            std::fs::write(root.join("A.lean"), module).unwrap();
            let mut cited =
                Cited { beside: Beside::of(&root), readings: readings.clone(), ..Cited::default() };
            cited.add(module.lines().next().unwrap(), "A.lean:1");
            cited.open(std::slice::from_ref(&sentence), &Marked::default())
        };
        let mut read = Readings::default();
        assert_eq!(of(&module, &read), BTreeSet::from([SECOND]));
        let number = Beside::of(&root).number_with(&print(&sentence), ["A.lean:1"]).unwrap();
        read.add(&said(&sentence), number, "media");
        assert!(of(&module, &read).is_empty());
        assert_eq!(of(&module.replace("name := 1", "name := 2"), &read), BTreeSet::from([SECOND]));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 004 FR25: a clause waits for its sentences that bind and for its figures, one without either for somebody to look at it, and
    /// notes, examples and code are none of it.
    #[test]
    fn a_clause_waits_for_what_it_asks() {
        let of = |texts: &[&str], cited: &Cited| {
            let paragraphs = texts.iter().map(|text| paragraph(text)).collect();
            let section = Section { paragraphs, ..Section::default() };
            let unit = of_a_section("7.1".into(), &section, cited, &Marked::default());
            unit.map(|unit| format!("{:?}: {}; {}", unit.kind, unit.waits.join(", "), unit.uses.join(", ")))
        };
        let none = Cited::default();
        let binding = "A key shall have a name (see 7.2, \"Names\", and Table 3).";
        assert_eq!(
            of(&[binding, "NOTE It should be short.", "Figure 2 — A key"], &none).as_deref(),
            Some("Requirement: a figure, a sentence that says what must be; 7.2, table 3")
        );
        let mut cited = Cited::default();
        cited.add(&format!("Figure 2, {:#010x}", number(&words(&letters(binding)))), "lean/Pdf/A.lean:1");
        assert_eq!(
            of(&[binding, "Figure 2 — A key"], &cited).as_deref(),
            Some("Requirement: a second reader; 7.2, table 3")
        );
        assert_eq!(of(&["A key has a name."], &none).as_deref(), Some("Prose: somebody to look at it; "));
        assert_eq!(of(&["NOTE It should be short."], &none), None);
        assert_eq!(of(&["NOTE7 It should be short."], &none), None);
    }
}
