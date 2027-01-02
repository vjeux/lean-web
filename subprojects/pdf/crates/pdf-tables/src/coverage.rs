//! `pdf-tables coverage --input iso32000-2=<directory> …`: the units of ISO 32000-2, a line of JSON for each (spec 004 FR25): each sentence of its clauses, of its tables
//! and of the pages of corrections behind it (`placed`), its tables, its figures, and the remarks that put something into it.
//!
//! A table is there as terms, but for its sentences, and a few wait to be read with their clauses. A sentence is done when a comment of the library has its number,
//! `0x1a2b3c4d`, for its words are not to be here (spec 003 FR14), and a figure when one has its name, `Figure 5`. Both can have a mark instead (`marks.rs`), and that of a
//! clause or a table is for its sentences in which no word binds. What a generated module has of a sentence is only where it stands, which accounts for nothing.
//!
//! A comment says no more than that the Lean beside it does what the sentence asks for: a second agent reads the two (`units::beside`), and `readings.txt` keeps that by the number of the sentence. What a
//! generated module cites is read with its generator.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use units::beside::{Accounted, Beside};
use units::marked::is_only_a_number;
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

/// The text from the inputs that are given, and the other arguments. Without any input it is the one that the version set pins.
pub fn text_of(arguments: &[&str]) -> Result<(Text, Vec<String>)> {
    let arguments: Vec<String> = arguments.iter().map(|argument| (*argument).to_string()).collect();
    let (inputs, others) = units::inputs(&arguments)?;
    let inputs: BTreeMap<String, PathBuf> = inputs.into_iter().collect();
    let directory = |name: &str| inputs.get(name).cloned().with_context(|| format!("no `--input {name}=…`"));
    Ok((if inputs.is_empty() { Text::read()? } else { Text::with(directory, listed)? }, others))
}

pub fn print_units(arguments: &[&str]) -> Result<()> {
    use std::io::Write as _;
    let (text, others) = text_of(arguments)?;
    ensure!(others.is_empty(), "no option {}", others.join(" "));
    let marked = Marked::read(&text)?;
    let cited = Cited::read()?;
    let found = units(&text, &cited, &marked)?;
    let mut out = std::io::stdout().lock();
    let read = BTreeMap::from([(FILE.to_string(), found.len())]);
    writeln!(out, "{}", units::read_line(TEXT, &read))?;
    let units: BTreeSet<&str> = found.iter().map(|unit| unit.unit.as_str()).collect();
    writeln!(out, "{}", units::cited_line(TEXT, &cited.by_unit(&placed(&text)?, &units)))?;
    for unit in found {
        writeln!(out, "{}", unit.line()?)?;
    }
    Ok(())
}

/// A sentence that counts, where it stands.
pub struct Placed {
    /// The name of its unit: `7.5.4/3`, `table 29/2`.
    pub unit: String,
    /// The clause or the page of corrections that it stands in, or that its table does.
    pub clause: String,
    /// The entry of the table that it is about.
    pub entry: Option<String>,
    pub words: Vec<Word>,
}

impl Placed {
    /// The clause or the table that it is a sentence of, whose mark can account for it.
    pub fn whole(&self) -> &str {
        self.unit.rsplit_once('/').map_or(&self.unit, |(whole, _)| whole)
    }
}

/// What stands below a heading, in the order of the text.
pub enum Part {
    /// A sentence. All of them have a place by their order, also one that is only the number of an item and no unit.
    Sentence(Vec<Word>),
    /// The caption of a figure, with its name.
    Figure(String, Vec<Word>),
    /// A note, an example, code, or what stands in a figure: nothing of it asks for something.
    Beside(Vec<Word>),
}

pub fn parts(section: &Section) -> Vec<Part> {
    let mut found = Vec::new();
    for paragraph in &section.paragraphs {
        let all = words(&paragraph.letters);
        match figure(&all).filter(|_| paragraph.form != Form::Figure) {
            Some(name) => found.push(Part::Figure(name, all)),
            None if paragraph.form == Form::Figure || is_beside(paragraph) => found.push(Part::Beside(all)),
            None => found.extend(sentences(&all).into_iter().map(|one| Part::Sentence(one.to_vec()))),
        }
    }
    found
}

/// All sentences that count, in the order of the text and behind them those of the tables: what is in front of clause 1 is about the text and not about PDF, and
/// notes, examples and code are beside it (`is_beside`). What a table says as a term is no sentence any more, and the number of an item is none, though it has a place.
pub fn placed(text: &Text) -> Result<Vec<Placed>> {
    let mut found = Vec::new();
    let mut add = |unit: &str, clause: &str, all: Vec<(Option<String>, Vec<Word>)>| {
        let own = (1..).zip(all).filter(|(_, (_, words))| !is_only_a_number(&print(words)));
        found.extend(own.map(|(at, (entry, words))| {
            let (unit, clause) = (format!("{unit}/{at}"), clause.to_string());
            Placed { unit, clause, entry, words }
        }));
    };
    for section in counted(text) {
        let own = parts(section).into_iter().filter_map(|part| match part {
            Part::Sentence(words) => Some((None, words)),
            Part::Figure(..) | Part::Beside(_) => None,
        });
        add(&name_of(section), &name_of(section), own.collect());
    }
    for (table, entries) in text.of_entries()? {
        let own = entries
            .iter()
            .flat_map(|entry| entry.prose.iter().map(|sentence| (Some(entry.key.clone()), sentence.clone())));
        let own = own.chain(below(table).into_iter().map(|sentence| (None, sentence)));
        add(&format!("table {}", table.number), &table.clause, own.collect());
    }
    for (form, rows) in text.of_rows()? {
        let table = text.whole.tables.iter().find(|table| table.number == form.number);
        let clause = table.map(|table| table.clause.clone()).unwrap_or_default();
        let own = rows.iter().flat_map(|row| row.prose.iter().map(|sentence| (None, sentence.clone())));
        add(&format!("table {}", form.number), &clause, own.collect());
    }
    Ok(found)
}

/// The clauses and the pages of corrections that count, each with the names of its figures, in the order of the text.
pub fn clauses(text: &Text) -> Vec<(String, Vec<String>)> {
    let figures = |section: &Section| {
        section.paragraphs.iter().filter_map(|own| figure(&words(&own.letters))).collect::<Vec<_>>()
    };
    counted(text).map(|section| (name_of(section), figures(section))).collect()
}

/// The clauses and the pages of corrections that count.
pub fn counted(text: &Text) -> impl Iterator<Item = &Section> {
    let of_pdf = |section: &&Section| !section.clause.is_empty() && !section.clause.starts_with("0.");
    text.whole.sections.iter().filter(of_pdf).chain(&text.whole.corrections)
}

/// The sentences of a clause, of those below it and of their tables that nobody accounts for, each with its place and its number, for whoever writes what they say or
/// marks them; those of the whole text for `all`, and with `every` all others too.
pub fn show_open(text: &Text, clause: &str) -> Result<()> {
    let cited = Cited::read()?;
    let marked = Marked::read(text)?;
    let is_asked = |own: &Placed| ["all", "every"].contains(&clause) || is_below(&own.clause, clause);
    let is_open = |own: &Placed| {
        let (waits, _) = cited.state(own, &marked);
        clause == "every" || waits.is_some_and(|waits| ![SECOND, SECOND_OF_NOTHING].contains(&waits))
    };
    let mut clause = String::new();
    for own in placed(text)?.iter().filter(|own| is_asked(own) && is_open(own)) {
        if clause != own.clause {
            clause.clone_from(&own.clause);
            let section = text.whole.sections.iter().find(|section| section.clause == clause);
            println!("== {}", section.map_or(clause.clone(), |section| print(&words(&section.title))));
        }
        let entry = own.entry.as_ref().map_or(String::new(), |entry| format!("[{entry}] "));
        println!("{} {} {entry}{}", own.unit, said(&own.words), print(&own.words));
    }
    Ok(())
}

/// The name of the unit that a section is: its clause, or the title of a page of corrections.
pub fn name_of(section: &Section) -> String {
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
        let name = format!("table {}", table.number);
        add(name.clone(), &table.clause);
        add(name.clone(), &name.replace(' ', "_"));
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
    placed(text)?.iter().for_each(|own| add(said(&own.words), &own.unit.replace(' ', "_")));
    Ok(found)
}

/// Whether a clause is another one or stands below it, and so is a sentence of it or of a table.
pub fn is_below(clause: &str, above: &str) -> bool {
    clause.strip_prefix(above).is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '/']))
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
    // A table by its sentences, and one that waits for its clauses by its rows.
    for own in placed(text)?.iter().filter(|own| own.unit.starts_with("table ")) {
        let said: &mut String = found.entry(own.whole().to_string()).or_default();
        *said += &format!("{}\n", print(&own.words));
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

/// What accounts for a sentence.
pub enum By<'a> {
    /// The mark with this name, its own.
    Mark(String),
    /// Comments at these places.
    Comments(&'a BTreeSet<String>),
    /// The mark of its clause or its table.
    Whole(&'a str),
    /// Nothing, and then it waits for this.
    Nothing(&'static str),
}

/// What the comments of the library name, each with where these stand, `<path>:<line>`. A generated module has the numbers of sentences as data, and in no comment.
#[derive(Default)]
pub struct Cited {
    sentences: BTreeMap<u32, BTreeSet<String>>,
    /// `Figure 5`
    figures: BTreeMap<String, BTreeSet<String>>,
    /// `table 29`, where a generated module has it as terms.
    tables: BTreeMap<String, BTreeSet<String>>,
    /// The Lean beside the comments, and who has read what of it.
    pub beside: Beside,
    readings: Readings,
}

impl Cited {
    /// The comments of one module in this directory, as a test has them.
    #[cfg(test)]
    pub fn of(root: &Path, module: &str) -> Result<Cited> {
        let mut found = Cited { beside: Beside::of(root), ..Cited::default() };
        for comment in lean::split(&std::fs::read_to_string(root.join(module))?).comments {
            found.add(&comment.text, &format!("{module}:{}", comment.line));
        }
        Ok(found)
    }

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

    /// The comments that name each of these units, for whoever asks whether anything uses the Lean beside them (`units::cited_line`): those of a sentence, wherever it stands, and
    /// of a figure, and for a table those of the terms that are made of it.
    fn by_unit(&self, placed: &[Placed], units: &BTreeSet<&str>) -> BTreeMap<String, Vec<String>> {
        let sentence = |own: &Placed| Some((own.unit.clone(), self.sentences.get(&number(&own.words))?));
        let others = self.figures.iter().chain(&self.tables).map(|(name, by)| (name.clone(), by));
        let all = placed.iter().filter_map(sentence).chain(others);
        let own = all.filter(|(unit, _)| units.contains(unit.as_str()));
        own.map(|(unit, by)| (unit, by.iter().cloned().collect())).collect()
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
            let next = all.get(at + 1).map(|number| number.trim_end_matches('.'));
            if let (&"Figure", Some(number)) = (word, next) {
                self.figures.entry(format!("Figure {number}")).or_default().insert(place.to_string());
            }
            if let (&"Table", Some(number)) = (word, next)
                && place.contains("/Gen/")
            {
                self.tables.entry(format!("table {number}")).or_default().insert(place.to_string());
            }
        }
    }

    /// What accounts for a sentence. Its own mark goes before the comments that name it, and these before the mark of its whole clause or table, which is only for the
    /// sentences in which no word binds.
    pub fn accounts<'a>(&'a self, own: &'a Placed, marked: &Marked) -> By<'a> {
        let (name, binding) = (said(&own.words), binds(&own.words));
        if marked.has(&name) {
            return By::Mark(name);
        }
        match (self.sentences.get(&number(&own.words)), binding) {
            (Some(by), _) => By::Comments(by),
            (None, None) if marked.has(own.whole()) => By::Whole(own.whole()),
            (None, binding) => By::Nothing(binding.unwrap_or(PROSE)),
        }
    }

    /// What a sentence waits for, and why it needs nothing, where a mark says so.
    pub fn state(&self, own: &Placed, marked: &Marked) -> (Option<&'static str>, Option<&'static str>) {
        match self.accounts(own, marked) {
            By::Mark(name) => (marked.waits(&name, PROSE), marked.nothing(&name)),
            By::Comments(by) => {
                let is_read = self.is_read(&said(&own.words), &print(&own.words), by);
                ((!is_read).then_some(SECOND), None)
            }
            By::Whole(name) => (marked.waits_within(name, PROSE), marked.nothing(name)),
            By::Nothing(waits) => (Some(waits), None),
        }
    }

    /// Where comments name a figure.
    pub fn of_a_figure(&self, figure: &str) -> Option<&BTreeSet<String>> {
        self.figures.get(figure)
    }

    /// What a figure waits for.
    pub fn waits_for(&self, figure: &str, words: &str, marked: &Marked) -> Option<&'static str> {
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
        let waits = marked.waits(&name, TABLE).filter(|_| is_open(number)).into_iter().collect();
        let refers: Vec<Reference> = if let Some(entries) = of_entries.get(number) {
            entries.iter().flat_map(|entry| entry.refers.clone()).collect()
        } else {
            of_rows.get(number).into_iter().flatten().flat_map(|row| row.refers.clone()).collect()
        };
        // Its rows are there as terms, unless it is one that waits for its clauses.
        let nothing = marked.nothing(&name).filter(|_| is_open(number));
        found.push(unit(name.clone(), Kind::Table, &waits, uses(&refers, &name), nothing));
    }
    // A page of corrections can have another version of one, and that counts then.
    let figures = counted(text).flat_map(|section| figures(section, cited, marked));
    let figures: BTreeMap<String, Unit> = figures.map(|unit| (unit.unit.clone(), unit)).collect();
    found.extend(figures.into_values());
    found.extend(placed(text)?.iter().map(|own| {
        let (waits, nothing) = cited.state(own, marked);
        let kind = if binds(&own.words).is_some() { Kind::Requirement } else { Kind::Prose };
        let uses = uses(&references(&own.words), &own.clause);
        unit(own.unit.clone(), kind, &waits.into_iter().collect(), uses, nothing)
    }));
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
    // A clause is there by its sentences.
    let whole = |name: &String| name.rsplit_once('/').map(|(whole, _)| whole.to_string());
    let mut names: BTreeSet<String> = found.iter().map(|unit| unit.unit.clone()).collect();
    names.extend(names.iter().filter_map(whole).collect::<Vec<_>>());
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

/// The figures of what stands below a heading, by their captions, each a unit by itself.
fn figures(section: &Section, cited: &Cited, marked: &Marked) -> Vec<Unit> {
    let prose = section.paragraphs.iter().filter(|paragraph| paragraph.form != Form::Figure);
    let of = |paragraph: &Paragraph| {
        let all = words(&paragraph.letters);
        let name = figure(&all)?;
        let waits = cited.waits_for(&name, &print(&all), marked).into_iter().collect();
        let uses = uses(&references(&all), &name);
        Some(unit(name.clone(), Kind::Structure, &waits, uses, marked.nothing(&name)))
    };
    prose.filter_map(of).collect()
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

    fn one(text: &str) -> Placed {
        Placed { unit: "7.1/1".into(), clause: "7.1".into(), entry: None, words: words(&letters(text)) }
    }

    /// spec 004 FR25: a sentence is done when a comment has its number, and a figure when one has its name.
    #[test]
    fn sentences_are_cited_by_numbers() {
        let [sentence, other] = ["A key shall have a name.", "A key has a name."].map(one);
        let mut cited = Cited::default();
        let comment =
            format!("Table 9, `Ab` ({:#010x}, 0x12, 0x1234567g), as in Figure 5.", number(&sentence.words));
        cited.add(&comment, "lean/Pdf/A.lean:1");
        assert_eq!((cited.sentences.len(), cited.figures.len()), (1, 1));
        let none = Marked::default();
        assert_eq!(cited.state(&sentence, &none), (Some(SECOND), None));
        assert_eq!(cited.state(&other, &none), (Some(PROSE), None));
        let must = "a sentence that says what must be";
        assert_eq!(Cited::default().state(&sentence, &none), (Some(must), None));
        // Where a generated module has a sentence says nothing of what it asks for.
        let mut made = Cited::default();
        made.add(&comment, "lean/Pdf/Gen/A.lean:1");
        assert!(made.state(&sentence, &none).0.is_none());
    }

    /// spec 006 FR17: whoever asks what uses the Lean of a unit gets the comments that name it: one sentence for all its places, and a table by its terms, which a comment by hand
    /// that names it is not. A figure of another text is none of this one.
    #[test]
    fn units_have_the_comments_that_name_them() {
        let mut cited = Cited::default();
        let own = one("A key shall have a name.");
        let again = Placed { unit: "table 9/2".into(), ..one("A key shall have a name.") };
        let comment = format!("Table 9 ({:#010x}), Figure 5 and T.88's Figure 77.", number(&own.words));
        cited.add(&comment, "lean/Pdf/B.lean:7");
        cited.add(&comment, "lean/Pdf/A.lean:1");
        cited.add("Table 9.", "lean/Pdf/Gen/C.lean:3");
        let units = BTreeSet::from(["7.1/1", "table 9/2", "table 9", "Figure 5", "7.1/2"]);
        let by_hand = ["lean/Pdf/A.lean:1", "lean/Pdf/B.lean:7"].map(str::to_string).to_vec();
        let wanted =
            ["7.1/1", "table 9/2", "Figure 5"].map(|unit| (unit.to_string(), by_hand.clone())).into_iter();
        let wanted = wanted.chain([("table 9".to_string(), vec!["lean/Pdf/Gen/C.lean:3".to_string()])]);
        assert_eq!(cited.by_unit(&[own, again], &units), wanted.collect());
    }

    /// spec 004 FR25: the mark of a clause is for its sentences in which no word binds, and that of a sentence goes before it.
    #[test]
    fn a_clause_is_marked_with_its_sentences() {
        let [sentence, other] = ["A key shall have a name.", "A key has a name."].map(one);
        let none = Cited::default();
        let of_clause = Marked::of("7.1 reader\n", &["7.1"]);
        let explains = Some("it explains, and asks for nothing");
        assert_eq!(none.state(&other, &of_clause), (None, explains));
        assert_eq!(none.state(&sentence, &of_clause).0, Some("a sentence that says what must be"));
        assert_eq!(none.state(&other, &Marked::of("7.1 reader\n", &[])).0, Some(SECOND_OF_NOTHING));
        let own = format!("7.1 reader\n{} Pdf.Object\n", said(&other.words));
        assert_eq!(none.state(&other, &Marked::of(&own, &["7.1"])), (Some(SECOND), None));
    }

    /// spec 006 FR15, spec 004 FR25: a second agent reads a sentence that a comment names beside the Lean there, and again when that is another one.
    #[test]
    fn what_comments_name_is_read_too() {
        let root = std::env::temp_dir().join(format!("lean-web-pdf-beside-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let sentence = one("A key shall have a name.");
        let module = format!("/-- A name ({:#010x}). -/\ndef name := 1\n", number(&sentence.words));
        let of = |module: &str, readings: &Readings| {
            std::fs::write(root.join("A.lean"), module).unwrap();
            let mut cited =
                Cited { beside: Beside::of(&root), readings: readings.clone(), ..Cited::default() };
            cited.add(module.lines().next().unwrap(), "A.lean:1");
            cited.state(&sentence, &Marked::default()).0
        };
        let mut read = Readings::default();
        assert_eq!(of(&module, &read), Some(SECOND));
        let number = Beside::of(&root).number_with(&print(&sentence.words), ["A.lean:1"]).unwrap();
        read.add(&said(&sentence.words), number, "media");
        assert_eq!(of(&module, &read), None);
        assert_eq!(of(&module.replace("name := 1", "name := 2"), &read), Some(SECOND));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 004 FR25: notes, examples, captions and code are no part of what a clause says.
    #[test]
    fn notes_are_beside_a_clause() {
        let texts = [
            "NOTE It should be short.",
            "NOTE7 It should be short.",
            "EXAMPLE It is short.",
            "Figure 2 — A key",
        ];
        assert!(texts.iter().all(|text| is_beside(&paragraph(text))));
        assert!(!is_beside(&paragraph("A key has a name.")));
    }
}
