//! Marks for the texts that are read by `units::run` (spec 004 FR25, spec 010 FR12): what makes a unit true here that no comment cites, and what
//! asks for nothing.
//!
//! `spec-data/<text>/<version>/marks.txt` has a line for a unit, or for one of its parts by its place among them (`Passage::parts`), with `_` for
//! each space of a name, and one of the marks of `marks`:
//!
//! ```text
//! 5.3 Net.Http.fields, Net.Http.order
//!   A sender MUST NOT generate multiple field lines with the same name in a
//! 5.4/2 reader
//!   It is common that
//! ```
//!
//! Below it stands how its words begin, so that a mark is never taken for one of other words; but not for a text whose words may not be here
//! (spec 003 FR14), which has a file of rules (`rules`).
//!
//! A mark counts when a second agent has read it, and `readings.txt` keeps that with a number for the words, the mark and the Lean that it names:
//! when one of them changes, it has to be read again. Until then its sentence is written only where something besides the mark holds the Lean to it (`Declarations::hold`).
//!
//! Every text counts by its parts, whether it has such a file or not, so that how much there is to do does not depend on whether somebody has begun: each is a unit,
//! `5.3/2`. It is done by its mark, or by that of all of its unit, or when a library quotes it, or names its rule, and cites the section; what is no prose is done when a
//! library cites the section, for nobody could quote it. It is left out when its mark says that it needs nothing. A sentence that nobody marks and in which no word binds
//! is one that nobody has looked at.
//!
//! A comment says no more than a mark that the Lean beside it (`beside`) does what a sentence asks for, so a second agent reads that too, and `readings.txt` keeps it by the name of the sentence with a
//! number for its words and for the Lean beside every comment that accounts for it. What is no prose is read with the program that generates Lean from it, where that has a comment for each table, grammar and
//! figure of the section.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::Range;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::beside::Accounted;
use crate::marks::{
    Declarations, Mark, Readings, Sentence, Signed, Waiting, marks, nothing, number_of, second,
};
use crate::program::{Counted, Said};
use crate::rules;
use crate::sentences::{Form, Passage, Quotation};
use crate::tree::{Tree, entries, text};
use crate::unit::{Kind, Unit};

/// The names of the files in `spec-data/<text>/<version>/`.
pub const FILE: &str = "marks.txt";
pub const READINGS: &str = "readings.txt";

pub use crate::marks::{MARKED, SECOND, SECOND_OF_NOTHING};

/// What a sentence waits for that no word of binds, and what an example does.
pub const PROSE: &str = "somebody to look at it";
pub const EXAMPLES: &str = "examples and test vectors";

/// How many letters of the words stand under a mark.
const SHOWN: usize = 72;

/// What takes a mark away in a file for `mark`.
const NONE: &str = "-";

const HEAD_OF_MARKS: &str = "\
# What makes true here what this text says, and what of it needs nothing: a unit, or a part of it by its place there (`5.3/2`), with its mark
# (`units::marks`), and under it how its words begin where they may be here. `cargo xtask coverage --mark <text> <file>` writes it.
";

/// The words at the top of `readings.txt`.
pub const HEAD_OF_READINGS: &str = "\
# What a second agent has read, a mark (`marks.txt`) or the Lean beside the comments that account for a sentence: the unit or its part, the number of
# the words, the mark and the Lean, and the lane of the reader. `cargo xtask coverage --sign <text> --by <lane> …` writes it. When a number changes, it
# has to be read again.
";

/// A unit, or a part of it by its place.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Name {
    /// With `_` for each space.
    unit: String,
    part: Option<usize>,
}

impl Name {
    fn of(unit: &str, part: Option<usize>) -> Name {
        Name { unit: unit.replace(' ', "_"), part }
    }

    fn parse(text: &str) -> Name {
        let part = text.rsplit_once('/').and_then(|(unit, part)| Some((unit, part.parse().ok()?)));
        match part {
            Some((unit, part)) => Name::of(unit, Some(part)),
            None => Name::of(text, None),
        }
    }

    fn show(&self) -> String {
        self.part.map_or_else(|| self.unit.clone(), |part| format!("{}/{part}", self.unit))
    }

    /// Whether it is what `name` says: a part, or a unit with all of its parts and what is below it.
    fn is_in(&self, name: &str) -> bool {
        let name = Name::parse(&name.replace(' ', "_"));
        let is_below = || self.unit.strip_prefix(&name.unit).is_some_and(|rest| rest.starts_with('.'));
        match name.part {
            Some(_) => *self == name,
            None => self.unit == name.unit || is_below(),
        }
    }
}

/// A line of `marks.txt`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Marking {
    mark: String,
    /// How the words begin.
    words: Option<String>,
}

type Markings = BTreeMap<Name, Marking>;

/// The words with single spaces.
fn on_a_line(says: &str) -> String {
    says.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// How the words begin.
fn beginning(says: &str) -> String {
    let mut out = String::new();
    for word in says.split_whitespace() {
        if out.len() + word.len() > SHOWN && !out.is_empty() {
            break;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out += word;
    }
    out
}

/// The lines of a file of marks, each with its number; and what is wrong with them.
fn parse(text: &str) -> (Vec<(usize, Name, Marking)>, Vec<String>) {
    let (mut found, mut wrong) = (Vec::<(usize, Name, Marking)>::new(), Vec::new());
    for (i, line) in text.lines().enumerate().filter(|(_, line)| !line.is_empty() && !line.starts_with('#')) {
        let at = i + 1;
        if let Some(words) = line.strip_prefix("  ") {
            match found.last_mut().filter(|(_, _, marking)| marking.words.is_none()) {
                Some((_, _, marking)) => marking.words = Some(words.to_string()),
                None => wrong.push(format!("line {at}: words without a mark above them")),
            }
            continue;
        }
        let Some((name, mark)) = line.split_once(' ') else {
            wrong.push(format!("line {at}: no mark: `{line}`"));
            continue;
        };
        let name = Name::parse(name);
        if found.iter().any(|(_, other, _)| *other == name) {
            wrong.push(format!("line {at}: {} has two marks", name.show()));
        }
        found.push((at, name, Marking { mark: mark.to_string(), words: None }));
    }
    (found, wrong)
}

/// What a text says, as its marks see it.
struct Says<'a> {
    text: &'a str,
    /// Whether its words may be in the repository.
    has_words: bool,
    tree: &'a Tree,
    /// The units by their names, each with the name by which comments cite the text.
    units: BTreeMap<String, (&'a str, &'a Said)>,
}

impl<'a> Says<'a> {
    fn of(text: &'a str, all: &'a [Counted], tree: &'a Tree) -> Says<'a> {
        let own = all.iter().filter(|own| own.text == text);
        let units = own.flat_map(|own| {
            own.units.iter().map(|said| (said.unit.unit.replace(' ', "_"), (own.cited.as_str(), said)))
        });
        Says { text, has_words: tree.files_of_rules(text).is_none(), tree, units: units.collect() }
    }

    /// The words of a unit or of a part of it.
    fn words(&self, name: &Name) -> Result<String> {
        let (_, said) = self.units.get(&name.unit).context("there is no such unit")?;
        let Some(part) = name.part else { return Ok(on_a_line(said.passage.text())) };
        let parts = said.passage.parts();
        let own = part.checked_sub(1).and_then(|i| parts.get(i));
        Ok(own.with_context(|| format!("the unit has {} parts", parts.len()))?.1.to_string())
    }
}

/// The marks of a text with who has read them, and the Lean that they name.
struct Marked<'a> {
    root: &'a Path,
    /// The text of `external.toml`.
    pins: String,
    markings: Markings,
    readings: Readings,
    lean: Declarations,
}

/// The number of each mark that is right.
type Numbers<'a> = BTreeMap<&'a Name, u64>;

/// What a part of a unit is, and what comments make of it.
struct Part<'a> {
    kind: Kind,
    /// What it waits for by what they cite, quote and name: nothing when they account for it.
    waits: BTreeSet<&'static str>,
    /// Where those stand that do, `<path>:<line>`: nowhere for what nobody has to read again.
    by: BTreeSet<&'a str>,
    /// Whether who cites its section means it: the only sentence, table or formula there, an example, or a step of what has a number of its own.
    is_all: bool,
    /// Whether they only cite a section with other tables or formulas: that says where the Lean for them is, and nothing of this one.
    is_of_all: bool,
}

impl Marked<'_> {
    fn new<'a>(root: &'a Path, markings: Markings, readings: Readings) -> Result<Marked<'a>> {
        let mut libraries = BTreeSet::new();
        for Marking { mark, .. } in markings.values() {
            for mark in marks(mark).unwrap_or_default() {
                if let Mark::Lean(names) = mark {
                    let roots = names.iter().filter_map(|name| name.split('.').next());
                    libraries.extend(roots.map(str::to_string));
                }
            }
        }
        let mut lean = Declarations::default();
        let mut projects = vec![root.to_path_buf()];
        if asked::known::is_dir(root.join("subprojects")) {
            projects.extend(entries(&root.join("subprojects"))?);
        }
        for place in projects.iter().flat_map(|own| libraries.iter().map(|name| own.join("lean").join(name)))
        {
            if asked::known::is_dir(&place) {
                read_modules(&mut lean, &place)?;
            }
            let module = place.with_extension("lean");
            if asked::known::is_file(&module) {
                lean.add(&text(&module)?);
            }
        }
        // Only a mark asks what is pinned, and most texts have none.
        let pins = root.join("external.toml");
        let pins =
            if !markings.is_empty() && asked::known::is_file(&pins) { text(&pins)? } else { String::new() };
        Ok(Marked { root, pins, markings, readings, lean })
    }

    /// What the Lean says that a mark names, by the names. Everything else that it names has to be there, too.
    fn lean_of(&self, says: &Says, name: &Name, mark: &str) -> Result<Vec<(String, &str)>> {
        let mut out = Vec::new();
        for mark in marks(mark)? {
            match mark {
                Mark::Lean(names) => {
                    for name in names {
                        let said = self.lean.said(&name);
                        let said = said.with_context(|| format!("no `{name}` in a library"))?;
                        out.push((name, said));
                    }
                }
                Mark::Issue(pages) => {
                    let pages_of = self.root.join("docs/spec-issues");
                    let is_there = |page: &String| asked::is_file(pages_of.join(format!("{page}.md")));
                    let gone = pages.iter().find(|page| !is_there(page));
                    ensure!(
                        gone.is_none(),
                        "no page {} in docs/spec-issues/",
                        gone.unwrap_or(&String::new())
                    );
                }
                Mark::Choice(names) if names.is_empty() => {
                    let own = says.units.get(&name.unit);
                    let is_there = own.is_some_and(|(cited, said)| says.tree.is_open(cited, &said.section));
                    ensure!(is_there, "docs/open-points.md does not name it");
                }
                Mark::Text(place) => {
                    let name = place.split('#').next().unwrap_or_default();
                    asked::note(&format!("pin {name}"));
                    let input = format!("[{name}]");
                    let is_there = self.pins.lines().any(|line| line == input);
                    ensure!(is_there, "external.toml has no text {input}");
                }
                Mark::Reader | Mark::Head | Mark::Out(_) => {}
                _ => bail!("`{mark:?}` is for a text with a transcription"),
            }
        }
        Ok(out)
    }

    /// A number for what a second agent reads: another one when the words, the mark or the Lean are.
    fn number(&self, says: &Says, name: &Name) -> Result<u64> {
        let Marking { mark, words } = &self.markings[name];
        let own = says.words(name)?;
        match words {
            _ if !says.has_words => ensure!(words.is_none(), "the words of {} may not be here", says.text),
            None => ensure!(own.is_empty(), "how its words begin has to stand under it"),
            Some(words) => {
                let is_same = !words.is_empty() && own.starts_with(words.as_str());
                ensure!(is_same, "it has other words: {}", beginning(&own));
            }
        }
        let mut read = format!("{own}\n{mark}");
        self.lean_of(says, name, mark)?.iter().for_each(|(_, said)| read += &format!("\n{said}"));
        Ok(number_of(&read))
    }

    /// The numbers of the marks, and what is wrong with others.
    fn numbers(&self, says: &Says) -> (Numbers<'_>, Vec<String>) {
        let (mut found, mut wrong) = (BTreeMap::new(), Vec::new());
        for name in self.markings.keys() {
            match self.number(says, name) {
                Ok(number) => {
                    found.insert(name, number);
                }
                Err(why) => wrong.push(format!("the mark of {}: {why:#}", name.show())),
            }
        }
        (found, wrong)
    }

    fn is_read(&self, name: &Name, numbers: &Numbers) -> bool {
        numbers.get(name).is_some_and(|number| self.readings.has(&name.show(), *number))
    }

    /// Whether a second agent has read what comments account for as it is now.
    fn is_read_beside(&self, says: &Says, name: &Name, by: &BTreeSet<&str>) -> bool {
        let is_one = |words: String| {
            says.tree.beside.is_read(&self.readings, &name.show(), &words, by.iter().copied())
        };
        says.words(name).is_ok_and(is_one)
    }

    /// Everything that waits for a second agent, by its name, with its number: marks, and what comments account for.
    fn waiting(&self, says: &Says, all: &[Counted], numbers: &Numbers) -> Result<Vec<(Name, u64)>> {
        let own = numbers.iter().filter(|(name, _)| !self.is_read(name, numbers));
        let mut found: Vec<(Name, u64)> = own.map(|(name, number)| ((*name).clone(), *number)).collect();
        for own in all.iter().filter(|own| own.text == says.text) {
            for (name, by) in
                own.units.iter().flat_map(|said| self.accounted(says, &own.cited, said, numbers))
            {
                if !self.is_read_beside(says, &name, &by) {
                    let number = says.tree.beside.number_with(&says.words(&name)?, by)?;
                    found.push((name, number));
                }
            }
        }
        Ok(found)
    }

    /// The names of all that has a mark or that comments account for.
    fn accounts(&self, says: &Says, all: &[Counted], numbers: &Numbers) -> BTreeSet<String> {
        let own = all.iter().filter(|own| own.text == says.text);
        let own = own.flat_map(|own| own.units.iter().map(move |said| (own.cited.as_str(), said)));
        let own = own.flat_map(|(cited, said)| self.accounted(says, cited, said, numbers));
        self.markings.keys().map(Name::show).chain(own.map(|(name, _)| name.show())).collect()
    }

    /// The parts of a unit that have no mark and that comments account for, each with where these stand.
    fn accounted<'a>(
        &self,
        says: &Says<'a>,
        cited: &str,
        said: &'a Said,
        numbers: &Numbers,
    ) -> Vec<(Name, BTreeSet<&'a str>)> {
        let whole = Name::of(&said.unit.unit, None);
        if said.unit.excluded.is_some() || numbers.contains_key(&whole) {
            return Vec::new();
        }
        let parts = by_comments(says, cited, said);
        if parts.is_empty() {
            let by: BTreeSet<&str> = said.by.iter().map(String::as_str).collect();
            return if by.is_empty() { vec![] } else { vec![(whole, by)] };
        }
        let own = parts.into_iter().enumerate();
        let own = own.map(|(i, part)| (Name::of(&said.unit.unit, Some(i + 1)), part));
        own.filter(|(name, part)| !part.by.is_empty() && !numbers.contains_key(name))
            .map(|(name, part)| (name, part.by))
            .collect()
    }

    /// Say of a unit what its mark makes of it, the first of these names that has one. One that nobody else has read waits for that, whatever comments account for; one
    /// that is read says of a unit that comments account for nothing more. What only comments account for, `by`, waits for a second agent, too.
    fn mark(
        &self,
        says: &Says,
        unit: &mut Unit,
        (names, sentence): (&[Name], Option<Sentence<'_>>),
        numbers: &Numbers,
        (by, is_of_all): (&BTreeSet<&str>, bool),
    ) {
        if unit.excluded.is_some() {
            unit.waits.clear();
            return;
        }
        let Some(name) = names.iter().find(|name| numbers.contains_key(name)) else {
            if unit.waits.is_empty() && !self.is_read_beside(says, &names[0], by) {
                // One that somebody had read, and whose Lean is another one since, waits for the same again.
                let was_read = self.readings.number(&names[0].show()).is_some();
                unit.waits.push(if is_of_all && !was_read { MARKED } else { SECOND }.to_string());
            }
            return;
        };
        let own = marks(&self.markings[name].mark).unwrap_or_default();
        if !self.is_read(name, numbers) {
            // What a comment of the library accounts for without the mark is written, whatever that names. Where somebody had read the mark and its Lean is another one since, it is written as before and waits for the
            // same again.
            let is_held = unit.waits.is_empty() && !is_of_all
                || numbers.get(name).is_some_and(|number| self.readings.had(&name.show(), *number))
                || sentence.is_some_and(|sentence| self.lean.hold(&own, &sentence));
            unit.waits = vec![second(&own, is_held).to_string()];
        } else if !unit.waits.is_empty() {
            unit.waits.clear();
            unit.excluded = nothing(&own).map(str::to_string);
        }
    }

    /// The units of the parts of a unit. What has no words, as a correction, stays one.
    fn parts(&self, says: &Says, cited: &str, said: &Said, numbers: &Numbers) -> Vec<Said> {
        let whole = Name::of(&said.unit.unit, None);
        let of =
            |unit: Unit| Said { unit, section: said.section.clone(), by: said.by.clone(), ..Said::default() };
        let parts = by_comments(says, cited, said);
        if parts.is_empty() {
            let mut unit = said.unit.clone();
            let by = said.by.iter().map(String::as_str).collect();
            self.mark(says, &mut unit, (&[whole], None), numbers, (&by, false));
            return vec![of(unit)];
        }
        // The number of an item is no sentence, though it has a place among them: the marks go by these.
        let own = parts.into_iter().zip(said.passage.parts()).enumerate();
        let own = own.filter(|(_, (_, (form, says)))| *form != Form::Prose || !is_only_a_number(says));
        let own = own.map(|(i, (Part { kind, waits, by, is_all, is_of_all }, (_, words)))| {
            let mut unit = Unit {
                unit: format!("{}/{}", said.unit.unit, i + 1),
                kind,
                waits: waits.into_iter().map(str::to_string).collect(),
                uses: said.uses.get(i).into_iter().flatten().cloned().collect(),
                ..said.unit.clone()
            };
            let name = Name::of(&said.unit.unit, Some(i + 1));
            // Where an input has several texts, the names of its units begin with that of their text, and a comment has that before the section.
            let section = if said.unit.text == cited { &said.unit.unit } else { &said.section };
            let sentence = Sentence::of_unit(words, section, i + 1, is_all).of_text(cited);
            let by = (&by, is_of_all);
            self.mark(says, &mut unit, (&[name, whole.clone()], Some(sentence)), numbers, by);
            of(unit)
        });
        own.collect()
    }
}

/// Whether these words are only the number or the sign of an item: `4.`, `(a)`, `o`, `iii)`.
pub fn is_only_a_number(says: &str) -> bool {
    let own = says.trim_matches(['(', ')', '.', '[', ']', ':', ' ']);
    let is_roman = || own.bytes().all(|byte| b"ivxIVX".contains(&byte));
    let is_dotted = || own.split('.').all(|part| part.bytes().all(|byte| byte.is_ascii_digit()));
    let is_short = own.chars().count() <= 1 || is_roman() || is_dotted();
    is_short && !says.contains(' ')
}

/// Whether a section is called by what it is, `Algorithm 8`: all of it is one thing, and who cites it means each of its steps.
fn is_one_thing(section: &str) -> bool {
    let own = section.rsplit(", ").next().unwrap_or(section);
    ["Algorithm ", "Figure ", "Table "].iter().any(|what| own.starts_with(what))
}

/// What each part of a unit is, and what comments make of it.
fn by_comments<'a>(says: &Says<'a>, cited: &str, said: &'a Said) -> Vec<Part<'a>> {
    let Said { unit, section, passage, by, .. } = said;
    let of_section: BTreeSet<&str> = by.iter().map(String::as_str).collect();
    let is_cited = !by.is_empty();
    let quotations: Vec<&Quotation> = says.tree.quotations(cited).iter().collect();
    let places = passage.places_of_parts();
    // What binds, each with where it is accounted for.
    let mut bound: Vec<Vec<(&str, BTreeSet<&str>)>> = vec![Vec::new(); places.len()];
    let quoted = passage.parts_said(&quotations);
    let part_at = |at: usize| places.iter().position(|(_, place)| place.contains(&at));
    let mut bind = |at: usize, waits: &'static str, by: BTreeSet<&'a str>| {
        if let Some(part) = part_at(at) {
            bound[part].push((waits, by));
        }
    };
    if says.has_words {
        for (place, binding, by) in passage.places_that_bind(says.tree.quotations(cited)) {
            bind(place.start, binding.waits(), if is_cited { by } else { BTreeSet::new() });
        }
    } else {
        let rules = passage.rules();
        for (place, numbers) in passage.places_of_rules() {
            for number in numbers {
                let by = rules::named_at(says.tree, cited, section, number);
                for binding in &rules[number - 1].bindings {
                    bind(place.start, binding.waits(), by.clone());
                }
            }
        }
    }
    let forms = passage.parts();
    // A program that reads a table or a grammar puts a comment with its section above what it makes of it: where the section has more of them than there are such comments, nobody can say which one it has. All the same it has read them from the text, and not somebody.
    let constructs =
        places.iter().filter(|(paragraph, _)| passage.construct(*paragraph).is_some()).count().max(1);
    let of_programs = of_section.iter().filter(|at| is_generated(at)).count();
    let is_sentence = |(form, says): &&(Form, &str)| *form == Form::Prose && !is_only_a_number(says);
    let is_alone = forms.iter().filter(is_sentence).count() == 1;
    let of_part = |(i, (paragraph, _)): (usize, &(usize, _))| {
        let construct = passage.construct(*paragraph);
        let open = bound[i].iter().filter(|(_, by)| by.is_empty()).map(|(waits, _)| *waits);
        let mut waits: BTreeSet<&'static str> = open.collect();
        let is_prose = forms[i].0 == Form::Prose;
        let kind = match (construct, unit.kind) {
            (_, Kind::Data) => Kind::Data,
            (Some((kind, _)), _) => kind,
            _ if !bound[i].is_empty() => Kind::Requirement,
            _ => Kind::Prose,
        };
        // A sentence that binds is accounted for by who quotes or names it, any other by who quotes all of it, and what nobody can quote by who
        // cites the section.
        let is_quoted = is_cited && !quoted[i].is_empty() && says.has_words;
        let is_done = match kind {
            _ if is_prose && kind != Kind::Data => !bound[i].is_empty() || is_quoted,
            _ => is_cited,
        };
        if !is_done {
            waits.insert(match construct {
                _ if kind == Kind::Data => EXAMPLES,
                Some((_, waits)) => waits,
                None => PROSE,
            });
        }
        let mut by: BTreeSet<&str> = bound[i].iter().flat_map(|(_, by)| by).copied().collect();
        match kind {
            _ if is_prose && kind != Kind::Data => {
                if bound[i].is_empty() {
                    by.extend(quoted[i].iter().flatten());
                }
            }
            // What a program has made of all of them is read with the program.
            _ if of_programs >= constructs => {}
            _ => by.extend(&of_section),
        }
        if !waits.is_empty() {
            by.clear();
        }
        // An example is held by the test that runs it.
        let is_all = match kind {
            Kind::Data => true,
            _ if is_prose => is_alone,
            _ => constructs == 1 || is_one_thing(&unit.unit),
        };
        // What the text's own program has is read with that program.
        if said.read.contains(&(i + 1)) {
            waits.clear();
            by.clear();
        }
        let is_of_all = !is_prose && !is_all && of_programs == 0 && !by.is_empty();
        Part { kind, waits, by, is_all, is_of_all }
    };
    places.iter().enumerate().map(of_part).collect()
}

/// Whether a comment is one that a program has written with the Lean below it.
fn is_generated(at: &str) -> bool {
    at.contains("/Gen/")
}

fn read_modules(lean: &mut Declarations, folder: &Path) -> Result<()> {
    for path in entries(folder)? {
        if asked::known::is_dir(&path) {
            read_modules(lean, &path)?;
        } else if path.extension().is_some_and(|extension| extension == "lean") {
            let is_generated = is_generated(&path.display().to_string());
            let text = text(&path)?;
            if is_generated { lean.add_generated(&text) } else { lean.add(&text) }
        }
    }
    Ok(())
}

/// A text by its name and version.
type Of<'a> = (&'a str, &'a str);

/// The marks of a text as they are in the repository, and what is wrong with their file.
fn there<'a>(root: &'a Path, tree: &Tree, (text, version): Of) -> Result<(Marked<'a>, Vec<String>)> {
    let Some(directory) = tree.directory_of_marks(text, version) else {
        return Ok((Marked::new(root, Markings::new(), Readings::default())?, vec![]));
    };
    let file = directory.join(FILE);
    let (found, wrong) = parse(&if asked::is_file(&file) { asked::read(&file)? } else { String::new() });
    let markings = found.into_iter().map(|(_, name, marking)| (name, marking)).collect();
    Ok((Marked::new(root, markings, Readings::at(directory)?)?, wrong))
}

/// What the reader of a text knows of it by itself, where two libraries have the text: marks and comments say nothing of that, and who has read it stands beside who has read the marks of the rest.
#[derive(Clone, Debug, Default)]
pub struct Own {
    /// The names of these parts, with `_` for each space.
    pub parts: BTreeSet<String>,
    /// What only quotations account for among them.
    pub accounted: Vec<Accounted>,
}

impl Own {
    fn has(&self, asked: &str) -> bool {
        self.parts.iter().any(|name| Name::parse(name).is_in(asked))
    }
}

/// Make a unit of each part of a text; and say what is wrong with its file of marks, where it has one.
pub fn apply(root: &Path, tree: &Tree, of: Of, all: &mut [Counted]) -> Result<Vec<String>> {
    let (parts, wrong) = parts_of(root, tree, of, all, &Own::default())?;
    put(all, parts);
    Ok(wrong)
}

/// The units of the parts of texts, each with the place of what they are made of among all that is counted.
pub type Parts = Vec<(usize, Vec<Said>)>;

/// The parts of a text, and what is wrong with its file of marks. Of the other texts it asks nothing, so that several can be taken apart beside each other. `own` is what is not among these units, for the
/// reader of the text knows it by itself: a mark there would say nothing.
pub fn parts_of(
    root: &Path,
    tree: &Tree,
    of: Of,
    all: &[Counted],
    own: &Own,
) -> Result<(Parts, Vec<String>)> {
    let (marked, mut wrong) = there(root, tree, of)?;
    let says = Says::of(of.0, all, tree);
    let (numbers, of_marks) = marked.numbers(&says);
    wrong.extend(of_marks);
    // A reading of what neither a mark nor a comment accounts for any more says nothing, and goes when somebody signs the next one.
    let is_gone = |name: &&str| !own.parts.contains(*name) && says.words(&Name::parse(name)).is_err();
    let gone = marked.readings.names().filter(is_gone);
    wrong.extend(gone.map(|name| format!("{READINGS} has {name}, which is not in the text")));
    let parts = |own: &Counted| -> Vec<Said> {
        own.units.iter().flat_map(|said| marked.parts(&says, &own.cited, said, &numbers)).collect()
    };
    let own = all.iter().enumerate().filter(|(_, own)| own.text == of.0);
    Ok((own.map(|(i, own)| (i, parts(own))).collect(), wrong))
}

/// Have what is counted be made of these parts.
pub fn put(all: &mut [Counted], parts: Parts) {
    for (i, units) in parts {
        all[i].units = units;
    }
}

/// The file of the marks of a text, with those of a file that somebody has written: each takes the place of the one that is there, and `-` takes
/// it away. The words can be missing there; what is there has to be right. An error has every line that is wrong, and then nothing is taken.
pub fn with(root: &Path, tree: &Tree, of: Of, all: &[Counted], given: &str) -> Result<String> {
    let (marked, _) = there(root, tree, of)?;
    let says = Says::of(of.0, all, tree);
    let (found, mut wrong) = parse(given);
    let mut markings = marked.markings;
    let mut lines = BTreeMap::new();
    for (at, name, Marking { mark, words }) in found {
        let own = match says.words(&name) {
            Ok(own) => own,
            Err(why) => {
                wrong.push(format!("line {at}: {}: {why:#}", name.show()));
                continue;
            }
        };
        if mark == NONE {
            markings.remove(&name);
            continue;
        }
        let words = words.or_else(|| (says.has_words && !own.is_empty()).then(|| beginning(&own)));
        lines.insert(name.clone(), at);
        markings.insert(name, Marking { mark, words });
    }
    let marked = Marked::new(root, markings, marked.readings)?;
    let mut out = HEAD_OF_MARKS.to_string();
    for (name, Marking { mark, .. }) in in_order(&says, all, &marked.markings) {
        if let Err(why) = marked.number(&says, name) {
            let at = lines.get(name).map_or("in the file before".to_string(), |at| format!("line {at}"));
            wrong.push(format!("{at}: {}: {why:#}", name.show()));
        }
        let _ = writeln!(out, "{} {mark}", name.show());
        let words = says.words(name).unwrap_or_default();
        if says.has_words && !words.is_empty() {
            let _ = writeln!(out, "  {}", beginning(&words));
        }
    }
    ensure!(
        wrong.is_empty(),
        "{} lines are wrong, and nothing was taken:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
    Ok(out)
}

/// The file of the readings of a text without those of what no mark and no comment accounts for any more: when a mark goes away, who has read it has read nothing that is left. Nothing when the
/// text has no such file.
pub fn readings_of_marks(root: &Path, tree: &Tree, of: Of, all: &[Counted], own: &Own) -> Result<String> {
    let has_some = tree.directory_of_marks(of.0, of.1).is_some_and(|own| asked::is_file(own.join(READINGS)));
    if !has_some {
        return Ok(String::new());
    }
    let (mut marked, _) = there(root, tree, of)?;
    let says = Says::of(of.0, all, tree);
    let mut names = marked.accounts(&says, all, &marked.numbers(&says).0);
    names.extend(own.accounted.iter().map(|one| one.name.clone()));
    marked.readings.keep(&names);
    Ok(marked.readings.show(HEAD_OF_READINGS))
}

/// What a reader is asked of the marks and comments of one text, with what it knows by itself of it: `list`, `marks <file>`, `readings`, `sign <lane> [<unit> …] [--but <unit> …]` and
/// `show [<unit> …]`, as `units::run` has them.
pub fn answer(
    root: &Path,
    tree: &Tree,
    of: Of,
    all: &[Counted],
    own: &Own,
    asked: &[&str],
) -> Result<String> {
    match asked {
        ["list"] => list(root, tree, of, all),
        ["marks", file] => with(root, tree, of, all, &text(Path::new(file))?),
        ["readings"] => readings_of_marks(root, tree, of, all, own),
        ["sign", lane, names @ ..] => sign(root, tree, of, (all, own), lane, &Signed::of(names)?),
        ["show", names @ ..] => {
            let shown = Shown::of(root, tree, of, all)?;
            let ours: Vec<&str> = names.iter().copied().filter(|name| own.has(name)).collect();
            // A name that nobody has is one for `Shown` to refuse.
            let theirs: Vec<&str> =
                names.iter().copied().filter(|name| shown.has(name) || !ours.contains(name)).collect();
            let mut out = String::new();
            if names.is_empty() || !theirs.is_empty() {
                out += &shown.show(&theirs)?;
            }
            if names.is_empty() || !ours.is_empty() {
                let readings = shown.marked.readings.clone();
                out += &tree.beside.answer(readings, &own.accounted, &[&["show"], &ours[..]].concat())?;
            }
            Ok(out)
        }
        _ => bail!(
            "of a text one can ask `list <text>`, `marks <text> <file>`, `readings <text>`, `sign <text> <lane> [<unit> …] [--but <unit> …]` and `show <text> [<unit> …]`"
        ),
    }
}

/// The marks in the order of the text; those of units that it has not come last.
fn in_order<'a>(says: &Says, all: &[Counted], markings: &'a Markings) -> Vec<(&'a Name, &'a Marking)> {
    let units = all.iter().filter(|own| own.text == says.text).flat_map(|own| &own.units);
    let places: BTreeMap<String, usize> =
        units.enumerate().map(|(i, said)| (said.unit.unit.replace(' ', "_"), i)).collect();
    let mut own: Vec<(&Name, &Marking)> = markings.iter().collect();
    own.sort_by_key(|(name, _)| (places.get(&name.unit).copied().unwrap_or(usize::MAX), name.part));
    own
}

/// The file of the readings of a text when a lane has read these marks: those that wait for a second reader of the units and parts that are named,
/// or all where none is. A name of a unit means its parts and what is below it.
fn sign(
    root: &Path,
    tree: &Tree,
    of: Of,
    (all, own): (&[Counted], &Own),
    lane: &str,
    signed: &Signed,
) -> Result<String> {
    let (mut marked, wrong) = there(root, tree, of)?;
    let says = Says::of(of.0, all, tree);
    let (numbers, of_marks) = marked.numbers(&says);
    let wrong: Vec<String> = wrong.into_iter().chain(of_marks).collect();
    ensure!(wrong.is_empty(), "nobody can read marks that are wrong:\n{}", wrong.join("\n"));
    let mut waits = marked.waiting(&says, all, &numbers)?;
    let unread = tree.beside.unread(&marked.readings, &own.accounted)?;
    waits.extend(unread.into_iter().map(|(one, number)| (Name::parse(&one.name), number)));
    for asked in &signed.names {
        let is_there = waits.iter().any(|(name, _)| name.is_in(asked));
        ensure!(is_there, "nothing of `{asked}` waits for a second reader");
    }
    let is_asked =
        |name: &Name| signed.names.is_empty() || signed.names.iter().any(|asked| name.is_in(asked));
    let waits = waits.iter().filter(|(name, _)| is_asked(name));
    let waiting: Vec<Waiting> = waits.map(|(name, number)| (name.show(), (name.show(), *number))).collect();
    let (readings, _) = signed.of_waiting(&waiting, |name, asked| Name::parse(name).is_in(asked))?;
    let mut there = marked.accounts(&says, all, &numbers);
    there.extend(own.accounted.iter().map(|one| one.name.clone()));
    marked.readings.sign(readings, lane);
    marked.readings.keep(&there);
    Ok(marked.readings.show(HEAD_OF_READINGS))
}

/// Every sentence of a text in a line of its own, with a TAB between its name, its kind, what it waits for, its mark and its words: for who marks many at once
/// (`cargo xtask mark`). What is left out has why in brackets, and what has no mark a `-`.
pub fn list(root: &Path, tree: &Tree, of: Of, all: &[Counted]) -> Result<String> {
    let (marked, _) = there(root, tree, of)?;
    let says = Says::of(of.0, all, tree);
    let (numbers, _) = marked.numbers(&says);
    let mut out = String::new();
    for own in all.iter().filter(|own| own.text == of.0) {
        for said in &own.units {
            let (whole, words) = (Name::of(&said.unit.unit, None), said.passage.parts());
            for part in marked.parts(&says, &own.cited, said, &numbers) {
                let Unit { unit, kind, waits, excluded, .. } = part.unit;
                // Its place is what its name ends with, and not that in this list: the number of an item has a place too, and is no sentence.
                let place = unit.strip_prefix(said.unit.unit.as_str());
                let place: Option<usize> = place.and_then(|rest| rest.strip_prefix('/')?.parse().ok());
                let name = Name::of(&said.unit.unit, place);
                let marking = marked.markings.get(&name).or_else(|| marked.markings.get(&whole));
                let state = excluded.map_or_else(|| waits.join("; "), |why| format!("({why})"));
                let says = place.and_then(|place| words.get(place - 1)).map_or("", |(_, words)| words);
                let _ = writeln!(
                    out,
                    "{}\t{}\t{state}\t{}\t{}",
                    name.show(),
                    serde_json::to_value(kind)?.as_str().context("a kind is a word")?,
                    marking.map_or("-", |marking| marking.mark.as_str()),
                    on_a_line(says)
                );
            }
        }
    }
    Ok(out)
}

/// A text for who holds the repository to it, on a screen and never in a file: what it says beside what accounts for it.
pub struct Shown<'a> {
    marked: Marked<'a>,
    says: Says<'a>,
    all: &'a [Counted],
}

impl<'a> Shown<'a> {
    pub fn of(root: &'a Path, tree: &'a Tree, of: Of<'a>, all: &'a [Counted]) -> Result<Shown<'a>> {
        Ok(Shown { marked: there(root, tree, of)?.0, says: Says::of(of.0, all, tree), all })
    }

    /// Whether there is something with this name, or below it.
    fn has(&self, asked: &str) -> bool {
        self.says.units.iter().any(|(unit, (_, said))| {
            let count = said.passage.parts().len();
            Name::of(unit, None).is_in(asked)
                || (1..=count).any(|part| Name::of(unit, Some(part)).is_in(asked))
        })
    }

    /// The rules that each part says, by their numbers, of a text whose words may not be here: by these a comment names them.
    fn rules_of_parts(&self, passage: &Passage) -> Vec<Vec<usize>> {
        if self.says.has_words {
            return Vec::new();
        }
        let placed = passage.places_of_rules();
        let of = |place: &Range<usize>| {
            let own = placed.iter().filter(|(own, _)| place.contains(&own.start));
            own.flat_map(|(_, rules)| rules).copied().collect()
        };
        passage.places_of_parts().iter().map(|(_, place)| of(place)).collect()
    }

    /// The units and parts that are named, with what is below them; without a name, those that wait for a second agent. What several marks name of the Lean stands under the first of them, and so does
    /// what is beside comments.
    pub fn show(&self, names: &[&str]) -> Result<String> {
        let text = self.says.text;
        let marked = &self.marked;
        let (numbers, _) = marked.numbers(&self.says);
        let unread: BTreeSet<Name> = match names {
            [] => marked.waiting(&self.says, self.all, &numbers)?.into_iter().map(|(name, _)| name).collect(),
            _ => BTreeSet::new(),
        };
        let is_asked = |name: &Name| match names {
            [] => unread.contains(name),
            _ => names.iter().any(|asked| name.is_in(asked)),
        };
        let (mut out, mut has_shown, mut beside) = (String::new(), BTreeSet::new(), BTreeSet::new());
        for own in self.all.iter().filter(|own| own.text == text) {
            for said in &own.units {
                let whole = Name::of(&said.unit.unit, None);
                let parts = said.passage.parts();
                let part = |i: usize| Name::of(&said.unit.unit, Some(i + 1));
                if !(is_asked(&whole) || (0..parts.len()).any(|i| is_asked(&part(i)))) {
                    continue;
                }
                let _ = writeln!(out, "{text}, {}", said.unit.unit);
                let states = marked.parts(&self.says, &own.cited, said, &numbers);
                let accounted: BTreeMap<Name, BTreeSet<&str>> =
                    marked.accounted(&self.says, &own.cited, said, &numbers).into_iter().collect();
                let rules = self.rules_of_parts(&said.passage);
                let state = |i: usize| {
                    let name = format!("{}/{}", said.unit.unit, i + 1);
                    // The number of an item has none, though it has a place.
                    let Some(Unit { waits, excluded, .. }) =
                        states.iter().map(|own| &own.unit).find(|own| own.unit == name)
                    else {
                        return "the number of an item".to_string();
                    };
                    let state = excluded.clone().unwrap_or_else(|| match &waits[..] {
                        [] => "done".to_string(),
                        waits => format!("waits for {}", waits.join(", ")),
                    });
                    rules.get(i).filter(|rules| !rules.is_empty()).map_or(state.clone(), |rules| {
                        format!(
                            "{}, {state}",
                            rules.iter().map(|rule| format!("rule {rule}")).collect::<Vec<_>>().join(", ")
                        )
                    })
                };
                let mut mark = |name: &Name| -> Result<String> {
                    let Some(Marking { mark, .. }) = marked.markings.get(name) else {
                        let by = accounted.get(name).into_iter().flatten().copied();
                        return self.says.tree.beside.show(by, "      ", &mut beside);
                    };
                    let mut out = format!("      = {mark}\n");
                    for (name, said) in marked.lean_of(&self.says, name, mark).unwrap_or_default() {
                        if has_shown.insert(name) {
                            said.lines().for_each(|line| out += &format!("      | {line}\n"));
                        }
                    }
                    Ok(out)
                };
                out += &mark(&whole)?;
                let is_whole = is_asked(&whole);
                for (i, (_, words)) in
                    parts.iter().enumerate().filter(|(i, _)| is_whole || is_asked(&part(*i)))
                {
                    let _ = writeln!(out, "  /{} ({}) {words}", i + 1, state(i));
                    out += &mark(&part(i))?;
                }
                out.push('\n');
            }
        }
        for asked in names {
            ensure!(self.has(asked), "{text} has no unit `{asked}`");
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Counted;
    use crate::sentences::Passage;
    use std::path::PathBuf;

    /// A repository with a text, in a directory of its own.
    struct Project(PathBuf);

    impl Project {
        fn new(name: &str) -> Project {
            let own =
                Project(std::env::temp_dir().join(format!("units-marked-{name}-{}", std::process::id())));
            own.write("lean/Box/Lid.lean", "namespace Box\n/-- Blue. -/\ndef lid := 1\nend Box\n");
            own.write("docs/open-points.md", "# Points\n\n- How long: RFC 9000 §4 does not say.\n");
            own.write("docs/spec-issues/keys.md", "# Keys\n");
            own.write("external.toml", "[rfc9001]\ntitle = \"x\"\n");
            own
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.0.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }

        fn tree(&self) -> Tree {
            Tree::read(&self.0).unwrap()
        }

        /// What these marks make of the text: each unit with its state.
        fn units(&self, marks: &str) -> (Vec<String>, Vec<String>) {
            self.write("spec-data/rfc9000/1/marks.txt", marks);
            let (tree, mut all) = (self.tree(), text());
            let wrong = apply(&self.0, &tree, ("rfc9000", "1"), &mut all).unwrap();
            let show = |Unit { unit, waits, excluded, .. }: Unit| match (excluded, &waits[..]) {
                (Some(why), _) => format!("{unit} ({why})"),
                (None, []) => format!("{unit} done"),
                (None, waits) => format!("{unit} {}", waits.join(" & ")),
            };
            (all.remove(0).units.into_iter().map(|said| show(said.unit)).collect(), wrong)
        }

        fn take(&self, given: &str) -> Result<String> {
            with(&self.0, &self.tree(), ("rfc9000", "1"), &text(), given)
        }

        fn sign(&self, words: &[&str]) -> Result<()> {
            let signed = Signed::of(words)?;
            let file =
                sign(&self.0, &self.tree(), ("rfc9000", "1"), (&text(), &Own::default()), "net", &signed)?;
            self.write("spec-data/rfc9000/1/readings.txt", &file);
            Ok(())
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A text of two sections, the first with a table, and with a correction.
    fn text() -> Vec<Counted> {
        let said = |name: &str, paragraphs: &[(&str, Form)]| {
            let mut passage = Passage::default();
            for (says, form) in paragraphs {
                passage.push(says, *form);
                if *form == Form::Notation {
                    passage.is_of(Kind::Table, "a table");
                }
            }
            let waits = vec!["a sentence that says what must be".to_string()];
            let unit = Unit { text: "rfc9000".into(), unit: name.into(), waits, ..Unit::default() };
            Said { section: name.into(), unit, passage, ..Said::default() }
        };
        let own = ("A box is a thing. Its lid MUST be blue. It is so.", Form::Prose);
        let units = vec![
            said("3", &[own, ("Name  Bits", Form::Notation)]),
            said("4", &[("How long is open.", Form::Prose)]),
            said("erratum 7", &[]),
        ];
        vec![Counted { text: "rfc9000".into(), cited: "rfc9000".into(), file: "a.txt".into(), units }]
    }

    const MARKS: &str = "3/1 reader\n  A box is a\n3/2 Box.lid\n  Its lid MUST be blue.\n4 choice\n  How long\nerratum_7 issue keys\n";

    /// spec 004 FR25: a text counts by its sentences. One is done by its mark or by that of its section when a second agent has read
    /// it, and is left out when it needs nothing; the others wait as they did.
    #[test]
    fn sentences_are_units() {
        let project = Project::new("units");
        let must = "a sentence that says what must be";
        let open = [
            format!("3/1 {PROSE}"),
            format!("3/2 {must}"),
            format!("3/3 {PROSE}"),
            "3/4 a table".into(),
            format!("4/1 {PROSE}"),
            format!("erratum 7 {must}"),
        ];
        assert_eq!(project.units("# nothing yet\n"), (open.to_vec(), vec![]));
        let mut once = open.clone();
        for (i, name) in [(0, "3/1"), (1, "3/2"), (4, "4/1"), (5, "erratum 7")] {
            once[i] = format!("{name} {}", if i == 0 { SECOND_OF_NOTHING } else { MARKED });
        }
        assert_eq!(project.units(MARKS), (once.to_vec(), vec![]));
        project.sign(&["3", "4", "--but", "3/2"]).unwrap();
        let reader = nothing(&[Mark::Reader]).unwrap();
        let read = |but: usize| {
            let mut read = once.clone();
            for (i, now) in [
                (0, format!("3/1 ({reader})")),
                (1, "3/2 done".into()),
                (4, "4/1 done".into()),
                (5, "erratum 7 done".into()),
            ] {
                if i != but {
                    read[i] = now;
                }
            }
            (read.to_vec(), vec![])
        };
        let mut but = read(1);
        but.0[5] = once[5].clone();
        assert_eq!(project.units(MARKS), but);
        assert!(project.sign(&["3/1"]).is_err() && project.sign(&["--but", "4"]).is_err());
        project.sign(&[]).unwrap();
        assert_eq!(project.units(MARKS), read(9));
        // The Lean is another one, or the words are.
        // Somebody had held it against the sentence, so it stays written and waits for the same again.
        project.write("lean/Box/Lid.lean", "namespace Box\n/-- Blue. -/\ndef lid := 2\nend Box\n");
        let mut again = read(1);
        again.0[1] = format!("3/2 {SECOND}");
        assert_eq!(project.units(MARKS), again);
        let (_, wrong) = project.units(&MARKS.replace("A box is a", "A box was a"));
        assert_eq!(wrong, ["the mark of 3/1: it has other words: A box is a thing."]);
    }

    /// The units of the text that wait for this, or for nothing, while a module has this comment in front of `key`.
    fn with_comment(project: &Project, comment: &str, waits: &[&str]) -> String {
        project.write("lean/Box/Key.lean", &format!("/-- {comment} -/\ndef key := 1\n"));
        waiting_for(project, waits)
    }

    fn waiting_for(project: &Project, waits: &[&str]) -> String {
        let (tree, mut all) = (project.tree(), cited(project));
        apply(&project.0, &tree, ("rfc9000", "1"), &mut all).unwrap();
        let own = all.remove(0).units.into_iter().map(|said| said.unit);
        let own = own.filter(|unit| unit.waits == waits && unit.excluded.is_none());
        own.map(|unit| unit.unit).collect::<Vec<_>>().join(" ")
    }

    /// The text with where the comments of the project cite its first section, as a reader has it.
    fn cited(project: &Project) -> Vec<Counted> {
        let mut all = text();
        let tree = project.tree();
        all[0].units[0].by = tree.places_of("rfc9000", "3").into_iter().map(str::to_string).collect();
        all
    }

    /// spec 004 FR25: what a library quotes, or cites where nobody can quote it, is written without a mark; and a section that is only cited is not. A text counts so
    /// without a file of marks too.
    #[test]
    fn sentences_are_done_by_comments_too() {
        let project = Project::new("comments");
        let written = |comment: &str| with_comment(&project, comment, &[SECOND]);
        for file in [None, Some("# none\n")] {
            if let Some(file) = file {
                project.write("spec-data/rfc9000/1/marks.txt", file);
            }
            assert_eq!(written("RFC 9000, 3: the bits."), "3/4");
            assert_eq!(written("RFC 9000, 3: \"Its lid MUST be blue.\""), "3/2 3/4");
            assert_eq!(written("RFC 9000, 3: \"A box is a thing.\""), "3/1 3/4");
            assert_eq!(written("RFC 9000, 4: \"Its lid MUST be blue.\""), "");
        }
        // A mark that nobody has signed waits for its reader, whatever a comment quotes; with the signature the sentence is done.
        let quoted = "RFC 9000, 3: \"Its lid MUST be blue.\"";
        project.write("spec-data/rfc9000/1/marks.txt", "3/2 Box.lid\n  Its lid MUST be blue.\n");
        assert_eq!((written(quoted), waiting_for(&project, &[])), ("3/2 3/4".to_string(), String::new()));
        project.sign(&["3/2"]).unwrap();
        assert_eq!((written(quoted), waiting_for(&project, &[])), ("3/4".to_string(), "3/2".to_string()));
    }

    /// spec 004 FR25, spec 006 DEC-26: a comment that cites a section is about its table, where it has one. Of several it says nothing of each: they are open until somebody holds the Lean to them by their numbers, or has read them. (961 figures, formulas and pieces of C of GLSL ES counted as written by
    /// comments that cite their sections, and nobody had looked at one of them.)
    #[test]
    fn a_section_is_none_of_its_tables() {
        let project = Project::new("tables");
        let waits = |project: &Project, what: &str| -> String {
            let (tree, mut all) = (project.tree(), text());
            all[0].units.truncate(1);
            let passage = &mut all[0].units[0].passage;
            passage.push("Code  Meaning", Form::Notation);
            passage.is_of(Kind::Table, "a table");
            all[0].units[0].by = tree.places_of("rfc9000", "3").into_iter().map(str::to_string).collect();
            apply(&project.0, &tree, ("rfc9000", "1"), &mut all).unwrap();
            let own = all.remove(0).units.into_iter().map(|said| said.unit);
            own.filter(|unit| unit.waits == [what]).map(|unit| unit.unit).collect::<Vec<_>>().join(" ")
        };
        let key =
            |comment: &str| project.write("lean/Box/Key.lean", &format!("/-- {comment} -/\ndef key := 1\n"));
        key("RFC 9000, 3: the bits and the codes.");
        assert_eq!((waits(&project, MARKED), waits(&project, SECOND)), ("3/4 3/5".into(), String::new()));
        // A program that has made something of them has read them from the text.
        project.write("lean/Box/Gen/Bits.lean", "/-- (RFC 9000, 3) -/\ndef bits := 1\n");
        assert_eq!((waits(&project, MARKED), waits(&project, SECOND)), (String::new(), "3/4 3/5".into()));
        project.write("lean/Box/Gen/Bits.lean", "def bits := 1\n");
        // A mark with its number beside the Lean holds the one that it is about.
        project.write(
            "spec-data/rfc9000/1/marks.txt",
            "3/4 Box.key\n  Name Bits\n3/5 Box.lid\n  Code Meaning\n",
        );
        project.write(
            "lean/Box/Key.lean",
            "namespace Box\n/-- The bits (RFC 9000, 3). [RFC 9000: 3/4] -/\ndef key := 1\nend Box\n",
        );
        assert_eq!((waits(&project, MARKED), waits(&project, SECOND)), ("3/5".into(), "3/4".into()));
    }

    /// spec 006 FR15, spec 004 FR25: a comment that quotes a sentence, or cites what nobody can quote, says no more than a mark that the Lean beside it does that: a second agent reads the two, and reads
    /// them again when one of them is another one. What a program has made of a table is read with the program.
    #[test]
    fn what_comments_account_for_is_read_too() {
        let project = Project::new("beside");
        let quoted = "RFC 9000, 3: \"Its lid MUST be blue.\"";
        let both = |project: &Project| (waiting_for(project, &[SECOND]), waiting_for(project, &[]));
        let texts = |waits: &str, done: &str| (waits.to_string(), done.to_string());
        assert_eq!(with_comment(&project, quoted, &[SECOND]), "3/2 3/4");
        let sign = |names: &[&str]| {
            let (tree, all) = (project.tree(), cited(&project));
            let all = (&all[..], &Own::default());
            let file = super::sign(&project.0, &tree, ("rfc9000", "1"), all, "raster", &Signed::of(names)?)?;
            project.write("spec-data/rfc9000/1/readings.txt", &file);
            anyhow::Ok(file)
        };
        // There is no file of marks, and the readings are kept all the same.
        let file = sign(&["3/2"]).unwrap();
        assert!(file.lines().any(|line| line.starts_with("3/2 ") && line.ends_with(" raster")), "{file}");
        assert_eq!(both(&project), texts("3/4", "3/2"));
        assert!(sign(&["3/2"]).is_err() && sign(&["3/1"]).is_err());
        sign(&["3"]).unwrap();
        assert_eq!(both(&project), texts("", "3/2 3/4"));
        // Another module is no matter, and the Lean below the comment is.
        project.write("lean/Box/Lid.lean", "def lid := 2\n");
        assert_eq!(both(&project), texts("", "3/2 3/4"));
        project.write("lean/Box/Key.lean", &format!("/-- {quoted} -/\ndef key := 2\n"));
        assert_eq!(both(&project), texts("3/2 3/4", ""));
        sign(&[]).unwrap();
        // Another place that quotes it has Lean of its own, which nobody has read.
        project.write("lean/Box/Lid.lean", &format!("/-- {quoted} -/\ndef lid := 2\n"));
        assert_eq!(both(&project), texts("3/2 3/4", ""));
        // What nobody accounts for any more has a reading that nothing is wrong with, and that goes with the next one.
        project.write("lean/Box/Lid.lean", "def lid := 2\n");
        project.write("lean/Box/Key.lean", "/-- RFC 9000, 3 -/\ndef key := 2\n");
        let wrong = {
            let (tree, mut all) = (project.tree(), cited(&project));
            apply(&project.0, &tree, ("rfc9000", "1"), &mut all).unwrap()
        };
        assert_eq!((both(&project), wrong), (texts("3/4", ""), vec![]));
        assert!(!sign(&[]).unwrap().contains("3/2 "));
        // The table that a program wrote needs no other reader.
        project.write("lean/Box/Key.lean", "def key := 2\n");
        project.write("lean/Box/Gen/Bits.lean", "/-- RFC 9000, 3 -/\ndef bits := 2\n");
        project.write("spec-data/rfc9000/1/readings.txt", "");
        assert_eq!(both(&project), texts("", "3/4"));
    }

    /// spec 004 FR25, spec 006 FR15: marks are taken by the hundred, all or none, and an error has every line that is wrong.
    #[test]
    fn marks_are_taken_together() {
        let project = Project::new("taken");
        let file = project.take(MARKS).unwrap();
        let lines: Vec<&str> = file.lines().filter(|line| !line.starts_with('#')).collect();
        let own = "3/1 reader|  A box is a thing.|3/2 Box.lid|  Its lid MUST be blue.|4 choice|  How long is open.|erratum_7 issue keys";
        assert_eq!(lines.join("|"), own);
        project.write("spec-data/rfc9000/1/marks.txt", &file);
        // One that is there gets another mark or none, and the others stay.
        let file = project.take("4 -\n3/1 out it says how standards are to be written\n").unwrap();
        assert!(
            !file.contains("How long") && file.contains("3/1 out it says") && file.contains("3/2 Box.lid")
        );
        let wrong = "3/1\n3/9 reader\n5 reader\n3/2 Box.lad\n3/3 choice\n4 text rfc9002#1\n4 reader\nerratum_7 issue locks\n3/4 steps\n3/4 out so\n";
        let error = project.take(wrong).unwrap_err().to_string();
        let expected = [
            "9 lines are wrong, and nothing was taken:",
            "line 1: no mark: `3/1`",
            "line 7: 4 has two marks",
            "line 10: 3/4 has two marks",
            "line 2: 3/9: the unit has 4 parts",
            "line 3: 5: there is no such unit",
            "line 4: 3/2: no `Box.lad` in a library",
            "line 5: 3/3: docs/open-points.md does not name it",
            "line 10: 3/4: no reason to leave something out: `so`",
            "line 8: erratum_7: no page locks in docs/spec-issues/",
        ];
        assert_eq!(error.lines().collect::<BTreeSet<_>>(), expected.into());
        let error = project.take("3/1 text rfc9002#1\n").unwrap_err().to_string();
        assert!(error.contains("external.toml has no text [rfc9002]"), "{error}");
        assert!(project.take("3/1 text rfc9001#1\n").is_ok());
    }

    /// spec 004 FR25, spec 006 FR15: a mark that goes away takes its signature with it, and those of the others stay.
    #[test]
    fn a_reading_goes_with_its_mark() {
        let project = Project::new("gone");
        project.write("spec-data/rfc9000/1/marks.txt", MARKS);
        let readings = || {
            let own = Own::default();
            readings_of_marks(&project.0, &project.tree(), ("rfc9000", "1"), &text(), &own)
                .expect("it is read")
        };
        assert_eq!(readings(), "");
        project.sign(&["3"]).unwrap();
        let before = readings();
        let names = |file: &str| {
            let own = file.lines().filter(|line| !line.starts_with('#'));
            own.map(|line| line.split(' ').next().unwrap_or_default().to_string()).collect::<Vec<_>>()
        };
        assert_eq!(names(&before), ["3/1", "3/2"]);
        let file = project.take("3/1 -\n").unwrap();
        assert_eq!(project.units(&file).1, [""; 0]);
        project.write("spec-data/rfc9000/1/readings.txt", &readings());
        assert_eq!((names(&readings()), project.units(&file).1), (vec!["3/2".to_string()], vec![]));
        // What the text has not is told: a name there is a slip, or the text is another one.
        project.write("spec-data/rfc9000/1/readings.txt", "3/9 0123456789abcdef raster\n");
        assert_eq!(project.units(&file).1, ["readings.txt has 3/9, which is not in the text"]);
    }

    /// spec 003 FR14, spec 004 FR25: no words stand under the marks of a text whose words may not be here.
    #[test]
    fn marks_have_no_words_of_some_texts() {
        let project = Project::new("words");
        project.write("spec-data/rfc9000/1/rules.txt", "3\tall\t5\t0\n");
        let file = project.take(MARKS).unwrap_err().to_string();
        assert!(file.contains("line 1: 3/1: the words of rfc9000 may not be here"), "{file}");
        let without: String =
            MARKS.lines().filter(|line| !line.starts_with("  ")).map(|line| format!("{line}\n")).collect();
        let file = project.take(&without).unwrap();
        assert!(
            !file.contains("box") && !file.contains("blue") && file.contains("\n3/2 Box.lid\n4 choice\n")
        );
        assert_eq!(project.units(&file).1, [""; 0]);
    }

    /// spec 006 FR15: who marks many sentences at once gets each with what accounts for it, also of a text that nobody has marked yet.
    #[test]
    fn sentences_are_listed_with_their_marks() {
        let project = Project::new("listed");
        let list_of = |all: &[Counted]| {
            let tree = project.tree();
            super::list(&project.0, &tree, ("rfc9000", "1"), all).unwrap()
        };
        let list = || list_of(&text());
        let must = "a sentence that says what must be";
        let open = [
            format!("3/1\tprose\t{PROSE}\t-\tA box is a thing."),
            format!("3/2\trequirement\t{must}\t-\tIts lid MUST be blue."),
            format!("3/3\tprose\t{PROSE}\t-\tIt is so."),
            "3/4\ttable\ta table\t-\tName Bits".into(),
            format!("4/1\tprose\t{PROSE}\t-\tHow long is open."),
            format!("erratum_7\tdefinition\t{must}\t-\t"),
        ];
        assert_eq!(list().lines().collect::<Vec<_>>(), open);
        project.write("spec-data/rfc9000/1/marks.txt", MARKS);
        project.sign(&["3"]).unwrap();
        let mut marked = open;
        let reader = nothing(&[Mark::Reader]).unwrap();
        for (i, line) in [
            (0, format!("3/1\tprose\t({reader})\treader\tA box is a thing.")),
            (1, "3/2\trequirement\t\tBox.lid\tIts lid MUST be blue.".into()),
            (4, format!("4/1\tprose\t{MARKED}\tchoice\tHow long is open.")),
            (5, format!("erratum_7\tdefinition\t{MARKED}\tissue keys\t")),
        ] {
            marked[i] = line;
        }
        assert_eq!(list().lines().collect::<Vec<_>>(), marked);

        // The number of an item has a place among the sentences, and stands in no line.
        let mut all = text();
        all[0].units.truncate(1);
        all[0].units[0].passage = Passage::default();
        all[0].units[0].passage.push("4. A box is a thing. It is so.", Form::Prose);
        project.write("spec-data/rfc9000/1/marks.txt", "3/3 reader\n  It is so.\n");
        let listed = list_of(&all);
        assert_eq!(
            listed.lines().collect::<Vec<_>>(),
            [
                format!("3/2\tprose\t{PROSE}\t-\tA box is a thing."),
                format!("3/3\tprose\t{SECOND_OF_NOTHING}\treader\tIt is so.")
            ]
        );
    }

    /// spec 004 FR25, spec 006 FR15: who reads sees each sentence with its mark and what that names of the Lean, once; also behind the number of an item, which has a place and is
    /// none.
    #[test]
    fn marks_are_shown_with_their_lean() {
        let project = Project::new("shown");
        project.write("spec-data/rfc9000/1/marks.txt", &MARKS.replace("3/1 reader", "3/1 Box.lid"));
        let show = |names: &[&str]| {
            let (tree, all) = (project.tree(), text());
            Shown::of(&project.0, &tree, ("rfc9000", "1"), &all).unwrap().show(names)
        };
        let shown = show(&["3/1", "3/2"]).unwrap();
        let expected = "rfc9000, 3\n  /1 (waits for somebody to hold the Lean against it) A box is a thing.\n      = Box.lid\n      | /-- Blue. -/\n      | def lid := 1\n  /2 (waits for \
                        somebody to hold the Lean against it) Its lid MUST be blue.\n      = Box.lid\n\n";
        assert_eq!(shown, expected);
        let unread = show(&[]).unwrap();
        assert!(unread.contains("rfc9000, 4\n      = choice\n") && !unread.contains("It is so."), "{unread}");
        assert!(show(&["3"]).unwrap().contains("/3 (waits for somebody to look at it) It is so."));
        assert!(show(&["5"]).is_err());
        // The number of an item has a place and no state, and those behind it have their own.
        let mut all = text();
        all[0].units[0].passage = Passage::default();
        all[0].units[0].passage.push("1. A box is a thing. 2. Its lid MUST be blue.", Form::Prose);
        project.write(
            "spec-data/rfc9000/1/marks.txt",
            "3/2 reader\n  A box is a\n3/4 Box.lid\n  Its lid MUST be blue.\n",
        );
        let tree = project.tree();
        let shown = Shown::of(&project.0, &tree, ("rfc9000", "1"), &all).unwrap().show(&["3"]).unwrap();
        assert!(
            shown.contains("/3 (the number of an item) 2.")
                && shown
                    .contains("/4 (waits for somebody to hold the Lean against it) Its lid MUST be blue."),
            "{shown}"
        );
    }
}
