//! `fonts-check coverage --input opentype=<directory>`: the units of the OpenType specification, a line of JSON for each (spec 004 FR25). What they are is read from its pages, and which are done from the
//! repository:
//!
//! - a structure, a table of numbers with a meaning or an example with its bytes, when its suite compares it and nothing of it differs;
//! - every sentence of a section and every one in the cells of a table, by its number there (`fonts_pages::parts`): `gvar#processing/3`, `gvar/'gvar' header/2`. A picture has a number, too, and so have a piece of
//!   code and a table that is no unit by itself.
//!
//! What accounts for one of these is its own number, in a comment of the library or in `docs/open-points.md`, or a mark of its own (`marks.rs`). The address of a section, `gvar#processing`, says where the Lean for it
//! is, and nothing of each of its sentences (spec 006 DEC-26): until Jan 2 2027 a mark of a section stood for all of it, and 178 of these for 1,700 sentences of the pages about scripts. Only a section that has
//! nothing but one sentence can be meant by its address.
//!
//! A comment by hand says no more than that the Lean beside it does what a sentence asks for: a second agent reads the two, and `spec-data/opentype/<version>/readings.txt` keeps that (`units::beside`), as it does
//! for each mark. `show opentype [<unit> …]` has the words beside the Lean, all that waits for that agent where no unit is named, and `sign opentype <lane> [<unit> …]` the file with these. What a generated module
//! names is read with its generator, and what a suite compares with the suite.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Expectations, Mode, Status};
use units::beside::Beside;
use units::lean;
use units::marked::HEAD_OF_READINGS;
use units::marks::{Readings, SECOND, Signed, Waiting, in_one_word, is_second};
use units::{Kind, Unit};
use versions::{DEFAULT_SET, Versions};

use crate::examples;
use crate::marks::{self, Marks, Tied, numbers};
use fonts_pages::{
    Block, Page, Part, Said, Section, of_cells, pages, parts, structures, tables_of_their_own, values,
    version, with_bytes, words,
};

const TEXT: &str = "opentype";

/// The section with the types that every structure is made of.
const DATA_TYPES: &str = "otff#data-types";

/// The page that only says what became of the others.
const CHANGES: &str = "changes";

/// What a part waits for.
const PROSE: &str = "somebody to look at it";
const DEFINITION: &str = "a definition in words";

/// Print the units, one a line; with `--sentences` instead all that is open of what the pages say; or what is asked of all that marks and comments account for.
pub fn print(arguments: &[String]) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    let is_of_sentences = others == ["--sentences"];
    let asked: Vec<&str> = others.iter().map(String::as_str).collect();
    let is_asked = matches!(asked[..], ["show" | "sign", TEXT, ..]);
    ensure!(is_of_sentences || is_asked || others.is_empty(), "no option {}", others.join(" "));
    let mut out = std::io::stdout().lock();
    for (name, directory) in inputs {
        ensure!(name == TEXT, "`{name}` is no text that this program reads");
        let known = Known::read(Path::new("."), &version(&directory)?)?;
        let pages = pages(&directory)?;
        if is_asked {
            let asked = [&[asked[0]], &asked[2..]].concat();
            write!(out, "{}", known.answer(&pages, &asked)?)?;
            continue;
        }
        let found = units(&pages, &known)?;
        if is_of_sentences {
            for Own { unit, words, .. } in found.iter().filter(|own| own.is_open()) {
                writeln!(out, "{} ({}) {}", unit.unit, unit.waits.join("; "), on_a_line(words))?;
            }
            continue;
        }
        let mut read: BTreeMap<_, _> = pages.iter().map(|page| (format!("{}.md", page.name), 0)).collect();
        for Own { unit: Unit { unit, .. }, .. } in &found {
            // `gvar#processing/1`, `gvar/'gvar' header`
            let page = unit.split(['#', '/']).next().unwrap_or_default();
            *read.get_mut(&format!("{page}.md")).with_context(|| format!("`{unit}` is of no page"))? += 1;
        }
        writeln!(out, "{}", units::read_line(TEXT, &read))?;
        let by = found.iter().filter(|own| !own.by.is_empty());
        let by = by.map(|own| (own.unit.unit.clone(), own.by.iter().cloned().collect()));
        writeln!(out, "{}", units::cited_line(TEXT, &by.collect()))?;
        for own in found {
            writeln!(out, "{}", own.unit.line()?)?;
        }
    }
    Ok(())
}

fn on_a_line(words: &str) -> String {
    words.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The pinned pages, and their version.
fn pinned() -> Result<(String, Vec<Page>)> {
    let versions = Versions::load(Path::new("."))?;
    let directory = versions.set(DEFAULT_SET)?.directory(TEXT)?;
    Ok((version(&directory)?, pages(&directory)?))
}

/// Whether a unit is meant by a name: itself, one of its parts, or all of a page.
fn is_named(unit: &str, name: &str) -> bool {
    let name = in_one_word(name);
    in_one_word(unit)
        .strip_prefix(&name[..])
        .is_some_and(|rest| rest.is_empty() || rest.starts_with(['/', '#']))
}

/// `units [<page or unit> …]`: a line for each unit, with its mark, what it waits for, where it is named and what it says; and above those of a section where comments cite its address, for there its Lean is.
pub fn show(names: &[String]) -> Result<()> {
    let (version, pages) = pinned()?;
    let known = Known::read(Path::new("."), &version)?;
    let mut last = String::new();
    for Own { unit, words, by, tied } in units(&pages, &known)? {
        if !names.is_empty() && !names.iter().any(|name| is_named(&unit.unit, name)) {
            continue;
        }
        let whole = unit.unit.rsplit_once('/').map_or("", |(whole, _)| whole);
        let on_a_line = |by: BTreeSet<String>| by.into_iter().collect::<Vec<_>>().join(" ");
        if whole != last && whole.contains('#') {
            println!("== {whole}\t{}", on_a_line(known.sections.get(whole).cloned().unwrap_or_default()));
            last = whole.to_string();
        }
        let state = unit.excluded.map_or_else(|| unit.waits.join("; "), |why| format!("({why})"));
        let mark = tied.map(|tied| tied.mark).unwrap_or_default();
        println!("{}\t{state}\t{mark}\t{}\t{}", unit.unit, on_a_line(by), self::on_a_line(&words));
    }
    Ok(())
}

/// `mark <file>`: put marks into `marks.txt`, from lines `<address> <mark>`.
pub fn mark(file: &str) -> Result<()> {
    let (version, pages) = pinned()?;
    let says: Vec<(String, String)> =
        pages.iter().flat_map(of_a_page).map(|(name, part)| (name, part.words)).collect();
    println!("{} marks", marks::mark(Path::new("."), &version, &says, &text(Path::new(file))?)?);
    Ok(())
}

/// Every part of a page by its address, in the order of the page.
fn of_a_page(page: &Page) -> Vec<(String, Part)> {
    let of_their_own = tables_of_their_own(page);
    let of_tables = tabular(page).into_iter().flat_map(|table| numbered(&table.unit, table.parts(page)));
    let sections = page.sections.iter();
    let of_sections = sections.flat_map(|own| numbered(&place(page, own), parts(page, own, &of_their_own)));
    of_tables.chain(of_sections).collect()
}

/// The parts of a section or a table with their addresses.
fn numbered(whole: &str, parts: Vec<Part>) -> Vec<(String, Part)> {
    parts.into_iter().zip(1..).map(|(part, at)| (format!("{whole}/{at}"), part)).collect()
}

/// Whether every place that the repository names is on the pages.
pub fn check(root: &Path, directory: &Path) -> Result<()> {
    let (known, pages) = (Known::read(root, &version(directory)?)?, pages(directory)?);
    let found = units(&pages, &known)?;
    let old = old(&pages, &found, known.cited.old.iter().chain(&known.others.old));
    let old: Vec<&String> = old.chain(known.marks.old()).collect();
    ensure!(old.is_empty(), "a part is called by the number behind a `/`, `gvar#processing/3`: {old:?}");
    are_there(&pages, &found, [&known.others])
}

/// Of what ends in `:` and a number, as a line of a file does, too, that which is about a section or a table of the pages.
fn old<'a>(
    pages: &[Page],
    found: &[Own],
    cited: impl Iterator<Item = &'a String>,
) -> impl Iterator<Item = &'a String> {
    let names: BTreeSet<String> = pages.iter().map(|page| page.name.clone()).collect();
    let there: BTreeSet<String> = found.iter().map(|own| own.unit.unit.clone()).collect();
    cited.filter(move |cited| {
        let place = cited.rsplit_once(':').map_or("", |(place, _)| place);
        there.contains(place) || place.split_once('#').is_some_and(|(page, _)| names.contains(page))
    })
}

/// Fail if one of these is a place of a page that it does not have: a slip, or the page has changed.
fn are_there<'a>(pages: &[Page], found: &[Own], cited: impl IntoIterator<Item = &'a Cited>) -> Result<()> {
    let names: BTreeSet<&str> = pages.iter().map(|page| page.name.as_str()).collect();
    let sections: BTreeSet<String> =
        pages.iter().flat_map(|page| page.sections.iter().map(|section| place(page, section))).collect();
    let there: BTreeSet<&str> = found.iter().map(|own| own.unit.unit.as_str()).collect();
    let is_of_a_page = |place: &str| place.split_once('#').is_some_and(|(page, _)| names.contains(page));
    let is_ours = |part: &str| {
        is_of_a_page(part) || part.rsplit_once('/').is_some_and(|(whole, _)| there.contains(whole))
    };
    let mut missing: BTreeSet<&str> = BTreeSet::new();
    for Cited { sections: own, parts, .. } in cited {
        let own = own.iter().map(String::as_str);
        missing.extend(own.filter(|place| is_of_a_page(place) && !sections.contains(*place)));
        let parts = parts.iter().map(String::as_str);
        missing.extend(parts.filter(|part| is_ours(part) && !there.contains(part)));
    }
    ensure!(missing.is_empty(), "comments cite places that no page has: {missing:?}");
    Ok(())
}

/// What the repository has of the specification.
#[derive(Default)]
struct Known {
    /// The sections that comments of the library cite by their addresses, `gvar#processing`, each with where that is, `<path>:<line>`.
    sections: BTreeMap<String, BTreeSet<String>>,
    /// The parts that comments of the library and open points call by their numbers, `gvar#processing/3`, with where.
    parts: BTreeMap<String, BTreeSet<String>>,
    /// All that these name.
    cited: Cited,
    /// The sections that comments of tests cite: examples.
    tested: BTreeSet<String>,
    /// What tests and the page of departures cite, sections and parts. Nothing is done by it, and all of it has to be there (`check`).
    others: Cited,
    /// The Lean beside the comments, and who has read what of it.
    beside: Beside,
    readings: Readings,
    /// What each suite is expected to say of the version of the pages.
    suites: BTreeMap<&'static str, Expectations>,
    /// What is said of parts in no comment.
    marks: Marks,
    version: String,
}

/// The sections that a text cites by their addresses, and the parts of sections and tables that it calls by their numbers.
#[derive(Default)]
struct Cited {
    sections: BTreeSet<String>,
    parts: BTreeSet<String>,
    /// What is called by a number as it was until Jan 2 2027, `gvar#processing:2`, which counted only the sentences that say what must be. `coverage --check` has a commit from before that counted, too, and there it names
    /// nothing; here it is refused (`check`).
    old: BTreeSet<String>,
}

impl Cited {
    /// What stands between backquotes: `gvar#processing`, `gvar#processing/3`, `gvar/'gvar' header/2,4`, `gvar#processing/3 to 5`.
    fn of(text: &str) -> Cited {
        let mut found = Cited::default();
        for cited in text.split('`').skip(1).step_by(2).map(on_a_line) {
            let own = cited.rsplit_once('/').and_then(|(whole, at)| Some((whole, numbers(at)?)));
            if marks::is_old(&cited) {
                found.old.insert(cited);
                continue;
            }
            match own {
                Some((whole, at)) => found.parts.extend(at.iter().map(|at| format!("{whole}/{at}"))),
                None if cited.contains('#') => found.sections.extend([cited]),
                None => {}
            }
        }
        found
    }

    fn add(&mut self, other: Cited) {
        self.sections.extend(other.sections);
        self.parts.extend(other.parts);
        self.old.extend(other.old);
    }
}

/// A unit: what it says, and what accounts for it.
struct Own {
    unit: Unit,
    /// Nothing for a table that a suite compares.
    words: String,
    /// Where comments of the library and open points name it, `<path>:<line>`.
    by: BTreeSet<String>,
    /// Its mark.
    tied: Option<Tied>,
}

impl Own {
    /// Whether somebody still has to do something for it, besides reading what is there.
    fn is_open(&self) -> bool {
        self.unit.excluded.is_none() && self.unit.waits.iter().any(|what| !is_second(what))
    }

    fn is_generated(&self) -> bool {
        self.by.iter().any(|at| at.contains("/Gen/"))
    }
}

impl Known {
    /// Read the library, the open points, the marks and the expectations below the root of the repository.
    fn read(root: &Path, version: &str) -> Result<Known> {
        let own = root.join("subprojects/fonts");
        let mut known = Known {
            version: version.to_string(),
            beside: Beside::of(root),
            readings: Readings::at(&own.join("spec-data").join(TEXT).join(version))?,
            ..Known::default()
        };
        let generated = own.join("lean/Fonts/Gen/Index.lean");
        ensure!(
            generated.is_file(),
            "{} is not there: `cargo xtask gen` writes the modules that cite most of the text",
            generated.display()
        );
        known.modules(root, &own.join("lean"))?;
        known.open_points(&text(&root.join("docs/open-points.md"))?);
        known.marks = Marks::read(root, version, None, points(root)?)?;
        known.others.add(Cited::of(&text(&root.join("docs/disagreements.md"))?));
        for suite in ["structures", "values", "examples"] {
            let path = own.join("tests/expectations").join(suite).join("latest.txt");
            let expected =
                Expectations::read(&text(&path)?).with_context(|| format!("{}", path.display()))?;
            known.suites.insert(suite, expected);
        }
        Ok(known)
    }

    /// The modules of a directory, but for the programs that run tests.
    fn modules(&mut self, root: &Path, directory: &Path) -> Result<()> {
        let entries = std::fs::read_dir(directory);
        for entry in entries.with_context(|| format!("reading {}", directory.display()))? {
            let path = entry?.path();
            let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
            if path.is_dir() && name != "Run" {
                self.modules(root, &path)?;
            } else if name.ends_with("Test.lean") {
                let source = text(&path)?;
                self.tested.extend(places(&source));
                for comment in lean::split(&source).comments {
                    self.others.add(Cited::of(&comment.text));
                }
            } else if name.ends_with(".lean") {
                let place = path.strip_prefix(root).unwrap_or(&path).display().to_string();
                self.module(&place, &text(&path)?);
            }
        }
        Ok(())
    }

    fn module(&mut self, path: &str, source: &str) {
        for comment in lean::split(source).comments {
            self.cites(&comment.text, &format!("{path}:{}", comment.line));
        }
    }

    /// What a comment or a line of a page cites that stands there.
    fn cites(&mut self, text: &str, at: &str) {
        let cited = Cited::of(text);
        for (own, all) in [(&cited.sections, &mut self.sections), (&cited.parts, &mut self.parts)] {
            for name in own {
                all.entry(name.clone()).or_default().insert(at.to_string());
            }
        }
        self.cited.add(cited);
    }

    /// What the section about fonts cites, line by line.
    fn open_points(&mut self, page: &str) {
        let start = page.find("\n## Fonts\n").map_or(page.len(), |at| at + 1);
        let end = page[start..].find("\n## ").map_or(page.len(), |at| start + at);
        let before = page[..start].matches('\n').count();
        for (i, line) in page[start..end].lines().enumerate() {
            self.cites(line, &format!("docs/open-points.md:{}", before + i + 1));
        }
    }

    /// Whether the suite of a table finds in the library what the page has; for an example it is enough that a test cites its section.
    fn compares(&self, page: &Page, table: &Tabular) -> bool {
        let has_it =
            |section: &&Section| table.tables.iter().any(|at| section.blocks.contains(&Block::Table(*at)));
        let is_tested = |section: &Section| self.tested.contains(&place(page, section));
        if table.kind == Kind::Data && page.sections.iter().filter(has_it).any(is_tested) {
            return true;
        }
        if table.kind == Kind::Data && !examples::is_compared(page) {
            return false;
        }
        let id = format!("{}/{}/{}", self.version, page.name, words(&table.caption));
        let passes = |expected: &Expectations| {
            let ends = expected.of(&(id.clone(), Mode::Only)).map_or(Status::Pass, |cause| cause.status);
            expected.runs(&self.version) && ends == Status::Pass
        };
        self.suites.get(table.suite()).is_some_and(passes)
    }

    /// The unit of a table that a suite compares.
    fn table(&self, page: &Page, table: &Tabular, names: &Names) -> Own {
        let rows = table.tables.iter().flat_map(|at| &page.tables[*at].rows);
        let is_structure = table.kind == Kind::Structure;
        let mut uses: BTreeSet<String> =
            rows.filter(|_| is_structure).flat_map(|row| names.of_row(page, row)).collect();
        uses.remove(&table.unit);
        let waits = if self.compares(page, table) { vec![] } else { vec![table.waits().to_string()] };
        let unit = Unit {
            text: TEXT.to_string(),
            unit: table.unit.clone(),
            kind: table.kind,
            waits,
            uses: uses.into_iter().collect(),
            excluded: None,
        };
        Own { unit, words: String::new(), by: BTreeSet::new(), tied: None }
    }

    /// The unit of a part with its address. `alone` is the section whose only part it is.
    fn part(
        &self,
        page: &Page,
        (name, part): (String, Part),
        alone: Option<&str>,
        names: &Names,
    ) -> Result<Own> {
        let mut by = self.parts.get(&name).cloned().unwrap_or_default();
        by.extend(alone.and_then(|section| self.sections.get(section)).into_iter().flatten().cloned());
        let tied = self.marks.tie(&name, &part.words, alone.is_some())?;
        let uses = part.links.iter().flat_map(|(target, words)| names.of_link(page, target, words));
        // What is said where it stands needs no other unit.
        let whole = name.rsplit_once('/').map_or("", |(whole, _)| whole);
        let uses: BTreeSet<String> =
            uses.filter(|used| used != whole && *used != of_section(whole)).collect();
        let is_seen = tied.is_some() || !by.is_empty();
        let (kind, open) = match part.said {
            Said::Table => (Kind::Table, "a table"),
            Said::Code => (Kind::Algorithm, "a formula"),
            Said::Step => (Kind::Algorithm, "steps"),
            _ => match part.bindings.first() {
                Some(binding) => (Kind::Requirement, binding.waits()),
                None if is_seen => (Kind::Definition, PROSE),
                None => (Kind::Prose, PROSE),
            },
        };
        let unit = Unit {
            text: TEXT.to_string(),
            unit: name,
            kind,
            waits: Vec::new(),
            uses: uses.into_iter().collect(),
            excluded: None,
        };
        let mut own = Own { unit, words: part.words, by, tied };
        if page.name == CHANGES {
            own.unit.excluded = Some("what changed on the pages, which have it".to_string());
            return Ok(own);
        }
        let waits = match &own.tied {
            Some(tied) if tied.is_open => Some(DEFINITION),
            Some(tied) if tied.is_read => None,
            Some(tied) => Some(tied.waits),
            None if own.is_generated() => None,
            None if own.by.is_empty() => Some(open),
            None => (!self.is_read(&own)).then_some(SECOND),
        };
        own.unit.waits = waits.into_iter().map(str::to_string).collect();
        own.unit.excluded =
            own.tied.as_ref().filter(|tied| tied.is_read).and_then(|tied| tied.nothing).map(str::to_string);
        Ok(own)
    }

    /// Whether a second agent has read what only comments account for.
    fn is_read(&self, own: &Own) -> bool {
        self.beside.is_read(&self.readings, &own.unit.unit, &own.words, own.by.iter().map(String::as_str))
    }

    /// What is asked of all that a second agent reads, marks and comments: `show [<unit> …]` and `sign <lane> [<unit> …] [--but <unit> …]`.
    fn answer(&self, pages: &[Page], asked: &[&str]) -> Result<String> {
        let mut all = units(pages, self)?;
        all.retain(|own| own.tied.is_some() || !own.by.is_empty() && !own.is_generated());
        let waits = |own: &Own| own.unit.waits.iter().any(|what| is_second(what));
        match asked {
            ["show", names @ ..] => {
                let (mut out, mut shown) = (String::new(), BTreeSet::new());
                for own in &all {
                    let is_asked = match names {
                        [] => waits(own),
                        _ => names.iter().any(|name| is_named(&own.unit.unit, name)),
                    };
                    if !is_asked {
                        continue;
                    }
                    let state =
                        own.unit.waits.first().map_or("read".to_string(), |what| format!("waits for {what}"));
                    writeln!(out, "{} ({state})", own.unit.unit)?;
                    own.words.lines().for_each(|line| out += &format!("  {line}\n"));
                    match &own.tied {
                        Some(tied) => tied.says.lines().for_each(|line| out += &format!("      | {line}\n")),
                        None => {
                            out +=
                                &self.beside.show(own.by.iter().map(String::as_str), "      ", &mut shown)?
                        }
                    }
                }
                Ok(out)
            }
            ["sign", lane, names @ ..] => {
                let signed = Signed::of(names)?;
                let mut waiting: Vec<Waiting> = Vec::new();
                for own in all.iter().filter(|own| waits(own)) {
                    let name = &own.unit.unit;
                    let number = match &own.tied {
                        Some(tied) => tied.number,
                        None => self.beside.number_with(&own.words, own.by.iter().map(String::as_str))?,
                    };
                    if signed.names.is_empty() || signed.names.iter().any(|asked| is_named(name, asked)) {
                        waiting.push((name.clone(), (name.clone(), number)));
                    }
                }
                for name in &signed.names {
                    ensure!(
                        waiting.iter().any(|(own, _)| is_named(own, name)),
                        "nothing of `{name}` waits for a second reader"
                    );
                }
                let (read, _) = signed.of_waiting(&waiting, is_named)?;
                let mut readings = self.readings.clone();
                readings.sign(read, lane);
                readings.keep(&all.into_iter().map(|own| own.unit.unit).collect());
                Ok(readings.show(HEAD_OF_READINGS))
            }
            _ => bail!("`show <text> [<unit> …]` and `sign <text> <lane> [<unit> …] [--but <unit> …]`"),
        }
    }
}

/// The addresses in the comments of a module: `gvar#processing`.
fn places(source: &str) -> BTreeSet<String> {
    let is_of_one = |c: char| c.is_ascii_alphanumeric() || matches!(c, '#' | '-' | '_');
    let comments = lean::split(source).comments;
    let words = comments.iter().flat_map(|comment| comment.text.split(|c: char| !is_of_one(c)));
    words.filter(|word| word.contains('#')).map(str::to_string).collect()
}

/// The section about fonts of the open points.
pub fn points(root: &Path) -> Result<String> {
    let page = text(&root.join("docs/open-points.md"))?;
    Ok(page.split("\n## ").find(|section| section.starts_with("Fonts\n")).unwrap_or_default().to_string())
}

fn text(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// The units of all pages.
fn units(pages: &[Page], known: &Known) -> Result<Vec<Own>> {
    let names = Names::of(pages);
    let mut found: Vec<Own> = Vec::new();
    for page in pages {
        for table in tabular(page) {
            found.push(known.table(page, &table, &names));
            for own in numbered(&table.unit, table.parts(page)) {
                found.push(known.part(page, own, None, &names)?);
            }
        }
        let of_their_own = tables_of_their_own(page);
        for section in &page.sections {
            let place = place(page, section);
            let own = parts(page, section, &of_their_own);
            let alone = (own.len() == 1).then_some(place.as_str());
            for own in numbered(&place, own) {
                found.push(known.part(page, own, alone, &names)?);
            }
        }
    }
    are_there(pages, &found, [&known.cited])?;
    let there: BTreeSet<&str> = found.iter().map(|own| own.unit.unit.as_str()).collect();
    known.marks.are_of(&there)?;
    // What asks for nothing has no Lean beside it, and no choice.
    let is_both =
        |own: &&Own| own.tied.as_ref().is_some_and(|tied| tied.nothing.is_some()) && !own.by.is_empty();
    let both: Vec<String> =
        found.iter().filter(is_both).map(|own| format!("{} ({:?})", own.unit.unit, own.by)).collect();
    ensure!(
        both.is_empty(),
        "marks say of these that they ask for nothing, and comments cite them: {}",
        both.join(", ")
    );
    Ok(found)
}

/// A unit that is a table of a page, or several with the same rows.
struct Tabular {
    /// `gsub/Ligature table`
    unit: String,
    caption: String,
    kind: Kind,
    tables: Vec<usize>,
}

impl Tabular {
    /// The suite that compares it.
    fn suite(&self) -> &'static str {
        match self.kind {
            Kind::Structure => "structures",
            Kind::Data => "examples",
            _ => "values",
        }
    }

    /// What it waits for as long as its suite does not find what the page has.
    fn waits(&self) -> &'static str {
        match self.kind {
            Kind::Structure => "a structure",
            Kind::Data => "examples and test vectors",
            _ => "a table",
        }
    }

    /// The sentences in its cells, each once. The suite of an example compares those, too.
    fn parts(&self, page: &Page) -> Vec<Part> {
        let tables = self.tables.iter().filter(|_| self.kind != Kind::Data);
        let mut seen = BTreeSet::new();
        let all = tables.flat_map(|at| of_cells(&page.tables[*at]));
        all.filter(|part| seen.insert(part.words.clone())).collect()
    }
}

/// The tables of a page that are units: its structures, its numbers with a meaning, and its examples with their bytes.
fn tabular(page: &Page) -> Vec<Tabular> {
    let structures = structures(page).0.into_iter().map(|table| (Kind::Structure, table.name, table.tables));
    let values = values(page).0.into_iter().map(|table| (Kind::Table, table.name, table.tables));
    let of_example = |at: usize| (Kind::Data, page.tables[at].caption.clone(), vec![at]);
    let examples = with_bytes(page).into_iter().map(of_example);
    let mut names = BTreeSet::new();
    let named = structures.chain(values).chain(examples).map(|(kind, caption, tables)| {
        let mut unit = format!("{}/{}", page.name, if caption.is_empty() { "table" } else { &caption });
        // A structure and the numbers that one of its fields can have stand under one heading.
        if !names.insert(unit.clone()) {
            unit += if kind == Kind::Table { " (values)" } else { " (example)" };
            names.insert(unit.clone());
        }
        Tabular { unit, caption, kind, tables }
    });
    named.collect()
}

/// The address of a section, with that of its page.
fn place(page: &Page, section: &Section) -> String {
    format!("{}#{}", page.name, section.address)
}

/// What another unit calls all of a section by: a name of this text, for `cff` is one of another.
fn of_section(place: &str) -> String {
    format!("{TEXT}:{place}")
}

/// Which units the names and links of the text mean.
struct Names {
    /// Structures by what cells call them, in small letters and without spaces: `coverage` is `CoverageFormat1 table` and
    /// `CoverageFormat2 table`.
    structures: BTreeMap<String, BTreeSet<String>>,
    /// The data types, such as `tag`.
    types: BTreeSet<String>,
    /// By the address of a section: the section, and the tables in it that are units.
    sections: BTreeMap<String, BTreeSet<String>>,
    /// The structures of each page.
    pages: BTreeMap<String, BTreeSet<String>>,
}

impl Names {
    fn of(pages: &[Page]) -> Names {
        let mut names = Names {
            structures: BTreeMap::new(),
            types: BTreeSet::new(),
            sections: BTreeMap::new(),
            pages: BTreeMap::new(),
        };
        for page in pages {
            let mut units: BTreeMap<usize, String> = BTreeMap::new();
            let mut own = BTreeSet::new();
            for table in tabular(page) {
                units.extend(table.tables.iter().map(|at| (*at, table.unit.clone())));
                if table.kind == Kind::Structure {
                    for name in names_of(&table.caption) {
                        names.structures.entry(name).or_default().insert(table.unit.clone());
                    }
                    own.insert(table.unit);
                }
            }
            names.pages.insert(page.name.clone(), own);
            for section in &page.sections {
                let place = place(page, section);
                if place == DATA_TYPES {
                    let tables = section.blocks.iter().filter_map(|block| match block {
                        Block::Table(at) => Some(&page.tables[*at]),
                        _ => None,
                    });
                    let cells = tables.flat_map(|table| &table.rows).filter_map(|row| row.first());
                    names.types.extend(cells.map(|cell| cell.to_lowercase()));
                }
                let is_unit = section.blocks.iter().any(|block| match block {
                    Block::Table(at) => !units.contains_key(at),
                    block => matches!(
                        block,
                        Block::Text(_) | Block::Step(_) | Block::Code { .. } | Block::Figure(_)
                    ),
                });
                let inside = section.blocks.iter().filter_map(|block| match block {
                    Block::Table(at) => units.get(at).cloned(),
                    _ => None,
                });
                let all = inside.chain(is_unit.then(|| of_section(&place))).collect();
                names.sections.insert(place, all);
            }
        }
        names
    }

    /// What a row of a structure leads to: the structure or the data types that it is made of, and the structures that an offset is said
    /// to lead to.
    fn of_row(&self, page: &Page, row: &[String]) -> BTreeSet<String> {
        let cell = |i: usize| row.get(i).map_or("", String::as_str);
        let kind = cell(0).split(['[', ' ']).next().unwrap_or_default().to_lowercase();
        if !self.types.contains(&kind)
            && let Some(found) = self.called(page, &kind)
        {
            return found;
        }
        let mut found = BTreeSet::from([of_section(DATA_TYPES)]);
        if kind.starts_with("offset") {
            found.extend(self.named(page, &without_origin(cell(2))));
        }
        found
    }

    /// The structures with a name: those of the page, or those of others.
    fn called(&self, page: &Page, name: &str) -> Option<BTreeSet<String>> {
        let all = self.structures.get(name)?;
        let start = format!("{}/", page.name);
        let own: BTreeSet<String> = all.iter().filter(|unit| unit.starts_with(&start)).cloned().collect();
        Some(if own.is_empty() { all.clone() } else { own })
    }

    /// The structures that some words name, with or without spaces: `Variation Index table`. The longest name counts, and the end of a
    /// word that is no name: `markCoverage table`. One small word is an ordinary one: `the data for this tag`.
    fn named(&self, page: &Page, about: &str) -> BTreeSet<String> {
        let words: Vec<&str> =
            about.split(|c: char| !c.is_alphanumeric()).filter(|word| !word.is_empty()).collect();
        let mut found = BTreeSet::new();
        let mut i = 0;
        while i < words.len() {
            let several = (i + 1..=words.len().min(i + 5)).rev();
            let mut names = several.map(|end| (end, words[i..end].concat().to_lowercase()));
            let is_name = |end: usize| end > i + 1 || words[i].contains(char::is_uppercase);
            let known =
                names.find_map(|(end, name)| Some((end, self.called(page, &name).filter(|_| is_name(end))?)));
            let tail = || {
                let at = words[i].rfind(char::is_uppercase).filter(|at| *at > 0)?;
                Some((i + 1, self.called(page, &words[i][at..].to_lowercase())?))
            };
            let (end, units) = known.or_else(tail).unwrap_or((i + 1, BTreeSet::new()));
            found.extend(units);
            i = end;
        }
        found
    }

    /// What a link leads to: a section with its tables, or the structures of a page. Some have addresses that the page had once, and
    /// then their words say which section is meant.
    fn of_link(&self, page: &Page, target: &str, words: &str) -> BTreeSet<String> {
        let (of, address) = target.split_once('#').unwrap_or((target, ""));
        let of = if of.is_empty() { &page.name } else { of };
        let whole = || self.pages.get(of).cloned().unwrap_or_default();
        if address.is_empty() {
            return whole();
        }
        let start = format!("{of}#{}", fonts_pages::address(words));
        let known = [format!("{of}#{address}"), format!("{of}#tag-{address}"), start.clone()];
        let found = known.iter().find_map(|place| self.sections.get(place)).cloned();
        let begins = || {
            let mut from =
                self.sections.range(start.clone()..).take_while(|(place, _)| place.starts_with(&start));
            from.next().filter(|_| !words.is_empty()).map(|(_, units)| units.clone())
        };
        found.or_else(begins).unwrap_or_else(whole)
    }
}

/// What a cell says of an offset, without where it counts from, which can stand before or behind where it leads: `Offset to A, from B` and
/// `Offset from B to A`.
fn without_origin(about: &str) -> String {
    let Some((before, after)) = about.split_once(" from ") else { return about.to_string() };
    let sentence = after.split(". ").next().unwrap_or_default();
    format!("{before} {}", sentence.split_once(" to ").map_or("", |(_, to)| to))
}

/// What the text calls a structure, by its caption: `PaintGlyph table (format 10)` is a `PaintGlyph` and a `Paint`, and
/// `CoverageFormat1 table` a `CoverageFormat1` and a `Coverage`.
fn names_of(caption: &str) -> BTreeSet<String> {
    const KINDS: [&str; 4] = ["table", "subtable", "record", "records"];
    let lower = caption.to_lowercase();
    let first = lower.split([',', '(', '—', ':']).next().unwrap_or_default();
    let mut words: Vec<&str> = first.split_whitespace().collect();
    while words.len() > 1 && words.last().is_some_and(|word| KINDS.contains(word)) {
        words.pop();
    }
    let whole: String = words.concat().chars().filter(|c| c.is_alphanumeric()).collect();
    let without = whole.trim_end_matches(|c: char| c.is_ascii_digit());
    let mut names = BTreeSet::from([whole.clone()]);
    names.extend(without.strip_suffix("format").map(str::to_string));
    if whole.starts_with("paint") && lower.contains("(format") {
        names.insert("paint".to_string());
    }
    names.remove("");
    names
}

#[cfg(test)]
mod tests {
    use super::*;
    use fonts_pages::page;
    use units::marks::MARKED;

    const PAGE: &str = "---\ntitle: x\n---\n# aaaa — A table\n\nIt is one.\n\n## Overview\n\nMore words, and [others](bbbb). They are blue.\n\n\
        ## Header\n\n*Header*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | version | It must be 1. |\n\
        | Offset16 | setOffset | Offset to Set table, from beginning of header. |\n\n\
        *SetFormat1 table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | count | How many |\n\n\
        | Value | Name |\n|---|---|\n| 1 | ONE |\n\n\
        ## Processing\n\nThe sets should be in order.\n\n1. Take [one](#header).\n2. Give it back.\n\n\
        ## Tables\n\n| Tag | Name |\n|---|---|\n| 'aaaa' | This one |\n\n\
        ## Tags\n\n| Script | Script Tag |\n|---|---|\n| A script | 'abcd' |\n\n\
        ## Example 1\n\n| Hex Data | Source | Comments |\n|---|---|---|\n| 0001 | 1 | version |\n";

    /// The repository as it is with these modules, and with suites that say this.
    fn known(modules: &[&str], fails: &str) -> Known {
        let mut known = Known { version: "1".into(), ..Known::default() };
        modules.iter().for_each(|module| known.module("lean/Fonts/A.lean", module));
        for suite in ["structures", "values", "examples"] {
            known.suites.insert(suite, Expectations::read(&format!("run 1\n{fails}")).unwrap());
        }
        known
    }

    fn shown(known: &Known) -> Vec<String> {
        let units =
            units(&[page("aaaa", PAGE), page("changes", "# Changes\n\nIt must be 2 now.\n")], known).unwrap();
        let show = |Own { unit, .. }: &Own| {
            let left_out = unit.excluded.as_ref().map_or("", |_| " (left out)");
            let (waits, uses) = (unit.waits.join(" & "), unit.uses.join(" & "));
            format!("{} {:?} waits {waits} uses {uses}{left_out}", unit.unit, unit.kind)
        };
        units.iter().map(show).collect()
    }

    /// What a part waits for.
    fn waits(known: &Known, part: &str) -> String {
        let all = units(&[page("aaaa", PAGE)], known).unwrap();
        let own = all.into_iter().find(|own| own.unit.unit == part).unwrap();
        own.unit.waits.join(" & ")
    }

    /// spec 004 FR25, spec 064 FR23: every table of a page is a unit, and so is every sentence, wherever it stands.
    #[test]
    fn a_page_gives_its_units() {
        let all = shown(&known(&[], ""));
        assert_eq!(
            all,
            [
                "aaaa/Header Structure waits  uses aaaa/SetFormat1 table & opentype:otff#data-types",
                "aaaa/Header/1 Requirement waits a sentence that says what must be uses ",
                "aaaa/Header/2 Prose waits somebody to look at it uses ",
                "aaaa/SetFormat1 table Structure waits  uses opentype:otff#data-types",
                "aaaa/Header (values) Table waits  uses ",
                "aaaa/Tables Table waits  uses ",
                "aaaa/Example 1 Data waits  uses ",
                "aaaa#/1 Prose waits somebody to look at it uses ",
                "aaaa#overview/1 Prose waits somebody to look at it uses ",
                "aaaa#overview/2 Prose waits somebody to look at it uses ",
                "aaaa#processing/1 Requirement waits a sentence that says what should be uses ",
                "aaaa#processing/2 Algorithm waits steps uses aaaa/Header & aaaa/Header (values) & aaaa/SetFormat1 table",
                "aaaa#processing/3 Algorithm waits steps uses ",
                "aaaa#tags/1 Table waits a table uses ",
                "changes#/1 Requirement waits  uses  (left out)",
            ]
        );
    }

    /// spec 004 FR25, spec 006 DEC-26: a table is done when its suite finds nothing wrong with it, and a sentence when the library calls it by its number. The address of a section says nothing of its sentences, unless
    /// it has only the one.
    #[test]
    fn units_are_done_by_the_repository() {
        let open = |known: &Known| -> Vec<String> {
            let all = units(&[page("aaaa", PAGE)], known).unwrap();
            all.into_iter().filter(Own::is_open).map(|own| own.unit.unit).collect()
        };
        let all = [
            "aaaa/Header/1",
            "aaaa/Header/2",
            "aaaa#/1",
            "aaaa#overview/1",
            "aaaa#overview/2",
            "aaaa#processing/1",
            "aaaa#processing/2",
            "aaaa#processing/3",
            "aaaa#tags/1",
        ];
        assert_eq!(open(&known(&[], "")), all);
        let but = |some: &[&str]| all.into_iter().filter(|own| !some.contains(own)).collect::<Vec<_>>();
        let of = |comment: &str| open(&known(&[&format!("/-- {comment} -/\ndef a := 1\n")], ""));
        assert_eq!(
            of("`aaaa#`, `aaaa#overview`, `aaaa#processing` and `aaaa#tags`, C#"),
            but(&["aaaa#/1", "aaaa#tags/1"])
        );
        assert_eq!(of("The sets (OpenType, `aaaa#processing/1`)."), but(&["aaaa#processing/1"]));
        assert_eq!(
            of("`aaaa/Header/1,2` and `aaaa#processing/1 to 3`"),
            but(&[
                "aaaa/Header/1",
                "aaaa/Header/2",
                "aaaa#processing/1",
                "aaaa#processing/2",
                "aaaa#processing/3"
            ])
        );
        let fails = known(&[], "fail: it is another one\n  1/aaaa/Header\n");
        assert_eq!(open(&fails)[..2], ["aaaa/Header", "aaaa/Header/1"]);
        for slip in ["`aaaa#nothing`", "`aaaa#processing/4`", "`aaaa/Header/3`", "`aaaa#nothing/1`"] {
            let why = units(&[page("aaaa", PAGE)], &known(&[&format!("/-- {slip} -/")], "")).err().unwrap();
            assert!(why.to_string().contains("aaaa"), "{slip}: {why}");
        }
    }

    /// spec 004 FR25, spec 064 FR23: a part with a mark waits for whoever holds the two to each other, and one of which nothing has to be here is left out once that is read. None is marked that a comment calls.
    #[test]
    fn marks_wait_for_a_second_reader() {
        let text = |marks: &[(&str, &str, &str)]| -> String {
            let line = |(part, words, mark): &(&str, &str, &str)| {
                format!("{part} {:08x} {mark}\n", marks::number(words))
            };
            marks.iter().map(line).collect()
        };
        let of = |marks: &[(&str, &str, &str)], comment: &str| {
            let mut known = known(&[], "");
            let lean = format!("namespace Fonts\n/-- {comment} -/\ndef f : Nat := 1\nend Fonts\n");
            known.marks = marks::of(&text(marks), &lean).unwrap();
            known
        };
        let sets = ("aaaa#processing/1", "The sets should be in order.", "Fonts.f");
        let all = of(
            &[sets, ("aaaa#/1", "It is one.", "reader"), ("aaaa#overview/2", "They are blue.", "open")],
            "",
        );
        assert_eq!(waits(&all, "aaaa#processing/1"), MARKED);
        assert_eq!(waits(&all, "aaaa#/1"), "a second reader of what asks for nothing");
        assert_eq!(waits(&all, "aaaa#overview/2"), DEFINITION);
        assert_eq!(waits(&all, "aaaa#processing/2"), "steps");
        assert_eq!(
            waits(&of(&[sets], "\"The sets should be in order\" (`aaaa#processing`)."), "aaaa#processing/1"),
            SECOND
        );
        // Whoever reads them signs all three ways.
        let mut signed = of(&[sets, ("aaaa#/1", "It is one.", "reader")], "");
        let pages = || vec![page("aaaa", PAGE)];
        let readings = signed.answer(&pages(), &["sign", "raster"]).unwrap();
        assert_eq!(readings.lines().filter(|line| line.ends_with(" raster")).count(), 2, "{readings}");
        let root = std::env::temp_dir().join(format!("lean-web-fonts-signed-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("readings.txt"), &readings).unwrap();
        signed.marks.read_by(Readings::at(&root).unwrap());
        std::fs::remove_dir_all(&root).unwrap();
        assert_eq!(waits(&signed, "aaaa#processing/1"), "");
        let own =
            units(&pages(), &signed).unwrap().into_iter().find(|own| own.unit.unit == "aaaa#/1").unwrap();
        assert!(own.unit.excluded.is_some() && own.unit.waits.is_empty());
        // What asks for nothing, and what the Lean cites for it, can't both be so.
        let mut both = of(&[("aaaa#/1", "It is one.", "reader")], "");
        both.module("lean/Fonts/A.lean", "/-- `aaaa#` -/\ndef a := 1\n");
        assert!(units(&pages(), &both).is_err());
        let gone = of(&[("aaaa#nothing/1", "", "reader")], "");
        assert!(
            units(&pages(), &gone).is_err()
                && units(&pages(), &of(&[("aaaa#/1", "It is two.", "reader")], "")).is_err()
        );
    }

    /// spec 006 FR15, spec 004 FR25: what a comment by hand calls by its number is read beside its Lean by a second agent, and again when that is another one. What a generated module names is read with its generator.
    #[test]
    fn what_comments_cite_is_read_too() {
        let root = std::env::temp_dir().join(format!("lean-web-fonts-beside-{}", std::process::id()));
        std::fs::create_dir_all(root.join("lean/Fonts/Gen")).unwrap();
        let module = "/-- The sets (OpenType, `aaaa#processing/1`). -/\ndef sets := 1\n";
        let of = |path: &str, module: &str, readings: &str| {
            std::fs::write(root.join(path), module).unwrap();
            std::fs::write(root.join("readings.txt"), readings).unwrap();
            let mut known = known(&[], "");
            known.module(path, module);
            (known.beside, known.readings) = (Beside::of(&root), Readings::at(&root).unwrap());
            known
        };
        let part = "aaaa#processing/1";
        let once = of("lean/Fonts/A.lean", module, "");
        assert_eq!(waits(&once, part), SECOND);
        let answer = |asked: &[&str]| once.answer(&[page("aaaa", PAGE)], asked).unwrap();
        let says = answer(&["show"]);
        assert!(says.contains("The sets should be in order.") && says.contains("| def sets := 1"), "{says}");
        assert!(!says.contains("Take one."), "{says}");
        for asked in
            [&["sign", "raster"][..], &["sign", "raster", part], &["sign", "raster", "aaaa#processing"]]
        {
            assert_eq!(waits(&of("lean/Fonts/A.lean", module, &answer(asked)), part), "", "{asked:?}");
        }
        assert!(once.answer(&[page("aaaa", PAGE)], &["sign", "raster", "aaaa#overview"]).is_err());
        let other = module.replace("sets := 1", "sets := 2");
        assert_eq!(waits(&of("lean/Fonts/A.lean", &other, &answer(&["sign", "raster"])), part), SECOND);
        assert_eq!(waits(&of("lean/Fonts/Gen/A.lean", module, ""), part), "");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 004 FR25: most of the text is cited in modules that are generated and in no repository, so nothing is counted without them.
    #[test]
    fn nothing_is_counted_without_the_generated_modules() {
        let root = std::env::temp_dir().join(format!("lean-web-fonts-coverage-{}", std::process::id()));
        std::fs::create_dir_all(root.join("subprojects/fonts/lean/Fonts")).unwrap();
        let why = Known::read(&root, "1").err().unwrap().to_string();
        std::fs::remove_dir_all(&root).unwrap();
        assert!(why.contains("Index.lean is not there: `cargo xtask gen` writes"), "{why}");
    }

    /// spec 004 FR26, spec 064 FR23: a departure and a test name a place that is there, a section or a part, and nothing is done by it.
    #[test]
    fn departures_name_places_that_are_there() {
        let of = |page: &str| {
            let mut known = known(&[], "");
            known.others.add(Cited::of(page));
            known
        };
        let page_of =
            "| – | what it says (`aaaa#processing/1`, `aaaa#tags`, `cbdt#`, `text/2`, §4.1) | `v8` |";
        assert_eq!(shown(&of(page_of)), shown(&known(&[], "")));
        let is_right = |page_of: &str| {
            let (known, pages) = (of(page_of), [page("aaaa", PAGE)]);
            are_there(&pages, &units(&pages, &known).unwrap(), [&known.others]).is_ok()
        };
        assert!(is_right(page_of));
        for slip in ["`aaaa#nothing`", "`aaaa#processing/4`", "`aaaa/Header/3`"] {
            assert!(!is_right(slip), "{slip}");
        }
    }

    /// spec 004 FR25: a commit from before the parts had numbers can be counted, too. Its marks are of whole sections and have spaces in their addresses, and its comments call sentences by numbers that counted otherwise: none of these names a part.
    #[test]
    fn numbers_from_before_name_nothing() {
        let all = Cited::of(
            "`aaaa#processing:1`, `aaaa/Header:1,2`, `aaaa#processing`, `https://a.b:80` and `x:1`",
        );
        assert!(all.parts.is_empty() && all.sections.len() == 1);
        let pages = [page("aaaa", PAGE)];
        let found = units(&pages, &known(&[], "")).unwrap();
        let own: Vec<&String> = old(&pages, &found, all.old.iter()).collect();
        assert_eq!(own, ["aaaa#processing:1", "aaaa/Header:1,2"]);
        let text = "# A head\naaaa# 00000000 reader\naaaa#processing:1 00000000 Fonts.f\naaaa/Two words 00000000 reader\naaaa/Two words/1 00000000 reader\naaaa#processing/1 00000000 reader\n";
        let (now, old) = marks::without_old(text);
        assert_eq!(now, "# A head\naaaa#processing/1 00000000 reader");
        assert_eq!(old.len(), 4, "{old:?}");
    }

    /// spec 004 FR25: what an offset leads to is not where it counts from, and the longest name counts.
    #[test]
    fn offsets_lead_to_structures() {
        let own = page(
            "a",
            "# A\n\n*DeviceIndex table*\n\n| Type | Name |\n|---|---|\n| uint8 | a |\n\n*Index table*\n\n| Type | Name |\n|---|---|\n| uint8 | b |\n",
        );
        let other = page("b", "# B\n\n*Index table*\n\n| Type | Name |\n|---|---|\n| uint8 | b |\n");
        let names = Names::of(&[own, other]);
        let of = |about: &str| {
            let row = ["Offset16", "offset", about].map(str::to_string);
            names
                .of_row(&page("a", ""), &row)
                .into_iter()
                .filter(|name| *name != of_section(DATA_TYPES))
                .collect::<Vec<_>>()
                .join(" ")
        };
        assert_eq!(
            of("Offset to Device Index table, from beginning of Index table (may be NULL)."),
            "a/DeviceIndex table"
        );
        assert_eq!(
            of("Offset from the start of the DeviceIndex table to the device index table. May be 0."),
            "a/DeviceIndex table"
        );
        assert_eq!(of("Offset to the index of the data."), "");
        assert_eq!(
            (of("Offset to the data."), of("Offset to baseIndex table.").as_str()),
            (String::new(), "a/Index table")
        );
        let row = |kind: &str| {
            names.of_row(&page("c", ""), &[kind.to_string()]).into_iter().collect::<Vec<_>>().join(" ")
        };
        assert_eq!(
            (row("Index"), row("uint8[4]")),
            ("a/Index table b/Index table".into(), of_section(DATA_TYPES))
        );
    }

    /// spec 004 FR25: what the text calls a structure.
    #[test]
    fn structures_have_names() {
        for (caption, names) in [
            ("CoverageFormat1 table", vec!["coverage", "coverageformat1"]),
            ("PaintGlyph table (format 10)", vec!["paint", "paintglyph"]),
            ("GSUB Header, version 1.1", vec!["gsubheader"]),
            ("VariationSelector Record", vec!["variationselector"]),
            ("'cmap' Subtable Format 14", vec!["cmapsubtable", "cmapsubtableformat14"]),
            ("BaseScript table", vec!["basescript"]),
            ("Header", vec!["header"]),
            ("", vec![]),
        ] {
            assert_eq!(names_of(caption).into_iter().collect::<Vec<_>>(), names, "{caption}");
        }
    }
}
