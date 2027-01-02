//! What each sentence of the text is here that is neither grammar nor data (spec 010 FR12, spec 004 FR25).
//!
//! A unit is tied to what makes it true in one of three ways, and it is done when `readings.txt` has who has read that, beside the one who
//! wrote it:
//!
//! - `gen` reads it, and writes Lean for all of its words;
//! - the comments of the library quote all of its words between “ and ”, each above the Lean that does it, unless the same words stand under
//!   another heading too;
//! - `marks.txt` has a line for it with its mark (`units::marks`), and under it how its words begin, since the name of a unit is only
//!   its place under a heading.
//!
//! ```text
//! shader-stages/prose-1 Shaders.Wgsl.Stage
//!   WebGPU issues work to the GPU in the form of draw or dispatch
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use units::marks::{self, Declarations, Mark, Readings, SECOND, Sentence, number_of};

/// Fewer words than this say nothing of where they are from.
pub const SHORT: usize = 3;

/// How many letters of a unit stand under its mark.
const SHOWN: usize = 72;

const HEAD_OF_MARKS: &str = "\
# What makes true what WGSL says outside of its grammar and its tables: a unit with its mark, and under it how its words begin
# (docs/notation.md, \"Sentences outside the lists\"). `wgsl-gen mark` writes the words, and `wgsl-gen coverage` compares them.
";

const HEAD_OF_READINGS: &str = "\
# Who has read a unit and what makes it true here, beside the one who wrote it: the unit, a number for both, and the lane.
# `wgsl-gen agree <lane> <unit or heading> …` writes it. When a number changes, somebody has to read the unit again.
";

/// The words of a text, in small letters and without what is between them.
pub fn words(text: &str) -> Vec<String> {
    text.split(|c: char| !c.is_alphanumeric())
        .filter(|word| !word.is_empty())
        .map(str::to_lowercase)
        .collect()
}

/// How the words of a unit begin.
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

/// A piece of the text that a comment quotes.
struct Piece {
    words: Vec<String>,
    /// The file and the line of the comment, and the Lean behind it.
    place: String,
    code: String,
}

/// What the comments of the library quote.
#[derive(Default)]
pub struct Quotations {
    pieces: Vec<Piece>,
    /// The pieces, by their first words: a text is looked through once.
    by_word: BTreeMap<String, Vec<usize>>,
}

/// The Lean that a comment is about: what stands before it on its line, or else the lines under it up to an empty one or the next comment. The
/// comment at the head of a module has none.
fn code_of(lines: &[&str], first: usize, last: usize) -> String {
    let is_comment = |line: &str| line.trim_start().starts_with("--") || line.trim_start().starts_with("/-");
    match lines.get(first - 1) {
        Some(line) if !is_comment(line) => return line.to_string(),
        _ => {}
    }
    let rest = lines.get(last..).unwrap_or_default().iter();
    rest.take_while(|line| !line.trim().is_empty() && !is_comment(line))
        .copied()
        .collect::<Vec<_>>()
        .join("\n")
}

impl Quotations {
    /// Read the modules below a directory, but for tests and for those that are generated.
    pub fn read(directory: &Path) -> Result<Quotations> {
        let mut out = Quotations::default();
        let mut open = vec![directory.to_path_buf()];
        let mut files = Vec::new();
        while let Some(path) = open.pop() {
            let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
            if path.is_dir() {
                if !matches!(name.as_str(), "Gen" | "Test") {
                    for entry in
                        std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))?
                    {
                        open.push(entry?.path());
                    }
                }
            } else if name.ends_with(".lean") && !name.ends_with("Test.lean") {
                files.push(path);
            }
        }
        files.sort();
        for path in files {
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            out.add(&path.strip_prefix(directory).unwrap_or(&path).to_string_lossy(), &text);
        }
        Ok(out)
    }

    /// Add what the comments of a module quote. “…” in a quotation leaves something out.
    pub fn add(&mut self, file: &str, module: &str) {
        // Lines that each begin with `--` are one comment, and a quotation can go on from one to the next.
        let mut comments: Vec<(usize, usize, String)> = Vec::new();
        for comment in units::lean::split(module).comments {
            match (comment.text.strip_prefix("--"), comments.last_mut()) {
                (Some(text), Some((_, last, before))) if *last + 1 == comment.line => {
                    (*last, _) = (comment.line, before.push_str(text));
                }
                (Some(text), _) => comments.push((comment.line, comment.line, text.to_string())),
                // What comes after a block is another comment.
                (None, _) => {
                    let last = comment.line + comment.text.matches('\n').count();
                    comments.push((comment.line, last, comment.text + "\n"));
                    comments.push((usize::MAX - 1, usize::MAX - 1, String::new()));
                }
            }
        }
        let lines: Vec<&str> = module.lines().collect();
        for (first, last, text) in comments.into_iter().filter(|(_, _, text)| !text.is_empty()) {
            let code = code_of(&lines, first, last);
            if code.is_empty() {
                continue;
            }
            for quoted in
                text.split('“').skip(1).filter_map(|rest| rest.split_once('”')).map(|(inside, _)| inside)
            {
                for piece in quoted.split('…').map(words).filter(|piece| piece.len() >= SHORT) {
                    self.by_word.entry(piece[0].clone()).or_default().push(self.pieces.len());
                    let place = format!("{file}:{first}");
                    self.pieces.push(Piece { words: piece, place, code: code.clone() });
                }
            }
        }
    }

    /// The words of a text that no quotation has, and the pieces that have the others.
    fn of(&self, text: &str) -> (Vec<String>, Vec<&Piece>) {
        let text = words(text);
        let mut own: Vec<Option<usize>> = vec![None; text.len()];
        for at in 0..text.len() {
            for &piece in self.by_word.get(&text[at]).into_iter().flatten() {
                let words = &self.pieces[piece].words;
                if text[at..].starts_with(words) {
                    // A longer piece says better what is meant than a shorter one inside of it.
                    for place in &mut own[at..at + words.len()] {
                        if place.is_none_or(|other| self.pieces[other].words.len() < words.len()) {
                            *place = Some(piece);
                        }
                    }
                }
            }
        }
        let missing = text.into_iter().zip(&own).filter(|(_, own)| own.is_none()).map(|(word, _)| word);
        let used: BTreeSet<usize> = own.iter().flatten().copied().collect();
        (missing.collect(), used.into_iter().map(|piece| &self.pieces[piece]).collect())
    }

    /// The Lean beside the quotations of some texts, if they have all words of each.
    pub fn beside(&self, texts: &[String]) -> Option<String> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for text in texts.iter().filter(|text| words(text).len() >= SHORT) {
            let (missing, pieces) = self.of(text);
            if !missing.is_empty() {
                return None;
            }
            out.extend(pieces.into_iter().filter(|piece| seen.insert(&piece.place)));
        }
        let shown = |piece: &Piece| format!("{}\n{}", piece.place, piece.code);
        (!out.is_empty()).then(|| out.into_iter().map(shown).collect::<Vec<_>>().join("\n"))
    }

    /// The words of a text that no quotation has, if one has any of the others.
    pub fn missing(&self, text: &str) -> Option<String> {
        let (missing, pieces) = self.of(text);
        (!pieces.is_empty() && !missing.is_empty()).then(|| missing.join(" "))
    }
}

/// Everything that marks can name.
#[derive(Default)]
pub struct Known {
    lean: Declarations,
    /// The numbers of the sections, by the ids of their headings, and the other ids with nothing.
    pub ids: BTreeMap<String, String>,
    /// The sections that `docs/open-points.md` has rows for, under the heading of the text.
    points: BTreeSet<String>,
    /// The pages of `docs/spec-issues/`.
    issues: BTreeSet<String>,
    /// The Lean that is generated for a rule, a token or the tables and lists of a section, by its id.
    data: BTreeMap<String, String>,
    /// The words that stand under several headings, so that a quotation of them does not say which ones it means.
    shared: BTreeSet<Vec<String>>,
}

/// The heading of WGSL in `docs/open-points.md`.
const POINTS: &str = "WebGPU Shading Language";

impl Known {
    /// Read them at the root of the repository, for the libraries in some directories with the text of the generated modules.
    pub fn read(root: &Path, libraries: &[&str], generated: &[(String, String)]) -> Result<Known> {
        let mut issues = BTreeSet::new();
        for entry in std::fs::read_dir(root.join("docs/spec-issues")).context("reading docs/spec-issues")? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            issues.extend(name.strip_suffix(".md").map(str::to_string));
        }
        let points =
            std::fs::read_to_string(root.join("docs/open-points.md")).context("docs/open-points.md")?;
        let mut lean = Declarations::default();
        for library in libraries {
            lean.read(&root.join(library))?;
        }
        generated.iter().for_each(|(_, text)| lean.add_generated(text));
        Ok(Known { lean, points: sections_of(&points), issues, ..Known::default() })
    }

    /// Fail unless a mark names what there is. It is in the section with this id.
    fn check(&self, mark: &Mark, section: &str) -> Result<()> {
        for id in mark.ids() {
            ensure!(self.ids.contains_key(id), "the text has no `{id}`");
        }
        match mark {
            Mark::Lean(names) => {
                for name in names {
                    ensure!(self.lean.said(name).is_some(), "no Lean is called `{name}`");
                }
            }
            Mark::Issue(pages) => {
                for page in pages {
                    ensure!(self.issues.contains(page), "docs/spec-issues has no page `{page}`");
                }
            }
            Mark::Choice(ids) => {
                for id in own_or(ids, section) {
                    let number = self.ids.get(&id).with_context(|| format!("the text has no `{id}`"))?;
                    ensure!(
                        self.points.contains(number),
                        "docs/open-points.md says nothing about §{number}, `{id}`"
                    );
                }
            }
            Mark::Data(ids) => {
                for id in own_or(ids, section) {
                    ensure!(self.data.contains_key(&id), "nothing is generated for `{id}`");
                }
            }
            Mark::Words(_) | Mark::Steps(_) => bail!("WGSL's text has no such marks"),
            Mark::Text(_) | Mark::Reader | Mark::Head | Mark::Out(_) => {}
        }
        Ok(())
    }

    /// What some marks of a unit in a section name in Lean, written by hand or generated.
    fn lean_of(&self, marks: &[Mark], section: &str) -> Vec<&str> {
        let mut out = Vec::new();
        for mark in marks {
            match mark {
                Mark::Lean(names) => out.extend(names.iter().filter_map(|name| self.lean.said(name))),
                Mark::Data(ids) => {
                    let ids = own_or(ids, section);
                    out.extend(ids.iter().filter_map(|id| self.data.get(id)).map(String::as_str));
                }
                _ => {}
            }
        }
        out
    }
}

/// The sections that a mark names, or that of its unit where it names none.
fn own_or(ids: &[String], section: &str) -> Vec<String> {
    if ids.is_empty() { vec![section.to_string()] } else { ids.to_vec() }
}

/// The numbers of the sections in the first cells of the rows below the heading of the text.
fn sections_of(points: &str) -> BTreeSet<String> {
    let own = points.split("\n## ").find(|section| section.starts_with(POINTS)).unwrap_or_default();
    let mut out = BTreeSet::new();
    for cell in own.lines().filter_map(|line| line.strip_prefix("| ")?.split(" |").next()) {
        for rest in cell.split('§').skip(1) {
            let end = rest.find(|c: char| !c.is_ascii_digit() && c != '.').unwrap_or(rest.len());
            out.insert(rest[..end].trim_end_matches('.').to_string());
        }
    }
    out
}

/// What a unit is here.
pub struct Tied {
    pub mark: Option<String>,
    /// What a second agent reads beside its words.
    pub as_: String,
    /// The number of both.
    pub number: u64,
    pub is_read: bool,
    /// What it waits for when nobody else has read it (`units::marks::second`).
    pub second: &'static str,
    /// Why it is not to be done, if the mark says so.
    pub excluded: Option<String>,
    /// The other parts of texts that its mark names.
    pub uses: Vec<String>,
}

/// The marks and the readings of a version of the text.
pub struct Marks {
    known: Known,
    quotations: Quotations,
    marks: BTreeMap<String, (String, String)>,
    readings: Readings,
}

/// The file with the marks, beside the phrasebook.
pub const FILE: &str = "marks.txt";

/// What is in it.
pub fn written(data: &Path) -> Result<String> {
    let path = data.join(FILE);
    if !path.is_file() {
        return Ok(String::new());
    }
    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
}

impl Marks {
    /// Read them, or take others in their place.
    pub fn read(data: &Path, marked: Option<&str>, known: Known, quotations: Quotations) -> Result<Marks> {
        let text = marked.map_or_else(|| written(data), |text| Ok(text.to_string()))?;
        let marks = read_marks(&text).with_context(|| format!("in {}", data.join(FILE).display()))?;
        Ok(Marks { known, quotations, marks, readings: Readings::at(data)? })
    }

    /// What the page has: the ids that marks can name, what is generated for them, and the texts of its paragraphs with their headings.
    pub fn know<'a>(
        &mut self,
        ids: BTreeMap<String, String>,
        data: BTreeMap<String, String>,
        texts: impl Iterator<Item = (&'a str, &'a str)>,
    ) {
        let mut headings: BTreeMap<Vec<String>, BTreeSet<&str>> = BTreeMap::new();
        for (text, heading) in texts {
            headings.entry(words(text)).or_default().insert(heading);
        }
        let shared = headings.into_iter().filter(|(_, of)| of.len() > 1).map(|(words, _)| words).collect();
        self.known = Known { ids, data, shared, ..std::mem::take(&mut self.known) };
    }

    /// What ties a unit, which says some texts, in the section with an id. Nothing, if nobody has said it yet.
    pub fn tie(&self, unit: &str, section: &str, texts: &[String]) -> Result<Option<Tied>> {
        let says = texts.join("\n");
        let (mark, as_, all) = match self.marks.get(unit) {
            Some((mark, begins)) => {
                let line = says.split_whitespace().collect::<Vec<_>>().join(" ");
                ensure!(line.starts_with(begins), "the words of {unit} are others: {}", beginning(&says));
                let all = marks::marks(mark).with_context(|| unit.to_string())?;
                for one in &all {
                    self.known.check(one, section).with_context(|| format!("the mark of {unit}"))?;
                }
                let lean = self.known.lean_of(&all, section).join("\n");
                (Some(mark.clone()), format!("{mark}\n{lean}").trim_end().to_string(), all)
            }
            None if texts.iter().any(|text| self.known.shared.contains(&words(text))) => return Ok(None),
            None => match self.quotations.beside(texts) {
                Some(code) => (None, code, vec![]),
                None => return Ok(None),
            },
        };
        // The line of a comment is no part of what is read.
        let read: Vec<&str> = as_.lines().filter(|line| !is_place(line)).collect();
        let number = number_of(&format!("{says}\n{}", read.join("\n")));
        let excluded = marks::nothing(&all).map(str::to_string);
        let uses = all.iter().flat_map(|mark| match mark {
            Mark::Data(ids) => ids.iter().map(|id| format!("wgsl:{id}")).collect(),
            Mark::Text(section) => vec![section.replacen('#', ":", 1)],
            _ => vec![],
        });
        // Without a mark it is quoted by what stands beside it.
        let is_held = mark.is_none()
            || self.readings.had(unit, number)
            || self.known.lean.hold(&all, &Sentence::of_itself(&says, unit, !unit.contains("/table-")));
        Ok(Some(Tied {
            is_read: self.readings.has(unit, number),
            second: marks::second(&all, is_held),
            uses: uses.collect(),
            mark,
            as_,
            number,
            excluded,
        }))
    }

    /// What ties a unit that `gen` reads: the Lean that it writes for it, or the rule of the grammar as it is printed back.
    pub fn generated(&self, unit: &str, says: &str, lean: &str) -> Tied {
        let number = number_of(&format!("{says}\n{lean}"));
        Tied {
            is_read: self.readings.has(unit, number),
            uses: vec![],
            mark: None,
            as_: lean.to_string(),
            number,
            second: SECOND,
            excluded: None,
        }
    }

    /// The words of a text that are not quoted, if some are.
    pub fn missing(&self, text: &str) -> Option<String> {
        self.quotations.missing(text)
    }

    /// Fail if a mark or a reading is of a unit that is not there.
    pub fn are_of(&self, units: &BTreeSet<String>) -> Result<()> {
        let gone: Vec<&String> = self.marks.keys().filter(|unit| !units.contains(*unit)).collect();
        ensure!(gone.is_empty(), "marks.txt has units that the text does not have: {gone:?}");
        let gone = self.readings.gone(units);
        ensure!(gone.is_empty(), "readings.txt has units that the text does not have: {gone:?}");
        Ok(())
    }

    /// Whether somebody has read a unit when it was something else.
    pub fn was_read(&self, unit: &str, number: u64) -> bool {
        self.readings.had(unit, number)
    }
}

/// Whether a line says where a quotation is: `Check/Names.lean:12`.
fn is_place(line: &str) -> bool {
    line.rsplit_once(".lean:").is_some_and(|(_, line)| line.chars().all(|c| c.is_ascii_digit()))
}

/// The lines of `marks.txt`, or of a file with some of them.
fn read_marks(text: &str) -> Result<BTreeMap<String, (String, String)>> {
    let mut out = BTreeMap::new();
    let mut lines = text.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty());
    while let Some(line) = lines.next() {
        let (unit, mark) =
            line.split_once(' ').with_context(|| format!("not a unit with its mark: {line}"))?;
        let words = lines.next().and_then(|line| line.strip_prefix("  "));
        let words = words.with_context(|| format!("no words under {unit}"))?;
        let before = out.insert(unit.to_string(), (mark.to_string(), words.to_string()));
        ensure!(before.is_none(), "{unit} has two marks");
    }
    Ok(out)
}

/// Put marks into the text of `marks.txt`, from lines `<unit> <mark>`; under each can stand some of the first words of the unit, which then have to be
/// there. `-` in the place of the mark takes one away. `intro/prose-3..7` is each of these units that is there, and `~` in a name of Lean
/// stands for `Shaders.Wgsl.`. `says` has the words of all units, in the order of the text.
pub fn mark(before: &str, says: &[(String, String)], new: &str) -> Result<(usize, String)> {
    let mut all = read_marks(before)?;
    let words: BTreeMap<&str, &str> =
        says.iter().map(|(unit, says)| (unit.as_str(), says.as_str())).collect();
    let mut count = 0;
    let mut lines = new.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()).peekable();
    while let Some(line) = lines.next() {
        let (unit, mark) =
            line.split_once(' ').with_context(|| format!("not a unit with its mark: {line}"))?;
        let mark = mark.replace('~', "Shaders.Wgsl.");
        let begins = lines.next_if(|line| line.starts_with("  "));
        for unit in units_in(unit, &words)? {
            let own = *words.get(unit.as_str()).with_context(|| format!("the text has no unit `{unit}`"))?;
            if let Some(begins) = begins {
                let line = own.split_whitespace().collect::<Vec<_>>().join(" ");
                ensure!(line.starts_with(begins.trim()), "{unit} has other words: {}", beginning(own));
            }
            if mark == "-" {
                all.remove(&unit);
            } else {
                marks::marks(&mark)?;
                all.insert(unit, (mark.clone(), beginning(own)));
            }
            count += 1;
        }
    }
    let mut out = HEAD_OF_MARKS.to_string();
    for (unit, _) in says {
        if let Some((mark, words)) = all.get(unit) {
            out += &format!("{unit} {mark}\n  {words}\n");
        }
    }
    Ok((count, out))
}

/// The units that a line names: one, or `intro/prose-3..7`.
fn units_in(name: &str, all: &BTreeMap<&str, &str>) -> Result<Vec<String>> {
    let range = name.rsplit_once('-').and_then(|(kind, numbers)| {
        let (first, last) = numbers.split_once("..")?;
        Some((kind, first.parse::<usize>().ok()?, last.parse::<usize>().ok()?))
    });
    let Some((kind, first, last)) = range else { return Ok(vec![name.to_string()]) };
    let units: Vec<String> = (first..=last)
        .map(|n| format!("{kind}-{n}"))
        .filter(|unit| all.contains_key(unit.as_str()))
        .collect();
    ensure!(units.first().is_some_and(|unit| *unit == format!("{kind}-{first}")), "the text has no `{name}`");
    ensure!(units.last().is_some_and(|unit| *unit == format!("{kind}-{last}")), "the text has no `{name}`");
    Ok(units)
}

/// Say that a lane has read some units as they are.
pub fn agree(data: &Path, lane: &str, read: &[(String, u64)], there: &BTreeSet<String>) -> Result<()> {
    let mut readings = Readings::at(data)?;
    read.iter().for_each(|(unit, number)| readings.add(unit, *number, lane));
    readings.keep(there);
    readings.write_with(data, HEAD_OF_READINGS)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR3, spec 004 FR25: a text is tied to the Lean beside its quotations when they have all of its words, in one piece or in several.
    #[test]
    fn quotations_have_whole_texts() {
        let mut quotations = Quotations::default();
        quotations.add(
            "A.lean",
            "/-!\n“What the module says.”\n-/\n\n/-- §1: “A `thing` is one of: this, or … that other one.” And “no”. -/\ndef x := 1 -- §2: “It must\n-- not be so.”\ndef y := 2\n\n-- “This is above it.”\ndef z := 3\n",
        );
        let beside = |text: &str| quotations.beside(&[text.to_string()]);
        let of_x = "def x := 1 -- §2: “It must";
        assert_eq!(beside("A _thing_ is one of: this or"), Some(format!("A.lean:5\n{of_x}")));
        assert_eq!(beside("It must not be so"), Some(format!("A.lean:6\n{of_x}")));
        assert_eq!(beside("This is above it.").as_deref(), Some("A.lean:10\ndef z := 3"));
        assert!(beside("That other one.").is_some());
        // Nothing stands under the head of a module.
        assert_eq!(beside("What the module says."), None);
        for text in
            ["A thing is one of: this", "A thing is one of: this or that", "no", "", "is one of this or"]
        {
            assert_eq!(beside(text), None, "{text}");
        }
        assert_eq!(quotations.missing("A thing is one of: this or that").as_deref(), Some("that"));
        assert_eq!(quotations.missing("Nothing of it."), None);
    }

    /// spec 067 FR3, spec 010 FR12: a mark has the first words of its unit under it, and says what there is.
    #[test]
    fn marks_have_their_units() {
        let data = std::env::temp_dir().join(format!("wgsl-marks-{}", std::process::id()));
        std::fs::create_dir_all(&data).unwrap();
        let says = [
            ("a/prose-1", "It is so."),
            (
                "a/prose-2",
                "It is a thing\nof two lines, and of so many words that they do not all have a place here.",
            ),
        ];
        let says = says.map(|(unit, says)| (unit.to_string(), says.to_string()));
        let (count, text) = mark("", &says, "a/prose-1..2 reader\na/prose-1 A.x\n  It is\n").unwrap();
        assert_eq!(count, 3);
        assert!(text.ends_with("a/prose-1 A.x\n  It is so.\na/prose-2 reader\n  It is a thing of two lines, and of so many words that they do not all\n"));
        for wrong in [
            "a/prose-3 reader",
            "a/prose-1..3 reader",
            "a/prose-1 because",
            "a/prose-1 reader\n  It was",
            "a/prose-1",
        ] {
            assert!(mark(&text, &says, wrong).is_err(), "{wrong}");
        }
        std::fs::write(data.join(FILE), &text).unwrap();
        let marks_of = |marked: Option<&str>| {
            let mut lean = Declarations::default();
            lean.add("namespace A\ndef x := 1\nend A\n");
            let known = Known {
                lean,
                points: sections_of(
                    "# P\n\n## WebGPU Shading Language\n\n| Section | |\n| §1, §2.1. | It |\n\n## B\n| §3 | |\n",
                ),
                ..Known::default()
            };
            let mut quotations = Quotations::default();
            quotations
                .add("A.lean", "-- “It is said twice.”\ndef x := 1\n\n-- “It is said once.”\ndef y := 2\n");
            let mut marks = Marks::read(&data, marked, known, quotations).unwrap();
            let ids = [("a".to_string(), "1".to_string()), ("c".to_string(), "2".to_string())];
            let texts = [("It is said twice.", "a"), ("It is said, twice", "c"), ("It is said once.", "a")];
            marks.know(ids.into(), [("a".to_string(), "rows".to_string())].into(), texts.into_iter());
            marks
        };
        let tie = |unit: &str, says: &str| marks_of(None).tie(unit, "a", &[says.to_string()]);
        let first = tie("a/prose-1", "It is so.").unwrap().unwrap();
        assert_eq!((first.as_.as_str(), first.is_read), ("A.x\ndef x := 1", false));
        assert_eq!(
            tie("a/prose-2", &says[1].1).unwrap().unwrap().excluded.as_deref(),
            Some("it explains, and asks for nothing")
        );
        assert!(tie("a/prose-1", "It was so.").is_err() && tie("a/prose-3", "It is so.").unwrap().is_none());
        // A quotation of words that two sections have does not say which ones it means.
        assert!(tie("a/prose-4", "It is said once.").unwrap().is_some());
        assert!(tie("a/prose-4", "It is said twice.").unwrap().is_none());
        // A second agent reads it, and has to read it again when it is something else.
        let there: BTreeSet<String> = says.iter().map(|(unit, _)| unit.clone()).collect();
        agree(&data, "pdf", &[("a/prose-1".to_string(), first.number)], &there).unwrap();
        assert!(tie("a/prose-1", "It is so.").unwrap().unwrap().is_read);
        assert!(!tie("a/prose-1", "It is so. Always.").unwrap().unwrap().is_read);
        assert!(marks_of(None).are_of(&there).is_ok() && marks_of(None).are_of(&BTreeSet::new()).is_err());
        // Others can stand in the place of the file, which can name what is not there any more.
        let with = |new: &str| {
            let marks = marks_of(Some(&mark(&text, &says, new).unwrap().1));
            marks.tie("a/prose-1", "a", &["It is so.".to_string()])
        };
        let read = with("a/prose-1 choice; data a\na/prose-2 -\n").unwrap().unwrap();
        assert_eq!(
            (read.as_.as_str(), &read.uses[..]),
            ("choice; data a\nrows", &["wgsl:a".to_string()][..])
        );
        for wrong in ["choice b", "data b", "data c", "A.y", "issue c", "steps"] {
            assert!(with(&format!("a/prose-1 {wrong}")).is_err(), "{wrong}");
        }
        std::fs::remove_dir_all(&data).unwrap();
    }
}
