//! AV1's specification as it is written: files of Markdown, cut into sections with their numbers, and these into blocks. Nothing is dropped:
//! the blocks of a file, one after the other, are the file.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};

use crate::spec;
use crate::text::{self, Text};

/// The files of the text in its order. The rest of the directory is what the page is made with.
const FILES: &[&str] = &[
    "01.scope.md",
    "02.terms.md",
    "03.symbols.md",
    "04.conventions.md",
    "06.bitstream.syntax.md",
    "07.bitstream.semantics.md",
    "08.decoding.process.md",
    "09.parsing.process.md",
    "10.additional.tables.md",
    "annex.a.levels.md",
    "annex.b.superframes.md",
    "annex.c.experiments.md",
    "annex.d.large.scale.tile.md",
    "annex.e.decoder.model.md",
    "bibliography.md",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A table with syntax elements and their descriptors.
    Syntax,
    /// A block of code, without the lines around it.
    Code,
    /// Another table.
    Table,
    /// A paragraph, or an item of a list with its mark.
    Prose,
    /// Only for the reader, as the text says: `**Note:**`.
    Note,
    /// A drawing, or the picture of a formula.
    Picture,
    /// The number and the name of a table or a picture, which stand beside it.
    Caption,
    /// What the page does not show.
    Comment,
    Heading,
    /// The lines around code, what a block looks like, and empty lines.
    Space,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub kind: Kind,
    /// The line of its file where it begins, from 1.
    pub line: usize,
    /// How far it is indented.
    pub depth: usize,
    pub source: String,
    /// Its units, when the text counts all of its sentences, formulas and tables together. The others count those of each kind.
    pub units: Option<Units>,
}

/// The units that a block is, in a text that counts them all together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Units {
    /// The number of the first one in its section.
    pub first: usize,
    /// What each of them says: a sentence, or all of a formula or a table.
    pub parts: Vec<String>,
    /// The numbers of those that a mark calls heads although the text has a condition in them: nothing that is done may stand under one.
    pub cases: Vec<usize>,
}

impl Units {
    pub fn of(first: usize, parts: Vec<String>) -> Units {
        Units { first, parts, cases: vec![] }
    }

    pub fn has(&self, number: usize) -> bool {
        (self.first..self.first + self.parts.len()).contains(&number)
    }

    pub fn numbered(&self) -> impl Iterator<Item = (usize, &String)> {
        (self.first..).zip(&self.parts)
    }
}

#[derive(Clone, Debug)]
pub struct Section {
    /// `5.9.2`, `A.3`
    pub number: String,
    pub title: String,
    pub file: &'static str,
    /// Its heading is the first.
    pub blocks: Vec<Block>,
}

impl Section {
    /// Its blocks of some kinds, each with its number: which of these it is, or that of its first unit.
    pub fn numbered(&self, kinds: &[Kind]) -> impl Iterator<Item = (usize, &Block)> {
        let own = self.blocks.iter().filter(|block| kinds.contains(&block.kind));
        own.enumerate().map(|(at, block)| (block.units.as_ref().map_or(at + 1, |own| own.first), block))
    }

    /// The block of some kinds that has this number, or a unit with it.
    pub fn with(&self, kinds: &[Kind], number: usize) -> Option<&Block> {
        let is_it =
            |(at, block): &(usize, &Block)| block.units.as_ref().map_or(*at == number, |own| own.has(number));
        self.numbered(kinds).find(is_it).map(|(_, block)| block)
    }

    /// Whether its title says that it is informative, or that of a section that it is in.
    pub fn is_informative(&self, all: &[Section]) -> bool {
        let is_above = |own: &&Section| {
            self.number
                .strip_prefix(&*own.number)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        all.iter().filter(is_above).any(|own| own.title.to_lowercase().contains("(informative)"))
    }
}

/// The sections of the text in this directory.
pub fn sections(directory: &Path) -> Result<Vec<Section>> {
    let mut all = Vec::new();
    let mut numbers = Numbers::default();
    for &file in FILES {
        let path = directory.join(file);
        let source = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let blocks = blocks(&source).with_context(|| file.to_string())?;
        ensure!(
            blocks.iter().map(|block| &*block.source).collect::<String>() == source,
            "{file}: a part of it is lost"
        );
        for block in blocks {
            if block.kind == Kind::Heading {
                let (number, title) =
                    numbers.next(&block.source).with_context(|| format!("{file}:{}", block.line))?;
                all.push(Section { number, title, file, blocks: vec![] });
            }
            // A file can begin with empty lines, which are of the section before.
            if let Some(section) = all.last_mut() {
                section.blocks.push(block);
            }
        }
    }
    Ok(all)
}

/// AV1's specification, from its directory.
pub fn read(directory: &Path) -> Result<Text> {
    let sections = sections(directory)?;
    check(&sections, directory)?;
    text::read(&spec::AV1, sections)
}

/// The numbers of the sections, which the page counts.
#[derive(Default)]
struct Numbers {
    chapter: Option<String>,
    chapters: usize,
    annexes: usize,
    below: Vec<usize>,
}

impl Numbers {
    fn next(&mut self, heading: &str) -> Result<(String, String)> {
        let heading = heading.trim_end();
        let title = heading.trim_start_matches('#');
        let level = heading.len() - title.len();
        ensure!((2..=5).contains(&level), "a heading with {level} signs");
        let title = title.trim().to_string();
        if level == 2 {
            self.below.clear();
            // `Annex A: Profiles and levels`; the bibliography comes behind the annexes and has the next letter.
            let annex = title
                .strip_prefix("Annex ")
                .and_then(|rest| rest.split_once(':'))
                .map(|(letter, _)| letter.to_string());
            self.annexes += usize::from(annex.is_some());
            self.chapters += usize::from(annex.is_none() && self.annexes == 0);
            let letter =
                || char::from_digit(10 + self.annexes as u32, 36).map(|c| c.to_ascii_uppercase().to_string());
            self.chapter =
                if self.annexes == 0 { Some(self.chapters.to_string()) } else { annex.or_else(letter) };
        } else {
            let depth = level - 2;
            ensure!(depth <= self.below.len() + 1, "`{title}` is too deep");
            self.below.resize(depth, 0);
            self.below[depth - 1] += 1;
        }
        let number = self.chapter.iter().cloned().chain(self.below.iter().map(usize::to_string));
        Ok((number.collect::<Vec<_>>().join("."), title))
    }
}

/// Cut a file.
fn blocks(source: &str) -> Result<Vec<Block>> {
    let lines: Vec<&str> = source.split_inclusive('\n').collect();
    let mut all: Vec<Block> = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        let line = lines[at];
        let own = line.trim();
        let start = at;
        let until = |end: &dyn Fn(&str) -> bool| (start..lines.len()).find(|&at| end(lines[at].trim()));
        let kind = if own.is_empty() || own.starts_with("{:") {
            // What the last block looks like, over several lines when the brace is open.
            at = if own.starts_with("{:") {
                until(&|line| line.ends_with('}')).context("an open `{:`")?
            } else {
                at
            } + 1;
            match all.last_mut() {
                Some(last) if own.contains(".alert") && last.kind == Kind::Prose => note(&mut all),
                Some(last) if own.contains(".syntax") && last.kind == Kind::Table => last.kind = Kind::Syntax,
                _ => {}
            }
            Kind::Space
        } else if own.starts_with("~~~~") {
            let end = lines[at + 1..].iter().position(|line| line.trim().starts_with("~~~~"));
            let end = at + 1 + end.with_context(|| format!("line {}: code without an end", at + 1))?;
            let depth = depth(line);
            let mut push = |kind: Kind, from: usize, to: usize| {
                let source = lines[from..to].concat();
                all.push(Block { kind, line: from + 1, depth, source, units: None });
            };
            push(Kind::Space, at, at + 1);
            push(Kind::Code, at + 1, end);
            push(Kind::Space, end, end + 1);
            at = end + 1;
            continue;
        } else if own.starts_with('#') {
            at += 1;
            Kind::Heading
        } else if own.starts_with('|') {
            // One line of AV1's syntax has a part of the last one in front, and one has no bar.
            let is_in = |line: &str| line.trim_start().starts_with('|');
            while at < lines.len()
                && (is_in(lines[at])
                    || at + 1 < lines.len() && !lines[at].trim().is_empty() && is_in(lines[at + 1]))
            {
                at += 1;
            }
            Kind::Table
        } else if own == "{% comment %}" {
            at = until(&|line| line == "{% endcomment %}").context("an open comment")? + 1;
            Kind::Comment
        } else if own.starts_with('<') {
            while at < lines.len() && !lines[at].trim().is_empty() {
                at += 1;
            }
            Kind::Picture
        } else {
            // It ends where a line is empty, where another item begins and where something else does.
            at += 1;
            let ends = |line: &str| {
                let own = line.trim();
                own.is_empty()
                    || own.starts_with("{:")
                    || own.starts_with("~~~~")
                    || own.starts_with('|')
                    || mark(own).is_some()
            };
            while at < lines.len() && !ends(lines[at]) {
                at += 1;
            }
            Kind::Prose
        };
        ensure!(at > start, "line {}: nothing is read", start + 1);
        let source = lines[start..at].concat();
        all.push(Block { kind, line: start + 1, depth: depth(line), source, units: None });
    }
    Ok(all)
}

/// The last paragraphs are a note: from the one that says so.
fn note(all: &mut [Block]) {
    let is_start =
        |block: &Block| block.kind == Kind::Prose && block.source.trim_start().starts_with("**Note:**");
    if let Some(start) = all.iter().rposition(is_start) {
        // Nothing but its own paragraphs is in it.
        if all[start..].iter().all(|block| matches!(block.kind, Kind::Prose | Kind::Space)) {
            all[start..]
                .iter_mut()
                .filter(|block| block.kind == Kind::Prose)
                .for_each(|block| block.kind = Kind::Note);
        }
    }
}

fn depth(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// The mark of an item of a list, and what stands behind it: `*`, `-`, `1.`, `a.`, `iv.`.
pub fn mark(line: &str) -> Option<(&str, &str)> {
    let (mark, rest) = line.split_once(char::is_whitespace)?;
    let is_number = |own: &str| !own.is_empty() && own.chars().all(|c| c.is_ascii_digit());
    let is_letter = |own: &str| own.len() == 1 && own.chars().all(|c| c.is_ascii_lowercase());
    let is_roman = |own: &str| !own.is_empty() && own.chars().all(|c| "ivx".contains(c));
    let is_mark = matches!(mark, "*" | "-")
        || mark.strip_suffix('.').is_some_and(|own| is_number(own) || is_letter(own) || is_roman(own));
    is_mark.then(|| (mark, rest.trim_start()))
}

/// Whether a unit is there: `6.8.2/38`, `6.8.2/note-1`, `A.3/table-2`, `4.7/picture-1`, `E.4.1/steps-2`. In a text whose units are numbered through, a number alone can be that of a table or a formula, too.
pub fn has(all: &[Section], unit: &str) -> bool {
    let Some((section, own)) = unit.split_once('/') else { return false };
    let (kinds, number): (&[Kind], &str) = match own.split_once('-') {
        Some(("note", at)) => (&[Kind::Note], at),
        Some(("table", at)) => (&[Kind::Table], at),
        Some(("picture", at)) => (&[Kind::Picture], at),
        Some(("steps", at)) => (&[Kind::Code, Kind::Syntax], at),
        _ => (&[Kind::Prose], own),
    };
    let section = all.iter().find(|one| one.number == section);
    let is_other = |section: &Section, at: usize| {
        let of_all = |block: &Block| block.units.as_ref().is_some_and(|own| own.has(at));
        kinds == [Kind::Prose]
            && section.blocks.iter().any(|own| matches!(own.kind, Kind::Table | Kind::Code) && of_all(own))
    };
    let is_there = |section: &Section| {
        number.parse().is_ok_and(|at| section.with(kinds, at).is_some() || is_other(section, at))
    };
    section.is_some_and(is_there)
}

/// The error of a block, with its file and line.
pub fn at(section: &Section, block: &Block) -> String {
    format!("{} ({}:{})", section.number, section.file, block.line)
}

/// The file in which the text has the number of every section with the address that is made of its title.
const LINKS: &str = "section.links.md";

/// What that file has not followed: a section with a new title, and drawings of layers that came later.
const OLDER_TITLES: &[&str] = &["E.6.2"];
const UNLINKED: &[&str] = &["6.7.6.10", "6.7.6.11", "6.7.6.12", "6.7.6.13", "6.7.6.14", "6.7.6.15"];

/// Refuse sections with other numbers than the text cites them by.
pub fn check(all: &[Section], directory: &Path) -> Result<()> {
    let path = directory.join(LINKS);
    let links = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let mut count = 0;
    for line in links.lines().filter(|line| line.starts_with("[section ")) {
        let link = line.trim_start_matches("[section ").split_once("]: #");
        let (number, address) = link.with_context(|| format!("no link: {line}"))?;
        let own = all.iter().find(|section| section.number == number);
        let title = &own.with_context(|| format!("there is no section {number}"))?.title;
        let is_older = OLDER_TITLES.contains(&number);
        ensure!(
            is_older || is_address(address, title),
            "{number} is `{title}`, and the text links it as #{address}"
        );
        count += 1;
    }
    let unlinked = all.iter().filter(|section| UNLINKED.contains(&&*section.number)).count();
    ensure!(count + unlinked == all.len(), "{} sections, and links to {count} of them", all.len());
    Ok(())
}

/// Whether this is the address of a heading: its words in small letters. The second one of two alike has `-1` behind it.
fn is_address(address: &str, title: &str) -> bool {
    let own: String = title
        .chars()
        .filter_map(|c| match c {
            ' ' | '-' => Some('-'),
            _ if c.is_ascii_alphanumeric() || c == '_' => Some(c.to_ascii_lowercase()),
            _ => None,
        })
        .collect();
    let number = address.strip_prefix(&own).map(|rest| rest.trim_start_matches('-'));
    number.is_some_and(|number| number.chars().all(|c| c.is_ascii_digit()))
}

/// A section of our own.
#[cfg(test)]
pub fn section(number: &str, title: &str, source: &str) -> Section {
    Section { number: number.into(), title: title.into(), file: "own.md", blocks: blocks(source).unwrap() }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\n## Aaa\n\n### Bbb\n\nIt is\nso:\n\n  * one\n    line\n  * two\n\n~~~~~ c\na = 1\n~~~~~\n\n**Note:** No.\n\nNor this.\n{:.alert .alert-info }\n\n\
        | ---- | -- |\n| aa( ) { | **Type**\n| }\n{:.syntax }\n\n| a | b |\n{:.table\n  .small }\n\n<figure>\n  <img>\n</figure>\n\n{% comment %}\n\nNo\n{% endcomment %}\n";

    /// spec 068 FR21: a file is cut into blocks, and nothing of it is lost.
    #[test]
    fn blocks_are_the_file() {
        let all = blocks(TEXT).unwrap();
        assert_eq!(all.iter().map(|block| &*block.source).collect::<String>(), TEXT);
        let kinds: Vec<_> = all
            .iter()
            .filter(|block| block.kind != Kind::Space)
            .map(|block| (block.kind, block.line, block.depth))
            .collect();
        assert_eq!(
            kinds,
            [
                (Kind::Heading, 2, 0),
                (Kind::Heading, 4, 0),
                (Kind::Prose, 6, 0),
                (Kind::Prose, 9, 2),
                (Kind::Prose, 11, 2),
                (Kind::Code, 14, 0),
                (Kind::Note, 17, 0),
                (Kind::Note, 19, 0),
                (Kind::Syntax, 22, 0),
                (Kind::Table, 27, 0),
                (Kind::Picture, 31, 0),
                (Kind::Comment, 35, 0),
            ]
        );
        assert!(blocks("~~~~~ c\na = 1\n").is_err());
    }

    /// spec 068 FR9, FR21: an item of a list has a sign, a number, a letter or a small Roman number before it, and a word is none of these.
    #[test]
    fn items_have_small_roman_numbers() {
        for (line, own) in [
            ("* one", Some("*")),
            ("12. one", Some("12.")),
            ("b. one", Some("b.")),
            ("iv. one", Some("iv.")),
            ("viii. one", Some("viii.")),
            ("if. one", None),
            ("I. one", None),
            ("iv one", None),
        ] {
            assert_eq!(mark(line).map(|own| own.0), own, "{line}");
        }
    }

    /// spec 068 FR21: sections have the numbers that the text cites them by.
    #[test]
    fn sections_are_counted() {
        let mut numbers = Numbers::default();
        let titles = [
            "## A",
            "### B",
            "#### C",
            "#### D",
            "### E",
            "## F",
            "### G",
            "## Annex A: H",
            "### I",
            "## Bibliography",
        ];
        let all: Vec<String> = titles.iter().map(|title| numbers.next(title).unwrap().0).collect();
        assert_eq!(all, ["1", "1.1", "1.1.1", "1.1.2", "1.2", "2", "2.1", "A", "A.1", "B"]);
        assert!(numbers.next("##### J").is_err());
    }

    /// spec 068 FR21: the numbers of the sections are held to those that the text links.
    #[test]
    fn addresses_are_made_of_titles() {
        assert!(is_address("get-mv-projection-process", "Get MV projection process"));
        assert!(is_address("general-12", "General") && is_address("general", "General"));
        assert!(is_address("parsing-process-for-fn", "Parsing process for f(n)"));
        assert!(!is_address("general-obu", "General") && !is_address("gen", "General"));
    }

    /// spec 068 FR21: items of lists by their marks.
    #[test]
    fn marks_of_lists_are_read() {
        assert_eq!(mark("* one"), Some(("*", "one")));
        assert_eq!(mark("12.  one two"), Some(("12.", "one two")));
        assert_eq!(mark("b. x"), Some(("b.", "x")));
        assert_eq!((mark("If a is"), mark("1.5"), mark("ab. x"), mark("*")), (None, None, None, None));
    }
}
