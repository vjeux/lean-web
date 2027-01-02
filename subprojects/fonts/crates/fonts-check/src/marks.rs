//! What each part of the pages is here that no comment of the library calls by its number (spec 004 FR25; `units::marks` says what a mark is, and `fonts_pages::parts` what a part).
//!
//! `spec-data/opentype/<version>/marks.txt` has a line for each: its address with `_` for each space, a number for its words, and the mark.
//!
//! ```text
//! base#baseline-values/2 0f3a9c21 Fonts.Base.Axis.baseline
//! hhea#/4 77b0c4de Fonts.Rules.boundsOfGlyphsWithContours
//! base#example-5-basecoordformat1-table/1 5d21c08a reader
//! ```
//!
//! A mark is for its own part. None is for a section, for that would say nothing of each of its sentences (spec 006 DEC-26). One with the mark `open` has been looked at, and says something that Lean still has to say:
//! its unit waits for that.
//!
//! The words themselves are not in it: `fonts-check units <address>` prints them from the page. A part with a mark is done when `readings.txt` has who has read it beside the one who wrote it. Before that it is written only
//! where something besides the mark holds the Lean to it (`units::marks::Declarations::hold`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use units::marks::{Declarations, Mark, Readings, Sentence, in_one_word, marks, nothing, number_of, second};

const FILE: &str = "marks.txt";

const HEAD: &str = "\
# What makes true what the pages of the OpenType specification say: a part of a section or of a table by its number there, a number for its words, and the mark (docs/notation.md, \"Sentences outside the lists\").
# `fonts-check mark <file>` writes it, from lines `<address> <mark>`, and `fonts-check units <address>` prints the words.
";

/// Whose definitions a mark can name: this library, and those that it uses.
const LEAN: [&str; 4] = [
    "subprojects/fonts/lean",
    "subprojects/raster/lean",
    "subprojects/unicode/lean",
    "subprojects/compression/lean",
];

/// The modules that are generated from the pages, with commands of the library in the place of Lean's own.
const GENERATED: &str = "subprojects/fonts/lean/Fonts/Gen";

/// A line of the file.
struct Line {
    number: u32,
    marks: Vec<Mark>,
    text: String,
}

/// What a part has whose Lean is still to be written.
const OPEN: &str = "open";

fn read(mark: &str) -> Result<Vec<Mark>> {
    if mark == OPEN { Ok(Vec::new()) } else { marks(mark) }
}

/// Everything that marks say, and everything that they can name.
#[derive(Default)]
pub struct Marks {
    /// By the address in one word.
    lines: BTreeMap<String, Line>,
    lean: Declarations,
    readings: Readings,
    /// The section about fonts of `docs/open-points.md`.
    points: String,
    /// The pages of `docs/spec-issues/`.
    issues: BTreeSet<String>,
    /// The lines with an address as it was until Jan 2 2027.
    old: Vec<String>,
}

/// A number for some words, which is another one when they are.
pub fn number(words: &str) -> u32 {
    let line = words.split_whitespace().collect::<Vec<_>>().join(" ");
    number_of(&line) as u32
}

/// Whether an address has a number as it was until Jan 2 2027, `gvar#processing:2`.
pub fn is_old(address: &str) -> bool {
    let own = address.rsplit_once(':').filter(|(place, _)| place.contains(['#', '/']));
    own.is_some_and(|(_, at)| numbers(at).is_some())
}

/// The numbers behind the address of a section or a table: `3`, `2,4`, `3 to 5`, `2-4, 6 and 8`.
pub fn numbers(text: &str) -> Option<BTreeSet<usize>> {
    let mut found = BTreeSet::new();
    for one in text.split(',').flat_map(|some| some.split(" and ")) {
        let (first, last) = one.split_once(" to ").or_else(|| one.split_once('-')).unwrap_or((one, one));
        let (first, last): (usize, usize) = (first.trim().parse().ok()?, last.trim().parse().ok()?);
        found.extend(Some(first..=last).filter(|all| first > 0 && !all.is_empty())?);
    }
    Some(found)
}

/// What a part is by its mark.
pub struct Tied {
    pub mark: String,
    /// The number of its words, the mark and the Lean that it names.
    pub number: u64,
    pub is_read: bool,
    /// Whether the Lean is still to be written.
    pub is_open: bool,
    /// What it waits for as long as nobody else has read it.
    pub waits: &'static str,
    /// Why nothing of it has to be here, if the mark says so.
    pub nothing: Option<&'static str>,
    /// What a second agent reads beside the words.
    pub says: String,
}

impl Marks {
    /// The marks of a version, or others in their place, with what they can name in the repository.
    pub fn read(root: &Path, version: &str, marked: Option<&str>, points: String) -> Result<Marks> {
        let data = directory(root, version);
        let text = marked.map_or_else(|| written(&data), |text| Ok(text.to_string()))?;
        let mut lean = Declarations::default();
        for library in LEAN {
            lean.read(&root.join(library))?;
        }
        for entry in std::fs::read_dir(root.join(GENERATED)).context(GENERATED)? {
            lean.add_generated(&plain(&std::fs::read_to_string(entry?.path())?));
        }
        let mut issues = BTreeSet::new();
        for entry in std::fs::read_dir(root.join("docs/spec-issues")).context("docs/spec-issues")? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            issues.extend(name.strip_suffix(".md").map(str::to_string));
        }
        let (text, old) = without_old(&text);
        let all = Marks { lines: lines(&text)?, lean, readings: Readings::at(&data)?, points, issues, old };
        for (address, line) in &all.lines {
            for mark in &line.marks {
                all.check(address, mark).with_context(|| format!("the mark of {address}"))?;
            }
        }
        Ok(all)
    }

    /// Fail unless a mark names what there is.
    fn check(&self, address: &str, mark: &Mark) -> Result<()> {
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
            Mark::Choice(of) => {
                let section = address.rsplit_once('/').map_or(address, |(section, _)| section).to_string();
                for section in if of.is_empty() { std::slice::from_ref(&section) } else { of } {
                    ensure!(
                        in_one_word(&self.points).contains(&format!("`{section}")),
                        "docs/open-points.md does not cite `{section}`"
                    );
                }
            }
            Mark::Data(_) | Mark::Words(_) | Mark::Steps(_) => {
                bail!("the pages of OpenType have no such marks")
            }
            Mark::Text(_) | Mark::Reader | Mark::Head | Mark::Out(_) => {}
        }
        Ok(())
    }

    /// What a part with this address is by its mark, if it has one, which has to be of these words. `is_all` says whether the address of its section means this part, too: it is the only one, or no sentence.
    pub fn tie(&self, address: &str, words: &str, is_all: bool) -> Result<Option<Tied>> {
        let Some(line) = self.lines.get(&in_one_word(address)) else { return Ok(None) };
        let own = number(words);
        ensure!(
            line.number == own,
            "the words of {address} are others than those that its mark is about: {own:08x}"
        );
        let mut says = format!("= {}\n", line.text);
        for name in
            line.marks.iter().flat_map(|mark| if let Mark::Lean(names) = mark { &names[..] } else { &[] })
        {
            says += self.lean.said(name).unwrap_or_default();
            says.push('\n');
        }
        let (whole, at) = address.rsplit_once('/').context("a mark is of a part")?;
        let sentence = Sentence::of_unit(words, whole, at.parse()?, is_all);
        let number = number_of(&format!("{words}\n{says}"));
        let is_held = self.readings.had(address, number) || self.lean.hold(&line.marks, &sentence);
        Ok(Some(Tied {
            mark: line.text.clone(),
            number,
            is_read: self.readings.has(address, number),
            is_open: line.marks.is_empty(),
            waits: second(&line.marks, is_held),
            nothing: nothing(&line.marks),
            says,
        }))
    }

    /// The lines whose addresses are as they were until Jan 2 2027.
    pub fn old(&self) -> &[String] {
        &self.old
    }

    /// Fail if a mark is of something that the pages do not have.
    pub fn are_of(&self, addresses: &BTreeSet<&str>) -> Result<()> {
        let addresses: BTreeSet<String> = addresses.iter().map(|address| in_one_word(address)).collect();
        let is_gone = |address: &&String| !addresses.contains(*address);
        let gone: Vec<&String> = self.lines.keys().filter(is_gone).collect();
        ensure!(gone.is_empty(), "{FILE} has addresses that no page has: {gone:?}");
        Ok(())
    }
}

fn directory(root: &Path, version: &str) -> std::path::PathBuf {
    root.join("subprojects/fonts/spec-data/opentype").join(version)
}

fn written(data: &Path) -> Result<String> {
    let path = data.join(FILE);
    if !path.is_file() {
        return Ok(String::new());
    }
    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
}

/// The lines with an address that ends in the number of a part, and the others: until Jan 2 2027 a mark was of a whole section or of a number that counted otherwise, and had spaces in its address. Such a file is read where
/// `coverage --check` counts a commit from before, and its marks say nothing of any part.
pub fn without_old(text: &str) -> (String, Vec<String>) {
    let is_of_now = |line: &&str| {
        let mut words = line.split(' ');
        let own = words.next().and_then(|address| address.rsplit_once('/'));
        let is_part = own.is_some_and(|(_, at)| at.parse::<usize>().is_ok());
        line.starts_with('#')
            || line.trim().is_empty()
            || is_part && words.next().is_some_and(|word| word.len() == 8)
    };
    let (now, old): (Vec<&str>, Vec<&str>) = text.lines().partition(is_of_now);
    (now.join("\n"), old.into_iter().map(str::to_string).collect())
}

/// The lines of the file: an address, a number of eight digits for the words, and the mark.
fn lines(text: &str) -> Result<BTreeMap<String, Line>> {
    let mut out = BTreeMap::new();
    for line in text.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let parts: Vec<&str> = line.splitn(3, ' ').collect();
        let [address, number, mark] = parts[..] else { bail!("`{line}` is no mark") };
        ensure!(number.len() == 8, "no number in `{line}`");
        let own = Line {
            number: u32::from_str_radix(number, 16).with_context(|| format!("no number in `{line}`"))?,
            marks: read(mark).with_context(|| address.to_string())?,
            text: mark.to_string(),
        };
        ensure!(out.insert(address.to_string(), own).is_none(), "{address} has two marks");
    }
    Ok(out)
}

/// The commands of `Fonts.Record` as Lean's own, for whoever looks for declarations.
fn plain(module: &str) -> String {
    let mut out = String::new();
    for line in module.lines() {
        let word = line.split(' ').next().unwrap_or_default();
        let own = match word {
            "record" | "table_of" => line.replacen(word, "structure", 1),
            "variants" => line.replacen(word, "inductive", 1),
            _ => line.to_string(),
        };
        out += &own;
        out.push('\n');
    }
    out
}

/// Put marks into the file, from lines `<address> <mark>`, where an address can have several numbers, `gvar#processing/2-5,7`, and has `_` for each space; `-` in the place of a mark takes one away, and `~` in a name of Lean stands for `Fonts.`.
/// `says` has the words of every address, in the order of the pages.
pub fn mark(root: &Path, version: &str, says: &[(String, String)], new: &str) -> Result<usize> {
    let data = directory(root, version);
    let mut all: BTreeMap<String, String> =
        lines(&written(&data)?)?.into_iter().map(|(address, line)| (address, line.text)).collect();
    let says: Vec<(String, &str)> =
        says.iter().map(|(address, says)| (in_one_word(address), says.as_str())).collect();
    let there: BTreeSet<&str> = says.iter().map(|(address, _)| address.as_str()).collect();
    let mut count = 0;
    for line in new.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let (own, text) = line.split_once(' ').with_context(|| format!("no mark in `{line}`"))?;
        let (whole, own) = own.rsplit_once('/').with_context(|| format!("`{line}` is about no part"))?;
        let own = numbers(own).with_context(|| format!("`{line}` is about no part"))?;
        let text = text.trim().replace('~', "Fonts.");
        for address in own.into_iter().map(|at| format!("{whole}/{at}")) {
            ensure!(there.contains(address.as_str()), "no page has `{address}`");
            if text == "-" {
                all.remove(&address);
            } else {
                read(&text).with_context(|| address.clone())?;
                all.insert(address, text.clone());
            }
            count += 1;
        }
    }
    let mut out = HEAD.to_string();
    for (address, words) in &says {
        if let Some(mark) = all.get(address) {
            out += &format!("{address} {:08x} {mark}\n", number(words));
        }
    }
    // What the new ones name has to be there.
    Marks::read(root, version, Some(&out), crate::coverage::points(root)?)?;
    let path = data.join(FILE);
    std::fs::write(&path, out).with_context(|| format!("writing {}", path.display()))?;
    Ok(count)
}

#[cfg(test)]
impl Marks {
    pub fn read_by(&mut self, readings: Readings) {
        self.readings = readings;
    }
}

/// Marks for a test, with what they can name.
#[cfg(test)]
pub fn of(text: &str, lean: &str) -> Result<Marks> {
    let mut all =
        Marks { lines: lines(text)?, points: "| `a#open:1` | It |".to_string(), ..Marks::default() };
    all.lean.add(&plain(lean));
    all.issues.insert("a-slip".to_string());
    for (address, line) in &all.lines {
        line.marks.iter().try_for_each(|mark| all.check(address, mark))?;
    }
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;
    use units::marks::{MARKED, SECOND, SECOND_OF_NOTHING};

    const LEAN: &str = "namespace Fonts\n\n/-- One. -/\nrecord Head in \"head\" \"\" where\n  version : uint16\n\ntable_of Bits in \"head\" \"flags\" where\n  \
                        BOLD := 0x01\n\ndef f : Nat := 1\n\nend Fonts\n";

    /// spec 004 FR25, spec 064 FR23: a mark names what there is, its words are those of the page, and an address can have spaces.
    #[test]
    fn marks_of_pages_name_what_there_is() {
        let of = |text: &str| of(text, LEAN);
        let words = "It must be so.";
        let line = |mark: &str| format!("a/A_header,_1.0/2 {:08x} {mark}\n", number(words));
        for mark in [
            "Fonts.f",
            "Fonts.Head, Fonts.Head.version",
            "Fonts.Bits.BOLD",
            "reader",
            "issue a-slip",
            "text rfc3986#5",
        ] {
            let all = of(&line(mark)).unwrap();
            let own = all.tie("a/A header, 1.0/2", "It  must be\nso.", false).unwrap().unwrap();
            assert!(own.mark == mark && !own.is_read && !own.is_open, "{mark}");
            assert!(all.tie("a/A header, 1.0/2", "It must be so!", false).is_err());
            assert!(all.tie("a#b/1", words, false).unwrap().is_none());
        }
        for mark in ["Fonts.g", "issue another", "data", "because", "choice", "reader; Fonts.f", ""] {
            assert!(of(&line(mark)).is_err(), "{mark}");
        }
        assert!(of("a#open/1 00000000 choice\na#b/1 00000000 choice a#open\n").is_ok());
        assert!(of(&line("open")).unwrap().tie("a/A header, 1.0/2", words, false).unwrap().unwrap().is_open);
        assert!(of("a#b/1 reader\n").is_err() && of("a#b/1 00000000 reader\na#b/1 00000000 head\n").is_err());
    }

    /// spec 004 FR25, spec 006 DEC-26: a mark is worth something by itself where the Lean is held to its very sentence, by the number of that or by its words; and a reading is of the words, the mark and the Lean that it
    /// names, so that one that changes has to be read again.
    #[test]
    fn marks_wait_for_what_holds_them() {
        let words = "The lid of a box is as blue as the sky is.";
        let of = |comment: &str, mark: &str, is_all: bool| {
            let lean = format!("namespace Fonts\n/-- {comment} -/\ndef f : Nat := 1\nend Fonts\n");
            let all = of(&format!("a#b/2 {:08x} {mark}\n", number(words)), &lean).unwrap();
            all.tie("a#b/2", words, is_all).unwrap().unwrap()
        };
        let waits = |comment: &str| of(comment, "Fonts.f", false).waits;
        for comment in ["`a#b/2`", "`a#b/1,2`", "`a#b/1 to 3`", "\"as blue as the sky is\" (`a#b`)"] {
            assert_eq!(waits(comment), SECOND, "{comment}");
        }
        for comment in ["`a#b`", "`a#b/3`", "`a#b/12`", "A lid (`a#b/1`) is \"blue\"."] {
            assert_eq!(waits(comment), MARKED, "{comment}");
        }
        assert_eq!(of("`a#b`", "Fonts.f", true).waits, SECOND);
        let nothing = of("", "reader", false);
        assert!(nothing.waits == SECOND_OF_NOTHING && nothing.nothing.is_some());
        let first = of("`a#b/2`", "Fonts.f", false).number;
        assert_eq!(first, of("`a#b/2`", "Fonts.f", true).number);
        assert!(first != of("`a#b/2`.", "Fonts.f", false).number && first != nothing.number);
    }

    /// spec 004 FR25: several parts of a section have one line in what somebody writes, and one each in the file.
    #[test]
    fn several_parts_have_one_line() {
        let of = |text: &str| numbers(text).map(|all| all.into_iter().collect::<Vec<_>>());
        assert_eq!(of("2-4,6 and 8"), Some(vec![2, 3, 4, 6, 8]));
        assert_eq!((of("3 to 5"), of("7")), (Some(vec![3, 4, 5]), Some(vec![7])));
        for wrong in ["", "a", "0", "5-3", "1,", "1.5"] {
            assert_eq!(of(wrong), None, "{wrong}");
        }
    }
}
