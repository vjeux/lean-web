//! What each paragraph is here of a text whose words may not stand in this repository (spec 066 FR18, spec 010 FR12, spec 004 FR25).
//!
//! `marks.txt`, beside the corrections of a text, has a line for each unit that no program reads: its name, a number for its words, and its mark
//! (`units::marks`).
//!
//! ```text
//! A.2.1.paragraph-1 1a2b3c4d Images.Jpeg.Scan.mcu
//! ```
//!
//! The number changes with the words, so a mark is never one of other words. `images-texts units` prints the words beside the mark and the Lean, and
//! `readings.txt` has who has read these beside the one who wrote them.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use units::marks::{self, Declarations, Mark, Readings, Sentence, number_of};

use crate::jpeg::flow::number;

const FILE: &str = "marks.txt";

/// Where the library is whose names a mark can have beside those of this one, from the root of the repository.
const COMPRESSION: &str = "subprojects/compression/lean/Compression";

const HEAD: &str = "\
# What each paragraph of this text is here: the unit, a number for its words, and its mark (docs/notation.md, \"Sentences outside the
# lists\"). `images-texts mark <text> <file>` writes it, and `images-texts units <text>` shows the words, for they may not stand here.
";

const HEAD_OF_READINGS: &str = "\
# Who has read a unit and what it is here, or the Lean beside the comments that quote it, beside the one who wrote it: the unit, a number for both, and the lane.
# `images-texts agree <lane> <text> <unit> …` writes it. When a number changes, somebody has to read the unit again.
";

/// A unit as its text has it: its name and its words.
pub type Said = (String, String);

/// Everything that a mark can name.
#[derive(Default)]
pub struct Known {
    lean: Declarations,
    issues: BTreeSet<String>,
    /// The sections with a row in `docs/open-points.md`, for each text by a part of its heading there.
    points: String,
}

impl Known {
    /// Read them at the root of the repository, with the generated modules of a library.
    pub fn read(root: &Path, library: &Path, generated: &[(String, String)]) -> Result<Known> {
        let mut issues = BTreeSet::new();
        for entry in std::fs::read_dir(root.join("docs/spec-issues")).context("reading docs/spec-issues")? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            issues.extend(name.strip_suffix(".md").map(str::to_string));
        }
        let points =
            std::fs::read_to_string(root.join("docs/open-points.md")).context("docs/open-points.md")?;
        let mut lean = Declarations::of(&root.join(library))?;
        // A compressed part of an image is read by the library of compression.
        lean.read(&root.join(COMPRESSION))?;
        generated.iter().for_each(|(_, text)| lean.add_generated(text));
        Ok(Known { lean, issues, points })
    }

    /// Whether `docs/open-points.md` has a row of a place. `T.81 §A.3.3` is none of `T.81 §A.3`, nor of `T.81 §A.3.31`.
    fn has_point(&self, place: &str) -> bool {
        self.points.match_indices(place).any(|(at, _)| {
            let rest =
                self.points[at + place.len()..].strip_prefix('.').unwrap_or(&self.points[at + place.len()..]);
            !rest.starts_with(|c: char| c.is_alphanumeric())
        })
    }

    /// Fail unless a mark of a unit names what there is.
    fn check(&self, mark: &Mark) -> Result<()> {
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
            Mark::Choice(places) => {
                ensure!(
                    !places.is_empty(),
                    "a choice names its place in docs/open-points.md, as `T.81 §A.3.3`"
                );
                let place = places.join(", ");
                ensure!(self.has_point(&place), "docs/open-points.md says nothing about {place}");
            }
            Mark::Words(_) | Mark::Steps(_) | Mark::Data(_) => bail!("texts of images have no such marks"),
            Mark::Text(_) | Mark::Reader | Mark::Head | Mark::Out(_) => {}
        }
        Ok(())
    }
}

/// What a unit is here by its mark.
#[derive(Clone, Debug)]
pub struct Tied {
    pub mark: String,
    /// The Lean that the mark names.
    pub lean: String,
    /// The number of the words, the mark and the Lean.
    pub number: u64,
    pub is_read: bool,
    /// What it waits for when nobody else has read it (`units::marks::second`).
    pub second: &'static str,
    /// Why it is not to be done, if the mark says so.
    pub excluded: Option<String>,
    /// The parts of other texts that it names.
    pub uses: Vec<String>,
}

/// The marks and the readings of a text.
#[derive(Default)]
pub struct Marks {
    marks: BTreeMap<String, (u32, String)>,
    readings: Readings,
    data: PathBuf,
}

/// A mark as `marks.txt` has it, or without the number, as `mark` takes it.
fn line_of(line: &str) -> Result<(&str, Option<u32>, &str)> {
    let (unit, rest) = line.split_once(' ').with_context(|| format!("not a unit with its mark: {line}"))?;
    let (first, mark) = rest.split_once(' ').unwrap_or((rest, ""));
    match u32::from_str_radix(first, 16) {
        Ok(number) if first.len() == 8 && !mark.is_empty() => Ok((unit, Some(number), mark)),
        _ => Ok((unit, None, rest)),
    }
}

impl Marks {
    /// Those of a text, by the directory of its version.
    pub fn read(data: &Path) -> Result<Marks> {
        let path = data.join(FILE);
        let mut marks = BTreeMap::new();
        if path.is_file() {
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            for line in text.lines().filter(|line| !line.starts_with('#')) {
                let (unit, number, mark) = line_of(line)?;
                let number = number.with_context(|| format!("{unit} has no number"))?;
                let before = marks.insert(unit.to_string(), (number, mark.to_string()));
                ensure!(before.is_none(), "{unit} has two marks");
            }
        }
        Ok(Marks { marks, readings: Readings::at(data)?, data: data.to_path_buf() })
    }

    /// What a unit with these words is here; nothing, if nobody has said it yet.
    pub fn tie(&self, known: &Known, unit: &str, words: &str) -> Result<Option<Tied>> {
        let Some((own, mark)) = self.marks.get(unit) else { return Ok(None) };
        ensure!(
            *own == number(words),
            "the words of {unit} are others, with the number {:08x}",
            number(words)
        );
        let all = marks::marks(mark).with_context(|| unit.to_string())?;
        let mut lean = Vec::new();
        let mut uses = Vec::new();
        for one in &all {
            known.check(one).with_context(|| format!("the mark of {unit}"))?;
            match one {
                Mark::Lean(names) => lean.extend(names.iter().filter_map(|name| known.lean.said(name))),
                Mark::Text(section) => uses.push(section.replacen('#', ":", 1)),
                _ => {}
            }
        }
        let lean = lean.join("\n");
        let number = number_of(&format!("{words}\n{mark}\n{lean}"));
        // `10.3.1.paragraph-2` is called by its section, which has others, so that only what quotes it is about this one.
        let is_held = self.readings.had(unit, number)
            || known.lean.hold(&all, &Sentence::of_itself(words, unit, !unit.contains(".table-")));
        let second = marks::second(&all, is_held);
        Ok(Some(Tied {
            second,
            mark: mark.clone(),
            lean,
            number,
            is_read: self.readings.has(unit, number),
            excluded: marks::nothing(&all).map(str::to_string),
            uses,
        }))
    }

    /// The marks that are of no unit which waits for one.
    pub fn unused(&self, units: &[Said]) -> Vec<&str> {
        let there: BTreeSet<&str> = units.iter().map(|(unit, _)| unit.as_str()).collect();
        self.marks.keys().map(String::as_str).filter(|unit| !there.contains(unit)).collect()
    }

    /// Let marks follow their words, when the paragraphs of a text are counted otherwise than before: a mark whose unit has other words goes to the one in the same
    /// section that has its words and no right mark. Those whose words are nowhere are given back, and are none any more.
    fn follow(&mut self, units: &[Said]) -> Vec<String> {
        let section =
            |unit: &str| unit.rsplit_once('.').map_or(String::new(), |(section, _)| section.to_string());
        let numbers: BTreeMap<&str, u32> =
            units.iter().map(|(unit, words)| (unit.as_str(), number(words))).collect();
        let (right, wrong): (BTreeMap<_, _>, BTreeMap<_, _>) = std::mem::take(&mut self.marks)
            .into_iter()
            .partition(|(unit, (own, _))| numbers.get(unit.as_str()) == Some(own));
        self.marks = right;
        let mut lost = Vec::new();
        for (unit, (own, mark)) in wrong {
            let is_it = |(name, words): &&Said| {
                section(name) == section(&unit) && number(words) == own && !self.marks.contains_key(name)
            };
            match units.iter().find(is_it) {
                Some((name, _)) => drop(self.marks.insert(name.clone(), (own, mark))),
                None => lost.push(format!("{unit} {own:08x} {mark}")),
            }
        }
        lost
    }

    /// Take marks, from lines `<units> <mark>`; `-` in the place of the mark takes one away. `units` are all that wait for one, in the order of the text.
    pub fn mark(&mut self, units: &[Said], new: &str) -> Result<usize> {
        for lost in self.follow(units) {
            println!("no unit has these words any more: {lost}");
        }
        let mut count = 0;
        for line in new.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
            let (name, _, mark) = line_of(line)?;
            if mark != "-" {
                marks::marks(mark).with_context(|| line.to_string())?;
            }
            for (unit, words) in named(name, units)? {
                match mark {
                    "-" => drop(self.marks.remove(unit)),
                    mark => drop(self.marks.insert(unit.clone(), (number(words), mark.to_string()))),
                }
                count += 1;
            }
        }
        let mut out = HEAD.to_string();
        for (unit, _) in units {
            if let Some((number, mark)) = self.marks.get(unit) {
                out += &format!("{unit} {number:08x} {mark}\n");
            }
        }
        std::fs::create_dir_all(&self.data)?;
        std::fs::write(self.data.join(FILE), out)?;
        Ok(count)
    }

    /// Who has read what.
    pub fn readings(&self) -> &Readings {
        &self.readings
    }

    /// Say that a lane has read these units as they are.
    pub fn agree(&mut self, lane: &str, read: BTreeMap<String, u64>, there: &BTreeSet<String>) -> Result<()> {
        self.readings.sign(read, lane);
        self.readings.keep(there);
        self.readings.write_with(&self.data, HEAD_OF_READINGS)
    }
}

/// The units that a name means: one, `A.2.1.paragraph-1..3` for these of them that are there, or `3.1.*` for all that begin so.
pub fn named<'a>(name: &str, units: &'a [Said]) -> Result<Vec<&'a Said>> {
    let found: Vec<&Said> = if let Some(start) = name.strip_suffix('*') {
        units.iter().filter(|(unit, _)| unit.starts_with(start)).collect()
    } else if let Some((kind, first, last)) = name.rsplit_once('-').and_then(|(kind, numbers)| {
        let (first, last) = numbers.split_once("..")?;
        Some((kind, first.parse::<usize>().ok()?, last.parse::<usize>().ok()?))
    }) {
        let is_one = |unit: &str| {
            let own = unit
                .strip_prefix(kind)
                .and_then(|rest| rest.strip_prefix('-'))
                .and_then(|rest| rest.parse().ok());
            own.is_some_and(|own: usize| first <= own && own <= last)
        };
        units.iter().filter(|(unit, _)| is_one(unit)).collect()
    } else {
        units.iter().filter(|(unit, _)| unit == name).collect()
    };
    ensure!(!found.is_empty(), "no unit that waits for a mark is called `{name}`");
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: a choice names the section that has a row, and not one around it or behind it.
    #[test]
    fn choices_have_a_row_of_their_own() {
        let known = Known {
            points:
                "| T.81 §A.3.3, how exact | a |\n| T.81 §B.2.4.1 and §B.2.4.2, a table | b |\n| T.81 §K. c"
                    .into(),
            ..Known::default()
        };
        for (place, is_there) in [
            ("T.81 §A.3.3", true),
            ("T.81 §A.3", false),
            ("T.81 §A", false),
            ("T.81 §A.3.31", false),
            ("T.81 §B.2.4.1 and §B.2.4.2", true),
            ("T.81 §B.2.4", false),
            ("T.81 §K", true),
        ] {
            assert_eq!(known.check(&Mark::Choice(vec![place.to_string()])).is_ok(), is_there, "{place}");
        }
    }

    /// spec 066 FR18: a mark is one of the words that its unit has, names what there is, and is read when somebody says so of the same words, mark and Lean.
    #[test]
    fn marks_are_of_their_words() {
        let data = std::env::temp_dir().join(format!("images-marks-{}", std::process::id()));
        std::fs::create_dir_all(&data).unwrap();
        let said = |unit: &str, words: &str| (unit.to_string(), words.to_string());
        let units = [
            said("1.paragraph-1", "It is."),
            said("1.paragraph-2", "It shall be."),
            said("2.table-1", "a b"),
            said("2.1.paragraph-1", "So."),
        ];
        let mut known = Known::default();
        known.lean.add("namespace A\n\n/-- One. -/\ndef one : Nat := 1\n\nend A\n");
        let mut marks = Marks::read(&data).unwrap();
        assert_eq!(marks.mark(&units, "1.paragraph-1..2 reader\n# no\n2.* A.one\n").unwrap(), 4);
        for wrong in
            ["3.paragraph-1 reader", "1.paragraph-3..4 reader", "1.paragraph-1 something", "1.paragraph-1"]
        {
            assert!(marks.mark(&units, wrong).is_err(), "{wrong}");
        }
        marks.mark(&units, "1.paragraph-2 A.one\n2.1.paragraph-1 -").unwrap();
        let mut marks = Marks::read(&data).unwrap();
        assert!(marks.tie(&known, "2.1.paragraph-1", "So.").unwrap().is_none());
        let first = marks.tie(&known, "1.paragraph-1", "It is.").unwrap().unwrap();
        assert!(first.excluded.is_some() && !first.is_read && first.lean.is_empty());
        let own = marks.tie(&known, "1.paragraph-2", "It shall be.").unwrap().unwrap();
        assert_eq!((own.excluded, own.lean.as_str()), (None, "/-- One. -/\ndef one : Nat := 1"));
        // Other words, and a name that nothing has.
        assert!(marks.tie(&known, "1.paragraph-2", "It shall not be.").is_err());
        assert!(marks.tie(&Known::default(), "1.paragraph-2", "It shall be.").is_err());
        let there = units.iter().map(|(unit, _)| unit.clone()).collect();
        marks.agree("pdf", BTreeMap::from([("1.paragraph-2".to_string(), own.number)]), &there).unwrap();
        let marks = Marks::read(&data).unwrap();
        assert!(marks.tie(&known, "1.paragraph-2", "It shall be.").unwrap().unwrap().is_read);
        assert!(!marks.tie(&known, "2.table-1", "a b").unwrap().unwrap().is_read);
        assert_eq!(marks.unused(&units[1..]), ["1.paragraph-1"]);
        // A paragraph more in front of the others: each mark follows its words, and one whose words are gone is none.
        let later = [
            said("1.paragraph-1", "New."),
            said("1.paragraph-2", "It is."),
            said("1.paragraph-3", "It shall be."),
            said("2.table-1", "a c"),
        ];
        let mut marks = marks;
        marks.mark(&later, "").unwrap();
        assert_eq!(marks.tie(&known, "1.paragraph-3", "It shall be.").unwrap().unwrap().mark, "A.one");
        assert!(marks.tie(&known, "1.paragraph-1", "New.").unwrap().is_none());
        assert_eq!(marks.unused(&later), Vec::<&str>::new());
        assert!(marks.tie(&known, "2.table-1", "a c").unwrap().is_none());
        std::fs::remove_dir_all(&data).unwrap();
    }
}
