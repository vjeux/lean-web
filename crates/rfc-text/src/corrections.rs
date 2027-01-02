//! Corrections of a text: places that do not say what they mean (spec 003 FR8, spec 010 FR7).
//!
//! What is generated is from the text with these changes. Each is an erratum that the RFC Editor verified, which belongs to the text, or
//! it has a name, with a page in `docs/spec-issues/` and an entry in `DIFFERENCES.md`:
//!
//! ```text
//! erratum 7517 (§2.3.1.1)
//!
//! correction deflate-no-distance-codes, erratum 8429 (§3.2.7)
//!
//! correction brotli-first-block-types (§10)
//!     initialize second-to-last and last block types to 0 and 1
//!   becomes
//!     initialize second-to-last and last block types to 1 and 0
//! ```
//!
//! An erratum is not written down here (spec 003 FR14): its words are those of the RFC Editor's list (`crate::errata`), which has what the
//! text says and what it should say. Only the words that differ between the two are changed, and the text has to have what is around them,
//! word for word and once. So one that does not fit stops the generator.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use anyhow::{Context as _, Result, bail, ensure};

use crate::errata::{Published, Status};
use crate::pages::{Paragraph, lines};
use crate::phrases::in_one_line;
use crate::sections::Rfc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Correction {
    /// The name of its page, but for a verified erratum.
    pub page: Option<String>,
    pub erratum: Option<u32>,
    /// The sections that it changes, `§3.2.7`.
    sections: BTreeSet<String>,
    /// What the text says, and what it should say. Those of an erratum are the RFC Editor's.
    written: String,
    becomes: String,
}

/// The corrections in a file of the text with this name, `rfc1951`, with the words of the errata, each of which has to be here.
pub fn parse(file: &str, text: &str, errata: &BTreeMap<u32, Published>) -> Result<Vec<Correction>> {
    of(names(file)?, text, errata)
}

/// The same without those errata that are not here, whose numbers are the second part.
pub fn parse_what_is_here(
    file: &str,
    text: &str,
    errata: &BTreeMap<u32, Published>,
) -> Result<(Vec<Correction>, Vec<u32>)> {
    let is_here = |one: &Correction| one.erratum.is_none_or(|number| errata.contains_key(&number));
    let (here, gone): (Vec<_>, Vec<_>) = names(file)?.into_iter().partition(is_here);
    Ok((of(here, text, errata)?, gone.iter().filter_map(|one| one.erratum).collect()))
}

/// Corrections with the words of the errata.
fn of(mut found: Vec<Correction>, text: &str, errata: &BTreeMap<u32, Published>) -> Result<Vec<Correction>> {
    for correction in &mut found {
        let shown = correction.shown();
        if let Some(number) = correction.erratum {
            let erratum = errata.get(&number).with_context(|| format!("{shown} is not here"))?;
            ensure!(erratum.text == text, "{shown} is about {}", erratum.text);
            match (correction.page.is_some(), erratum.status) {
                (false, Status::Verified) | (true, Status::Reported | Status::Held) => {}
                (_, status) => {
                    bail!(
                        "{shown} is {status:?}: only a verified one belongs to the text, and a rejected one is wrong"
                    )
                }
            }
            (correction.written, correction.becomes) = (erratum.written.clone(), erratum.becomes.clone());
        }
        ensure!(!words(&correction.becomes).is_empty(), "{shown} puts nothing in the place of anything");
    }
    Ok(found)
}

/// The corrections in a file, without the words of the errata, which are not written down there. Lines that start with `#` say something to
/// the reader.
pub fn names(file: &str) -> Result<Vec<Correction>> {
    let mut found: Vec<Correction> = Vec::new();
    // Whether the lines that follow are what is written or what it becomes.
    let mut is_after = false;
    for (i, line) in file.lines().enumerate().filter(|(_, line)| !line.starts_with('#')) {
        let at = || format!("line {}", i + 1);
        if line.starts_with("erratum ") || line.starts_with("correction ") {
            found.push(Correction::named(line).with_context(at)?);
            is_after = false;
            continue;
        }
        let Some(correction) = found.last_mut() else {
            ensure!(line.is_empty(), "{}: before the first correction", at());
            continue;
        };
        if line == "  becomes" {
            ensure!(!is_after && !correction.written.trim().is_empty(), "{}: becomes of nothing", at());
            is_after = true;
        } else if line.is_empty() || line.starts_with("    ") {
            let of = if is_after { &mut correction.becomes } else { &mut correction.written };
            *of += &format!("{line}\n");
        } else {
            bail!("{}: neither a name, `becomes` nor a line of the text", at());
        }
    }
    for correction in &found {
        let has_words = !correction.written.trim().is_empty() || !correction.becomes.trim().is_empty();
        let shown = correction.shown();
        ensure!(
            correction.erratum.is_none() || !has_words,
            "{shown} is written down, and the RFC Editor's words are none of ours"
        );
    }
    Ok(found)
}

impl Correction {
    /// `erratum 7517 (§2.3.1.1)`, `correction zstandard-checksums, erratum 9228 (§3)`, or `correction brotli-first-block-types (§10)`.
    fn named(line: &str) -> Result<Correction> {
        let (name, sections) =
            line.strip_suffix(')').and_then(|line| line.split_once(" (")).context("no sections")?;
        let sections: BTreeSet<String> = sections.split(", ").map(str::to_string).collect();
        ensure!(sections.iter().all(|section| section.starts_with('§')), "the sections have no `§`");
        let number = |text: &str| -> Result<u32> {
            let digits = text.strip_prefix("erratum ").with_context(|| format!("`{text}` is no erratum"))?;
            digits.parse().with_context(|| format!("erratum `{digits}`"))
        };
        let (page, erratum) = match name.strip_prefix("correction ") {
            None => (None, Some(number(name)?)),
            Some(name) => match name.split_once(", ") {
                None => (Some(name), None),
                Some((name, erratum)) => (Some(name), Some(number(erratum)?)),
            },
        };
        let is_name =
            |name: &str| name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
        ensure!(page.is_none_or(is_name), "`{name}` has no name of a page");
        let page = page.map(str::to_string);
        Ok(Correction { page, erratum, sections, written: String::new(), becomes: String::new() })
    }

    /// Whether it changes a section, by its name without `§`.
    pub fn changes(&self, section: &str) -> bool {
        self.sections.iter().any(|own| own.strip_prefix('§') == Some(section))
    }

    fn shown(&self) -> String {
        let erratum = self.erratum.map(|number| format!("erratum {number}"));
        erratum.or(self.page.clone()).unwrap_or_default()
    }

    /// What it changes of a text: places, and what is there then. `[...]` leaves something out, in both texts at the same places. `section`
    /// says in which section a place is.
    fn edits(
        &self,
        text: &str,
        section: impl Fn(usize) -> Option<usize>,
    ) -> Result<Vec<(Range<usize>, String)>> {
        let [written, becomes] =
            [&self.written, &self.becomes].map(|text| text.split("[...]").collect::<Vec<_>>());
        ensure!(written.len() == becomes.len(), "its two texts leave out other parts");
        let own = words(text);
        let mut found = Vec::new();
        for (written, becomes) in written.iter().zip(becomes) {
            let (old, new) = (words(written), words(becomes));
            let hunks = differences(&old, &new);
            if hunks.is_empty() {
                continue;
            }
            let is_it = |at: &usize| own[*at..].iter().zip(&old).all(|((_, own), (_, old))| own == old);
            let places: Vec<usize> = (0..(own.len() + 1).saturating_sub(old.len())).filter(is_it).collect();
            // Several sections can have the same words, each once, and then they are all named.
            let sections: BTreeSet<_> = places.iter().map(|at| section(own[*at].0.start)).collect();
            let is_there = !places.is_empty() && places.len() == sections.len();
            ensure!(is_there, "a section has `{}` more than once, or none has it", written.trim());
            for (at, (from, to)) in places.iter().flat_map(|at| hunks.iter().map(move |hunk| (at, hunk))) {
                let place = |word: usize| own[at + word].0.clone();
                // What stands around the words stays as it is in the text, but for lines that are empty then.
                found.push(match (from.is_empty(), to.is_empty()) {
                    (false, false) => {
                        let new = new[to.start].0.start..new[to.end - 1].0.end;
                        (place(from.start).start..place(from.end - 1).end, becomes[new].to_string())
                    }
                    // With the space before what follows, or with the space after what is before.
                    (false, true) if from.end < old.len() => {
                        (place(from.start).start..place(from.end).start, String::new())
                    }
                    (false, true) => {
                        ensure!(from.start > 0, "nothing of it stays");
                        (place(from.start - 1).end..place(from.end - 1).end, String::new())
                    }
                    // What begins a line stands before the words of that line: a comment of ASN.1 has its `--` there.
                    _ if from.start > 0 && !begins_a_line(becomes, &new, to) => {
                        let end = place(from.start - 1).end;
                        (end..end, becomes[new[to.start - 1].0.end..new[to.end - 1].0.end].to_string())
                    }
                    _ => {
                        ensure!(!old.is_empty(), "nothing says where it comes");
                        let start = place(from.end).start;
                        (start..start, becomes[new[to.start].0.start..new[to.end].0.start].to_string())
                    }
                });
            }
        }
        ensure!(!found.is_empty(), "it changes nothing");
        Ok(found)
    }
}

/// Whether words come at the beginning of a line, with the words behind them in the same one.
fn begins_a_line(text: &str, all: &[(Range<usize>, &str)], own: &Range<usize>) -> bool {
    let has_break = |from: usize, to: usize| text[all[from].0.end..all[to].0.start].contains('\n');
    own.start > 0
        && own.end < all.len()
        && has_break(own.start - 1, own.start)
        && !has_break(own.end - 1, own.end)
}

/// The words of a text, each with its place.
fn words(text: &str) -> Vec<(Range<usize>, &str)> {
    let start = |word: &str| word.as_ptr() as usize - text.as_ptr() as usize;
    text.split_whitespace().map(|word| (start(word)..start(word) + word.len(), word)).collect()
}

/// The words that go and those that come, by their numbers in the one text and the other, with as few of them as there can be.
fn differences(
    old: &[(Range<usize>, &str)],
    new: &[(Range<usize>, &str)],
) -> Vec<(Range<usize>, Range<usize>)> {
    // How many words both have from these on.
    let mut same = vec![vec![0_usize; new.len() + 1]; old.len() + 1];
    for i in (0..old.len()).rev() {
        for j in (0..new.len()).rev() {
            same[i][j] = if old[i].1 == new[j].1 {
                same[i + 1][j + 1] + 1
            } else {
                same[i + 1][j].max(same[i][j + 1])
            };
        }
    }
    let mut found: Vec<(Range<usize>, Range<usize>)> = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < old.len() || j < new.len() {
        if i < old.len() && j < new.len() && old[i].1 == new[j].1 {
            (i, j) = (i + 1, j + 1);
            continue;
        }
        let goes = j == new.len() || i < old.len() && same[i + 1][j] >= same[i][j + 1];
        let next = if goes { (i + 1, j) } else { (i, j + 1) };
        match found.last_mut() {
            Some((from, to)) if (from.end, to.end) == (i, j) => (from.end, to.end) = next,
            _ => found.push((i..next.0, j..next.1)),
        }
        (i, j) = next;
    }
    found
}

/// What a correction does to the words of a section in one line: those from `at` on, as many bytes as `before`, are `after` bytes then.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Changed {
    at: usize,
    before: usize,
    after: usize,
    /// The errata whose words are there then.
    errata: Vec<u32>,
}

impl Changed {
    /// The words between those that both have at the beginning and at the end.
    fn between(before: &str, after: &str, errata: Vec<u32>) -> Changed {
        let same = |a: &mut dyn Iterator<Item = &str>, b: &mut dyn Iterator<Item = &str>, most: usize| {
            let mut count = 0;
            for (a, _) in a.zip(b).take_while(|(a, b)| a == b) {
                if count + a.len() > most {
                    break;
                }
                count += a.len();
            }
            count
        };
        let (a, b): (Vec<&str>, Vec<&str>) =
            (before.split_inclusive(' ').collect(), after.split_inclusive(' ').collect());
        let least = before.len().min(after.len());
        let at = same(&mut a.iter().copied(), &mut b.iter().copied(), least);
        let behind = same(&mut a.iter().rev().copied(), &mut b.iter().rev().copied(), least - at);
        Changed { at, before: before.len() - at - behind, after: after.len() - at - behind, errata }
    }

    /// Where some words are after the change, if it leaves them.
    fn moved(&self, words: Range<usize>) -> Option<Range<usize>> {
        let end = self.at + self.before;
        if words.end <= self.at {
            return Some(words);
        }
        (end <= words.start)
            .then(|| words.start - self.before + self.after..words.end - self.before + self.after)
    }
}

/// Where words of a section are in the corrected one, without those that its corrections take out, which come one after the other.
pub(crate) fn in_the_corrected(words: Vec<Range<usize>>, changes: &[Changed]) -> Vec<Range<usize>> {
    let moved = |words| changes.iter().try_fold(words, |words, change| change.moved(words));
    words.into_iter().filter_map(moved).collect()
}

/// The errata whose words are among these of the corrected section.
pub(crate) fn errata_in(changes: &[Changed], words: &Range<usize>) -> Vec<u32> {
    let all: BTreeSet<u32> = changes.iter().flat_map(|change| change.errata.iter().copied()).collect();
    let is_there = |number: &u32| {
        of_errata(changes, |own| own == *number)
            .iter()
            .any(|own| own.start < words.end && words.start < own.end)
    };
    all.into_iter().filter(is_there).collect()
}

/// The words of the corrected section that these errata put in.
pub(crate) fn of_errata(changes: &[Changed], is_one: impl Fn(u32) -> bool) -> Vec<Range<usize>> {
    let own =
        changes.iter().enumerate().filter(|(_, change)| change.errata.iter().any(|number| is_one(*number)));
    let place = |(i, change): (usize, &Changed)| {
        let words = change.at..change.at + change.after;
        changes[i + 1..].iter().try_fold(words, |words, change| change.moved(words))
    };
    own.filter_map(place).collect()
}

/// The text with the corrections, without its pages.
pub fn text(text: &str, corrections: &[Correction]) -> Result<String> {
    Ok(corrected(text, corrections)?.0)
}

/// The same for a text that is given by its sections, as a PDF is.
pub fn sections(text: &Rfc, corrections: &[Correction]) -> Result<Rfc> {
    Ok(corrected_sections(text, corrections)?.0)
}

/// The text with the corrections, without its pages, and what they do to the words of each section in one line, by its number, one after the
/// other. Every one is about the text itself, so two that change the same words have to say the same.
pub(crate) fn corrected(
    text: &str,
    corrections: &[Correction],
) -> Result<(String, BTreeMap<usize, Vec<Changed>>)> {
    let mut now = lines(text).join("\n");
    // Two corrections can say the same of the same words.
    let mut edits: BTreeMap<(usize, usize), (String, Vec<&Correction>)> = BTreeMap::new();
    let itself = Rfc::read(&now);
    let section = |rfc: &Rfc, at: usize| {
        let line = now[..at].matches('\n').count();
        rfc.sections.iter().rposition(|section| section.line <= line)
    };
    for correction in corrections {
        let own = correction.edits(&now, |at| section(&itself, at)).with_context(|| correction.shown())?;
        for (place, becomes) in own {
            let (own, of) = edits.entry((place.start, place.end)).or_insert((becomes.clone(), Vec::new()));
            ensure!(*own == becomes, "{} says otherwise than {}", correction.shown(), of[0].shown());
            of.push(correction);
        }
    }
    let starts = edits.keys().skip(1).map(|(start, _)| *start);
    ensure!(edits.keys().zip(starts).all(|((_, end), next)| *end <= next), "two corrections meet");
    let mut changed: BTreeMap<usize, Vec<Changed>> = BTreeMap::new();
    let mut before = Rfc::read(&now);
    let mut places: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // From the last one on, so that the places of the others stay.
    for ((start, end), (becomes, of)) in edits.into_iter().rev() {
        let line = now[..start].matches('\n').count();
        let own = before.sections.iter().rposition(|section| section.line <= line);
        let own = own.with_context(|| format!("{} is before the first section", of[0].shown()))?;
        for correction in &of {
            let section = format!("§{}", before.sections[own].name);
            places.entry(correction.shown()).or_default().insert(section);
        }
        now.replace_range(start..end, &becomes);
        let after = Rfc::read(&now);
        let names = |rfc: &Rfc| rfc.sections.iter().map(|section| section.name.clone()).collect::<Vec<_>>();
        ensure!(names(&before) == names(&after), "with {} the text has other sections", of[0].shown());
        let words = |rfc: &Rfc| in_one_line(&rfc.sections[own].paragraphs).0;
        let errata = of.iter().filter_map(|correction| correction.erratum).collect();
        changed.entry(own).or_default().push(Changed::between(&words(&before), &words(&after), errata));
        before = after;
    }
    for correction in corrections {
        let own = places.get(&correction.shown()).cloned().unwrap_or_default();
        ensure!(
            own == correction.sections,
            "{} changes {own:?}, and not {:?}",
            correction.shown(),
            correction.sections
        );
    }
    Ok((now, changed))
}

/// The same for a text that is given by its sections. A correction changes words, and no paragraph becomes two or goes away.
pub(crate) fn corrected_sections(
    text: &Rfc,
    corrections: &[Correction],
) -> Result<(Rfc, BTreeMap<usize, Vec<Changed>>)> {
    let mut now = text.clone();
    let mut changed: BTreeMap<usize, Vec<Changed>> = BTreeMap::new();
    for correction in corrections {
        for name in &correction.sections {
            let own =
                now.sections.iter().position(|section| Some(section.name.as_str()) == name.strip_prefix('§'));
            let own = own.with_context(|| format!("{}: there is no {name}", correction.shown()))?;
            let paragraphs = &mut now.sections[own].paragraphs;
            let before = in_one_line(paragraphs).0;
            let mut lines = paragraphs.iter().map(Paragraph::text).collect::<Vec<_>>().join("\n\n");
            // From the last one on, so that the places of the others stay.
            let mut edits = correction.edits(&lines, |_| Some(own)).with_context(|| correction.shown())?;
            edits.sort_by_key(|(place, _)| place.start);
            for (place, becomes) in edits.into_iter().rev() {
                lines.replace_range(place, &becomes);
            }
            let parts: Vec<&str> = lines.split("\n\n").collect();
            ensure!(parts.len() == paragraphs.len(), "{} makes other paragraphs", correction.shown());
            for (paragraph, part) in paragraphs.iter_mut().zip(parts) {
                paragraph.lines = part.lines().map(str::to_string).collect();
            }
            let after = in_one_line(paragraphs).0;
            let errata = correction.erratum.into_iter().collect();
            changed.entry(own).or_default().push(Changed::between(&before, &after, errata));
        }
    }
    Ok((now, changed))
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "# About them.\nerratum 7 (§1)\n\ncorrection a-b, erratum 8 (§1, §2)\ncorrection c (§1)\n    z is\n  becomes\n    zz z \
                        is\n";
    const TEXT: &str = "\n1.  A\n\n   one  two\n     three\n\n\n\nA. Author                 Informational                      [Page 1]\n\u{c}\nRFC \
                        1234                       Title                   May 1996\n\n\n   six and\n   z is here.\n\n     +--+\n     |x |\n     \
                        +--+\n     |y |\n     +--+\n\n2.  B\n\n   x is x\n   x\n";

    fn errata() -> BTreeMap<u32, Published> {
        let erratum = |number, status, written: &str, becomes: &str| {
            let (written, becomes) = (written.to_string(), becomes.to_string());
            (number, Published { text: "rfc1".into(), status, written, becomes })
        };
        // The one has other lines than the text, and the other one leaves something out.
        [
            erratum(7, Status::Verified, "one two three six\nand", "one 2 three five and"),
            erratum(
                8,
                Status::Held,
                "|x |\n+--+\n|y |\n+--+ [...] is x\nx",
                "|x |\n+--+ [...] is x\nx\n\n   y",
            ),
        ]
        .into()
    }

    /// spec 003 FR8, FR14: corrections are read with their names, and what is none is refused: an erratum of another text, one that is
    /// written down, a rejected one, and one that is not verified without a page.
    #[test]
    fn corrections_are_read() {
        let found = parse(FILE, "rfc1", &errata()).unwrap();
        let named: Vec<_> =
            found.iter().map(|one| (one.page.as_deref(), one.erratum, one.sections.len())).collect();
        assert_eq!(named, [(None, Some(7), 1), (Some("a-b"), Some(8), 2), (Some("c"), None, 1)]);
        for (from, to) in [
            ("erratum 7", "erratum x"),
            ("erratum 7", "erratum 9"),
            ("erratum 7", "erratum 8"),
            ("erratum 7", "correction d, erratum 7"),
            ("7 (§1)", "7 (1)"),
            ("7 (§1)", "7"),
            ("7 (§1)\n", "7 (§1)\n    one\n  becomes\n    two\n"),
            ("correction c", "correction A b"),
            ("a-b, erratum 8", "a-b, 8"),
            ("    zz z is\n", ""),
            ("  becomes\n    zz", "    zz"),
            ("    zz z", "  zz z"),
            ("# About them.", "About them."),
        ] {
            assert!(parse(&FILE.replacen(from, to, 1), "rfc1", &errata()).is_err(), "{to}");
        }
        assert!(parse(FILE, "rfc2", &errata()).is_err());
        let mut rejected = errata();
        rejected.get_mut(&8).unwrap().status = Status::Rejected;
        assert!(parse(FILE, "rfc1", &rejected).is_err());
        assert!(parse("", "rfc1", &errata()).unwrap().is_empty());
        // One that is not here is told, for whoever can do without it.
        rejected.remove(&8);
        assert!(parse(FILE, "rfc1", &rejected).is_err());
        let (here, gone) = parse_what_is_here(FILE, "rfc1", &rejected).unwrap();
        assert_eq!((here, gone), (vec![found[0].clone(), found[2].clone()], vec![8]));
        assert!(parse_what_is_here(FILE, "rfc2", &rejected).is_err());
    }

    /// spec 003 FR8, spec 010 FR7: a correction changes its words, over the end of a page too, and leaves the lines of the others. It is
    /// refused when the text does not have what is around them once, or in another section than it says.
    #[test]
    fn texts_are_corrected() {
        let corrections = parse(FILE, "rfc1", &errata()).unwrap();
        let (text, changed) = corrected(TEXT, &corrections).unwrap();
        let expected = "\n1.  A\n\n   one  2\n     three\n\n   five and\n   zz z is here.\n\n     +--+\n     |x |\n     +--+\n\n2.  B\n\n   x is \
                        x\n   x\n\n   y\n";
        assert_eq!(text, expected);
        let shown =
            |own: usize| changed[&own].iter().map(|one| (one.at, one.before, one.after)).collect::<Vec<_>>();
        assert_eq!(shown(1), [(9, 0, 2)]);
        assert_eq!(shown(0).len(), 4);
        let wrong = |from: &str, to: &str| corrected(&TEXT.replacen(from, to, 1), &corrections).is_err();
        assert!(
            wrong("one  two", "one too")
                && wrong("   x\n", "   x is x\n   x\n")
                && !wrong("one  two", "one two")
        );
        let other = parse(&FILE.replace("(§1, §2)", "(§2)"), "rfc1", &errata()).unwrap();
        assert!(corrected(TEXT, &other).is_err());
        // What begins a line is put before its words, and not behind the line before: RFC 3161, erratum 2931.
        let mut more = errata();
        let (written, becomes) = ("six and\n z is".to_string(), "six and\n -- z is".to_string());
        more.insert(9, Published { text: "rfc1".into(), status: Status::Verified, written, becomes });
        let begun = corrected(TEXT, &parse("erratum 9 (§1)\n", "rfc1", &more).unwrap()).unwrap().0;
        assert!(begun.contains("six and\n   -- z is here."), "{begun}");
        // Two that say the same of the same words are one, and otherwise they are refused.
        for (becomes, is_right) in [("one 2 three", true), ("one 3 three", false)] {
            let mut errata = errata();
            let written = "one two three".to_string();
            errata.insert(
                9,
                Published { text: "rfc1".into(), status: Status::Verified, written, becomes: becomes.into() },
            );
            let file = format!("{FILE}erratum 9 (§1)\n");
            let done = corrected(TEXT, &parse(&file, "rfc1", &errata).unwrap());
            assert_eq!(done.is_ok(), is_right, "{becomes}");
        }
    }

    /// spec 003 FR8, spec 010 FR7: a text that is given by its sections is corrected in them, also in the cells of a table.
    #[test]
    fn sections_are_corrected() {
        let file = "correction c (§1)\n    six and\n    z is\n  becomes\n    six or\n    z is\n\ncorrection d (§2)\n    x\n    x\n  \
                    becomes\n    x\n    y\n";
        let read =
            |text: &str| corrected_sections(&Rfc::read(text), &parse(file, "rfc1", &errata()).unwrap());
        let (text, changed) = read(TEXT).unwrap();
        let shown = |own: usize| in_one_line(&text.sections[own].paragraphs).0;
        assert_eq!((&shown(0)[..31], &*shown(1)), ("one two three six or z is here.", "x is x y "));
        assert_eq!(text.sections[0].paragraphs.len(), Rfc::read(TEXT).sections[0].paragraphs.len());
        assert_eq!((changed[&0].len(), changed[&1].len()), (1, 1));
        // The words around it have to be there, once, and in this section.
        assert!(read(&TEXT.replacen("six and", "six or", 1)).is_err());
        assert!(read(&TEXT.replacen("2.  B", "3.  B", 1)).is_err());
    }

    /// spec 069 FR1, spec 003 FR8, spec 010 FR7: a correction is about words that several sections have when it names all of them, and no other.
    #[test]
    fn sections_can_have_the_same_words() {
        let text = "\n1.  A\n\n   a b c\n\n2.  B\n\n   a b\n   c\n\n3.  C\n\n   d\n";
        let done = |sections: &str| {
            let file = format!("correction e ({sections})\n    a b c\n  becomes\n    a x c\n");
            corrected(text, &parse(&file, "rfc1", &errata()).unwrap())
        };
        assert_eq!(done("§1, §2").unwrap().0, text.replace("a b", "a x"));
        assert!(done("§1").is_err() && done("§1, §3").is_err() && done("§1, §2, §3").is_err());
    }

    /// spec 003 FR8: words that a correction leaves are found again behind it, those that it takes out are not, and the words of an erratum
    /// are where it put them.
    #[test]
    fn words_are_found_again() {
        // `a x d` becomes `a b c d`.
        let change = Changed::between("a x d ", "a b c d ", vec![7]);
        assert_eq!(change, Changed { at: 2, before: 2, after: 4, errata: vec![7] });
        let found = [0..1, 2..3, 4..5, 0..5].map(|words| change.moved(words));
        assert_eq!(found, [Some(0..1), None, Some(6..7), None]);
        // Words that are gone, and new ones.
        assert_eq!(Changed::between("a b b c ", "a b c ", vec![]).moved(6..7), Some(4..5));
        assert_eq!(Changed::between("a c ", "a b c ", vec![]).moved(2..3), Some(4..5));
        // One after the other: `a b c d` becomes `a b x`, and that becomes `y z b x`.
        let changes = [
            Changed::between("a b c d ", "a b x ", vec![7]),
            Changed::between("a b x ", "y z b x ", vec![8]),
        ];
        // `b` is where `b` was, and `x` and `y z` are new.
        assert_eq!(in_the_corrected(vec![0..1, 2..3, 4..5, 6..7], &changes).first(), Some(&(4..5)));
        assert_eq!(of_errata(&changes, |number| number == 8).first(), Some(&(0..4)));
        assert_eq!(of_errata(&changes, |_| true), [6..8, 0..4]);
        assert_eq!(
            [0..2, 4..6, 5..7, 0..8].map(|words| errata_in(&changes, &words)),
            [vec![8], vec![], vec![7], vec![7, 8]]
        );
    }
}
