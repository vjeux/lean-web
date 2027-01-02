#![forbid(unsafe_code)]
//! Reads RFCs (spec 004 FR25): their sections without the pages, and which of them the libraries have.

pub mod abnf;
pub mod c;
pub mod changes;
pub mod corrections;
pub mod documents;
pub mod drawings;
pub mod errata;
pub mod layouts;
pub mod notation;
pub mod pages;
pub mod phrases;
pub mod presentation;
pub mod reading;
pub mod references;
pub mod sections;
pub mod tables;
pub mod units;

use std::path::{Path, PathBuf};

use ::units::citations::without_version;
use ::units::{Counted, Tree};
use anyhow::{Context as _, Result, ensure};

pub use errata::Erratum;
pub use sections::{Number, Rfc, Section};

use crate::units::Text;

/// The units of the RFCs among these inputs, by what a tree has of them. One of the inputs has to be the list of errata.
pub fn coverage(inputs: &[(String, PathBuf)], tree: &Tree) -> Result<Vec<Counted>> {
    let list = inputs.iter().find(|(name, _)| name == errata::INPUT);
    let (_, directory) =
        list.with_context(|| format!("no `--input {}=…`: errata are units too", errata::INPUT))?;
    let errata = errata::read(directory)?;
    let names: Vec<&str> = inputs.iter().map(|(name, _)| name.as_str()).collect();
    let numbers = errata::numbers(directory, &names)?;
    let texts: Vec<&(String, PathBuf)> = inputs.iter().filter(|(name, _)| name != errata::INPUT).collect();
    let of_each = processors::in_parallel(&texts, |(name, directory)| -> Result<Counted> {
        let (text, cited) = text(name, directory)?;
        let text = errata::with_numbers(text, numbers.get(name.as_str()).map_or(&[], Vec::as_slice))?;
        let rfc = Rfc::read(&text);
        let missing: Vec<&str> = rfc.missing.iter().map(|entry| entry.title.as_str()).collect();
        ensure!(missing.is_empty(), "{name}: the table of contents has what the text has not: {missing:?}");
        let is_one = |section: &Section| section.number.is_some() || !units::is_apart(section);
        ensure!(rfc.sections.iter().any(is_one), "{name} has no sections");
        let units = units::units(&Text { name, cited: &cited, text: &text }, &errata, tree);
        Ok(Counted { text: name.clone(), cited, file: file(name), units })
    });
    of_each.into_iter().collect()
}

/// The RFCs and drafts among these inputs, each with the name that comments cite it by, with the numbers of its sections as the errata have them.
pub fn read(inputs: &[(String, PathBuf)]) -> Result<Vec<(String, Rfc)>> {
    let list = inputs.iter().find(|(name, _)| name == errata::INPUT).context("the list of errata")?;
    let texts: Vec<_> = inputs.iter().filter(|(name, _)| name != errata::INPUT).collect();
    let names: Vec<&str> = texts.iter().map(|(name, _)| name.as_str()).collect();
    let numbers = errata::numbers(&list.1, &names)?;
    let read = processors::in_parallel(&texts, |(name, directory)| -> Result<(String, Rfc)> {
        let (text, cited) = text(name, directory)?;
        let own = numbers.get(name.as_str()).map_or(&[][..], Vec::as_slice);
        Ok((cited, Rfc::read(&errata::with_numbers(text, own)?)))
    });
    read.into_iter().collect()
}

fn is_rfc(name: &str) -> bool {
    name.strip_prefix("rfc").is_some_and(|number| number.bytes().all(|b| b.is_ascii_digit()))
}

/// The file of an input that is an RFC or a draft.
fn file(name: &str) -> String {
    if is_rfc(name) { format!("{name}.txt") } else { DRAFT.to_string() }
}

/// An RFC, or a draft, and the name that comments cite it by. Some old ones have letters that are not UTF-8.
fn text(name: &str, directory: &Path) -> Result<(String, String)> {
    let path = directory.join(file(name));
    let bytes = std::fs::read(&path)
        .with_context(|| format!("reading {}: is {name} an RFC or a draft?", path.display()))?;
    let text = String::from_utf8_lossy(&bytes).into_owned();
    if is_rfc(name) {
        return Ok((text, name.to_string()));
    }
    let own = draft_name(&text).with_context(|| format!("{name}: no name of a draft on its first page"))?;
    let own = own.to_string();
    Ok((text, own))
}

/// The name of a draft without its version, which its first page has in a line of its own; the old ones have it between `<` and `>`.
fn draft_name(text: &str) -> Option<&str> {
    let names = text.lines().take(40).map(|line| {
        let line = line.trim();
        line.strip_prefix('<').and_then(|line| line.strip_suffix('>')).unwrap_or(line)
    });
    let own = names.map(|name| name.strip_suffix(".txt").unwrap_or(name));
    own.into_iter().find(|name| name.starts_with("draft-") && !name.contains(' ')).map(without_version)
}

/// The file of an input that is a draft.
const DRAFT: &str = "draft.txt";

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use versions::{DEFAULT_SET, Versions};

    use super::*;

    /// spec 003 FR8: a draft is cited by the name on its first page, without the version, and old ones have it in brackets with `.txt`.
    #[test]
    fn drafts_say_their_names() {
        let named = |line: &str| {
            let text = format!(
                "Network Working Group      A. Author\n\n          A Title\n          {line}\n\nAbstract\n"
            );
            draft_name(&text).map(str::to_string)
        };
        assert_eq!(named("draft-ietf-tls-mldsa-06").as_deref(), Some("draft-ietf-tls-mldsa"));
        let own = Some("draft-author-old-cipher");
        assert_eq!(named("<draft-author-old-cipher-03.txt>").as_deref(), own);
        assert_eq!(named("draft-author-old-cipher-03.txt").as_deref(), own);
        for line in ["A draft-ietf-tls-mldsa-06", "draft-ietf-tls-mldsa-06 is it", "<A Title>"] {
            assert_eq!(named(line), None, "{line}");
        }
    }

    /// The words in capitals that bind, in a text.
    fn binding(text: &str) -> usize {
        const WORDS: [&str; 7] = ["MUST", "SHALL", "REQUIRED", "SHOULD", "RECOMMENDED", "MAY", "OPTIONAL"];
        text.split(|c: char| !c.is_alphanumeric()).filter(|word| WORDS.contains(word)).count()
    }

    /// The sections that a text itself refers to, and that are not there; and how many it refers to.
    fn own_references(rfc: &Rfc) -> (Vec<String>, usize) {
        let labels = references::References::of(rfc).labels;
        let own = rfc.sections.iter().flat_map(|section| &section.paragraphs).flat_map(|paragraph| {
            let places = ::units::citations::references(&paragraph.text(), "own", &labels).into_iter();
            places.filter(|place| place.text == "own").filter_map(|place| place.section)
        });
        let own: Vec<String> = own.collect();
        (own.iter().filter(|section| rfc.section(section).is_none()).cloned().collect(), own.len())
    }

    /// spec 004 FR25: of every RFC and draft that is pinned and here, each section of its table of contents is found, and each word
    /// that binds is in some section, or before the first one. What stands at the margin with a number like `5.1` is a section, and
    /// so is what the text refers to, but for a few places where it means another text. The number of a section can be a mistake that the RFC
    /// Editor corrected, as in RFC 2046.
    #[test]
    fn nothing_of_a_pinned_text_is_lost() {
        let versions = Versions::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).unwrap();
        let mut wrong = Vec::new();
        let set = versions.set(DEFAULT_SET).unwrap();
        let is_one = |name: &str, pin: &versions::Version| {
            pin.files.contains_key(DRAFT)
                || name.starts_with("rfc") && pin.files.contains_key(&format!("{name}.txt"))
        };
        let names: Vec<&str> =
            set.own().filter(|(name, _, pin)| is_one(name, pin)).map(|(name, ..)| name).collect();
        let list = set.if_there(errata::INPUT).unwrap();
        let numbers = list.map_or_else(BTreeMap::new, |list| errata::numbers(&list, &names).unwrap());
        for name in names {
            // What is not fetched can't be looked at.
            let Some(directory) = set.if_there(name).unwrap() else { continue };
            let (text, _) = text(name, &directory).unwrap();
            let text = errata::with_numbers(text, numbers.get(name).map_or(&[], Vec::as_slice)).unwrap();
            let rfc = Rfc::read(&text);
            wrong.extend(rfc.missing.iter().map(|entry| format!("{name}: no section `{}`", entry.title)));
            let paragraphs = rfc.sections.iter().flat_map(|section| &section.paragraphs).chain(&rfc.front);
            let there: usize = paragraphs.map(|paragraph| binding(&paragraph.text())).sum();
            // A title with such a word: `2.  MUST`. The table of contents has it too.
            let titles: usize = rfc.sections.iter().map(|section| binding(&section.title)).sum();
            let all: usize = pages::lines(&text).iter().map(|line| binding(line)).sum();
            let lines = pages::lines(&text);
            let apart = lines.windows(2).filter(|two| two[0].is_empty()).map(|two| two[1].as_str());
            for (number, title) in apart.filter_map(|line| line.split_once(' ')) {
                let is_number = number.starts_with(|c: char| c.is_ascii_digit())
                    && number.trim_end_matches('.').contains('.')
                    && Number::parse(number.trim_end_matches('.')).is_some();
                let has_words = title.trim_start().starts_with(char::is_alphabetic);
                if is_number && has_words && rfc.section(number.trim_end_matches('.')).is_none() {
                    wrong.push(format!("{name}: no section `{number} {}`", title.trim_start()));
                }
            }
            // What such a text says of the annexes of others, and the modules that it takes out of them. RFC 5035 has new sections for RFC 2634.
            const OF_OTHERS: [&str; 3] = ["rfc3551", "rfc5035", "rfc5911"];
            let (lost, own) = own_references(&rfc);
            if lost.len() > 6 && lost.len() * 4 > own && !OF_OTHERS.contains(&name) {
                wrong.push(format!(
                    "{name} refers to {} of its own sections that are not there: {lost:?}",
                    lost.len()
                ));
            }
            if all > there + 2 * titles {
                wrong.push(format!("{name}: {} of {all} words that bind are in no section", all - there));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
