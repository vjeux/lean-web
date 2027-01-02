//! Quotations that stand in no text (spec 003 FR14, spec 006 DEC-26). What a comment has in quotation marks is somebody else's words, and a reader takes them for the text's. So each is looked for in every pinned
//! text, and in the sources of programs, word for word: what somebody made up, or changed without `…` and `[…]`, is in none.
//!
//! What a page writes in another way than a comment can is not compared: numbers, which it can count by itself, names of one letter, and what is in code, in brackets or between marks of a notation, which can stand for something
//! of the text. What is left between these, and between the ends of sentences, for a list has each in a line of its own, is looked for in runs of four words. A text that has all of these is looked at: it has the quotation when the
//! pieces stand in one of its files one behind the other, and near each other.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

use crate::runs::number;

/// So many words in a row are looked for.
const RUN: usize = 4;

/// A larger file is no text that anybody quotes.
const MOST: u64 = 80_000_000;

/// The words of a text in small letters. `reader's` is one, and so are `color_0` and `10^x`.
fn words(text: &str) -> Vec<String> {
    let mut all = Vec::new();
    let mut own = String::new();
    for c in text.chars().chain([' ']) {
        if c.is_alphanumeric() {
            own.extend(c.to_lowercase());
        } else if !matches!(c, '_' | '\'' | '’' | '^') && !own.is_empty() {
            all.push(std::mem::take(&mut own));
        }
    }
    all
}

/// The numbers of the runs of some words.
fn runs_of(words: &[String]) -> impl Iterator<Item = u64> {
    let numbers: Vec<u64> = words.iter().map(|word| number(word)).collect();
    let all: Vec<u64> = numbers
        .windows(RUN)
        .map(|run| {
            run.iter().fold(0u64, |all, word| (all.rotate_left(5) ^ word).wrapping_mul(0x517C_C1B7_2722_0A95))
        })
        .collect();
    all.into_iter()
}

/// Marks in pairs, between which stands what isn't compared, and how far the second one can be.
const PAIRS: [(char, char); 9] = [
    ('`', '`'),
    ('|', '|'),
    ('~', '~'),
    ('*', '*'),
    ('_', '_'),
    ('[', ']'),
    ('{', '}'),
    ('<', '>'),
    ('«', '»'),
];
const FAR: usize = 80;

/// What is compared of a quotation: the words between all that can be another one in the text.
fn pieces(quotation: &str) -> Vec<Vec<String>> {
    let letters: Vec<char> = quotation.chars().collect();
    let is_word = |at: usize| letters.get(at).is_some_and(|c| c.is_alphanumeric());
    let mut all: Vec<String> = vec![String::new()];
    let mut at = 0;
    while let Some(c) = letters.get(at).copied() {
        // `[t]he` is a word of the text whose letter was another one.
        if c == '['
            && is_word(at + 1)
            && letters.get(at + 2) == Some(&']')
            && is_word(at + 3)
            && !(at > 0 && is_word(at - 1))
        {
            all.last_mut().expect("there is one").push(letters[at + 1]);
            at += 3;
            continue;
        }
        // A word can have `_` and `*` in it.
        let opens = !(matches!(c, '_' | '*') && at > 0 && is_word(at - 1));
        let close = PAIRS.iter().find(|(open, _)| opens && *open == c).and_then(|(_, close)| {
            let behind = at + 1..letters.len().min(at + 1 + FAR);
            behind.into_iter().find(|i| letters[*i] == *close && !(matches!(c, '_') && is_word(i + 1)))
        });
        if let Some(close) = close {
            at = close + 1;
            // `_record_'s` is one name.
            let is_of_it =
                letters.get(at).is_some_and(|c| matches!(c, '\'' | '’')) && letters.get(at + 1) == Some(&'s');
            at += if is_of_it { 2 } else { 0 };
            all.push(String::new());
            continue;
        }
        let ends = matches!(c, '.' | ':' | ';' | '?' | '!')
            && letters.get(at + 1).is_none_or(|next| next.is_whitespace());
        if ends
            || matches!(c, '…' | '(' | ')' | '[' | ']' | '{' | '}' | '"' | '“' | '”')
            || c == '.' && letters[at..].starts_with(&['.', '.', '.'])
        {
            all.push(String::new());
        } else {
            all.last_mut().expect("there is one").push(c);
        }
        at += 1;
    }
    let is_compared = |word: &String| {
        !word.contains(|c: char| c.is_ascii_digit()) && (word == "a" || word.chars().count() > 1)
    };
    let mut found = Vec::new();
    for own in &all {
        let own = words(own);
        found.extend(
            own.split(|word| !is_compared(word)).filter(|piece| piece.len() >= RUN).map(<[String]>::to_vec),
        );
    }
    found
}

/// Something in quotation marks in a file of ours.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Quotation {
    pub path: String,
    /// 1-based.
    pub line: usize,
    pub text: String,
}

/// A text with its files, and the name by which its runs are kept.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Source {
    pub key: String,
    pub files: Vec<PathBuf>,
}

/// Whether the pieces of a quotation stand in the words of a file, one behind the other, and each near the one before: what stands between two can be another one in the text, or longer, where the quotation leaves something out.
fn has_in_order(text: &[u64], all: &[Vec<u64>]) -> bool {
    let Some((first, rest)) = all.split_first() else { return true };
    let starts = (0..text.len().saturating_sub(first.len() - 1)).filter(|at| text[*at..].starts_with(first));
    starts.into_iter().any(|start| {
        let mut from = start + first.len();
        rest.iter().all(|piece| {
            let until = text.len().min(from + NEAR + piece.len());
            let found =
                (from..until.saturating_sub(piece.len() - 1)).find(|at| text[*at..].starts_with(piece));
            from = found.map_or(from, |at| at + piece.len());
            found.is_some()
        })
    })
}

/// So many words can stand between two pieces of a quotation in the text: a section, and not a book.
const NEAR: usize = 1500;

/// The numbers of the words of a file.
fn numbers_of(text: &str) -> Vec<u64> {
    words(text).iter().map(|word| number(word)).collect()
}

/// The runs of a text, each once and in their order, as they are kept in a directory, or read from its files and kept there.
fn runs_of_a_text(
    kept: &Path,
    source: &Source,
    read: &(impl Fn(&Path) -> Result<Option<String>> + Sync),
) -> Result<Vec<u64>> {
    let file = kept.join(&source.key);
    if let Ok(bytes) = std::fs::read(&file) {
        return Ok(bytes.as_chunks().0.iter().map(|run| u64::from_le_bytes(*run)).collect());
    }
    let mut all = Vec::new();
    for path in &source.files {
        let size = std::fs::metadata(path).with_context(|| format!("looking at {}", path.display()))?.len();
        // One that nobody can read is no text, or says so where its words are asked for.
        if let Some(text) = (size <= MOST).then(|| read(path)).transpose()?.flatten() {
            all.extend(runs_of(&words(&text)));
        }
    }
    all.sort_unstable();
    all.dedup();
    let part = file.with_extension(format!("part-{}", std::process::id()));
    let bytes: Vec<u8> = all.iter().flat_map(|run| run.to_le_bytes()).collect();
    std::fs::write(&part, bytes).with_context(|| format!("writing {}", part.display()))?;
    std::fs::rename(&part, &file).with_context(|| format!("writing {}", file.display()))?;
    Ok(all)
}

/// So many texts are searched beside each other, before the next ones are asked only for what these didn't have.
const AT_ONCE: usize = 128;

impl Source {
    fn size(&self) -> u64 {
        self.files.iter().filter_map(|path| std::fs::metadata(path).ok()).map(|data| data.len()).sum()
    }
}

/// Which of these quotations stand in one file of a text. What was found is kept beside its runs, by the quotations that were asked.
fn in_one_file(
    kept: &Path,
    source: &Source,
    wanted: &[usize],
    all: &[Vec<Vec<u64>>],
    read: &(impl Fn(&Path) -> Result<Option<String>> + Sync),
) -> Result<Vec<usize>> {
    let of = |i: &usize| -> u64 {
        let words = all[*i].iter().flat_map(|piece| piece.iter().copied().chain([u64::MAX]));
        words.fold(0u64, |all, word| (all.rotate_left(5) ^ word).wrapping_mul(0x517C_C1B7_2722_0A95))
    };
    let file = kept.join(format!("{}.found", source.key));
    // `<number> 1` for a quotation that it has, and `<number> 0` for one whose runs it has and not the words in a row.
    let known = std::fs::read_to_string(&file).unwrap_or_default();
    let mut known: BTreeMap<u64, bool> = known
        .lines()
        .filter_map(|line| line.split_once(' '))
        .filter_map(|(number, is)| Some((number.parse().ok()?, is == "1")))
        .collect();
    let open: Vec<usize> = wanted.iter().copied().filter(|i| !known.contains_key(&of(i))).collect();
    if !open.is_empty() {
        let mut found = vec![false; open.len()];
        for path in &source.files {
            if found.iter().all(|found| *found) {
                break;
            }
            let size = std::fs::metadata(path).map_or(0, |data| data.len());
            let Some(text) = (size <= MOST).then(|| read(path)).transpose()?.flatten() else { continue };
            let text = numbers_of(&text);
            for (i, found) in open.iter().zip(&mut found).filter(|(_, found)| !**found) {
                *found = has_in_order(&text, &all[*i]);
            }
        }
        known.extend(open.iter().zip(found).map(|(i, found)| (of(i), found)));
        let says: String = known.iter().map(|(number, is)| format!("{number} {}\n", u8::from(*is))).collect();
        let part = file.with_extension(format!("part-{}", std::process::id()));
        std::fs::write(&part, says).with_context(|| format!("writing {}", part.display()))?;
        std::fs::rename(&part, &file).with_context(|| format!("writing {}", file.display()))?;
    }
    Ok(wanted.iter().copied().filter(|i| known[&of(i)]).collect())
}

/// A quotation that no text has.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NoText {
    pub quotation: Quotation,
    /// The first words of it in a row that no text has; nothing where each text has only some of them.
    pub without: String,
}

/// Those quotations that no text has. What is too short to tell has no run, and is in none of these.
pub fn nowhere(
    quotations: Vec<Quotation>,
    sources: &BTreeMap<String, Source>,
    kept: &Path,
    read: impl Fn(&Path) -> Result<Option<String>> + Sync,
) -> Result<Vec<NoText>> {
    std::fs::create_dir_all(kept).with_context(|| format!("creating {}", kept.display()))?;
    let asked: Vec<(Quotation, Vec<u64>)> = quotations
        .into_iter()
        .map(|own| {
            let runs = pieces(&own.text).iter().flat_map(|piece| runs_of(piece)).collect();
            (own, runs)
        })
        .filter(|(_, runs): &(_, Vec<u64>)| !runs.is_empty())
        .collect();
    let sources: Vec<&Source> = sources.values().collect();
    // A large source has most runs of four words somewhere, so that they only say where to look: `as if it was wrapped in a |BlockStatement|` was "in" the sources of a compiler.
    let found = processors::in_parallel(&sources, |source| -> Result<Vec<usize>> {
        let own = runs_of_a_text(kept, source, &read)?;
        let has_all = |runs: &[u64]| runs.iter().all(|run| own.binary_search(run).is_ok());
        Ok(asked.iter().enumerate().filter(|(_, (_, runs))| has_all(runs)).map(|(i, _)| i).collect())
    });
    let mut left: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (source, own) in sources.iter().zip(found) {
        left.insert(&source.key, own?);
    }
    let all: Vec<Vec<Vec<u64>>> = processors::in_parallel(&asked, |(own, _)| {
        pieces(&own.text).iter().map(|piece| piece.iter().map(|word| number(word)).collect()).collect()
    });
    // The smallest ones first: a text is quoted more often than a program, and is read sooner.
    let mut is_there = vec![false; asked.len()];
    let mut by_size: Vec<(&Source, u64)> =
        processors::in_parallel(&sources, |source| (*source, source.size()));
    by_size.sort_by_key(|(source, size)| (*size, &source.key));
    for of_them in by_size.chunks(AT_ONCE) {
        let found = processors::in_parallel(of_them, |(source, _)| -> Result<Vec<usize>> {
            let wanted: Vec<usize> =
                left[source.key.as_str()].iter().copied().filter(|i| !is_there[*i]).collect();
            in_one_file(kept, source, &wanted, &all, &read)
        });
        for own in found {
            own?.into_iter().for_each(|i| is_there[i] = true);
        }
    }
    let left: Vec<(Quotation, Vec<u64>)> =
        asked.into_iter().zip(is_there).filter(|(_, is_there)| !is_there).map(|(own, _)| own).collect();
    // These are few, so that each run is looked for in every text.
    let found = processors::in_parallel(&sources, |source| -> Result<Vec<bool>> {
        let own = runs_of_a_text(kept, source, &read)?;
        Ok(left.iter().flat_map(|(_, runs)| runs).map(|run| own.binary_search(run).is_ok()).collect())
    });
    let mut somewhere = vec![false; left.iter().map(|(_, runs)| runs.len()).sum()];
    for own in found {
        somewhere.iter_mut().zip(own?).for_each(|(all, own)| *all |= own);
    }
    let mut somewhere = somewhere.into_iter();
    let of = |(quotation, runs): (Quotation, Vec<u64>)| {
        let first = somewhere.by_ref().take(runs.len()).collect::<Vec<_>>().into_iter().position(|own| !own);
        let all = pieces(&quotation.text);
        let mut words = all.iter().flat_map(|piece| piece.windows(RUN)).map(|run| run.join(" "));
        let without = first.and_then(|first| words.nth(first)).unwrap_or_default();
        NoText { quotation, without }
    };
    Ok(left.into_iter().map(of).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR14, spec 006 DEC-26: what stands in quotation marks is in some text, word for word, but for what the one that quotes leaves out or puts in brackets, and for what a page writes in its own way.
    #[test]
    fn quotations_of_no_text_are_found() {
        let place = std::env::temp_dir().join(format!("words-quoted-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let text = "1. The keeper's _lamp_ MUST be lit before any ship comes in.\n2. Otherwise, color_0 of the lamp is that of table 7.\nThe harbour of n lamps has one keeper.";
        std::fs::write(place.join("a.txt"), text).unwrap();
        std::fs::write(place.join("b.txt"), "Nobody lights a second lamp in this harbour at night.").unwrap();
        let source = |name: &str| {
            let files = vec![place.join(format!("{name}.txt"))];
            (name.to_string(), Source { key: format!("key-{name}"), files })
        };
        let sources = BTreeMap::from(["a", "b"].map(source));
        let without = |text: &str| {
            let own = Quotation { path: "a.lean".into(), line: 1, text: text.into() };
            let read = |path: &Path| Ok(Some(std::fs::read_to_string(path)?));
            let found = nowhere(vec![own], &sources, &place.join("kept"), read).unwrap();
            found.into_iter().map(|one| one.without).next()
        };
        for right in [
            "The keeper's lamp MUST be lit before any ship comes in.",
            "[t]he keepers lamp must be … before any ship comes in",
            "before any ship comes in. Otherwise, color0 of the lamp is that of table 12",
            "the lamp is that of `tableOf 7`",
            "The harbour of k lamps has one keeper",
            "_someone_ lights a second lamp in this harbour",
            // Too short to tell.
            "no such lamp",
            "x + y = z + 1",
        ] {
            assert_eq!(without(right), None, "{right}");
        }
        for (wrong, first) in [
            ("The keeper's lamp SHOULD be lit before any ship comes in.", "the keepers lamp should"),
            ("The lamp MUST be lit by the keeper before any ship comes in.", "the lamp must be"),
            ("The keeper's lamp MUST be lit before any ship leaves the harbour", "before any ship leaves"),
            // Each half is of another text.
            ("be lit before any ship … lights a second lamp in this harbour", ""),
            // All of its runs are in one, and in another order.
            ("lamps has one keeper … be lit before any ship comes in", ""),
            ("lit before any ship comes in … be lit before any ship", ""),
        ] {
            assert_eq!(without(wrong).as_deref(), Some(first), "{wrong}");
        }
        // What is kept is taken again, also when the files are gone.
        assert_eq!(without("lit before any ship comes in"), None);
        for name in ["a.txt", "b.txt"] {
            std::fs::remove_file(place.join(name)).unwrap();
        }
        assert_eq!(without("lit before any ship comes in"), None);
        std::fs::remove_dir_all(&place).unwrap();
    }
}
