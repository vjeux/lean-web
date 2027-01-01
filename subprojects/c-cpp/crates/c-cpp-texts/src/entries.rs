//! The entries of C's Annex J with the paragraphs that they are about (spec 072 FR5). An entry names clauses, `(6.2.4, 6.7.11)`, and says once more in other words what a paragraph there
//! says. So it goes to the paragraph that has the most of its words, and where that is another one, `spec-data/iso9899/2024/annex-j.txt` says which: `J.2/43 6.5.7p9`.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::compare::tokens;
use crate::coverage::{Paragraph, paragraphs};
use crate::text::{Beside, Clause, Text, What, by_label, plain};

/// An entry of a list.
#[derive(Clone, Debug)]
pub struct Entry {
    /// The clause with the list: `J.2`, `J.3.5`.
    pub list: String,
    pub number: u32,
    pub words: String,
    /// The paragraphs that it is about, by their clauses and numbers, each with how much of the entry's words it has.
    pub places: Vec<(String, u32, f64)>,
}

/// The annex with its lists.
const ANNEX: &str = "J.";

/// What a paragraph says that an entry of a list is about, by the list.
fn sign(list: &str) -> &'static [&'static str] {
    match list {
        "J.1" => &["unspecified"],
        "J.2" => &["undefined", "shall"],
        "J.4" => &["locale"],
        _ => &["implementationdefined", "implementation"],
    }
}

/// The clauses in parentheses in an entry: `(6.2.6.1, 7.24)`, `(Clause 4)`.
fn named(words: &str, text: &Text) -> Vec<String> {
    let is_clause = |own: &str| text.clauses.iter().any(|clause| clause.number == own);
    let mut found: Vec<String> = Vec::new();
    for inside in words.split('(').skip(1).filter_map(|rest| rest.split(')').next()) {
        let all = inside
            .split(',')
            .flat_map(|part| part.split(" and "))
            .map(|own| own.trim().trim_start_matches("Clause "));
        let all: Vec<&str> = all.filter(|own| !own.is_empty()).collect();
        if all.iter().all(|own| is_clause(own)) {
            for own in all {
                if !found.iter().any(|other| other == own) {
                    found.push(own.to_string());
                }
            }
        }
    }
    found
}

/// The entries of the list in a clause, by their numbers.
fn of_list(clause: &Clause) -> Result<Vec<(u32, String)>> {
    let mut all: BTreeMap<u32, String> = BTreeMap::new();
    for block in clause.blocks.iter().filter(|block| !matches!(block.beside, Some(Beside::Footnote(_)))) {
        let (What::Words(line), [number, ..]) = (&block.what, &block.item[..]) else { continue };
        *all.entry(*number).or_default() += &(plain(line, &by_label) + " ");
    }
    let is_whole = all.keys().copied().eq(1..=u32::try_from(all.len())?);
    ensure!(is_whole && !all.is_empty(), "the list in {} has the numbers {:?}", clause.number, all.keys());
    Ok(all.into_iter().collect())
}

/// What a paragraph says, by its blocks.
fn says(paragraph: &Paragraph) -> Vec<BTreeSet<String>> {
    let words = |what: &What| match what {
        What::Words(line) | What::Formula(line) | What::Code(line) | What::Declaration(line) => {
            plain(line, &by_label)
        }
        What::Table(table) => plain(&table.shown, &by_label),
        _ => String::new(),
    };
    let asks = paragraph.blocks.iter().filter(|block| block.beside.is_none());
    asks.map(|block| tokens(&words(&block.what)).into_iter().collect()).collect()
}

/// All entries of the annex, each with its paragraphs. `given` is the file with those that a person has found.
pub fn read(text: &Text, given: &str) -> Result<Vec<Entry>> {
    let mut by_hand: BTreeMap<String, Vec<(String, u32)>> = BTreeMap::new();
    for line in given.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (entry, places) = line.split_once(' ').with_context(|| format!("`{line}` has no place"))?;
        let place = |own: &str| -> Result<(String, u32)> {
            let (clause, paragraph) = own.split_once('p').with_context(|| format!("`{own}` is no place"))?;
            Ok((clause.to_string(), paragraph.parse()?))
        };
        let places = places.split(' ').map(place).collect::<Result<_>>()?;
        ensure!(by_hand.insert(entry.to_string(), places).is_none(), "{entry} is there twice");
    }
    let all: Vec<Paragraph> = paragraphs(text).into_iter().filter(|own| !own.clause.is_informative).collect();
    let said: Vec<Vec<BTreeSet<String>>> = all.iter().map(says).collect();
    // A word that few paragraphs have says more of which one is meant.
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for blocks in &said {
        let words: BTreeSet<&String> = blocks.iter().flatten().collect();
        words.into_iter().for_each(|word| *counts.entry(word).or_default() += 1);
    }
    let weight =
        |word: &str| (all.len() as f64 / (1 + counts.get(word).copied().unwrap_or(0)) as f64).ln().max(0.0);
    let share = |entry: &BTreeSet<String>, words: &BTreeSet<String>| {
        let of = |all: &mut dyn Iterator<Item = &String>| all.map(|word| weight(word)).sum::<f64>();
        of(&mut entry.intersection(words)) / of(&mut entry.iter()).max(0.001)
    };
    let mut found = Vec::new();
    for clause in text.clauses.iter().filter(|clause| {
        clause.number.starts_with(ANNEX)
            && !clause.number.starts_with("J.5")
            && !clause.number.starts_with("J.6")
    }) {
        if clause.blocks.iter().all(|block| block.item.is_empty()) {
            continue;
        }
        for (number, words) in of_list(clause)? {
            let name = format!("{}/{number}", clause.number);
            if let Some(places) = by_hand.remove(&name) {
                for (own, paragraph) in &places {
                    let is_there = all
                        .iter()
                        .any(|other| other.clause.number == *own && other.blocks[0].paragraph == *paragraph);
                    ensure!(is_there, "{name} is about {own}p{paragraph}, which is not there");
                }
                let places = places.into_iter().map(|(own, paragraph)| (own, paragraph, 1.0)).collect();
                found.push(Entry { list: clause.number.clone(), number, words, places });
                continue;
            }
            let own: BTreeSet<String> =
                tokens(words.split(" (").next().unwrap_or(&words)).into_iter().collect();
            let mut places = Vec::new();
            for named in named(&words, text) {
                let below = format!("{named}.");
                let is_in = |other: &Clause| other.number == named || other.number.starts_with(&below);
                let score = |at: usize| {
                    let whole: BTreeSet<String> = said[at].iter().flatten().cloned().collect();
                    let best = said[at].iter().map(|block| share(&own, block)).fold(0.0, f64::max);
                    let has_sign = sign(&clause.number).iter().any(|sign| whole.contains(*sign));
                    0.5 * share(&own, &whole) + 0.5 * best + if has_sign { 0.2 } else { 0.0 }
                };
                let best = (0..all.len()).filter(|at| is_in(all[*at].clause)).map(|at| (at, score(at)));
                let best = best.max_by(|a, b| a.1.total_cmp(&b.1));
                let (at, score) = best.with_context(|| format!("{name}: {named} has no paragraph"))?;
                places.push((all[at].clause.number.clone(), all[at].blocks[0].paragraph, score));
            }
            if places.is_empty() {
                bail!("{name} names no clause, and annex-j.txt doesn't say what it is about: {words}");
            }
            found.push(Entry { list: clause.number.clone(), number, words, places });
        }
    }
    ensure!(by_hand.is_empty(), "annex-j.txt has entries that are not there: {:?}", by_hand.keys());
    Ok(found)
}

/// What an entry and its paragraphs say, for who holds the two to each other.
pub fn show(entry: &Entry, text: &Text) -> String {
    let mut out = format!("{}/{} {}\n", entry.list, entry.number, entry.words.trim());
    for (clause, paragraph, score) in &entry.places {
        let own = text.clauses.iter().find(|own| own.number == *clause);
        let blocks = own
            .into_iter()
            .flat_map(|own| &own.blocks)
            .filter(|block| block.paragraph == *paragraph && block.beside.is_none());
        let words: Vec<String> = blocks.map(|block| crate::show::block(block).trim().to_string()).collect();
        out += &format!("    {score:.2} {clause}p{paragraph}: {}\n", words.join(" ").replace('\n', " "));
    }
    out
}
