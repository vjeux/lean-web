//! Which sentences of the FLS say what one of the Reference says, as far as their words show it (spec 073 FR1). Both texts are about one language, so most of what one says stands in the other in
//! other words. For each sentence of the FLS this finds the one of the Reference that shares most of its words, and how many of both they share: whoever writes the one sees the other.

use std::collections::{BTreeMap, BTreeSet};

use crate::text::Text;

/// Words that say nothing about what a sentence is about.
const COMMON: [&str; 46] = [
    "a", "an", "the", "is", "are", "be", "of", "in", "on", "to", "and", "or", "that", "this", "it", "its",
    "by", "as", "with", "for", "from", "if", "then", "when", "where", "which", "has", "have", "not", "no",
    "can", "may", "must", "shall", "such", "any", "all", "each", "at", "than", "other", "there", "will",
    "but", "into", "same",
];

/// What a sentence is about: its words in small letters without their ends for more than one, and without the common ones.
fn words(sentence: &str) -> BTreeSet<String> {
    let of_a_word = |c: char| c.is_alphanumeric() || "_#&*!?:<>=+-'".contains(c);
    let own = sentence
        .split(|c: char| !of_a_word(c))
        .map(|word| word.trim_matches(['-', '\'', ':']).to_lowercase());
    let plain = |word: String| match word.strip_suffix('s') {
        Some(one) if word.len() > 3 && !one.ends_with('s') => one.to_string(),
        _ => word,
    };
    own.filter(|word| !word.is_empty() && !COMMON.contains(&word.as_str())).map(plain).collect()
}

/// A sentence of the FLS with the closest one of the Reference.
pub struct Pair {
    pub own: (String, String),
    pub other: (String, String),
    /// Of the words that one of them has, how many both have: 0 to 1.
    pub share: f64,
}

pub fn pairs(reference: &Text, fls: &Text, is_asked: impl Fn(&str) -> bool) -> Vec<Pair> {
    let of = |text: &Text| -> Vec<((String, String), BTreeSet<String>)> {
        let all = text.sentences().into_iter().map(|(key, sentence)| {
            (key.split_once(':').map_or(key.clone(), |(_, name)| name.to_string()), sentence)
        });
        all.map(|(name, sentence)| {
            let own = words(&sentence);
            ((name, sentence), own)
        })
        .filter(|(_, own)| own.len() > 1)
        .collect()
    };
    let others = of(reference);
    let mut by_word: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, (_, own)) in others.iter().enumerate() {
        own.iter().for_each(|word| by_word.entry(word).or_default().push(i));
    }
    let mut found = Vec::new();
    for (own, about) in of(fls).into_iter().filter(|((name, _), _)| is_asked(name)) {
        let mut shared: BTreeMap<usize, usize> = BTreeMap::new();
        for i in about.iter().filter_map(|word| by_word.get(word.as_str())).flatten() {
            *shared.entry(*i).or_default() += 1;
        }
        let share =
            |(i, both): (&usize, &usize)| *both as f64 / (about.len() + others[*i].1.len() - both) as f64;
        let best = shared.iter().max_by(|a, b| share(*a).total_cmp(&share(*b)));
        if let Some(best) = best {
            found.push(Pair { own, other: others[*best.0].0.clone(), share: share(best) });
        }
    }
    found
}
