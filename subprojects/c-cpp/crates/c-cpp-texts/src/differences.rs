//! Where a final edition has other words than the draft next to it (spec 072 FR2, DEC-2), by its paragraphs and without these words: `spec-data/<text>/<version>/differences.txt`. The
//! edition's words count in each. Whoever writes a paragraph of the list writes it from the edition, for people know the draft.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use units::marks::number_of;

use crate::both::Joined;

/// The file: a paragraph in each line, how many words are others there, and a number for the words of both.
pub fn file(text: &str, joined: &Joined) -> String {
    let mut out = format!(
        "# Where the final edition of {text} has other words than the draft next to it (spec 072 FR2): the paragraph, how many words are others, and a number for the words\n\
         # of both. The edition counts in each. `cargo run -p c-cpp-texts -- differences {text}` writes this file, and `show-differences {text}` prints the words.\n"
    );
    let words = |own: &str| own.split_whitespace().count();
    let mut places: Vec<(String, usize, String)> = Vec::new();
    for own in &joined.differences {
        let place = format!("{}.{}", own.label, own.place.replace(' ', "_"));
        let (count, both) = (words(&own.old).max(words(&own.new)), format!("{}\n{}\n", own.old, own.new));
        match places.last_mut().filter(|(last, ..)| *last == place) {
            Some((_, all, text)) => {
                *all += count;
                *text += &both;
            }
            None => places.push((place, count, both)),
        }
    }
    for label in &joined.gone {
        places.push((format!("{label}_is_gone"), 0, String::new()));
    }
    for label in &joined.new {
        places.push((format!("{label}_is_new"), 0, String::new()));
    }
    for (place, count, both) in places {
        let _ = writeln!(out, "{place}\t{count}\t{:016x}", number_of(&both));
    }
    out
}

/// How many words are others, by what kind of change it is: the first is the words of the draft, and the second those of the edition.
pub fn by_words(joined: &Joined) -> Vec<((&str, &str), usize)> {
    let mut found: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for own in &joined.differences {
        *found.entry((&own.old, &own.new)).or_default() += 1;
    }
    let mut found: Vec<_> = found.into_iter().collect();
    found.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    found
}
