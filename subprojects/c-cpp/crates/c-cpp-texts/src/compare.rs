//! Two readings of nearly the same words, made in two ways, held against each other (spec 072 FR2): what the source of a draft says, block by block, and what stands on the pages of the
//! edition. Where the words differ, the edition counts, and the place is one of the list.

use std::collections::HashMap;
use std::ops::Range;

/// A word, or a sign by itself, as it is compared: in small letters, and without what the two ways of setting a text do differently.
pub type Token = String;

/// The marks of footnotes among the letters of a line: one of these with the number of the footnote added. The number is another one where an earlier footnote is gone, so that
/// it isn't compared.
const MARKS: std::ops::RangeInclusive<char> = '\u{E000}'..='\u{F8FF}';

/// The mark of a footnote.
pub fn mark(number: u32) -> char {
    char::from_u32(0xE000 + number).filter(|c| MARKS.contains(c)).unwrap_or('\u{E000}')
}

/// The number of the footnote that a letter is the mark of.
pub fn marked(c: char) -> Option<u32> {
    MARKS.contains(&c).then(|| u32::from(c) - 0xE000)
}

/// The words and signs of a text, each with the place of its letters. A hyphen between two letters is none, for a page cuts words with it at the end of a line.
pub fn words(letters: &[char]) -> Vec<(Token, Range<usize>)> {
    let mut found: Vec<(Token, Range<usize>)> = Vec::new();
    let mut word = (String::new(), 0..0);
    let chars: Vec<(char, usize)> =
        letters.iter().enumerate().flat_map(|(i, c)| same(*c).map(move |own| (own, i))).collect();
    let is_of_word = |c: char| c.is_alphanumeric() || c == '_';
    for (i, (c, place)) in chars.iter().copied().enumerate() {
        if is_of_word(c) {
            if word.0.is_empty() {
                word.1.start = place;
            }
            word.0.push(c);
            word.1.end = place + 1;
            continue;
        }
        let is_inside = !word.0.is_empty() && chars.get(i + 1).is_some_and(|(next, _)| is_of_word(*next));
        if c == '-' && is_inside {
            continue;
        }
        if !word.0.is_empty() {
            found.push(std::mem::take(&mut word));
        }
        if !c.is_whitespace() {
            found.push((c.to_string(), place..place + 1));
        }
    }
    if !word.0.is_empty() {
        found.push(word);
    }
    found
}

/// The words alone.
pub fn tokens(text: &str) -> Vec<Token> {
    words(&text.chars().collect::<Vec<_>>()).into_iter().map(|(word, _)| word).collect()
}

/// What a character is compared as.
fn same(c: char) -> impl Iterator<Item = char> {
    let own = match c {
        '’' | '‘' | '′' | '`' => "'",
        '“' | '”' => "\"",
        '–' | '−' | '‐' | '‑' => "-",
        '∗' => "*",
        '·' | '⋅' => "·",
        '…' => "...",
        '⋯' => "···",
        '∼' | '˜' => "~",
        '〈' | '⟨' | '\u{2329}' => "⟨",
        '〉' | '⟩' | '\u{232A}' => "⟩",
        '∕' | '⁄' => "/",
        '∣' => "|",
        'ϕ' => "φ",
        'µ' => "μ",
        '≠' => "\u{338}=",
        '\u{A0}' => " ",
        c if MARKS.contains(&c) => "\u{E000}",
        _ => "",
    };
    let is_other = !own.is_empty() || c == '\u{AD}';
    let lower = (!is_other).then(|| c.to_lowercase()).into_iter().flatten();
    own.chars().chain(lower)
}

/// A place in which the two have other words: where it is in the one and in the other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub old: Range<usize>,
    pub new: Range<usize>,
}

/// Where two lists of words differ.
pub fn changes(old: &[Token], new: &[Token]) -> Vec<Change> {
    let mut found = Vec::new();
    let (mut i, mut j) = (0, 0);
    for (x, y) in pairs(old, new).into_iter().chain([(old.len(), new.len())]) {
        if x > i || y > j {
            found.push(Change { old: i..x, new: j..y });
        }
        (i, j) = (x + 1, y + 1);
    }
    found
}

/// The places of the words that both have in the same order, as many as there are.
pub fn pairs(old: &[Token], new: &[Token]) -> Vec<(usize, usize)> {
    let (a, b) = numbers(old, new);
    let mut pairs = Vec::new();
    align(&a, &b, 0, 0, &mut pairs);
    pairs
}

/// The words of both as numbers, the same one for the same word.
fn numbers(old: &[Token], new: &[Token]) -> (Vec<u32>, Vec<u32>) {
    let mut ids: HashMap<&str, u32> = HashMap::new();
    let mut found = Vec::with_capacity(old.len() + new.len());
    for word in old.iter().chain(new) {
        let next = ids.len() as u32;
        found.push(*ids.entry(word.as_str()).or_insert(next));
    }
    let rest = found.split_off(old.len());
    (found, rest)
}

/// So many pairs of words are compared one by one.
const MOST: usize = 4_000_000;

/// The pairs of places with the same word, as many as there are in the same order.
fn align(a: &[u32], b: &[u32], from: usize, to: usize, pairs: &mut Vec<(usize, usize)>) {
    let front = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    pairs.extend((0..front).map(|i| (from + i, to + i)));
    let (a, b) = (&a[front..], &b[front..]);
    let (from, to) = (from + front, to + front);
    let back = a.iter().rev().zip(b.iter().rev()).take_while(|(x, y)| x == y).count();
    let (inner_a, inner_b) = (&a[..a.len() - back], &b[..b.len() - back]);
    if !inner_a.is_empty() && !inner_b.is_empty() {
        if inner_a.len() * inner_b.len() <= MOST {
            longest(inner_a, inner_b, from, to, pairs);
        } else {
            let anchors = anchors(inner_a, inner_b);
            let (mut i, mut j) = (0, 0);
            for (x, y) in anchors.iter().copied().chain([(inner_a.len(), inner_b.len())]) {
                if anchors.is_empty() {
                    // Nothing in common that stands once: the two are taken for different ones.
                    break;
                }
                align(&inner_a[i..x], &inner_b[j..y], from + i, to + j, pairs);
                if x < inner_a.len() {
                    pairs.push((from + x, to + y));
                }
                (i, j) = (x + 1, y + 1);
            }
        }
    }
    let (i, j) = (from + inner_a.len(), to + inner_b.len());
    pairs.extend((0..back).map(|k| (i + k, j + k)));
}

/// The longest list of words that both have in the same order.
fn longest(a: &[u32], b: &[u32], from: usize, to: usize, pairs: &mut Vec<(usize, usize)>) {
    let width = b.len() + 1;
    let mut table = vec![0_u16; (a.len() + 1) * width];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            table[i * width + j] = if a[i] == b[j] {
                table[(i + 1) * width + j + 1].saturating_add(1)
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            pairs.push((from + i, to + j));
            (i, j) = (i + 1, j + 1);
        } else if table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
}

/// Places where five words stand that both have once, in an order that both have.
fn anchors(a: &[u32], b: &[u32]) -> Vec<(usize, usize)> {
    const LONG: usize = 5;
    let places = |own: &[u32]| {
        let mut found: HashMap<Vec<u32>, Option<usize>> = HashMap::new();
        for (i, words) in own.windows(LONG).enumerate() {
            found.entry(words.to_vec()).and_modify(|place| *place = None).or_insert(Some(i));
        }
        found
    };
    let (of_a, of_b) = (places(a), places(b));
    let mut both: Vec<(usize, usize)> =
        of_a.iter().filter_map(|(words, i)| Some((((*i)?), (*of_b.get(words)?)?))).collect();
    both.sort_unstable();
    // The longest part of them that goes up in both.
    let mut ends: Vec<usize> = Vec::new();
    let mut before: Vec<Option<usize>> = vec![None; both.len()];
    for (k, (_, j)) in both.iter().enumerate() {
        let at = ends.partition_point(|end| both[*end].1 < *j);
        before[k] = at.checked_sub(1).map(|at| ends[at]);
        if at == ends.len() {
            ends.push(k);
        } else {
            ends[at] = k;
        }
    }
    let mut found = Vec::new();
    let mut last = ends.last().copied();
    while let Some(k) = last {
        found.push(both[k]);
        last = before[k];
    }
    found.reverse();
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(text: &str) -> Vec<Token> {
        tokens(text)
    }

    /// spec 072 FR2: a word that the end of a line cuts is the same, and so are the marks and dashes of both ways to set a text.
    #[test]
    fn words_are_compared_as_they_are_read() {
        assert_eq!(words("right-to-left char_-traits"), ["righttoleft", "char_traits"]);
        assert_eq!(words("p - q"), ["p", "-", "q"]);
        assert_eq!(words("‘a’ “b”"), ["'", "a", "'", "\"", "b", "\""]);
        assert_eq!(words("X::eq(a, b)"), ["x", ":", ":", "eq", "(", "a", ",", "b", ")"]);
    }

    /// spec 072 FR2: what the one has more, and what it says otherwise, is found where it is.
    #[test]
    fn changes_are_found() {
        let (old, new) = (words("the lid shall be blue and new"), words("the lid can be blue, and very new"));
        let found = changes(&old, &new);
        let shown: Vec<(String, String)> = found
            .iter()
            .map(|own| (old[own.old.clone()].join(" "), new[own.new.clone()].join(" ")))
            .collect();
        let expected = [("shall", "can"), ("", ","), ("", "very")];
        assert_eq!(shown, expected.map(|(a, b)| (a.to_string(), b.to_string())));
        assert!(changes(&old, &old).is_empty());
    }

    /// spec 072 FR2: long lists are cut where both have the same words once.
    #[test]
    fn long_lists_are_cut() {
        let old: Vec<Token> = (0..5000).map(|i| format!("w{}", i * 7919 % 5003)).collect();
        let mut new = old.clone();
        new[2500] = "other".into();
        new.insert(4000, "more".into());
        new.remove(10);
        let found = changes(&old, &new);
        assert_eq!(found.len(), 3);
        assert_eq!(found[0], Change { old: 10..11, new: 10..10 });
    }
}
