//! Runs of words that two texts have in common.

use std::ops::Range;

/// So many words in a row are the least that is looked for. A shorter one is a name, or what anybody would write.
pub const RUN: usize = 6;

/// Words that every text is full of, and what names of texts begin with, `Rec. ITU-T X.680 | ISO/IEC 8824-1`. What is made of them only, anybody
/// can have written.
const PLAIN: [&str; 68] = [
    "rec", "itu", "iec", "rfc", "the", "are", "was", "were", "been", "its", "that", "this", "these", "those",
    "which", "with", "for", "from", "and", "not", "then", "than", "when", "where", "one", "all", "any",
    "each", "other", "their", "they", "has", "have", "had", "can", "may", "must", "shall", "should", "such",
    "into", "only", "same", "between", "but", "also", "there", "will", "would", "does", "how", "what", "who",
    "here", "more", "most", "some", "very", "used", "use", "uses", "using", "given", "nor", "yet", "you",
    "our", "per",
];

/// A word of a text: letters and digits, in small letters, and where it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Word {
    pub text: String,
    pub place: Range<usize>,
}

impl Word {
    /// Whether it says something: no number, nothing as short as `is`, and none that every text is full of.
    pub fn says_something(&self) -> bool {
        self.text.chars().count() > 2
            && !self.text.starts_with(|c: char| c.is_ascii_digit())
            && !PLAIN.contains(&&self.text[..])
    }
}

/// The words of a text, without what is between them, so that a hyphen, the end of a line or another kind of quotation mark makes no
/// difference. An address is no words.
pub fn words(text: &str) -> Vec<Word> {
    let is_inside = |c: char| c.is_alphanumeric() || c == '_';
    let mut found: Vec<Word> = Vec::new();
    let mut from = None;
    let mut skip = 0;
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        if i < skip {
            continue;
        }
        match (is_inside(c), from) {
            (true, None) => from = Some(i),
            (false, Some(start)) => {
                from = None;
                let is_address =
                    matches!(&text[start..i], "http" | "https" | "ftp") && text[i..].starts_with("://");
                if is_address || &text[start..i] == "www" && c == '.' {
                    skip = text[i..]
                        .find(|c: char| c.is_whitespace() || "<>\"'`)]".contains(c))
                        .map_or(text.len(), |end| i + end);
                    continue;
                }
                // `_x_` is a variable of an algorithm: the marks are no part of it.
                let word = text[start..i].trim_matches('_');
                if !word.is_empty() {
                    let start = start + text[start..i].find(word).unwrap_or_default();
                    found.push(Word { text: word.to_lowercase(), place: start..start + word.len() });
                }
            }
            _ => {}
        }
    }
    found
}

/// A number for each run of so many words, in their order. It is the same everywhere and always, for the numbers of a text are kept.
pub fn runs(words: &[Word]) -> Vec<u64> {
    let numbers: Vec<u64> = words.iter().map(|word| number(&word.text)).collect();
    let of = |run: &[u64]| {
        run.iter().fold(0u64, |all, word| (all.rotate_left(5) ^ word).wrapping_mul(0x517C_C1B7_2722_0A95))
    };
    numbers.windows(RUN).map(of).collect()
}

/// FNV-1a.
pub fn number(word: &str) -> u64 {
    word.bytes()
        .fold(0xCBF2_9CE4_8422_2325, |all, byte| (all ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01B3))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(text: &str) -> Vec<String> {
        words(text).into_iter().map(|word| word.text).collect()
    }

    /// spec 003 FR14: words are the same in whatever a text and a file have between them, and an address has none.
    #[test]
    fn what_is_between_words_makes_no_difference() {
        assert_eq!(
            of("A blue-green\n  _lamp_ (No. 7), “lit”."),
            ["a", "blue", "green", "lamp", "no", "7", "lit"]
        );
        assert_eq!(
            of("see https://example.com/a-lamp_b?c=d, or www.example.com/e: both"),
            ["see", "or", "both"]
        );
        assert_eq!(of("snake_case __ x"), ["snake_case", "x"]);
        let text = "Größe _n_";
        let places: Vec<&str> = words(text).into_iter().map(|word| &text[word.place]).collect();
        assert_eq!(places, ["Größe", "n"]);
    }

    /// spec 003 FR14: a run is so many words, each with its number, and the same in every text and on every machine.
    #[test]
    fn a_run_has_the_same_number_everywhere() {
        let numbers = |text: &str| runs(&words(text));
        assert_eq!(numbers("one lamp is lit at noon"), numbers("One lamp—is\nlit, at “noon”"));
        assert_eq!(numbers("one lamp is lit at noon"), [0xB13A_6630_1A95_48A0]);
        assert_eq!(numbers("a one lamp is lit at noon")[1..], numbers("one lamp is lit at noon"));
        assert_ne!(numbers("one lamp is lit at noon"), numbers("lamp one is lit at noon"));
        assert!(numbers("one lamp is lit at").is_empty());
    }

    /// spec 003 FR14: what every text is full of says nothing, and neither does a number.
    #[test]
    fn some_words_say_something() {
        let says: Vec<String> = words("The lamp shall be 12 or 3px, and RFC only if it is lit")
            .into_iter()
            .filter(Word::says_something)
            .map(|word| word.text)
            .collect();
        assert_eq!(says, ["lamp", "lit"]);
    }
}
