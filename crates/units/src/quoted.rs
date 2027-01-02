//! Whether a quotation stands where its comment says, `"…" (RFC 9110, 8.4.1.2)`, word for word. "Quoted beside the Lean" is one of the ways in which a unit counts as written (spec 006 DEC-26), so a quotation that
//! somebody has made up, changed or given another section would count, too.

use std::collections::{BTreeMap, BTreeSet};

use crate::citations::Citation;
use crate::program::Counted;
use crate::tree::Tree;

/// The words of a text or of a quotation in small letters, ` a lamp must be lit `, whatever stands between them: `color_0` is one word, and so is `reader's`.
fn words(text: &str) -> String {
    let mut out = String::from(" ");
    for c in text.chars().filter(|c| !matches!(c, '_' | '\'' | '’')) {
        if c.is_alphanumeric() {
            out.extend(c.to_lowercase());
        } else if !out.ends_with(' ') {
            out.push(' ');
        }
    }
    if !out.ends_with(' ') {
        out.push(' ');
    }
    out
}

/// A quotation as it stands, and the same without what its writer has put in brackets: `[t]he` has another letter than the text, and `[the lamp]` stands for something, if it isn't the text's own.
fn readings(quotation: &str) -> [String; 2] {
    let (mut own, mut without) = (String::new(), String::new());
    let mut rest = quotation;
    while let Some((before, behind)) = rest.split_once('[') {
        let (inside, after) = behind.split_once(']').unwrap_or((behind, ""));
        // `tree[I]` is the text's own.
        let is_letter = inside.chars().count() == 1
            && !before.ends_with(char::is_alphanumeric)
            && after.starts_with(char::is_alphabetic);
        let [as_it_stands, as_it_is_there] = if is_letter {
            [inside.to_string(), inside.to_string()]
        } else {
            [format!("[{inside}]"), "…".into()]
        };
        own = own + before + &as_it_stands;
        without = without + before + &as_it_is_there;
        rest = after;
    }
    [own + rest, without + rest]
}

/// The words of a quotation, those on either side of `…` apart.
fn pieces(quotation: &str) -> Vec<String> {
    let all = quotation.split('…').flat_map(|piece| piece.split("..."));
    all.map(words).filter(|piece| !piece.trim().is_empty()).collect()
}

/// Whether a quotation has two words of a language one behind the other. A formula and a name have none, and a text often has them in another way than a comment can, `\lfloor{C\over 4}\rfloor`.
fn is_of_words(quotation: &str) -> bool {
    let letters = |word: &str| -> usize {
        let word = word.trim_matches(|c: char| ".,;:'’\"“”".contains(c));
        if word.chars().all(char::is_alphabetic) { word.chars().count() } else { 0 }
    };
    let all: Vec<usize> = quotation.split_whitespace().map(letters).collect();
    all.windows(2).any(|two| two[0].min(two[1]) > 1 && two[0].max(two[1]) > 2)
}

/// Whether the pieces stand in a text, one behind the other.
fn has(text: &str, pieces: &[String]) -> bool {
    let mut rest = text;
    pieces.iter().all(|piece| {
        let Some(at) = rest.find(piece.as_str()) else { return false };
        // The next one can begin where this one ends, with the space between them.
        rest = &rest[at + piece.len() - 1..];
        true
    })
}

/// The words of a text by the names of its sections.
#[derive(Default)]
struct Sections(BTreeMap<String, Vec<String>>);

impl Sections {
    fn of(all: &[&Counted]) -> Sections {
        let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for said in all.iter().flat_map(|own| &own.units) {
            let own = by.entry(said.section.clone()).or_default();
            own.extend(
                [said.title.as_str(), said.passage.text()].map(words).into_iter().filter(|own| own.len() > 1),
            );
        }
        Sections(by)
    }

    /// The section and those below it; with no name, all.
    fn below<'a>(&'a self, section: Option<&'a str>) -> impl Iterator<Item = (&'a String, &'a Vec<String>)> {
        self.0.iter().filter(move |(name, _)| {
            let rest = section.map_or(Some(""), |section| name.strip_prefix(section));
            rest.is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', ',', ' ', '/']))
        })
    }

    /// The sections below this one that have these words.
    fn places<'a>(&'a self, quotation: &str, section: Option<&'a str>) -> Vec<&'a str> {
        let ways = readings(quotation).map(|own| pieces(&own));
        let is_there = |texts: &Vec<String>| texts.iter().any(|text| ways.iter().any(|way| has(text, way)));
        self.below(section).filter(|(_, texts)| is_there(texts)).map(|(name, _)| name.as_str()).collect()
    }
}

/// The quotations that name a place of these texts and don't stand there, `<path>:<line>: …`. One that names several places stands in one of them; of a text that isn't among these nobody says anything here.
pub fn wrong(all: &[&Counted], tree: &Tree) -> Vec<String> {
    let mut by: BTreeMap<&str, Vec<&Counted>> = BTreeMap::new();
    all.iter().for_each(|own| by.entry(&own.cited).or_default().push(own));
    let texts: BTreeMap<&str, Sections> =
        by.into_iter().map(|(name, own)| (name, Sections::of(&own))).collect();
    let mut found = BTreeSet::new();
    // What a program has made of a text has its words from there.
    let by_hand = tree.placed.iter().filter(|(at, ..)| !at.contains("/Gen/"));
    for (at, quotation, places) in by_hand.filter(|(_, quotation, _)| is_of_words(quotation)) {
        let of_these: Vec<(&Citation, &Sections)> =
            places.iter().filter_map(|place| Some((place, texts.get(place.text.as_str())?))).collect();
        // Another one of its places is of a text that somebody else reads.
        if of_these.len() < places.len() || of_these.is_empty() {
            continue;
        }
        let is_there = |(place, text): &(&Citation, &Sections)| {
            !text.places(quotation, place.section.as_deref()).is_empty()
        };
        // A section that this text doesn't have is of another one, where nobody says of which: `(RFC 4648, 4) … (§23.3.2.3)`.
        let is_of_another = |(place, text): &(&Citation, &Sections)| {
            tree.without_a_text.contains(&(at.clone(), quotation.clone()))
                && text.below(place.section.as_deref()).next().is_none()
        };
        if of_these.iter().any(|own| is_there(own) || is_of_another(own)) {
            continue;
        }
        let named = of_these.iter().map(|(place, _)| match &place.section {
            Some(section) => format!("{}, {section}", place.text),
            None => place.text.clone(),
        });
        let named: Vec<String> = named.collect();
        let there: BTreeSet<&str> =
            of_these.iter().flat_map(|(_, text)| text.places(quotation, None)).collect();
        let there = match there.is_empty() {
            true => "and nowhere else in the text".to_string(),
            false => format!("but in {}", there.into_iter().take(4).collect::<Vec<_>>().join(", ")),
        };
        found.insert(format!("{at}: “{quotation}” is not in {}, {there}", named.join(" or in ")));
    }
    found.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Said;
    use crate::sentences::{Form, Passage};

    fn text(cited: &str, sections: &[(&str, &str, &str)]) -> Counted {
        let of = |(section, title, words): &(&str, &str, &str)| {
            let mut passage = Passage::default();
            passage.push(words, Form::Prose);
            Said { section: section.to_string(), title: title.to_string(), passage, ..Said::default() }
        };
        Counted {
            text: cited.to_string(),
            cited: cited.to_string(),
            file: "a.txt".into(),
            units: sections.iter().map(of).collect(),
        }
    }

    /// spec 004 FR25, spec 006 DEC-26: a quotation with a place stands there word for word, for quoted beside the Lean is one of the ways in which a unit counts as written. What a program wrote has its words from the
    /// text, and of a text that isn't read here nobody says anything.
    #[test]
    fn quotations_stand_where_they_say() {
        let one = text(
            "rfc1",
            &[
                ("4.2", "Lamps of the Harbor", "A lamp\n| MUST be lit before a ship comes in.\n"),
                (
                    "4.2.1",
                    "",
                    "-- It SHOULD have the color_0 of the\n-- other lamps. Then lamp[I].Len is known.\n",
                ),
                ("5", "", "A ship is never lit."),
            ],
        );
        let found = |comment: &str| {
            let mut tree = Tree::default();
            tree.add("lean/Lamp.lean", &format!("/-- {comment} -/\ndef lamp := 1\n"));
            wrong(&[&one], &tree)
        };
        for right in [
            "\"A lamp MUST be lit before a ship comes in.\" (RFC 1, 4.2)",
            "\"`[a] = b_0 over 2`\" (RFC 1, 4.2), for a formula is written in another way",
            "\"[t]hen lamp[I].Len is known\" (RFC 1, 4.2), \"[The lamp] SHOULD have the color_0\" (RFC 1, 4.2)",
            "the bytes (RFC 1, 4.2): \"made up by somebody\" (§23.3.2.3), which is no section of that one",
            "\"Lamps of the Harbor\" (RFC 1, 4.2), \"[i]t SHOULD have the color0 of the other lamps\" (RFC 1, 4.2)",
            "\"A lamp … before a ship comes in\" (RFC 1, 5; RFC 1, 4.2)",
            "\"A ship is never lit.\" (RFC 1), \"made up by somebody\" (RFC 2, 4.2), \"made up by somebody\"",
            // Of a standard that has no name here, and a place that can be of either.
            "\"Made up by somebody\" (HTML §4.2), \"with padding omitted\" (§5.3.4; RFC 1, 4.2)",
        ] {
            assert_eq!(found(right), [""; 0], "{right}");
        }
        for (wrong, says) in [
            ("\"made up by somebody\" (RFC 1, 23.3)", "is not in rfc1, 23.3, and nowhere else in the text"),
            ("RFC 1: \"A ship is never lit.\" (§4.2)", "is not in rfc1, 4.2, but in 5"),
            (
                "\"A lamp MUST be lit before a ship leaves.\" (RFC 1, 4.2)",
                "is not in rfc1, 4.2, and nowhere else in the text",
            ),
            ("\"A ship is never lit.\" (RFC 1, 4.2)", "is not in rfc1, 4.2, but in 5"),
            (
                "\"A lamp MUST be lit\" (RFC 1, 4.2.1 and 5)",
                "is not in rfc1, 4.2.1 or in rfc1, 5, but in 4.2",
            ),
        ] {
            let found = found(wrong);
            assert!(
                found.len() == 1 && found[0].starts_with("lean/Lamp.lean:1: ") && found[0].ends_with(says),
                "{wrong}: {found:?}"
            );
        }
        let mut made = Tree::default();
        made.add("lean/Web/Gen/Lamp.lean", "/-- \"A ship is never lit.\" (RFC 1, 4.2) -/\ndef lamp := 1\n");
        assert_eq!(wrong(&[&one], &made), [""; 0]);
    }
}
