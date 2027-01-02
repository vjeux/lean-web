//! `unicode/bidi`: the levels of texts in two directions and the order in which they are seen, by the files that Unicode publishes (spec 061 FR3, FR17, UAX #44 §6.3).
//!
//! `BidiTest.txt` has every text of up to four characters by their types, each in up to three directions, and under which levels and which order its lines stand. `BidiCharacterTest.txt` has texts of characters, with brackets among
//! them. A case is a few hundred of them, for there are 980,000 in each version; what is wrong says which.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Points, number};

pub struct Bidi;

/// So many texts are asked for together.
const TOGETHER: usize = 500;

/// A text with what is right of it.
#[derive(Debug, PartialEq, Eq)]
struct Text {
    request: Value,
    /// The level of the paragraph, where the file has it.
    paragraph: Option<u32>,
    /// The level of each character, and none for one that X9 removes.
    levels: Vec<Option<u32>>,
    order: Vec<u32>,
}

/// `x 1 0`.
fn levels(words: &str) -> Result<Vec<Option<u32>>> {
    let level = |word: &str| match word {
        "x" => Ok(None),
        word => word.parse().map(Some).with_context(|| format!("`{word}` is no level")),
    };
    words.split_whitespace().map(level).collect()
}

fn order(words: &str) -> Result<Vec<u32>> {
    words
        .split_whitespace()
        .map(|word| word.parse().with_context(|| format!("`{word}` is no place")))
        .collect()
}

/// The directions of the bits in `BidiTest.txt`.
const DIRECTIONS: [(u32, &str); 3] = [(1, "auto"), (2, "left"), (4, "right")];

/// The texts of `BidiTest.txt`: `@Levels: x 1 0`, `@Reorder: 2 1`, and under them lines as `LRE R L; 7`.
fn by_types(text: &str) -> Result<Vec<Text>> {
    let (mut all, mut of_levels, mut of_order) = (Vec::new(), None, None);
    for (line, at) in text.lines().zip(1..) {
        let at = || format!("line {at}");
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(words) = line.strip_prefix("@Levels:") {
            of_levels = Some(levels(words).with_context(at)?);
        } else if let Some(words) = line.strip_prefix("@Reorder:") {
            of_order = Some(order(words).with_context(at)?);
        } else {
            let (types, bits) = line.split_once(';').with_context(at)?;
            let bits = u32::from_str_radix(bits.trim(), 16).with_context(at)?;
            ensure!((1..8).contains(&bits), "{}: `{bits}` are no directions", at());
            let (levels, order) = of_levels.as_ref().zip(of_order.as_ref()).with_context(at)?;
            ensure!(types.split_whitespace().count() == levels.len(), "{}: its levels are others", at());
            for (_, direction) in DIRECTIONS.iter().filter(|(bit, _)| bits & bit != 0) {
                all.push(Text {
                    request: json!({ "types": types.trim(), "direction": direction }),
                    paragraph: None,
                    levels: levels.clone(),
                    order: order.clone(),
                });
            }
        }
    }
    Ok(all)
}

/// The texts of `BidiCharacterTest.txt`: `05D0 0028;1;1;1 1;1 0`, the characters, the direction, the level of the paragraph, the levels and the order.
fn by_characters(text: &str) -> Result<Vec<Text>> {
    let lines = text.lines().zip(1..).filter(|(line, _)| !line.is_empty() && !line.starts_with('#'));
    let read = |line: &str| -> Result<Text> {
        let [text, direction, paragraph, own, places] = line.split(';').collect::<Vec<_>>()[..] else {
            bail!("it has five fields")
        };
        let points: Points = text.split_whitespace().map(number).collect::<Result<_>>()?;
        let direction = match direction {
            "0" => "left",
            "1" => "right",
            "2" => "auto",
            _ => bail!("`{direction}` is no direction"),
        };
        let levels = levels(own)?;
        ensure!(levels.len() == points.len(), "its levels are others");
        Ok(Text {
            request: json!({ "text": points, "direction": direction }),
            paragraph: Some(paragraph.parse().context("the level of the paragraph")?),
            levels,
            order: order(places)?,
        })
    };
    lines.map(|(line, at)| read(line).with_context(|| format!("line {at}"))).collect()
}

/// How a file is read.
type Read = fn(&str) -> Result<Vec<Text>>;

const FILES: [(&str, &str, Read); 2] =
    [("types", "BidiTest.txt", by_types), ("characters", "BidiCharacterTest.txt", by_characters)];

/// What is right of a text, in the form of an answer.
fn expected(text: &Text) -> Value {
    let mut own = json!({ "levels": text.levels, "order": text.order });
    if let Some(level) = text.paragraph {
        own["paragraphs"] = json!([level]);
    }
    own
}

impl Suite for Bidi {
    fn name(&self) -> &str {
        "bidi"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for (version, directory) in inputs.versions("unicode-tests")? {
            for (kind, file, read) in FILES {
                let path: &Path = &directory.join(file);
                let text =
                    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
                let texts = read(&text).with_context(|| path.display().to_string())?;
                *counts.entry(kind).or_default() += texts.len();
                for (texts, part) in texts.chunks(TOGETHER).zip(0..) {
                    let requests: Vec<&Value> = texts.iter().map(|text| &text.request).collect();
                    cases.push(Case {
                        id: format!("{kind}/{version}/{part:04}"),
                        request: json!({ "version": version, "ask": "bidi texts", "texts": requests }),
                        expected: texts.iter().map(expected).collect(),
                    });
                }
            }
        }
        ensure!(
            FILES.iter().all(|(kind, ..)| counts.get(kind).is_some_and(|n| *n > 0)),
            "a file has no texts"
        );
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let (Some(own), Some(right)) = (answer["texts"].as_array(), case.expected.as_array()) else {
            return Verdict::fail(format!("no texts: {}", excerpt(&answer.to_string())));
        };
        if own.len() != right.len() {
            return Verdict::fail(format!("{} texts, and {} were asked for", own.len(), right.len()));
        }
        // The level of a paragraph is only in one of the files.
        let is_right = |own: &Value, right: &Value| {
            right.as_object().is_some_and(|fields| fields.iter().all(|(name, value)| own[name] == *value))
        };
        let wrong: Vec<usize> = (0..own.len()).filter(|i| !is_right(&own[*i], &right[*i])).collect();
        match wrong[..] {
            [] => Verdict::pass(),
            [i, ..] => Verdict::fail(excerpt(&format!(
                "{} of {} are wrong, the first is {}: {} where {} is right",
                wrong.len(),
                own.len(),
                case.request["texts"][i],
                own[i],
                right[i]
            ))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR17: both files, line by line: a text in each of its directions, with levels and order, and lines that are none.
    #[test]
    fn texts_of_both_files_are_read() {
        let types = "# x\n\n@Levels:\tx 1 0\n@Reorder:\t1 2\nLRE R L; 5\n";
        let all = by_types(types).unwrap();
        let directions: Vec<&Value> = all.iter().map(|text| &text.request["direction"]).collect();
        assert_eq!(directions, ["auto", "right"]);
        assert_eq!((&all[0].levels[..], &all[0].order[..]), (&[None, Some(1), Some(0)][..], &[1, 2][..]));
        assert_eq!(all[0].request["types"], "LRE R L");
        for (from, to) in
            [("; 5", "; 8"), ("; 5", ""), ("x 1 0", "x 1"), ("x 1 0", "y 1 0"), ("@Levels", "# ")]
        {
            assert!(by_types(&types.replacen(from, to, 1)).is_err(), "{from}");
        }
        let characters = "05D0 0061;1;1;1 2;1 0\n";
        let all = by_characters(characters).unwrap();
        assert_eq!(all[0].request, json!({ "text": [0x5D0, 0x61], "direction": "right" }));
        assert_eq!((all[0].paragraph, &all[0].order[..]), (Some(1), &[1, 0][..]));
        for (from, to) in [(";1;1", ";3;1"), ("1 2", "1"), (";1 0", ""), ("0061", "x")] {
            assert!(by_characters(&characters.replacen(from, to, 1)).is_err(), "{from}");
        }
    }

    /// spec 061 FR3, FR17: one wrong level, one wrong place or one wrong paragraph makes a case fail, and so do texts that are not there.
    #[test]
    fn every_text_is_judged() {
        let texts = by_characters("05D0 0061;1;1;1 2;1 0\n0061 200E 202C;2;0;0 0 x;0 1\n").unwrap();
        let expected: Value = texts.iter().map(expected).collect();
        let requests: Vec<&Value> = texts.iter().map(|text| &text.request).collect();
        let case = Case {
            id: "characters/1.0/0000".into(),
            request: json!({ "texts": requests }),
            expected: expected.clone(),
        };
        let right = json!({ "texts": expected });
        assert_eq!(Bidi.judge(&case, &right), Verdict::pass());
        for (field, wrong) in
            [("levels", json!([1, 1])), ("order", json!([0, 1])), ("paragraphs", json!([0]))]
        {
            let mut own = right.clone();
            own["texts"][0][field] = wrong;
            assert_ne!(Bidi.judge(&case, &own), Verdict::pass(), "{field}");
        }
        assert_ne!(Bidi.judge(&case, &json!({ "texts": [expected[0]] })), Verdict::pass());
        assert_ne!(Bidi.judge(&case, &json!({})), Verdict::pass());
    }
}
