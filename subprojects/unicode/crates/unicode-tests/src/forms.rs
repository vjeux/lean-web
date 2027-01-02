//! `unicode/forms`: UTF-8, UTF-16 and UTF-32 (chapter 3, §3.9) and their encoding schemes (§3.10), against Rust's own library, which others wrote: every pair of bytes, sequences of up to four that are at the edges of table 3-7 and ones put together by chance, with one U+FFFD for each maximal subpart as
//! `String::from_utf8_lossy` has it, and the same of code units of 16 and of 32 bits (spec 061 FR15, FR17).

use anyhow::Result;
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

pub struct Forms;

/// How many sequences one question has.
const TOGETHER: usize = 4096;

/// The encoding schemes with the size of their units, and whether the lowest byte comes first where the name or the mark says so.
const SCHEMES: [(&str, usize); 7] = [
    ("utf-8", 1),
    ("utf-16be", 2),
    ("utf-16le", 2),
    ("utf-16", 2),
    ("utf-32be", 4),
    ("utf-32le", 4),
    ("utf-32", 4),
];

/// What the bytes of a scheme are as code units, and how many are left: by chapter 3, §3.10, with the order of the name, or else of the byte order mark, or else `believed`.
fn units_of(scheme: &str, width: usize, bytes: &[u8], is_little: bool) -> (Vec<u32>, usize) {
    let marks: [&[u8]; 2] =
        if width == 2 { [&[0xFE, 0xFF], &[0xFF, 0xFE]] } else { [&[0, 0, 0xFE, 0xFF], &[0xFF, 0xFE, 0, 0]] };
    let marked = marks.iter().position(|mark| bytes.starts_with(mark));
    let (is_little, bytes) = match (scheme.ends_with("be"), scheme.ends_with("le"), marked) {
        (true, ..) => (false, bytes),
        (_, true, _) => (true, bytes),
        (.., Some(place)) if width > 1 => (place == 1, &bytes[width..]),
        _ => (is_little, bytes),
    };
    let units = bytes.chunks_exact(width);
    let left = units.remainder().len();
    let unit = |own: &[u8]| match (width, is_little) {
        (2, false) => u32::from(u16::from_be_bytes([own[0], own[1]])),
        (2, true) => u32::from(u16::from_le_bytes([own[0], own[1]])),
        (4, false) => u32::from_be_bytes([own[0], own[1], own[2], own[3]]),
        (4, true) => u32::from_le_bytes([own[0], own[1], own[2], own[3]]),
        _ => u32::from(own[0]),
    };
    (units.map(unit).collect(), left)
}

/// The bytes that a text has in each scheme, by both orders, and with a byte order mark and without one.
fn bytes_of(scheme: &str, width: usize, text: &str, is_little: bool, has_mark: bool) -> Vec<u8> {
    let is_little = scheme.ends_with("le") || is_little && !scheme.ends_with("be");
    let has_mark = has_mark && width > 1 && !scheme.ends_with("be") && !scheme.ends_with("le");
    let marked = if has_mark { format!("\u{FEFF}{text}") } else { text.to_string() };
    match width {
        1 => marked.into_bytes(),
        2 if is_little => marked.encode_utf16().flat_map(u16::to_le_bytes).collect(),
        2 => marked.encode_utf16().flat_map(u16::to_be_bytes).collect(),
        _ if is_little => marked.chars().flat_map(|c| u32::from(c).to_le_bytes()).collect(),
        _ => marked.chars().flat_map(|c| u32::from(c).to_be_bytes()).collect(),
    }
}

/// What a sequence is decoded to, and whether it is well-formed.
type Decoded = (Vec<u32>, bool);

/// What the units of a text are in each of the three forms, or nothing where some are ill-formed (D93).
fn in_all_forms(text: &[u32], is_right: bool) -> Value {
    let text: String = text.iter().filter_map(|c| char::from_u32(*c)).collect();
    if !is_right {
        return json!([null, null, null]);
    }
    let wide: Vec<u32> = text.chars().map(u32::from).collect();
    json!([text.as_bytes(), text.encode_utf16().collect::<Vec<u16>>(), wide])
}

/// How many pairs of surrogates there are: as many as characters that have no unit of 16 bits by themselves.
fn pairs(text: &[u32]) -> usize {
    text.iter().filter(|c| **c > 0xFFFF).count()
}

fn of_bytes(units: &[u32]) -> Decoded {
    let bytes: Vec<u8> = units.iter().filter_map(|unit| u8::try_from(*unit).ok()).collect();
    let text = String::from_utf8_lossy(&bytes);
    (text.chars().map(u32::from).collect(), std::str::from_utf8(&bytes).is_ok())
}

fn of_pairs(units: &[u32]) -> Decoded {
    let units: Vec<u16> = units.iter().filter_map(|unit| u16::try_from(*unit).ok()).collect();
    let text = String::from_utf16_lossy(&units);
    (text.chars().map(u32::from).collect(), String::from_utf16(&units).is_ok())
}

fn of_wide(units: &[u32]) -> Decoded {
    let all: Vec<Option<char>> = units.iter().map(|unit| char::from_u32(*unit)).collect();
    let text = all.iter().map(|c| c.map_or(0xFFFD, u32::from)).collect();
    (text, all.iter().all(Option::is_some))
}

/// The bytes at which some row of table 3-7 begins or ends, one beside each, and a letter.
const EDGES: [u32; 33] = [
    0x00, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC1, 0xC2, 0xC3, 0xDF, 0xE0, 0xE1, 0xE2,
    0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF2, 0xF3, 0xF4, 0xF5, 0xF7, 0xF8, 0xFB, 0xFC, 0xFE, 0xFF,
];

/// Code units of 16 bits at the edges of the surrogates.
const UNITS: [u32; 11] = [0x0, 0x41, 0xD7FF, 0xD800, 0xD801, 0xDBFF, 0xDC00, 0xDC01, 0xDFFF, 0xE000, 0xFFFF];

/// Code units of 32 bits at the edges of the scalar values.
const WIDE: [u32; 9] = [0x0, 0x41, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF, 0x10_FFFF, 0x11_0000];

/// Every sequence of `length` of some units.
fn all_of(units: &[u32], length: u32) -> Vec<Vec<u32>> {
    let count = units.len().pow(length);
    let digit = |i: usize, place: u32| units[i / units.len().pow(place) % units.len()];
    (0..count).map(|i| (0..length).map(|place| digit(i, place)).collect()).collect()
}

/// Numbers by a rule that gives the same ones each time (xorshift), for sequences of chance.
struct Chance(u64);

impl Chance {
    fn below(&mut self, count: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % count as u64).unwrap_or(0)
    }

    fn sequences(&mut self, units: &[u32], count: usize) -> Vec<Vec<u32>> {
        let one = |chance: &mut Chance| {
            let length = 5 + chance.below(12);
            (0..length).map(|_| units[chance.below(units.len())]).collect()
        };
        (0..count).map(|_| one(self)).collect()
    }
}

/// The name of a form, and of a part of its sequences, what they are decoded to, and the sequences.
type Part = (&'static str, &'static str, fn(&[u32]) -> Decoded, Vec<Vec<u32>>);

fn sequences() -> Vec<Part> {
    let bytes: Vec<u32> = (0..0x100).collect();
    let mut chance = Chance(0x2545_F491_4F6C_DD1D);
    let scalars = (0..0x11_0000u32).step_by(37).filter_map(char::from_u32);
    let encoded: Vec<Vec<u32>> =
        scalars.clone().map(|c| c.to_string().bytes().map(u32::from).collect()).collect();
    let paired =
        scalars.map(|c| c.encode_utf16(&mut [0; 2]).iter().map(|unit| u32::from(*unit)).collect()).collect();
    vec![
        ("utf-8", "one", of_bytes, all_of(&bytes, 1)),
        ("utf-8", "two", of_bytes, all_of(&bytes, 2)),
        ("utf-8", "three", of_bytes, all_of(&EDGES, 3)),
        ("utf-8", "four", of_bytes, all_of(&EDGES, 4)),
        ("utf-8", "chance", of_bytes, chance.sequences(&EDGES, 20_000)),
        ("utf-8", "characters", of_bytes, encoded),
        ("utf-16", "three", of_pairs, all_of(&UNITS, 3)),
        ("utf-16", "chance", of_pairs, chance.sequences(&UNITS, 5_000)),
        ("utf-16", "characters", of_pairs, paired),
        ("utf-32", "two", of_wide, all_of(&WIDE, 2)),
    ]
}

impl Suite for Forms {
    fn name(&self) -> &str {
        "forms"
    }

    /// A case is some sequences of one form. Nothing of it depends on a version of Unicode, so the version is the newest one that is here.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let versions = inputs.versions("unicode")?;
        let Some((version, _)) = versions.last() else { return Ok(Vec::new()) };
        let mut cases = Vec::new();
        for (form, part, decoded, all) in sequences() {
            for (i, some) in all.chunks(TOGETHER).enumerate() {
                let right = some.iter().map(|units| decoded(units)).collect::<Vec<Decoded>>();
                cases.push(Case {
                    id: format!("{form}/{part}/{i:03}"),
                    request: json!({ "version": version, "ask": "decode", "form": form, "strings": some }),
                    expected: right
                        .iter()
                        .map(|(text, is_right)| {
                            json!([text, is_right, in_all_forms(text, *is_right), pairs(text)])
                        })
                        .collect(),
                });
            }
        }
        // What the bytes of each scheme are: texts that are written with them, and bytes of chance with some of a mark in front.
        let mut chance = Chance(0x9E37_79B9_7F4A_7C15);
        let texts: Vec<String> =
            ["", "M\u{430}\u{4E8C}\u{10302}", "\u{FEFF}a", "\u{FFFE}\u{FFFF}", "a\u{10FFFF}"]
                .map(String::from)
                .to_vec();
        for (scheme, width) in SCHEMES {
            for (is_little, has_mark) in [(false, false), (false, true), (true, false), (true, true)] {
                let wide = |bytes: Vec<u8>| bytes.into_iter().map(u32::from).collect::<Vec<u32>>();
                let written: Vec<Vec<u32>> = texts
                    .iter()
                    .map(|text| wide(bytes_of(scheme, width, text, is_little, has_mark)))
                    .collect();
                let order = if is_little { "little" } else { "big" };
                let points: Vec<Vec<u32>> =
                    texts.iter().map(|text| text.chars().map(u32::from).collect()).collect();
                cases.push(Case {
                    id: format!("written/{scheme}/{order}-{has_mark}"),
                    request: json!({ "version": version, "ask": "serialize", "scheme": scheme, "order": order, "hasMark": has_mark, "texts": points }),
                    expected: json!(written),
                });
                let bytes = [0x00, 0xFE, 0xFF, 0xEF, 0xBB, 0xBF, 0x41, 0xD8, 0xDC, 0x10];
                let mut all = chance.sequences(&bytes, if has_mark { 2_000 } else { 200 });
                all.extend(all_of(&bytes, 4).into_iter().step_by(if has_mark { 1 } else { 97 }));
                all.extend(written);
                let right = all.iter().map(|own| {
                    let own: Vec<u8> = own.iter().filter_map(|b| u8::try_from(*b).ok()).collect();
                    let (units, left) = units_of(scheme, width, &own, is_little);
                    let mut text = [of_bytes, of_pairs, of_wide][width / 2](&units).0;
                    text.extend((left > 0).then_some(0xFFFD));
                    json!([units, left, text])
                });
                cases.push(Case {
                    id: format!("read/{scheme}/{order}-{has_mark}"),
                    expected: right.collect(),
                    request: json!({ "version": version, "ask": "parse", "scheme": scheme, "order": order, "strings": all }),
                });
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.request["ask"] != "decode" {
            let (right, own) = (&case.expected, &answer["texts"]);
            let wrong = right.as_array().zip(own.as_array()).and_then(|(right, own)| {
                let other = right.iter().zip(own).position(|(right, own)| right != own)?;
                Some(format!(
                    "number {other} is {} and not {}",
                    excerpt(&own[other].to_string()),
                    excerpt(&right[other].to_string())
                ))
            });
            let why =
                || wrong.unwrap_or_else(|| format!("no answer for each: {}", excerpt(&answer.to_string())));
            return if right == own { Verdict::pass() } else { Verdict::fail(why()) };
        }
        let right = case.expected.as_array().map_or(&[][..], Vec::as_slice);
        let given = answer["texts"].as_array().map_or(&[][..], Vec::as_slice);
        if given.len() != right.len() {
            return Verdict::fail(format!("no answer for each sequence: {}", excerpt(&answer.to_string())));
        }
        let wrong = right.iter().zip(given).enumerate().find(|(_, (right, own))| {
            // What is decoded, whether it is well-formed, that a well-formed text gives the same units again, its units in all three forms, and how many pairs of surrogates are in UTF-16. And each unit is one of its form.
            right[0] != own["text"]
                || right[1] != own["isWellFormed"]
                || own["isSame"] != right[1]
                || own["forms"] != right[2]
                || case.request["form"] == "utf-16" && own["pairs"] != right[3]
                || own["isString"] != true
        });
        wrong.map_or_else(Verdict::pass, |(i, (right, own))| {
            Verdict::fail(format!("{} is {own} and not {right}", case.request["strings"][i]))
        })
    }
}

#[cfg(test)]
mod tests {
    use conformance::Status;

    use super::*;

    /// spec 061 FR15, FR17: the judge has the answers of tables 3-8 to 3-11, which others wrote down, and every sequence of two bytes is asked.
    #[test]
    fn the_other_library_replaces_maximal_subparts() {
        let decoded = |bytes: &[u32]| of_bytes(bytes).0;
        assert_eq!(
            decoded(&[0xE1, 0x80, 0xE2, 0xF0, 0x91, 0x92, 0xF1, 0xBF, 0x41]),
            [0xFFFD, 0xFFFD, 0xFFFD, 0xFFFD, 0x41]
        );
        assert_eq!(
            decoded(&[0xF4, 0x91, 0x92, 0x93, 0xFF, 0x41]),
            [0xFFFD, 0xFFFD, 0xFFFD, 0xFFFD, 0xFFFD, 0x41]
        );
        assert_eq!(of_bytes(&[0xC2, 0x80]), (vec![0x80], true));
        assert_eq!(of_pairs(&[0xD800, 0xD800, 0xDC00]), (vec![0xFFFD, 0x1_0000], false));
        assert_eq!(of_wide(&[0x41, 0x11_0000]), (vec![0x41, 0xFFFD], false));
        let two = all_of(&(0..0x100).collect::<Vec<u32>>(), 2);
        assert!(two.len() == 0x1_0000 && two.contains(&vec![0xC2, 0x80]) && two.contains(&vec![0xFF, 0xFF]));
    }

    /// spec 061 FR15, FR17: the bytes of each scheme as chapter 3 prints them, §3.10/prose-14 and §3.10/prose-15: with a mark and without one, in both orders.
    #[test]
    fn marks_say_the_order() {
        let text = "M\u{430}";
        assert_eq!(bytes_of("utf-16", 2, text, true, true), [0xFF, 0xFE, 0x4D, 0x00, 0x30, 0x04]);
        assert_eq!(bytes_of("utf-16", 2, text, false, false), [0x00, 0x4D, 0x04, 0x30]);
        assert_eq!(bytes_of("utf-16le", 2, text, false, true), [0x4D, 0x00, 0x30, 0x04]);
        assert_eq!(units_of("utf-16", 2, &[0xFF, 0xFE, 0x4D, 0x00], false), (vec![0x4D], 0));
        assert_eq!(units_of("utf-16be", 2, &[0xFE, 0xFF, 0x00], true), (vec![0xFEFF], 1));
        assert_eq!(units_of("utf-32", 4, &[0, 0, 0xFE, 0xFF, 0, 0, 0, 0x4D], true), (vec![0x4D], 0));
        assert_eq!(units_of("utf-8", 1, &[0xFE, 0xFF], true), (vec![0xFE, 0xFF], 0));
    }

    /// spec 061 FR15, FR17: another text, another word about it, and a text that doesn't give its units again are refused.
    #[test]
    fn other_texts_of_units_are_refused() {
        let case = Case {
            id: "utf-8/one/000".to_string(),
            request: json!({ "ask": "decode", "form": "utf-8", "strings": [[0x41], [0xC2]] }),
            expected: json!([
                [[0x41], true, [[0x41], [0x41], [0x41]], 0],
                [[0xFFFD], false, [null, null, null], 0]
            ]),
        };
        let answer = |text: u32, is_right: bool, is_same: bool| {
            let forms = json!([[0x41], [0x41], [0x41]]);
            let none = json!([null, null, null]);
            json!({ "texts": [
                { "text": [0x41], "isWellFormed": true, "isSame": is_same, "forms": forms, "pairs": 0, "isString": true },
                { "text": [text], "isWellFormed": is_right, "isSame": false, "forms": none, "pairs": 0, "isString": true }
            ] })
        };
        assert_eq!(Forms.judge(&case, &answer(0xFFFD, false, true)).status, Status::Pass);
        for wrong in [
            answer(0xC2, false, true),
            answer(0xFFFD, true, true),
            answer(0xFFFD, false, false),
            json!({ "texts": [] }),
        ] {
            assert_eq!(Forms.judge(&case, &wrong).status, Status::Fail, "{wrong}");
        }
    }
}
