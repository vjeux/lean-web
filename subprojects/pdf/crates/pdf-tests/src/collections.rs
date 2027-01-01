//! `pdf/collections`: the predefined CMaps of ISO 32000-2, table 116, and the characters of their collections in Unicode, by Adobe's other tables of these
//! collections, `cid2code.txt`, which have a line for each character with its codes in every encoding (spec 070 FR10, FR21). The library is made from other
//! files, so what one of both has wrong is another thing here.
//!
//! A case is a map, or a thousand characters in Unicode. Of a character the table says by which code points it is meant, and the library has to say one of
//! them. Where that is an old one that Unicode has only for a form of a character, the character with a sign for this form is the same by Unicode
//! (`StandardizedVariants.txt`), and right, too.
//!
//! What a case says is which codes are others, so that an expectation stands for these alone, and one more is noticed.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

pub struct Collections;

const TABLES: &str = "cid2code.txt";

/// The collections with the column that says their characters in Unicode: for Japan that with the forms of 2004.
const UNICODE: [(&str, &str); 5] = [
    ("Adobe-CNS1-7", "UniCNS-UTF32"),
    ("Adobe-GB1-6", "UniGB-UTF32"),
    ("Adobe-Japan1-7", "UniJIS2004-UTF32"),
    ("Adobe-Korea1-2", "UniKS-UTF32"),
    ("Adobe-KR-9", "UniAKR-UTF32"),
];

/// The names of table 116, those with `-H` and `-V` without it. The tables have columns for others of Adobe's maps, too, which a PDF can't name.
const NAMES: &str = "GB-EUC GBpc-EUC GBK-EUC GBKp-EUC GBK2K UniGB-UCS2 UniGB-UTF16 B5pc HKscs-B5 ETen-B5 ETenms-B5 CNS-EUC UniCNS-UCS2 UniCNS-UTF16 \
                     83pv-RKSJ-H 90ms-RKSJ 90msp-RKSJ 90pv-RKSJ-H Add-RKSJ EUC Ext-RKSJ H UniJIS-UCS2 UniJIS-UCS2-HW UniJIS-UTF16 KSC-EUC KSCms-UHC \
                     KSCms-UHC-HW KSCpc-EUC-H UniKS-UCS2 UniKS-UTF16";

const MAPS: usize = 59;

/// How many characters are in a case for Unicode.
const TOGETHER: u32 = 1000;

/// How many codes a case names that are others.
const NAMED: usize = 16;

/// What is asked for, a code or a character, and what is right for it.
#[derive(Debug, Serialize, Deserialize)]
struct Asked(Value, Vec<Value>);

impl Suite for Collections {
    fn name(&self) -> &str {
        "collections"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let read = |path: &Path| {
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
        };
        let forms = forms(&read(&inputs.directory("unicode")?.join("StandardizedVariants.txt"))?)?;
        let directory = inputs.directory("cmap-resources")?;
        let mut cases = Vec::new();
        for (collection, unicode) in UNICODE {
            let text = read(&directory.join(collection).join(TABLES))?;
            cases.extend(of_table(collection, unicode, &text, &forms)?);
        }
        let maps = cases.iter().filter(|case| case.request["collections"]["map"].is_string()).count();
        ensure!(maps == MAPS, "{maps} maps, and not {MAPS}");
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let Ok(asked) = Vec::<Asked>::deserialize(&case.expected) else {
            return Verdict::fail("no case");
        };
        let found = answer.as_array().map_or(&[][..], Vec::as_slice);
        if found.len() != asked.len() {
            return Verdict::fail("another number of answers than questions");
        }
        let others: Vec<(&Asked, &Value)> =
            asked.iter().zip(found).filter(|(Asked(_, right), found)| !right.contains(found)).collect();
        if others.is_empty() {
            return Verdict::pass();
        }
        let said = said(&others);
        let more = said.len().saturating_sub(NAMED);
        let named = said.into_iter().take(NAMED).collect::<Vec<_>>().join("; ");
        Verdict::fail(if more > 0 { format!("{named}; and {more} more") } else { named })
    }
}

/// `151: 2212 for AD`, and for characters in a row for which there is nothing, `30284 to 30571: nothing`.
fn said(others: &[(&Asked, &Value)]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut without: Option<(u64, u64)> = None;
    let close = |without: &mut Option<(u64, u64)>, all: &mut Vec<String>| match without.take() {
        Some((first, last)) if first < last => all.push(format!("{first} to {last}: nothing")),
        Some((first, _)) => all.push(format!("{first}: nothing")),
        None => {}
    };
    for (Asked(own, right), found) in others {
        if let (Some(number), Value::Null) = (own.as_u64(), found) {
            match &mut without {
                Some((_, last)) if *last + 1 == number => *last = number,
                _ => {
                    close(&mut without, &mut all);
                    without = Some((number, number));
                }
            }
            continue;
        }
        close(&mut without, &mut all);
        let right: Vec<String> = right.iter().map(shown).collect();
        all.push(format!("{}: {} for {}", shown_key(own), shown(found), right.join(" or ")));
    }
    close(&mut without, &mut all);
    all
}

fn shown_key(own: &Value) -> String {
    own.as_str().map_or_else(|| own.to_string(), str::to_string)
}

/// A text as its code points, and a number as it is.
fn shown(value: &Value) -> String {
    let points =
        |text: &str| text.chars().map(|c| format!("{:X}", u32::from(c))).collect::<Vec<_>>().join(" ");
    value.as_str().map_or_else(|| if value.is_null() { "nothing".into() } else { value.to_string() }, points)
}

/// The old code points that stand for one form of a character, each with that character and the sign for the form.
fn forms(text: &str) -> Result<BTreeMap<u32, Vec<String>>> {
    let mut forms: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for line in text.lines() {
        let mut fields = line.split(';').map(str::trim);
        let (Some(own), Some(what)) = (fields.next(), fields.next()) else { continue };
        let Some(old) = what.strip_prefix("CJK COMPATIBILITY IDEOGRAPH-") else { continue };
        let own = own.split(' ').map(|point| character(u32::from_str_radix(point, 16)?));
        forms.entry(u32::from_str_radix(old, 16)?).or_default().push(own.collect::<Result<_>>()?);
    }
    ensure!(!forms.is_empty(), "no forms of characters");
    Ok(forms)
}

fn character(point: u32) -> Result<char> {
    char::from_u32(point).with_context(|| format!("no character {point:X}"))
}

/// The cases of one table: a map for each of its columns that is one of table 116, another one for the codes there that are for lines from top to bottom, and
/// the characters in Unicode.
fn of_table(
    collection: &str,
    unicode: &str,
    text: &str,
    forms: &BTreeMap<u32, Vec<String>>,
) -> Result<Vec<Case>> {
    let mut rows = text.lines().filter(|line| !line.starts_with('#'));
    let heads: Vec<&str> = rows.next().context("a table without heads")?.split('\t').collect();
    ensure!(heads.contains(&unicode), "no column `{unicode}`");
    let mut maps: BTreeMap<String, Vec<Asked>> = BTreeMap::new();
    let mut characters: BTreeMap<u32, Vec<Asked>> = BTreeMap::new();
    for row in rows {
        let cells: Vec<&str> = row.split('\t').collect();
        let number: u32 = cells[0].parse().with_context(|| format!("the character `{}`", cells[0]))?;
        for (head, cell) in heads.iter().zip(&cells).skip(1).filter(|(_, cell)| !["", "*"].contains(*cell)) {
            // The table of GB1 has a space behind a few.
            let own: Vec<&str> = cell.split(',').map(str::trim).collect();
            if *head == unicode {
                let mut right = Vec::new();
                for code in &own {
                    let point = u32::from_str_radix(code.trim_end_matches('v'), 16)?;
                    right.push(json!(character(point)?));
                    right.extend(forms.get(&point).into_iter().flatten().map(|text| json!(text)));
                }
                characters.entry(number / TOGETHER).or_default().push(Asked(json!(number), right));
            }
            for code in own {
                let (code, mode) = code.strip_suffix('v').map_or((code, "H"), |code| (code, "V"));
                let name = if *head == "H" { mode.to_string() } else { format!("{head}-{mode}") };
                if NAMES.split_whitespace().any(|known| known == *head || known == name) {
                    let asked = Asked(json!(in_bytes(code)?), vec![json!(number)]);
                    maps.entry(name).or_default().push(asked);
                }
            }
        }
    }
    let of = |asked: &[Asked]| asked.iter().map(|Asked(own, _)| own.clone()).collect::<Vec<Value>>();
    let maps = maps.into_iter().map(|(name, asked)| Case {
        id: format!("{collection}/{name}"),
        request: json!({ "collections": { "map": name, "codes": of(&asked) } }),
        expected: json!(asked),
    });
    let ordering = collection.split('-').nth(1).unwrap_or_default();
    let characters = characters.into_iter().map(|(first, asked)| Case {
        id: format!("{collection}/Unicode/{}", first * TOGETHER),
        request: json!({ "collections": { "ordering": ordering, "characters": of(&asked) } }),
        expected: json!(asked),
    });
    Ok(maps.chain(characters).collect())
}

/// A code as its bytes. Where the table of GB1 has a code point of five digits in its column for UTF-16, the two units of that are its code.
fn in_bytes(code: &str) -> Result<String> {
    if code.len() == 5 {
        let above =
            u32::from_str_radix(code, 16)?.checked_sub(0x1_0000).context("no code point of a plane")?;
        return Ok(format!("{:04x}{:04x}", 0xD800 + (above >> 10), 0xDC00 + (above & 0x3FF)));
    }
    ensure!(code.len() % 2 == 0 && code.bytes().all(|byte| byte.is_ascii_hexdigit()), "the code `{code}`");
    Ok(code.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TABLE: &str = "# A table\nCID\tGB-EUC\tH\tGBT\tUniGB-UTF16\tUniGB-UTF32\n0\t*\t*\t*\t*\t*\n1\t20\t2121\t21\t0020,00a0\t00000020,000000a0\n\
                         2\ta1a2,a6e0v\t2122v\t22\t20164 \t00020164 \n1003\t*\t*\t*\tfa1f\t0000fa1f\n";

    fn cases() -> Vec<Case> {
        let forms = forms(
            "# What\n0030 FE00; short diagonal stroke form; # DIGIT ZERO\n8612 FE00; CJK COMPATIBILITY IDEOGRAPH-FA1F;\n",
        );
        of_table("Adobe-GB1-6", "UniGB-UTF32", TABLE, &forms.unwrap()).unwrap()
    }

    /// spec 070 FR10, FR21: a column is a map, with the codes for lines from top to bottom in another one, and what has no code is not asked for.
    #[test]
    fn tables_are_maps() {
        let cases = cases();
        let ids: Vec<&str> = cases.iter().map(|case| case.id.as_str()).collect();
        let names = ["GB-EUC-H", "GB-EUC-V", "H", "UniGB-UTF16-H", "V", "Unicode/0", "Unicode/1000"];
        assert_eq!(ids, names.map(|name| format!("Adobe-GB1-6/{name}")));
        assert_eq!(
            cases[0].request,
            json!({ "collections": { "map": "GB-EUC-H", "codes": ["20", "a1a2"] } })
        );
        assert_eq!(
            (&cases[0].expected, &cases[1].expected),
            (&json!([["20", [1]], ["a1a2", [2]]]), &json!([["a6e0", [2]]]))
        );
        assert_eq!(cases[3].request["collections"]["codes"], json!(["0020", "00a0", "d840dd64", "fa1f"]));
        assert_eq!(cases[5].request, json!({ "collections": { "ordering": "GB1", "characters": [1, 2] } }));
        assert_eq!(cases[6].expected, json!([[1003, ["\u{fa1f}", "\u{8612}\u{fe00}"]]]));
        assert!(of_table("Adobe-GB1-6", "none", TABLE, &BTreeMap::new()).is_err() && forms("").is_err());
    }

    /// spec 070 FR21: every code counts, and what is another one is said with its code.
    #[test]
    fn every_code_counts() {
        let cases = cases();
        let why = |case: &Case, answer: Value| Collections.judge(case, &answer).why;
        assert_eq!(why(&cases[0], json!([1, 2])), "");
        assert_eq!(why(&cases[0], json!([1, 3])), "a1a2: 3 for 2");
        assert_eq!(why(&cases[0], json!([null, 2])), "20: nothing for 1");
        assert!(
            why(&cases[0], json!([1])).contains("another number")
                && why(&cases[0], json!({})).contains("another number")
        );
        assert_eq!(why(&cases[5], json!(["\u{a0}", "\u{20164}"])), "");
        assert_eq!(why(&cases[5], json!(["A", null])), "1: 41 for 20 or A0; 2: nothing");
        assert_eq!(why(&cases[5], json!([null, null])), "1 to 2: nothing");
        assert_eq!(why(&cases[6], json!(["\u{8612}\u{fe00}"])), "");
        assert_eq!(why(&cases[6], json!(["\u{8612}\u{fe01}"])), "1003: 8612 FE01 for FA1F or 8612 FE00");
    }

    /// spec 070 FR21: a case that has many others names the first ones, and counts all.
    #[test]
    fn many_are_counted() {
        let asked: Vec<Asked> = (0..20).map(|i| Asked(json!(format!("{i:02x}")), vec![json!(i)])).collect();
        let case = Case { id: "a".into(), request: json!({}), expected: json!(asked) };
        let why = Collections.judge(&case, &json!(vec![30; 20])).why;
        assert!(
            why.starts_with("00: 30 for 0; 01: 30 for 1; ") && why.ends_with("0f: 30 for 15; and 4 more"),
            "{why}"
        );
    }
}
