//! `unicode/normalization`: `NormalizationTest.txt`, which Unicode publishes with each version (spec 061 FR2, FR17). Its header says what
//! has to hold of each line and each form, and that every assigned code point that part 1 does not list is its own form.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Files, Points, points, range};

pub struct Normalization;

const FILE: &str = "NormalizationTest.txt";

/// A line of the file.
struct Line {
    part: usize,
    /// Which line of the file it is.
    number: usize,
    /// A text, and its NFC, NFD, NFKC and NFKD.
    columns: [Points; 5],
}

fn read(text: &str) -> Result<Vec<Line>> {
    let mut found = Vec::new();
    let mut part = None;
    for (line, number) in text.lines().zip(1..) {
        let line = line.split('#').next().unwrap_or_default().trim();
        if let Some(name) = line.strip_prefix("@Part") {
            part = Some(name.trim().parse().with_context(|| format!("`{line}` is no part"))?);
            continue;
        }
        if line.is_empty() {
            continue;
        }
        let part = part.with_context(|| format!("line {number} is in no part"))?;
        let columns: Vec<Points> =
            line.strip_suffix(';').unwrap_or(line).split(';').map(points).collect::<Result<_>>()?;
        let columns = <[Points; 5]>::try_from(columns)
            .ok()
            .filter(|columns| columns.iter().all(|text| !text.is_empty()))
            .with_context(|| format!("line {number} does not have five texts"))?;
        found.push(Line { part, number, columns });
    }
    Ok(found)
}

/// The forms, in the order in which the program gives them, each with the columns that it makes of the five: NFC makes the second one of the
/// first three, and the fourth one of the others, and so on.
const FORMS: [(&str, [usize; 5]); 4] =
    [("NFC", [1, 1, 1, 3, 3]), ("NFD", [2, 2, 2, 4, 4]), ("NFKC", [3; 5]), ("NFKD", [4; 5])];

/// The code points that part 1 lists.
fn listed(lines: &[Line]) -> Result<BTreeSet<u32>> {
    let own = lines.iter().filter(|line| line.part == 1);
    own.map(|line| match line.columns[0][..] {
        [c] => Ok(c),
        _ => Err(anyhow::anyhow!("line {} of part 1 is not about one character", line.number)),
    })
    .collect()
}

impl Suite for Normalization {
    fn name(&self) -> &str {
        "normalization"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode")? {
            let files = Files { directory };
            let lines = read(&files.text(FILE)?)?;
            let listed = listed(&lines)?;
            let old = old_enough(&files)?;
            let vertical = Vertical::read(&files)?;
            ensure!(!listed.is_empty(), "{FILE} of {version} has no part 1");
            for Line { part, number, columns } in &lines {
                let of = |text: usize| FORMS.map(|(_, gives)| &columns[gives[text]]);
                cases.push(Case {
                    id: format!("part{part}/{version}/{number}"),
                    request: json!({ "version": version, "ask": "normalize", "texts": columns }),
                    expected: json!([of(0), of(1), of(2), of(3), of(4)]),
                });
                // spec 061 FR2, FR20: what UAX #15 says of the same texts, §9 to §13, held to the forms of the line.
                // Which of the columns older versions gave today's NFC as well: those of code points that 3.1 had, and that no corrigendum changed (§11.3).
                let is_old = |text: &Points| text.iter().all(|c| old.contains(c));
                cases.push(Case {
                    id: format!("texts{part}/{version}/{number}"),
                    request: json!({ "version": version, "ask": "texts", "texts": columns }),
                    expected: json!({
                        "columns": columns,
                        "old": columns.iter().map(is_old).collect::<Vec<_>>(),
                        "vertical": columns.iter().map(|text| vertical.of(&json!(text))).collect::<Vec<_>>(),
                    }),
                });
            }
            // No form changes an assigned code point that part 1 does not list. Those that are not assigned have no mapping, and no form
            // changes them either. The other way round, part 1 has a character only if some form changes it.
            cases.push(Case {
                id: format!("others/{version}"),
                request: json!({ "version": version, "ask": "changed" }),
                expected: json!(listed),
            });
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.id.starts_with("texts") {
            return held(case, answer);
        }
        if case.id.starts_with("others/") {
            let own = answer["changed"].as_array().map_or(&[][..], Vec::as_slice);
            let expected = case.expected.as_array().map_or(&[][..], Vec::as_slice);
            let more = own.iter().find(|c| !expected.contains(c));
            let fewer = expected.iter().find(|c| !own.contains(c));
            return match (more, fewer) {
                (None, None) if own.len() == expected.len() => Verdict::pass(),
                (Some(c), _) => {
                    Verdict::fail(format!("a form changes {}, which part 1 does not list", hex(c)))
                }
                (_, Some(c)) => Verdict::fail(format!("no form changes {}, which part 1 lists", hex(c))),
                _ => Verdict::fail("a code point is there twice"),
            };
        }
        for (text, column) in (0..5).zip(["source", "NFC", "NFD", "NFKC", "NFKD"]) {
            for (form, (name, _)) in FORMS.iter().enumerate() {
                if answer["texts"][text][form] != case.expected[text][form] {
                    return Verdict::fail(format!("the {name} of the column {column} is another one"));
                }
            }
        }
        match answer["texts"].as_array().map(Vec::len) {
            Some(5) => Verdict::pass(),
            _ => Verdict::fail(format!("no answer for five texts: {}", excerpt(&answer.to_string()))),
        }
    }
}

/// What UAX #15 asks of the texts of a line, each of which is its own NFC, NFD, NFKC or NFKD or not, by the file's columns:
///
/// * §9: a quick check that says `Y` of a text that is not in that form is wrong, and so is one that says `N` of a text that is;
/// * §13: the stream-safe text of each has no more than 30 non-starters in a row (the program's own test of the same answers that), and the same normal forms;
/// * §11: a text that is stable is its own NFC, when it has no code point that is not assigned.
///
/// And what UAX #53, UAX #24 and UAX #11 ask of every text: the order of marks for display is the same for the columns that are canonically equivalent, the first three and the last two, and has
/// the characters of their NFD; each character is in one run of a script; and each has a width, which is narrow where nothing is known, if it is so in any text. Of UAX #31, §5.1.3: a text is an
/// identifier when its NFC or NFD is one, and only then, and each of its other forms is one where it is.
fn held(case: &Case, answer: &Value) -> Verdict {
    let Some(columns) = case.expected["columns"].as_array() else { return Verdict::fail("no columns") };
    let old = case.expected["old"].as_array().map_or(&[][..], Vec::as_slice);
    let Some(texts) = answer["texts"].as_array() else {
        return Verdict::fail(format!("no texts: {}", excerpt(&answer.to_string())));
    };
    if texts.len() != columns.len() {
        return Verdict::fail("not an answer for each text");
    }
    // The form of each column, in the order in which the program gives its quick checks: NFC, NFD, NFKC, NFKD.
    let formed = |text: usize| FORMS.map(|(_, gives)| gives[text]);
    for (i, own) in texts.iter().enumerate() {
        let quick: Vec<char> = own["quick"].as_str().unwrap_or_default().chars().collect();
        if quick.len() != 4 {
            return Verdict::fail(format!("the quick check of column {i} is `{}`", own["quick"]));
        }
        for (form, gives) in formed(i).iter().enumerate() {
            let is_in_form = columns[*gives] == columns[i];
            match (quick[form], is_in_form) {
                ('Y', false) => {
                    return Verdict::fail(format!(
                        "the quick check says that column {i} is in {}, and it is not",
                        FORMS[form].0
                    ));
                }
                ('N', true) => {
                    return Verdict::fail(format!(
                        "the quick check says that column {i} is not in {}, and it is",
                        FORMS[form].0
                    ));
                }
                _ => {}
            }
        }
        // §11.3: what an older version makes of a text is today's NFC when it has only code points that were there and that no corrigendum changed; those of
        // `NormalizationCorrections.txt` are the ones that the file's lines have, and none of them is in part 1's texts of more than one code point but U+F951 and its kin.
        if let Some(older) = own["older"].as_array() {
            if older.len() != 4 {
                return Verdict::fail(format!("not four older forms of column {i}"));
            }
            // Of a text of old code points, 3.1, 3.2 and 4.0 gave the NFC of today: the column that is its NFC.
            if old.get(i).and_then(Value::as_bool) == Some(true)
                && older[..3].iter().any(|own| *own != columns[FORMS[0].1[i]])
            {
                return Verdict::fail(format!("an older version makes another NFC of column {i}"));
            }
        } else {
            return Verdict::fail(format!("no older forms of column {i}"));
        }
        if own["streamSafe"].as_array().is_none() {
            return Verdict::fail(format!("no stream-safe text of column {i}"));
        }
        let nfd = if i < 3 { 2 } else { 4 };
        let sorted = |text: &Value| {
            let mut points: Vec<u64> =
                text.as_array().into_iter().flatten().filter_map(Value::as_u64).collect();
            points.sort_unstable();
            points
        };
        if own["display"] != texts[nfd]["display"] {
            return Verdict::fail(format!("the marks of column {i} get another order than those of its NFD"));
        }
        if own["display"].is_null() || sorted(&own["display"]) != sorted(&columns[nfd]) {
            return Verdict::fail(format!("the marks of column {i} for display are others than its NFD has"));
        }
        let is_identifier = |text: usize| texts[text]["identifier"].as_bool();
        let compatible = [is_identifier(3), is_identifier(4)];
        if is_identifier(i).is_none() || is_identifier(i) != is_identifier(nfd) {
            return Verdict::fail(format!("column {i} and its NFD are not both identifiers, or none"));
        }
        if is_identifier(i) == Some(true) && compatible != [Some(true); 2] {
            return Verdict::fail(format!("column {i} is an identifier, and its NFKC or NFKD is none"));
        }
        let count = columns[i].as_array().map_or(0, Vec::len);
        if own["space"].as_str().map(str::len) != Some(count) {
            return Verdict::fail(format!("the white space of column {i} is {}", own["space"]));
        }
        let in_runs: u64 =
            own["scripts"].as_array().into_iter().flatten().filter_map(|run| run[1].as_u64()).sum();
        if in_runs != count as u64 {
            return Verdict::fail(format!("{in_runs} characters of the {count} in column {i} are in a run"));
        }
        let wide: Vec<&str> =
            own["wide"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
        let is_wide = |context: usize, c: usize| wide[context].as_bytes()[c] == b'W';
        if wide.len() != 3
            || wide.iter().any(|all| all.len() != count)
            || (0..count).any(|c| is_wide(1, c) != is_wide(2, c) || is_wide(2, c) && !is_wide(0, c))
        {
            return Verdict::fail(format!("the widths of column {i} are {}", own["wide"]));
        }
        // UAX #50, 3.2.1: by the files, for a text as one cluster.
        if own["vertical"] != case.expected["vertical"][i] {
            return Verdict::fail(format!(
                "column {i} is {} in a vertical line, and not {}",
                own["vertical"], case.expected["vertical"][i]
            ));
        }
        // A text that is its own NFC is stable as it is, or has a code point that isn't assigned.
        if columns[1] == columns[i] && !own["stable"].is_null() && own["stable"] != columns[i] {
            return Verdict::fail(format!("column {i} is its own NFC, and its stable text is another one"));
        }
    }
    Verdict::pass()
}

/// How a text stands in a vertical line as one cluster, by `VerticalOrientation.txt` and the enclosing marks of `DerivedGeneralCategory.txt` (UAX #50, 3.1 and 3.2.1). What no line lists has the value of `@missing`.
struct Vertical {
    values: BTreeMap<u32, String>,
    missing: Vec<(u32, u32, String)>,
    enclosing: BTreeSet<u32>,
}

impl Vertical {
    fn read(files: &Files) -> Result<Vertical> {
        const FILE: &str = "VerticalOrientation.txt";
        let of = |name: &str| match name {
            "U" | "Upright" => Ok("upright"),
            "R" | "Rotated" => Ok("rotated"),
            "Tu" | "Transformed_Upright" => Ok("upright, transformed"),
            "Tr" | "Transformed_Rotated" => Ok("rotated, transformed"),
            _ => bail!("{FILE} has the value {name}"),
        };
        let mut values = BTreeMap::new();
        for fields in files.lines(FILE)? {
            let (first, last) = range(&fields[0])?;
            let value = of(fields.get(1).context("a line without a value")?)?;
            values.extend((first..=last).map(|c| (c, value.to_string())));
        }
        let text = files.text(FILE)?;
        let missing = text
            .lines()
            .filter_map(|line| line.strip_prefix("# @missing: ")?.split_once(';'))
            .map(|(points, value)| {
                let (first, last) = range(points.trim())?;
                Ok((first, last, of(value.trim())?.to_string()))
            })
            .collect::<Result<Vec<_>>>()?;
        ensure!(!missing.is_empty(), "{FILE} says nothing of the code points that it doesn't list");
        let mut enclosing = BTreeSet::new();
        for fields in files.lines("DerivedGeneralCategory.txt")? {
            if fields.get(1).is_some_and(|value| value == "Me") {
                let (first, last) = range(&fields[0])?;
                enclosing.extend(first..=last);
            }
        }
        ensure!(!enclosing.is_empty(), "no character has Me");
        Ok(Vertical { values, missing, enclosing })
    }

    fn of(&self, text: &Value) -> Value {
        let points: Vec<u32> = text
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_u64)
            .filter_map(|c| u32::try_from(c).ok())
            .collect();
        let Some(first) = points.first() else { return Value::Null };
        if points.iter().any(|c| self.enclosing.contains(c)) {
            return json!("upright");
        }
        // The last line of those that are for a code point is the one that says it.
        let missing = || {
            self.missing.iter().rfind(|(a, b, _)| a <= first && first <= b).map(|(.., value)| value.clone())
        };
        json!(self.values.get(first).cloned().or_else(missing))
    }
}

/// The code points that were there before the first corrigendum of `NormalizationCorrections.txt`, by `DerivedAge.txt`, but those that it corrects: their NFC was
/// the same in every version since (UAX #15 §11.3). Versions are compared as the files write them, by their numbers, and none is named here.
fn old_enough(files: &Files) -> Result<BTreeSet<u32>> {
    // The first two numbers: `3.2.0` and `3.2` are the same version of the properties.
    let numbers =
        |version: &str| -> Vec<u32> { version.split('.').filter_map(|n| n.parse().ok()).take(2).collect() };
    let corrections = files.lines("NormalizationCorrections.txt")?;
    let first = corrections
        .iter()
        .filter_map(|fields| fields.get(3))
        .map(|v| numbers(v))
        .min()
        .context("no corrigendum")?;
    let mut found = BTreeSet::new();
    for fields in files.lines("DerivedAge.txt")? {
        let age = numbers(fields.get(1).map(String::as_str).unwrap_or_default());
        if !age.is_empty() && age < first {
            let (first, last) = range(&fields[0])?;
            found.extend(first..=last);
        }
    }
    for fields in &corrections {
        found.remove(&u32::from_str_radix(&fields[0], 16)?);
    }
    Ok(found)
}

fn hex(c: &Value) -> String {
    c.as_u64().map_or_else(|| c.to_string(), |c| format!("U+{c:04X}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "# a comment\n@Part0 # Specific cases\n1E0A;1E0A;0044 0307;1E0A;0044 0307; # LATIN …\n@Part1\n\
        00A0;00A0;00A0;0020;0020;\n";

    /// spec 061 FR17: every line of the file is read, with its part, and one that is no line is refused.
    #[test]
    fn lines_are_read_with_their_parts() {
        let lines = read(TEXT).unwrap();
        assert_eq!(lines.iter().map(|line| (line.part, line.number)).collect::<Vec<_>>(), [(0, 3), (1, 5)]);
        assert_eq!(lines[0].columns[2], [0x44, 0x307]);
        assert_eq!(lines[1].columns.concat(), [0xA0, 0xA0, 0xA0, 0x20, 0x20]);
        assert_eq!(listed(&lines).unwrap(), [0xA0].into());
        for wrong in ["1E0A;1E0A;0044;1E0A;", "1E0A;1E0A;0044;1E0A;0044;0045;", "X;X;X;X;X;", ";;;;;"] {
            assert!(read(&format!("@Part0\n{wrong}\n")).is_err(), "{wrong}");
        }
        assert!(read("1E0A;1E0A;0044 0307;1E0A;0044 0307;\n").is_err());
        assert!(listed(&read("@Part1\n41 42;41;41;41;41;\n").unwrap()).is_err());
    }

    /// spec 061 FR2, FR17: each form of each column is held to the column that the file's header names, and the code points that change to
    /// those of part 1, both ways.
    #[test]
    fn every_form_of_every_column_is_judged() {
        let suite = Normalization;
        let line = |id: &str, expected: Value| Case { id: id.into(), request: json!(null), expected };
        let columns = &read(TEXT).unwrap()[1].columns;
        let of = |text: usize| FORMS.map(|(_, gives)| columns[gives[text]].clone());
        let right = [of(0), of(1), of(2), of(3), of(4)];
        assert_eq!(right[0], [vec![0xA0], vec![0xA0], vec![0x20], vec![0x20]]);
        assert_eq!(right[3], [vec![0x20], vec![0x20], vec![0x20], vec![0x20]]);
        let case = line("part1/1.0/5", json!(right));
        assert_eq!(suite.judge(&case, &json!({ "texts": right })), Verdict::pass());
        for text in 0..5 {
            for form in 0..4 {
                let mut wrong = right.clone();
                wrong[text][form].push(0x41);
                assert_ne!(suite.judge(&case, &json!({ "texts": wrong })), Verdict::pass(), "{text} {form}");
            }
        }
        assert_ne!(suite.judge(&case, &json!({ "texts": right[..4] })), Verdict::pass());
        let others = line("others/1.0", json!([0xA0, 0xC0]));
        assert_eq!(suite.judge(&others, &json!({ "changed": [0xA0, 0xC0] })), Verdict::pass());
        for wrong in [json!([0xA0]), json!([0xA0, 0xC0, 0xC1]), json!([0xA0, 0xC0, 0xC0]), json!(null)] {
            assert_ne!(suite.judge(&others, &json!({ "changed": wrong })), Verdict::pass(), "{wrong}");
        }
    }

    /// spec 061 FR2, FR9, FR17: of the texts of a line, an order of marks that another equivalent text doesn't get or that loses one, a run that leaves a character out, and a width that is
    /// wide where nothing is known are wrong.
    #[test]
    fn what_is_said_of_texts_is_judged() {
        let columns = json!(read(TEXT).unwrap()[0].columns);
        let case = Case {
            id: "texts0/1.0/3".into(),
            request: json!(null),
            expected: json!({ "columns": columns, "old": [true, true, true, true, true], "vertical": vec!["rotated"; 5] }),
        };
        let quick = ["YNYN", "YNYN", "NYNY", "YNYN", "NYNY"];
        let right: Vec<Value> = (0..5)
            .map(|i| {
                let count = columns[i].as_array().unwrap().len();
                json!({
                    "quick": quick[i], "older": [[0x1E0A], [0x1E0A], [0x1E0A], [0x1E0A]], "streamSafe": columns[i], "stable": null,
                    "display": [0x44, 0x307], "scripts": [["Latn", count]], "wide": vec!["N".repeat(count); 3],
                    "identifier": true, "space": "-".repeat(count), "vertical": "rotated",
                })
            })
            .collect();
        assert_eq!(held(&case, &json!({ "texts": right })), Verdict::pass());
        for (field, wrong) in [
            ("quick", json!("YYYY")),
            ("older", json!([[0x1E0A], [0x44], [0x1E0A], [0x1E0A]])),
            ("display", json!([0x307, 0x44])),
            ("display", json!([0x44])),
            ("scripts", json!([["Latn", 9]])),
            ("wide", json!(["N", "N", "W"])),
            ("wide", json!(["N", "N"])),
            ("identifier", json!(false)),
            ("space", json!("--")),
            ("vertical", json!("upright")),
        ] {
            let mut texts = right.clone();
            texts[1][field] = wrong.clone();
            assert_ne!(held(&case, &json!({ "texts": texts })), Verdict::pass(), "{field} {wrong}");
        }
        // The same wrong order for all of them has other characters than the text.
        let mut texts = right.clone();
        for text in &mut texts {
            text["display"] = json!([0x44, 0x308]);
        }
        assert_ne!(held(&case, &json!({ "texts": texts })), Verdict::pass());
    }
}
