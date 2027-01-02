//! `unicode/breaks`: where texts can be divided by the files that Unicode publishes, `LineBreakTest.txt` of each version (spec 061 FR4, FR17). A line of a file is a text with `÷` or `×` at each place, and its comment has the
//! number of the rule that decides there. Both are asked for.

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Points, number};

pub struct Breaks;

/// The files, each with what it is about, and the letters in front of the numbers of its rules.
const FILES: [(&str, &str, &str); 1] = [("LineBreakTest.txt", "lines", "LB")];

/// A line of a file.
#[derive(Debug, PartialEq, Eq)]
struct Line {
    text: Points,
    /// What stands at each place and the name of the rule that says so: one more than the text has characters.
    places: Vec<String>,
}

/// `÷ 0061 × 0308 ÷ # ÷ [1.0] LATIN SMALL LETTER A (ALetter) × [4.0] COMBINING DIAERESIS (Extend) ÷ [2.0]`
fn read(line: &str, letters: &str) -> Result<Line> {
    let (data, comment) = line.split_once('#').context("a line without the numbers of its rules")?;
    let mut text = Points::new();
    let mut breaks = Vec::new();
    for (i, word) in data.split_whitespace().enumerate() {
        match (i % 2, word) {
            (0, "÷") => breaks.push(true),
            (0, "×") => breaks.push(false),
            (0, _) => bail!("`{word}` is no sign"),
            _ => text.push(number(word)?),
        }
    }
    ensure!(breaks.len() == text.len() + 1, "`{data}` does not end with a sign");
    let mut rules = Vec::new();
    // Its words are the names of characters, in which are no signs, and `[4.0]` comes behind one.
    let mut words = comment.split_whitespace();
    while let Some(word) = words.next() {
        let is_break = match word {
            "÷" => true,
            "×" => false,
            _ => continue,
        };
        let number = words.next().and_then(|word| word.strip_prefix('[')?.strip_suffix(']'));
        rules.push((is_break, number.context("a sign without the number of its rule")?));
    }
    let same = rules.iter().map(|(is_break, _)| *is_break).eq(breaks.iter().copied());
    ensure!(same, "the comment of `{data}` has other breaks");
    let places = rules.into_iter().map(|(is_break, number)| {
        let rule = rule(number, is_break, letters)?;
        let sign = match (is_break, MANDATORY.contains(&rule.as_str())) {
            (false, _) => "×",
            (true, false) => "÷",
            (true, true) => "!",
        };
        Ok(format!("{sign} {rule}"))
    });
    Ok(Line { text, places: places.collect::<Result<_>>()? })
}

/// The name of a rule in the annex by its number in the files, whose tenths are the letters of the names and whose hundredths are the formulas of a rule: 19.13 is the third formula of LB19a, and 19.1 the first one.
fn rule(number: &str, is_break: bool, letters: &str) -> Result<String> {
    match (letters, number) {
        // The numbers of 17.0.0 for the ends of a text and for what no other rule says.
        ("LB", "0.3") => return Ok(if is_break { "LB3" } else { "LB2" }.to_string()),
        ("LB", "999.0") => return Ok("LB31".to_string()),
        // The file has a third formula for LB30a, `RI ÷ RI`. The annex says that in words, and its two formulas leave the break to LB31.
        ("LB", "30.13") => return Ok("LB31".to_string()),
        _ => {}
    }
    let digits = number.split_once('.').filter(|(whole, _)| whole.parse::<u32>().is_ok_and(|n| n > 0));
    let (whole, part) = digits.with_context(|| format!("`{number}` is no number of a rule"))?;
    let tenth = match part.as_bytes() {
        [tenth @ b'0'..=b'9'] | [tenth @ b'0'..=b'9', b'1'..=b'9'] => *tenth,
        _ => bail!("`{number}` is no number of a rule"),
    };
    // LB25 has no letter: it has fifteen formulas, so 25.1 is its tenth one, and 25.15 the last.
    let letter = match tenth {
        b'0' => String::new(),
        _ if (letters, whole) == ("LB", "25") => String::new(),
        _ => char::from(b'a' + (tenth - b'1')).to_string(),
    };
    Ok(format!("{letters}{whole}{letter}"))
}

/// The rules of UAX #14 after which a line has to end, `!`. The file has `÷` for them as well.
const MANDATORY: [&str; 3] = ["LB3", "LB4", "LB5"];

impl Suite for Breaks {
    fn name(&self) -> &str {
        "breaks"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode-tests")? {
            for (file, kind, letters) in FILES {
                let path = directory.join(file);
                let text =
                    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                let before = cases.len();
                let lines =
                    text.lines().zip(1..).filter(|(line, _)| !line.is_empty() && !line.starts_with('#'));
                for (line, number) in lines {
                    let own = read(line, letters)
                        .with_context(|| format!("line {number} of {file} of {version}"))?;
                    cases.push(Case {
                        id: format!("{kind}/{version}/{number}"),
                        request: json!({ "version": version, "ask": "breaks", "of": kind, "text": own.text }),
                        expected: json!({ "breaks": own.places }),
                    });
                }
                // `# Lines: 853` stands at the end of each.
                let said =
                    text.lines().rev().find_map(|line| line.strip_prefix("# Lines: ")?.trim().parse().ok());
                let read = cases.len() - before;
                ensure!(said == Some(read), "{file} of {version} has {said:?} lines, and {read} are read");
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let (own, expected) = (answer["breaks"].as_array(), case.expected["breaks"].as_array());
        let (Some(own), Some(expected)) = (own, expected) else {
            return Verdict::fail(format!("no breaks: {}", excerpt(&answer.to_string())));
        };
        if own.len() != expected.len() {
            return Verdict::fail(format!("{} places, and there are {}", own.len(), expected.len()));
        }
        match own.iter().zip(expected).position(|(own, expected)| own != expected) {
            None => Verdict::pass(),
            Some(i) => Verdict::fail(format!("{} where {} is right", own[i], expected[i])),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR17: a line of a file, with the sign and the rule at each place, and lines that are none.
    #[test]
    fn a_line_has_a_rule_at_each_place() {
        let line =
            "× 2028 × 0308 ÷\t#  × [0.3] LINE SEPARATOR (BK) × [9.0] COMBINING DIAERESIS (CM1_CM) ÷ [0.3]";
        let own = read(line, "LB").unwrap();
        assert_eq!(own.text, [0x2028, 0x308]);
        assert_eq!(own.places, ["× LB2", "× LB9", "! LB3"]);
        for (from, to) in [
            ("× 2028 ×", "× 2028 ÷"),
            ("0308 ÷", "0308"),
            ("× 0308", "+ 0308"),
            ("[9.0]", "9.0"),
            ("#", ""),
            ("[9.0]", "[x]"),
        ] {
            assert!(read(&line.replacen(from, to, 1), "LB").is_err(), "{from}");
        }
    }

    /// spec 061 FR4: the numbers of the files are those of the rules in the annex.
    #[test]
    fn numbers_are_those_of_rules() {
        for (number, name) in [
            ("5.02", "LB5"),
            ("15.21", "LB15b"),
            ("19.02", "LB19"),
            ("19.1", "LB19a"),
            ("25.1", "LB25"),
            ("25.15", "LB25"),
            ("31.01", "LB31"),
            ("999.0", "LB31"),
            ("30.12", "LB30a"),
            ("30.13", "LB31"),
            ("0.3", "LB3"),
        ] {
            assert_eq!(rule(number, true, "LB").unwrap(), name, "{number}");
        }
        assert_eq!(rule("0.3", false, "LB").unwrap(), "LB2");
        for wrong in ["", "4", "0.4", "4.10", "4.x", "x.1", "4.123"] {
            assert!(rule(wrong, true, "LB").is_err(), "{wrong}");
        }
    }

    /// spec 061 FR4, FR17: a place with another sign or another rule is no pass, and neither is an answer with other places.
    #[test]
    fn every_place_is_judged() {
        let expected = json!({ "breaks": ["× LB2", "÷ LB18", "! LB3"] });
        let case = Case { id: "lines/1.0/1".into(), request: json!(null), expected: expected.clone() };
        assert_eq!(Breaks.judge(&case, &expected), Verdict::pass());
        for (i, wrong) in [(1, json!("× LB18")), (1, json!("÷ LB31")), (2, json!("÷ LB3")), (0, json!(null))]
        {
            let mut own = expected.clone();
            own["breaks"][i] = wrong;
            assert_ne!(Breaks.judge(&case, &own), Verdict::pass(), "{i}");
        }
        assert_ne!(Breaks.judge(&case, &json!({ "breaks": ["× LB2"] })), Verdict::pass());
        assert_ne!(Breaks.judge(&case, &json!({})), Verdict::pass());
    }
}
