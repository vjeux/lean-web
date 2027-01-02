//! `unicode/clusters`: where a grapheme cluster begins by UAX #29 §3.1.1, against `GraphemeBreakTest.txt` of each version (spec 061 FR4, FR17). `unicode-examples`: what the sentences of the annexes ask for, `spec-data/<text>/<version>/examples.txt`
//! (spec 006 FR17).

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, examples, excerpt};
use serde_json::{Value, json};

use crate::files::number;

pub struct Clusters;

/// How many lines one question has.
const TOGETHER: usize = 50;

/// A line of the file, `÷ 0020 × 0308 ÷ 0020 ÷`: the code points, and before how many of them there is a break.
fn line(text: &str) -> Result<(Vec<String>, Vec<usize>)> {
    let (mut codes, mut places) = (Vec::new(), Vec::new());
    for (i, one) in text.split_whitespace().enumerate() {
        match (i % 2, one) {
            (0, "÷") => places.push(codes.len()),
            (0, "×") => (),
            (1, code) => {
                number(code)?;
                codes.push(code.to_string());
            }
            _ => bail!("`{text}` has {one} in the place of a break"),
        }
    }
    ensure!(!codes.is_empty() && places.last() == Some(&codes.len()), "`{text}` does not end with a break");
    Ok((codes, places))
}

impl Suite for Clusters {
    fn name(&self) -> &str {
        "clusters"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode-tests")? {
            let path = directory.join("GraphemeBreakTest.txt");
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let lines = text.lines().map(|line| line.split('#').next().unwrap_or_default().trim());
            let all: Vec<_> = lines.filter(|line| !line.is_empty()).map(line).collect::<Result<_>>()?;
            ensure!(!all.is_empty(), "{} has no line", path.display());
            for (i, some) in all.chunks(TOGETHER).enumerate() {
                let (texts, places): (Vec<_>, Vec<_>) = some.iter().cloned().unzip();
                cases.push(Case {
                    id: format!("{version}/{i:02}"),
                    request: json!({ "version": version, "ask": "clusters", "texts": texts }),
                    expected: json!({ "texts": places }),
                });
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(case, answer)
    }
}

/// The first text whose answer is another one.
fn judge(case: &Case, answer: &Value) -> Verdict {
    let all = |of: &Value| of["texts"].as_array().cloned();
    let (Some(right), Some(ours)) = (all(&case.expected), all(answer)) else {
        return Verdict::fail(format!("no answer for each text: {}", excerpt(&answer.to_string())));
    };
    if right == ours {
        return Verdict::pass();
    }
    let wrong =
        right.iter().zip(&ours).position(|(right, own)| right != own).unwrap_or(ours.len().min(right.len()));
    let at = |of: &[Value]| of.get(wrong).cloned().unwrap_or_default();
    Verdict::fail(excerpt(&format!(
        "{} begins clusters at {}, and not at {}",
        case.request["texts"][wrong],
        at(&ours),
        at(&right)
    )))
}

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "unicode-examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::of_texts(&inputs.own().join("../../../spec-data"), inputs.texts())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(case, answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR17: a line of the file says where clusters begin and where the text ends, and one that says something else is no line.
    #[test]
    fn a_line_has_its_breaks() {
        let (codes, places) = line("÷ 0020 × 0308 ÷ 0020 ÷").unwrap();
        assert_eq!((codes.len(), places), (3, vec![0, 2, 3]));
        assert!(line("÷ 0020 × 0308 × 0020").is_err() && line("÷ 0020 0308 ÷").is_err() && line("").is_err());
    }
}
