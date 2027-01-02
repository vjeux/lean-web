//! `codecs/notation`: every function, table and constant that the library has of a text, against the text itself, sign by sign (spec 068 FR21).
//! The library's Lean is made from the same pages (`codecs-notation`), so what this finds is a part of the way from the page to the program that
//! loses or changes something. One more case asks for what the library has and the text does not. Signs alone do not say which operation is done first, so each answer says whether
//! its tree has the order that the text gives them (`Codecs.Notation.Order`).
//!
//! Two things may be written in another way: a number (`0x1F` is 31), and a list, which can have a comma behind its last item. A descriptor that the text explains by a
//! function of its own has that function's name here, `read_literal( 8 )` for `L(8)`.

use anyhow::{Result, ensure};
use codecs_notation::spec::Spec;
use codecs_notation::text::{Text, sizes_of};
use codecs_notation::tree::{Expr, Item};
use codecs_notation::{laid, markdown, parse, placed};
use conformance::{Case, Inputs, Suite, Verdict};
use pdf_text::Names;
use pdf_text::names::{ENCODINGS, GLYPHS, METRICS};
use serde_json::{Value, json};

pub struct Notation;

impl Suite for Notation {
    fn name(&self) -> &str {
        "notation"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let of = |name| inputs.directory(name);
        let names = Names::read(of(GLYPHS)?, of(METRICS)?, of(ENCODINGS)?)?;
        let mut all = of_text(&markdown::read(of("av1-spec")?)?)?;
        all.extend(of_text(&placed::read(of("vp9-bitstream")?, &names)?)?);
        all.extend(of_text(&laid::read(of("h264")?, &names)?)?);
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if *answer == case.expected {
            return Verdict::pass();
        }
        if answer["section"] != case.expected["section"] {
            return Verdict::fail("another section");
        }
        if answer["signs"] == case.expected["signs"] {
            return Verdict::fail("another order of operations");
        }
        Verdict::fail("other signs than the text")
    }
}

fn of_text(text: &Text) -> Result<Vec<Case>> {
    let own = text.spec.name.to_lowercase();
    let (mut cases, mut names) = (Vec::new(), Vec::new());
    // What becomes no Lean is counted as not written, and not here.
    let is_written = |section: &str| !Spec::is_among(text.spec.not_written, section);
    for piece in text.pieces.iter().filter(|own| is_written(&own.section)) {
        for item in &piece.items {
            let (kind, name) = match item {
                Item::Function(function) => ("function", &function.name),
                Item::Table(name, ..) if text.spec.is_table(name) => ("table", name),
                // Another table is written with the variables of a process, whose steps have it.
                Item::Table(..) | Item::Step(_) | Item::Value(_) => continue,
            };
            let mut signs = Vec::new();
            item.signs(&mut signs);
            names.push(name.clone());
            cases.push(Case {
                id: format!("{own}/{}/{name}", piece.section),
                request: json!({ "text": own, kind: name }),
                expected: json!({ "section": piece.section, "signs": plain(&signs), "isOrdered": true }),
            });
        }
    }
    // Arrays that stand in the rows of tables.
    for (section, name, all) in &text.rows {
        let mut signs = Vec::new();
        Item::Table(name.clone(), sizes_of(all), Expr::List(all.clone(), false)).signs(&mut signs);
        names.push(name.clone());
        cases.push(Case {
            id: format!("{own}/{section}/{name}"),
            request: json!({ "text": own, "table": name }),
            expected: json!({ "section": section, "signs": plain(&signs), "isOrdered": true }),
        });
    }
    for constant in &text.constants {
        let mut signs = Vec::new();
        constant.value.signs(&mut signs);
        names.push(constant.name.clone());
        cases.push(Case {
            id: format!("{own}/{}/constants/{}", constant.section, constant.name),
            request: json!({ "text": own, "constant": constant.name }),
            expected: json!({ "section": constant.section, "signs": plain(&signs), "isOrdered": true }),
        });
    }
    ensure!(!cases.is_empty(), "nothing in the text of {own}");
    // The words define some tables by formulas, which have no signs of their own.
    names.extend(text.processes.tables.iter().map(|own| own.name.clone()));
    names.sort_unstable();
    cases.push(Case {
        id: format!("{own}/none-is-made-up"),
        request: json!({ "text": own, "names": true }),
        expected: json!(names),
    });
    Ok(cases)
}

/// The signs with numbers in decimal digits, and without a comma behind the last item of a list.
fn plain(signs: &[String]) -> Vec<String> {
    let is_last = |at: usize| signs[at] == "," && signs.get(at + 1).is_some_and(|next| next == "}");
    let own = (0..signs.len()).filter(|&at| !is_last(at)).map(|at| &signs[at]);
    own.map(|sign| parse::value(sign).map_or_else(|| sign.clone(), |value| value.to_string())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR21: signs are compared as they are, but for how a number is written and the last comma of a list.
    #[test]
    fn signs_are_compared_as_they_are() {
        let own = |signs: &str| plain(&signs.split(' ').map(str::to_string).collect::<Vec<_>>()).join(" ");
        assert_eq!(own("a [ 0x1F ] = { 1 , { 0b1_0000 , } , }"), "a [ 31 ] = { 1 , { 16 } }");
        assert_eq!(own("f ( a , b )"), "f ( a , b )");
        assert_eq!(own("a <= 1.5"), "a <= 1.5");
    }
}
