//! `pdf/examples`: the examples of the texts of PDF, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17), each a page of `made`.
//!
//! What a viewer says is asked of its profile. Where both say the same, that is asked of the standards profile as well, and else the text's answer (spec 070 DEC-12).

use anyhow::{Context as _, Result, ensure};
use conformance::examples::{self, Example, TEXT, is_same};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde_json::{Value, json};

use crate::asked::without_space;
use crate::made;
use crate::viewers::{hexadecimal, rows_of};

pub struct Examples;

/// The viewers, as our program calls them as well.
const VIEWERS: [&str; 2] = ["chromium", "firefox"];

/// The profiles that each example is asked of.
pub const PROFILES: [&str; 3] = ["standard", VIEWERS[0], VIEWERS[1]];

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (text, file, own) in examples::of_part(&inputs.own().join("../spec-data"))? {
            let wrong = own.wrong();
            ensure!(wrong.is_empty(), "{}: {}", file.display(), wrong.join("; "));
            for (name, example) in own.all() {
                let id = format!("{text}/{}", name.replace(' ', "_"));
                cases.push(of_example(&id, example).with_context(|| id.clone())?);
            }
        }
        Ok(cases)
    }

    /// An example passes when every profile answers it as it has to. Where no page is shown, any reason for that is right.
    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let mut wrong = Vec::new();
        for profile in PROFILES {
            let own = own_of(&program.ask(&case.request[profile])?);
            let right = &case.expected[profile];
            if !is_same(right, &own) {
                wrong.push(format!("{profile}: {} instead of {}", line_of(&own), line_of(right)));
            }
        }
        Ok(if wrong.is_empty() { Verdict::pass() } else { Verdict::fail(wrong.join("; ")) })
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

/// What an answer shows, in one line: the rows of a page, what it says, or why there is none.
pub fn line_of(answer: &Value) -> String {
    match (answer.get("text"), answer["page"].as_array()) {
        (Some(text), _) => text.to_string(),
        (None, Some(rows)) => rows.iter().filter_map(Value::as_str).collect::<Vec<_>>().join("/"),
        (None, None) => answer["error"].to_string().chars().take(110).collect(),
    }
}

/// A glyph whose character nobody knows by the text, in an answer about what a page says.
const UNKNOWN: &str = "\u{fffd}";

/// What our program says, as the viewers' answers are written: the picture of a page or what it says, or why there is none.
pub fn own_of(answer: &Value) -> Value {
    if let (Some(texts), None) = (answer.get("texts").and_then(Value::as_array), answer.get("pixels")) {
        let all: String =
            texts.iter().filter_map(|one| one.get(0).map(|own| own.as_str().unwrap_or(UNKNOWN))).collect();
        return json!({ "text": without_space(&all) });
    }
    match rows_of(answer) {
        Ok(rows) => json!({ "page": rows }),
        Err(why) => json!({ "error": format!("{why:#}") }),
    }
}

/// The question to our program for an example, with one of its profiles.
pub fn question(request: &Value, profile: &str) -> Result<Value> {
    let data = hexadecimal(&made::file(request)?);
    Ok(if made::asks_text(request) {
        json!({ "page": { "data": data, "profile": profile, "textOnly": true } })
    } else {
        json!({ "page": { "data": data, "profile": profile, "middles": true } })
    })
}

/// What a profile has to answer, and why, if that isn't said.
pub fn right<'a>(example: &'a Example, profile: &str) -> Result<&'a Value> {
    let said = |who: &str| example.answers.iter().find(|(own, _)| own == who).map(|(_, answer)| answer);
    if let Some(answer) = said(profile) {
        return Ok(answer);
    }
    let [one, other] = VIEWERS.map(said);
    let both = one.zip(other).and_then(|(one, other)| is_same(one, other).then_some(one));
    both.or_else(|| said(TEXT)).context("the viewers don't say the same, and nothing says what the text has")
}

/// An example as a case, with what is asked of each profile and what it has to answer.
fn of_example(id: &str, example: &Example) -> Result<Case> {
    let asked = example.request()?;
    let (mut request, mut expected) = (json!({}), json!({}));
    for profile in PROFILES {
        ensure!(
            profile == "standard" || example.answers.iter().any(|(who, _)| who == profile),
            "nobody has asked {profile}"
        );
        request[profile] = question(&asked, profile)?;
        expected[profile] = right(example, profile)?.clone();
    }
    Ok(Case { id: id.to_string(), request, expected })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR21, spec 006 FR17: an example is a case for each profile (spec 070 FR4). The standards profile has what both viewers say, and where they don't agree the text has to say what is right.
    #[test]
    fn examples_are_asked_of_each_profile() {
        let of = |answers: &str| {
            let text = format!(
                "asked chromium 1\nasked firefox 1\n1/1\n  {{\"draws\":\"0 0 1 1 re f\",\"size\":[3,3]}}\n{answers}"
            );
            let read = examples::Examples::read(&text).unwrap();
            let found = read.all().map(|(name, own)| of_example(&name, own)).next().unwrap();
            found.map(|case| {
                assert_eq!(case.id, "1/1/1");
                PROFILES.map(|who| case.expected[who]["page"][0].as_str().unwrap_or("-").to_string())
            })
        };
        let all = |own: [&str; 3]| own.map(str::to_string);
        let (black, white) = ("{\"page\":[\"#\"]}", "{\"page\":[\".\"]}");
        assert_eq!(
            of(&format!("    chromium {black}\n    firefox {black}\n")).unwrap(),
            all(["#", "#", "#"])
        );
        assert_eq!(
            of(&format!("    text {white}\n    chromium {black}\n    firefox {{\"error\":\"\"}}\n")).unwrap(),
            all([".", "#", "-"])
        );
        assert_eq!(
            of(&format!("    text {{\"error\":\"9.1/1\"}}\n    chromium {black}\n    firefox {black}\n"))
                .unwrap(),
            all(["#", "#", "#"])
        );
        assert!(of(&format!("    chromium {black}\n    firefox {white}\n")).is_err());
        assert!(of(&format!("    firefox {white}\n")).is_err());
    }

    /// spec 070 FR21, spec 006 FR17: of a page that says something its text is asked, without white space, and a glyph whose character nobody knows has a sign of its own.
    #[test]
    fn examples_ask_what_a_page_says() {
        let text = json!({ "asks": "text", "draws": "BT /S 2 Tf 0 2 Td (ab) Tj ET" });
        assert_eq!(question(&text, "firefox").unwrap()["page"]["textOnly"], true);
        let said = |texts: Value| own_of(&json!({ "texts": texts }));
        assert_eq!(said(json!([["a"], ["\u{a0}"], ["b c"]])), json!({ "text": "abc" }));
        assert_eq!(said(json!([["a"], [null]])), json!({ "text": "a\u{fffd}" }));
        assert_eq!(line_of(&json!({ "page": ["#.", ".."] })), "#./..");
    }
}
