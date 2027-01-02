//! `pdf/viewers`: the cases of `tests/profiles/iso32000-2/`, pages that the viewers of Chromium and Firefox show otherwise than ISO 32000-2 says, or where it
//! leaves something to them (spec 004 FR20, spec 070 FR17).
//!
//! The input of a case is `page` with the objects of a file in one line, which begin with the catalog; the file around them is made here. What each profile
//! gives are the pixels of its first page, one for a unit of its space, from above. `after` with a list in front of the objects has what somebody does first
//! (`Pdf.Run.Events`), and then the pixels of the page that is shown; and `fields` with such a list gives each field with its value, `a = abc`, where a field
//! without a name has the number of its object. `printed` has the pixels of a page on paper, and `submits` with such a list says what the last thing of it
//! sends: `nothing`, or the format and the names of the fields, `fdf a b`. `error` in place of a picture is for a page that is refused.
//!
//! ```text
//! page 1 0 obj <</Type/Catalog/Pages 2 0 R>> endobj 2 0 obj …
//!
//! standard:
//! ....
//! .rr.
//! ```
//!
//! `pdf-tests file <case> <file>` writes the file of a case, for whoever wants to open it in a browser.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::profiles::{CASES, FROM_OWN, STANDARD};

pub struct Viewers;

const FOLDER: &str = "profiles/iso32000-2";

/// Who shows pages, as `lean-web-pdf` calls them.
const PROFILES: [&str; 3] = [STANDARD, "chromium", "firefox"];

/// What a profile gives for a page that it refuses, whatever it finds wrong in it.
const REFUSED: &str = "error";

/// A color by its letter.
const COLORS: [(char, [u8; 3]); 6] = [
    ('.', [255, 255, 255]),
    ('#', [0, 0, 0]),
    ('r', [255, 0, 0]),
    ('g', [0, 255, 0]),
    ('b', [0, 0, 255]),
    ('y', [255, 255, 0]),
];

impl Suite for Viewers {
    fn name(&self) -> &str {
        "viewers"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let folder = inputs.own().join(FROM_OWN).join("tests").join(FOLDER);
        let mut cases = Vec::new();
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let path = entry?.path();
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.to_string())?;
            cases.extend(of_given(name, &given).with_context(|| name.to_string())?);
        }
        cases.sort_by(|a, b| a.id.cmp(&b.id));
        ensure!(!cases.is_empty(), "{} has no cases", folder.display());
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let is_not_yet = case.expected["notYet"] == true;
        let rows = match (answer.is_array(), answer.get("wrong"), answer.get("sends")) {
            (true, _, _) => values_of(answer),
            (_, Some(_), _) => Ok(vec![REFUSED.to_string()]),
            (_, _, Some(sent)) => sent_of(sent),
            _ => rows_of(answer),
        };
        let found = rows.map_or_else(|why| format!("{why:#}"), |rows| rows.join("/"));
        match (Some(found.as_str()) == case.expected["rows"].as_str(), is_not_yet) {
            (true, true) => Verdict::fail("does what is said not to be there yet"),
            (false, false) => Verdict::fail(format!("gives something else: {found}")),
            _ => Verdict::pass(),
        }
    }
}

/// What a case asks for: the word in front, what somebody does, and the objects of the file.
struct Asked<'a> {
    kind: &'a str,
    events: Value,
    objects: &'a str,
}

impl<'a> Asked<'a> {
    fn read(input: &'a str) -> Result<Asked<'a>> {
        let (kind, rest) = input.split_once(' ').with_context(|| format!("`{input}` has no objects"))?;
        let (events, objects) = match kind {
            "page" | "printed" => (json!([]), rest),
            "after" | "fields" | "submits" => {
                let at = rest.find("1 0 obj").with_context(|| format!("`{input}` has no objects"))?;
                (serde_json::from_str(&rest[..at]).context("what somebody does is no list")?, &rest[at..])
            }
            _ => bail!("`{kind}` is none of `page`, `printed`, `after`, `fields` and `submits`"),
        };
        Ok(Asked { kind, events, objects })
    }
}

/// A case for each profile.
fn of_given(name: &str, given: &Given) -> Result<Vec<Case>> {
    let named: Vec<&str> = given.gives.keys().map(String::as_str).collect();
    ensure!(
        PROFILES.iter().all(|profile| named.contains(profile)) && named.len() == PROFILES.len(),
        "it says what {} give, and there are {}",
        named.join(", "),
        PROFILES.join(", ")
    );
    let asked = Asked::read(&given.input)?;
    let file = file(asked.objects)?;
    let of = |(profile, rows): (&String, &Vec<String>)| {
        let width = rows[0].len();
        let is_picture = rows.iter().all(|row| {
            row.len() == width && row.chars().all(|c| COLORS.iter().any(|(letter, _)| *letter == c))
        });
        let is_refused = *rows == [REFUSED];
        let says = matches!(asked.kind, "fields" | "submits");
        ensure!(says || is_picture || is_refused, "what `{profile}` gives is no picture");
        let mut own = json!({ "data": hexadecimal(&file), "profile": profile, "events": asked.events });
        let kind = if asked.kind == "printed" { "page" } else { asked.kind };
        if asked.kind == "printed" {
            own["occasion"] = json!("print");
        }
        Ok(Case {
            id: format!("{CASES}/{name}/{profile}"),
            request: json!({ kind: own }),
            expected: json!({ "rows": rows.join("/"), "notYet": given.not_yet.contains(profile) }),
        })
    };
    given.gives.iter().map(of).collect()
}

/// The file whose objects stand in a line, behind a header and before a table with their places.
fn file(objects: &str) -> Result<Vec<u8>> {
    let mut file = String::from("%PDF-2.0\n");
    let mut places = Vec::new();
    for (own, number) in objects.split_inclusive("endobj").zip(1..) {
        let own = own.trim_start();
        ensure!(
            own.starts_with(&format!("{number} 0 obj")),
            "the object {number} doesn't come behind {}",
            number - 1
        );
        ensure!(own.ends_with("endobj"), "the object {number} has no end");
        places.push(file.len());
        file += &own.replace("stream ", "stream\n").replace(" endstream", "\nendstream");
        file += "\n";
    }
    let table = file.len();
    file += &format!("xref\n0 {}\n0000000000 65535 f \n", places.len() + 1);
    for place in &places {
        file += &format!("{place:010} 00000 n \n");
    }
    file += &format!("trailer\n<</Size {}/Root 1 0 R>>\nstartxref\n{table}\n%%EOF\n", places.len() + 1);
    Ok(file.into_bytes())
}

/// Writes the file of a case.
pub fn write(case: &Path, to: &Path) -> Result<()> {
    let given = Given::read(&std::fs::read_to_string(case)?)?;
    let file = file(Asked::read(&given.input)?.objects)?;
    std::fs::write(to, file).with_context(|| format!("writing {}", to.display()))
}

/// The fields of a document, each with its value.
fn values_of(answer: &Value) -> Result<Vec<String>> {
    let fields: Vec<(String, String)> =
        serde_json::from_value(answer.clone()).with_context(|| format!("no fields: {answer}"))?;
    Ok(fields.into_iter().map(|(name, value)| format!("{name} = {value}").trim_end().to_string()).collect())
}

/// What is sent, if anything is: the format, and then the names of the fields.
fn sent_of(sent: &Value) -> Result<Vec<String>> {
    if sent.is_null() {
        return Ok(vec!["nothing".to_string()]);
    }
    let (format, names): (String, Vec<String>) =
        serde_json::from_value(sent.clone()).with_context(|| format!("nothing that is sent: {sent}"))?;
    Ok(vec![[vec![format], names].concat().join(" ")])
}

#[derive(Deserialize)]
struct Answer {
    width: usize,
    height: usize,
    /// Red, green and blue of each pixel, as hexadecimal digits.
    pixels: String,
}

/// A color by its letter, as near as two programs round it: one of the eight with all of red, green and blue or nothing of it, or a gray by its tenths.
pub fn letter(color: [u8; 3]) -> char {
    const ALL: [(char, [u8; 3]); 2] = [('c', [0, 255, 255]), ('m', [255, 0, 255])];
    let is_near = |own: [u8; 3]| color.iter().zip(own).all(|(one, other)| one.abs_diff(other) <= 4);
    let named = COLORS.iter().chain(&ALL).find(|(_, own)| is_near(*own)).map(|(letter, _)| *letter);
    named
        .or_else(|| {
            ('1'..='9')
                .zip([26, 51, 77, 102, 128, 153, 179, 204, 230])
                .find(|(_, gray)| is_near([*gray; 3]))
                .map(|(tenth, _)| tenth)
        })
        .unwrap_or('?')
}

/// A picture as letters, or what the answer says instead.
pub fn rows_of(answer: &Value) -> Result<Vec<String>> {
    let Ok(Answer { width, height, pixels }) = Answer::deserialize(answer) else {
        bail!("no picture: {answer}")
    };
    ensure!(
        width > 0 && pixels.len() == 6 * width * height,
        "another number of pixels than {width} by {height}"
    );
    let color = |digits: &[u8]| -> Result<char> {
        let value = |at: usize| -> Result<u8> {
            Ok(u8::from_str_radix(std::str::from_utf8(&digits[2 * at..2 * at + 2])?, 16)?)
        };
        Ok(letter([value(0)?, value(1)?, value(2)?]))
    };
    let row = |digits: &[u8]| digits.chunks(6).map(color).collect::<Result<String>>();
    pixels.as_bytes().chunks(6 * width).map(row).collect()
}

pub fn hexadecimal(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const INPUT: &str =
        "page 1 0 obj <</Type/Catalog>> endobj 2 0 obj <</Length 3>> stream abc endstream endobj";

    /// spec 070 FR17: a case has the objects of a file, in their order, and the file leads to each of them.
    #[test]
    fn a_case_is_a_file() {
        let asked = Asked::read(INPUT).unwrap();
        let file = String::from_utf8(file(asked.objects).unwrap()).unwrap();
        assert!(file.contains("2 0 obj <</Length 3>> stream\nabc\nendstream\nendobj\n"));
        let places: Vec<usize> =
            file.lines().filter_map(|line| line.strip_suffix(" 00000 n ")?.parse().ok()).collect();
        assert_eq!(places.len(), 2);
        for (place, number) in places.into_iter().zip(1..) {
            assert!(file[place..].starts_with(&format!("{number} 0 obj")));
        }
        assert!(super::file("2 0 obj <<>> endobj").is_err() && super::file("1 0 obj <<>>").is_err());
        assert!(Asked::read("sheet 1 0 obj <<>> endobj").is_err() && Asked::read("page").is_err());
    }

    /// spec 070 FR16, FR17: a case can say what somebody does to the document, and then ask for the page or for the values of the fields.
    #[test]
    fn a_case_can_do_something_first() {
        let asked = Asked::read("fields [[500,1000],\"leave\"] 1 0 obj <<>> endobj").unwrap();
        assert_eq!((asked.kind, asked.objects), ("fields", "1 0 obj <<>> endobj"));
        assert_eq!(asked.events, json!([[500, 1000], "leave"]));
        assert!(Asked::read("fields [ 1 0 obj <<>> endobj").is_err());
        let values = values_of(&json!([["a", "On"], ["12", ""]])).unwrap();
        assert_eq!(values, ["a = On", "12 ="]);
        assert!(values_of(&json!([["a"]])).is_err());
        let sends = Asked::read("submits [[500,1000]] 1 0 obj <<>> endobj").unwrap();
        assert_eq!((sends.kind, sends.events), ("submits", json!([[500, 1000]])));
        assert_eq!(sent_of(&json!(["fdf", ["a", "b"]])).unwrap(), ["fdf a b"]);
        assert!(sent_of(&Value::Null).unwrap() == ["nothing"] && sent_of(&json!("fdf")).is_err());
    }

    /// spec 070 FR16, FR17: a case can ask for a page on paper, which is the same question with another occasion.
    #[test]
    fn a_case_can_be_printed() {
        let of = |kind: &str| {
            let text = format!(
                "# Why.\n\n{}\n\nstandard, chromium, firefox:\n.r\n",
                INPUT.replacen("page", kind, 1)
            );
            of_given("a", &Given::read(&text).unwrap()).unwrap().swap_remove(0).request
        };
        assert!(of("printed")["page"]["occasion"] == "print" && of("page")["page"]["occasion"].is_null());
        assert_eq!(of("printed")["page"]["data"], of("page")["page"]["data"]);
    }

    /// spec 070 FR17: a case says what the text gives and what each viewer shows, and the picture has to be that one; where a profile isn't there yet, it has to
    /// be another.
    #[test]
    fn a_page_is_what_its_profile_shows() {
        let of = |more: &str, top: &str| {
            let text = format!("{top}# Why.\n\n{INPUT}\n\nstandard:\n.r\nchromium:\n.g\n{more}");
            of_given("a", &Given::read(&text).unwrap())
        };
        let cases = of("firefox:\n.b\n", "# not yet: firefox\n").unwrap();
        let answer = |pixels: &str| json!({ "width": 2, "height": 1, "pixels": format!("ffffff{pixels}") });
        let passes = |i: usize, pixels: &str| {
            Viewers.judge(&cases[i], &answer(pixels)).status == conformance::Status::Pass
        };
        assert_eq!(cases[2].id, "profiles/a/standard");
        assert!(passes(2, "ff0000") && !passes(2, "00ff00") && passes(0, "00ff00"));
        assert!(passes(1, "ff0000") && !passes(1, "0000ff"));
        assert!(
            of("", "").is_err()
                && of("firefox:\n.x\n", "").is_err()
                && of("firefox:\n.b\nwebkit:\n.b\n", "").is_err()
        );
        assert!(rows_of(&json!({ "wrong": "font" })).is_err());
        let refused = of_given(
            "b",
            &Given::read(&format!("# Why.\n\n{INPUT}\n\nstandard:\nerror\nchromium, firefox:\n.r\n"))
                .unwrap(),
        )
        .unwrap();
        let says = |i: usize| Viewers.judge(&refused[i], &json!({ "wrong": "font", "place": 0 })).status;
        assert!(says(2) == conformance::Status::Pass && says(0) != conformance::Status::Pass);
    }
}
