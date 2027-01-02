//! The cases of structured fields that the HTTP working group has (httpwg/structured-field-tests), for RFC 9651.
//!
//! - `read/<file>/<number>-<name>`: a field from its lines. It has to be refused, or to have this value, and the value is written in its canonical form.
//! - `write/<file>/<number>-<name>`: a value that is written in this form, or that no field can have.
//!
//! Where a case says `can_fail`, a program passes by the suite's own rule whether it reads the field or refuses it. Here only what we do passes, so that nothing changes by itself: one that the text has refused is in
//! `REFUSED`, and every other one is read. Three of these the text wants read, signs `=` that are missing and bits behind the last byte that are no zeros (RFC 9651, 4.2.7). For the other four it leaves the choice: dates
//! beyond the year 9999 (RFC 9651, 3.3.7), and a string in two lines (RFC 9651, 4.2).

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

/// The input, and where it has the cases of writing.
const INPUT: &str = "structured-field-tests";
const OF_WRITING: &str = "serialisation-tests";

/// The cases, by their files and names, in which the suite lets a program refuse the field and the text has it refused.
///
/// - More `=` than there have to be: a text can say that they are ignored (RFC 4648, 3.3), and this one "does not relax the requirements in Sections 3.1 and 3.3 of [RFC4648]" (RFC 9651, 4.2.7).
const REFUSED: [(&str, &str); 1] = [("binary", "extra padding")];

/// A case as the README of the suite describes it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    name: String,
    raw: Option<Vec<String>>,
    header_type: String,
    expected: Option<Value>,
    #[serde(default)]
    must_fail: bool,
    #[serde(default)]
    can_fail: bool,
    canonical: Option<Vec<String>>,
}

/// The bytes of Base32, without what fills the end (RFC 4648, 6).
fn base32(text: &str) -> Result<Vec<u8>> {
    let (mut bytes, mut held, mut bits) = (Vec::new(), 0u32, 0);
    for sign in text.trim_end_matches('=').bytes() {
        let value = match sign {
            b'A'..=b'Z' => sign - b'A',
            b'2'..=b'7' => sign - b'2' + 26,
            _ => bail!("`{text}` is not in Base32"),
        };
        held = held << 5 | u32::from(value);
        bits += 5;
        if bits >= 8 {
            bits -= 8;
            bytes.push((held >> bits & 0xff) as u8);
        }
    }
    Ok(bytes)
}

/// A decimal by the digits that the file has, in thousandths or in smaller parts where it has more of them.
fn decimal(text: &str) -> Result<Value> {
    let (whole, part) = text.split_once('.').with_context(|| format!("`{text}` has no point"))?;
    let scale = u32::try_from(part.len())?.max(3);
    let digits: i64 =
        format!("{whole}{part:0<3}").parse().with_context(|| format!("`{text}` is no decimal"))?;
    Ok(match scale {
        3 => json!({ "decimal": digits }),
        _ => json!({ "decimal": digits, "of": 10i64.pow(scale) }),
    })
}

/// A value of the suite as `lean-web-net` says it.
fn value(own: &Value) -> Result<Value> {
    Ok(match own {
        Value::Array(all) => Value::Array(all.iter().map(value).collect::<Result<_>>()?),
        Value::Number(number) if number.is_f64() => decimal(&number.to_string())?,
        Value::Object(object) => match (object["__type"].as_str(), &object["value"]) {
            (Some("token"), own) => json!({ "token": own }),
            (Some("date"), own) => json!({ "date": own }),
            (Some("displaystring"), own) => json!({ "display": own }),
            (Some("binary"), own) => {
                let bytes = base32(own.as_str().context("Base32 is a text")?)?;
                json!({ "bytes": bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>() })
            }
            (kind, _) => bail!("no type {kind:?}"),
        },
        own => own.clone(),
    })
}

/// How a value is written: `""` for a list or a dictionary that has nothing, which is a field that is not there.
fn written(canonical: &[String]) -> Result<&str> {
    match canonical {
        [] => Ok(""),
        [one] => Ok(one),
        _ => bail!("a value is written in {} lines", canonical.len()),
    }
}

impl Record {
    /// Whether it is one of `REFUSED`.
    fn is_refused(&self, file: &str) -> Result<bool> {
        let is_refused = REFUSED.contains(&(file, self.name.as_str()));
        ensure!(
            !is_refused || self.can_fail && !self.must_fail,
            "the suite says something else of it by now"
        );
        Ok(is_refused)
    }

    /// What the program is asked, and what it has to say.
    fn case(&self, is_writing: bool) -> Result<(Value, Value)> {
        ensure!(
            self.raw.is_none() == is_writing,
            "lines stand in a case of writing, or none in one of reading"
        );
        let own = match (&self.expected, self.must_fail) {
            (_, true) if !is_writing => Value::Null,
            (Some(own), _) => value(own)?,
            (None, _) => bail!("no value is expected"),
        };
        if is_writing {
            let expected = match (&self.canonical, self.must_fail) {
                (None, true) => Value::Null,
                (Some(canonical), false) => json!(written(canonical)?),
                _ => bail!("neither a form nor a failure is expected, or both"),
            };
            return Ok((
                json!({ "ask": "structuredWrite", "kind": self.header_type, "value": own }),
                expected,
            ));
        }
        let lines = self.raw.as_ref().context("a case of reading has lines")?;
        let expected = match self.must_fail {
            true => Value::Null,
            false => json!({ "value": own, "written": written(self.canonical.as_ref().unwrap_or(lines))? }),
        };
        Ok((json!({ "ask": "structured", "kind": self.header_type, "lines": lines }), expected))
    }
}

/// A name without signs that a path cannot have.
pub fn slug(name: &str) -> String {
    let is_sign = |sign: char| sign.is_ascii_alphanumeric() || sign == '.';
    let words: Vec<&str> = name.split(|sign| !is_sign(sign)).filter(|word| !word.is_empty()).collect();
    words.join("-")
}

pub struct Structured;

impl Suite for Structured {
    fn name(&self) -> &str {
        "structured-fields"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let directory = inputs.directory(INPUT)?;
        let (mut cases, mut refused) = (Vec::new(), 0);
        for (way, folder) in [("read", directory.to_path_buf()), ("write", directory.join(OF_WRITING))] {
            let entries =
                std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))?;
            for entry in entries {
                let path = entry?.path();
                if path.extension().is_none_or(|ending| ending != "json") {
                    continue;
                }
                let file = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
                let records: Vec<Record> = serde_json::from_str(&std::fs::read_to_string(&path)?)
                    .with_context(|| format!("reading {}", path.display()))?;
                for (number, record) in records.iter().enumerate() {
                    let id = format!("{way}/{file}/{:03}-{}", number + 1, slug(&record.name));
                    let (request, mut expected) = record.case(way == "write").with_context(|| id.clone())?;
                    if record.is_refused(file).with_context(|| id.clone())? {
                        expected = Value::Null;
                        refused += 1;
                    }
                    cases.push(Case { id, request, expected });
                }
            }
        }
        ensure!(refused == REFUSED.len(), "{refused} of {REFUSED:?} are there");
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match (answer, &case.expected) {
            (ours, theirs) if ours == theirs => Verdict::pass(),
            (Value::Null, _) => Verdict::fail("refuses it"),
            (_, Value::Null) => Verdict::fail("takes what has to be refused"),
            (ours, theirs) if ours["value"] != theirs["value"] => Verdict::fail("has another value"),
            _ => Verdict::fail("writes it in another form"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR5, FR21, spec 004 FR6: what the suite writes in JSON is said in the program's words, a decimal by its digits; and another value, another form, a refusal and a field that is taken are wrong.
    #[test]
    fn cases_of_structured_fields() {
        assert_eq!(base32("MZXW6===").unwrap(), b"foo");
        assert_eq!(base32("RE======").unwrap(), [0x89]);
        assert!(base32("mzxw6===").is_err() && base32("MZ1W").is_err());
        assert_eq!(decimal("2.5").unwrap(), json!({ "decimal": 2_500 }));
        assert_eq!(decimal("-0.5015").unwrap(), json!({ "decimal": -5_015, "of": 10_000 }));
        assert!(decimal("1e-7").is_err());
        assert_eq!(slug("decimal, 12 digits - 1.5"), "decimal-12-digits-1.5");
        let read = |own: Value| serde_json::from_value::<Record>(own).unwrap();
        let (request, expected) = read(json!({
            "name": "a", "raw": ["a;b=1.0 "], "header_type": "item", "canonical": ["a;b=1.0"],
            "expected": [{ "__type": "token", "value": "a" }, [["b", 1.0]]],
        }))
        .case(false)
        .unwrap();
        assert_eq!(request, json!({ "ask": "structured", "kind": "item", "lines": ["a;b=1.0 "] }));
        let right =
            json!({ "value": [{ "token": "a" }, [["b", { "decimal": 1_000 }]]], "written": "a;b=1.0" });
        assert_eq!(expected, right);
        let case = |request: Value, expected: Value| Case { id: "a".into(), request, expected };
        let own = case(request, expected);
        assert_eq!(Structured.judge(&own, &right), Verdict::pass());
        for wrong in [
            json!({ "value": [{ "token": "a" }, [["b", 1]]], "written": "a;b=1.0" }),
            json!({ "value": [{ "token": "a" }, [["b", { "decimal": 1_000 }]]], "written": "a;b=1" }),
            Value::Null,
        ] {
            assert_ne!(Structured.judge(&own, &wrong), Verdict::pass(), "{wrong}");
        }
        let refused = json!({ "name": "b", "raw": ["?2"], "header_type": "item", "must_fail": true });
        let (request, expected) = read(refused).case(false).unwrap();
        assert_ne!(Structured.judge(&case(request, expected), &right), Verdict::pass());
        let too_large = json!({ "name": "c", "header_type": "item", "expected": [1_000_000_000_000_000u64, []], "must_fail": true });
        let (request, expected) = read(too_large.clone()).case(true).unwrap();
        let asked =
            json!({ "ask": "structuredWrite", "kind": "item", "value": [1_000_000_000_000_000u64, []] });
        assert_eq!((request, expected), (asked, Value::Null));
        assert!(read(too_large).case(false).is_err());
        let padded = json!({ "name": "extra padding", "raw": [":aQ===:"], "header_type": "item", "expected": [1, []], "can_fail": true });
        assert!(
            read(padded.clone()).is_refused("binary").unwrap() && !read(padded).is_refused("item").unwrap()
        );
        let changed = json!({ "name": "extra padding", "raw": [":aQ===:"], "header_type": "item", "expected": [1, []] });
        assert!(read(changed).is_refused("binary").is_err());
    }
}
