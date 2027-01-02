//! `raster/examples`: the examples of the texts on color, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17). What they ask of an ICC profile is written there as what its bytes say, and made into the
//! bytes here, so that two examples differ where the sentence says something and nowhere else.
//!
//! `{"icc": {…}}` is a profile. All that it doesn't say is that of a display with a matrix, which keeps to its version:
//!
//! - `version`, `intent`, `flags`, `attributes` and `number` are those fields of the header, in hexadecimal digits; `class`, `space` and `connection` are four characters each.
//! - `with` has tags that it has besides, `without` names of some that it has not, and `tags` those that it has in the place of the matrix and the curves.
//! - The data of a tag are words: `'mpet'` is four characters, `s0.5` an `s15Fixed16Number`, `f0.5` a `float32Number`, and all others are hexadecimal digits, `00*4` four times.
//!
//! What is asked is whether it is `right`, and with `colors` what becomes of these, in parts of `most`, or of 10,000: X, Y and Z of a color of the device, or with `from` the other way round. `named` is where the colors with
//! names are, and `devices` what their device has for them. What is said of a color is in parts of 10,000. `md5` has other profiles, each with the `sum` of its bytes. All other requests are as the program reads them.

use std::borrow::Cow;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::{self, is_same};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Map, Value, json};

/// What the numbers of a color are parts of, where an example doesn't say it, and in an answer.
const PARTS: i64 = 10_000;

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    /// With the profiles as bytes.
    fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
        let mut own = case.clone();
        for name in ["icc", "to"] {
            if let Some(said) = own.request.get(name) {
                own.request[name] = json!({ "bytes": digits(&profile(said)?) });
            }
        }
        for of in own.request.get_mut("md5").and_then(Value::as_array_mut).into_iter().flatten() {
            *of = json!({ "bytes": digits(&profile(&of["icc"])?), "sum": of["sum"] });
        }
        if own.request.get("colors").is_some() && own.request.get("most").is_none() {
            own.request["most"] = json!(PARTS);
        }
        Ok(Cow::Owned(own))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ours = match &case.expected {
            expected if expected.get("right").is_some() => {
                let is_right = answer["problems"].as_array().is_some_and(Vec::is_empty);
                if expected["right"] == json!(is_right) {
                    return Verdict::pass();
                }
                // What it breaks says more than that it does.
                if is_right { json!({ "right": true }) } else { json!({ "problems": answer["problems"] }) }
            }
            expected if expected.get("colors").is_some() => json!({ "colors": in_parts(&answer["colors"]) }),
            expected if expected.get("named").is_some() => json!({ "named": of_names(answer, "place") }),
            expected if expected.get("devices").is_some() => json!({ "devices": of_names(answer, "device") }),
            _ => answer.clone(),
        };
        if is_same(&case.expected, &ours) {
            Verdict::pass()
        } else {
            Verdict::fail(format!("{ours} instead of {}", case.expected))
        }
    }
}

/// Billionths as the nearest parts of 10,000, in any lists; what is no number stays.
fn in_parts(own: &Value) -> Value {
    match own {
        Value::Array(all) => all.iter().map(in_parts).collect(),
        Value::Number(own) => own.as_i64().map_or(Value::Null, |own| {
            let step = 1_000_000_000 / PARTS;
            json!((own + step / 2).div_euclid(step))
        }),
        other => other.clone(),
    }
}

/// What is said of each color with a name.
fn of_names(answer: &Value, what: &str) -> Map<String, Value> {
    let all = answer["named"].as_array().into_iter().flatten();
    all.map(|own| (own["name"].as_str().unwrap_or_default().to_string(), in_parts(&own[what]))).collect()
}

fn digits(own: &[u8]) -> String {
    own.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The data of a tag from its words.
fn data(text: &str) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    while !rest.is_empty() {
        let word = match rest.strip_prefix('\'') {
            Some(own) => &rest[..own.find('\'').context("four characters end with a `'`")? + 2],
            None => rest.split(' ').next().unwrap_or_default(),
        };
        rest = rest[word.len()..].trim_start();
        let (own, times) = match word.split_once('*') {
            Some((own, times)) => (own, times.parse().with_context(|| format!("`{word}`"))?),
            None => (word, 1),
        };
        let bytes = match own.as_bytes() {
            [b'\'', own @ .., b'\''] => own.to_vec(),
            [b's', ..] => fixed(own[1..].parse().with_context(|| format!("`{word}`"))?).to_vec(),
            [b'f', ..] if own.contains('.') => own[1..].parse::<f32>()?.to_be_bytes().to_vec(),
            _ => hexadecimal(own)?,
        };
        (0..times).for_each(|_| out.extend_from_slice(&bytes));
    }
    Ok(out)
}

/// An `s15Fixed16Number`.
fn fixed(own: f64) -> [u8; 4] {
    ((own * 65_536.0).round() as i32).to_be_bytes()
}

fn hexadecimal(own: &str) -> Result<Vec<u8>> {
    ensure!(own.len() % 2 == 0 && own.is_ascii(), "`{own}` is no whole number of bytes");
    let byte = |at: usize| u8::from_str_radix(&own[at..at + 2], 16).with_context(|| format!("`{own}`"));
    (0..own.len()).step_by(2).map(byte).collect()
}

/// A tag by its name, with its data in words.
type Tag<'a> = (&'a str, &'a str);

/// What every profile has to have, by its version.
fn common(is_old: bool) -> [Tag<'static>; 3] {
    const WHITE: &str = "'XYZ ' 00*4 s0.9642 s1 s0.8249";
    if is_old {
        let name = "'desc' 00*4 00000002 4100 00*78";
        [("desc", name), ("cprt", "'text' 00*4 4100"), ("wtpt", WHITE)]
    } else {
        let name = "'mluc' 00*4 00000001 0000000c 'enUS' 00000002 0000001c 0041";
        [("desc", name), ("cprt", name), ("wtpt", WHITE)]
    }
}

/// The matrix and the curves of a display.
const DISPLAY: [Tag<'static>; 6] = [
    ("rXYZ", "'XYZ ' 00*4 s0.4361 s0.2225 s0.0139"),
    ("gXYZ", "'XYZ ' 00*4 s0.3851 s0.7169 s0.0971"),
    ("bXYZ", "'XYZ ' 00*4 s0.1431 s0.0606 s0.7139"),
    ("rTRC", "'curv' 00*4 00000001 0233"),
    ("gTRC", "'curv' 00*4 00000001 0233"),
    ("bTRC", "'curv' 00*4 00000001 0233"),
];

/// The bytes of a profile by what is said of it.
fn profile(said: &Value) -> Result<Vec<u8>> {
    const FIELDS: [&str; 11] = [
        "version",
        "intent",
        "flags",
        "attributes",
        "number",
        "class",
        "space",
        "connection",
        "with",
        "without",
        "tags",
    ];
    let fields = said.as_object().context("a profile is an object")?;
    if let Some(name) = fields.keys().find(|name| !FIELDS.contains(&name.as_str())) {
        bail!("a profile has no `{name}`");
    }
    let text = |name: &str, usual: &'static str| -> Result<String> {
        fields.get(name).map_or(Ok(usual.to_string()), |own| {
            Ok(own.as_str().with_context(|| format!("`{name}` is a text"))?.to_string())
        })
    };
    let field = |name: &str, width: usize| -> Result<Vec<u8>> {
        let own = hexadecimal(&text(name, "")?)?;
        ensure!(own.is_empty() || own.len() == width, "`{name}` has {width} bytes");
        Ok(if own.is_empty() { vec![0; width] } else { own })
    };
    let letters = |name: &str, usual: &'static str| -> Result<Vec<u8>> {
        let own = text(name, usual)?.into_bytes();
        ensure!(own.len() == 4, "`{name}` has four characters");
        Ok(own)
    };
    let pairs = |name: &str| -> Result<Vec<Tag<'_>>> {
        let Some(own) = fields.get(name) else { return Ok(Vec::new()) };
        let own = own.as_object().with_context(|| format!("`{name}` has tags by their names"))?;
        own.iter().map(|(name, own)| Ok((name.as_str(), own.as_str().context("data are words")?))).collect()
    };
    let version = text("version", "04400000")?;
    let without = fields.get("without").and_then(Value::as_array).cloned().unwrap_or_default();
    let usual = if fields.contains_key("tags") { pairs("tags")? } else { DISPLAY.to_vec() };
    let all = common(version.starts_with("02")).into_iter().chain(usual).chain(pairs("with")?);
    let all: Vec<Tag<'_>> = all.filter(|(name, _)| !without.contains(&json!(name))).collect();
    // The table, and behind it the data of each at a multiple of 4. Those of two tags that say the same are there once.
    let (mut table, mut behind, mut places) = (Vec::new(), Vec::new(), Vec::<(Vec<u8>, usize)>::new());
    let start = 132 + 12 * all.len();
    for (name, words) in &all {
        let own = data(words).with_context(|| format!("the data of `{name}`"))?;
        ensure!(name.len() == 4, "`{name}` is no name of a tag");
        let place = match places.iter().find(|(other, _)| *other == own) {
            Some((_, place)) => *place,
            None => {
                let place = start + behind.len();
                behind.extend_from_slice(&own);
                behind.resize(behind.len().next_multiple_of(4), 0);
                places.push((own.clone(), place));
                place
            }
        };
        table.extend_from_slice(name.as_bytes());
        table.extend_from_slice(&u32::try_from(place)?.to_be_bytes());
        table.extend_from_slice(&u32::try_from(own.len())?.to_be_bytes());
    }
    let created: Vec<u8> = [2026_u16, 12, 31, 23, 59, 58].iter().flat_map(|own| own.to_be_bytes()).collect();
    let light: Vec<u8> = [0.9642, 1.0, 0.8249].iter().flat_map(|own| fixed(*own)).collect();
    let out = [
        u32::try_from(start + behind.len())?.to_be_bytes().to_vec(),
        vec![0; 4],
        hexadecimal(&version)?,
        letters("class", "mntr")?,
        letters("space", "RGB ")?,
        letters("connection", "XYZ ")?,
        created,
        b"acsp".to_vec(),
        vec![0; 4],
        field("flags", 4)?,
        vec![0; 8],
        field("attributes", 8)?,
        field("intent", 4)?,
        light,
        vec![0; 4],
        field("number", 16)?,
        vec![0; 28],
        u32::try_from(all.len())?.to_be_bytes().to_vec(),
        table,
        behind,
    ]
    .concat();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 065 FR14, spec 006 FR17: an example says of a profile only what it is about, and the bytes of all others are those of a display.
    #[test]
    fn a_profile_is_written_by_what_is_said_of_it() {
        let own = profile(
            &json!({ "space": "GRAY", "tags": { "kTRC": "'curv' 00*4 00000000" }, "without": ["cprt"] }),
        );
        let own = own.unwrap();
        let number = |at: usize| u32::from_be_bytes(own[at..at + 4].try_into().unwrap()) as usize;
        assert_eq!(
            (number(0), &own[12..20], &own[36..40], number(128)),
            (own.len(), &b"mntrGRAY"[..], &b"acsp"[..], 3)
        );
        let names: Vec<&[u8]> = (0..3).map(|k| &own[132 + 12 * k..136 + 12 * k]).collect();
        assert_eq!(names, [b"desc", b"wtpt", b"kTRC"]);
        assert_eq!(&own[number(160)..number(160) + number(164)], b"curv\0\0\0\0\0\0\0\0");
        assert!(profile(&json!({ "clas": "mntr" })).is_err() && profile(&json!({ "class": "mnt" })).is_err());
    }

    /// spec 065 FR14, spec 006 FR17: data are words, and each kind of number has its own form.
    #[test]
    fn data_are_words() {
        assert_eq!(data("'XYZ ' 00*2 0aff s-0.5 f0.5").unwrap(), b"XYZ \0\0\x0a\xff\xff\xff\x80\0\x3f\0\0\0");
        assert!(data("'XYZ").is_err() && data("0").is_err() && data("zz").is_err() && data("sx").is_err());
    }

    /// spec 065 FR14, spec 006 FR17: a color is said in parts of 10,000, whatever is beyond 0 and 1.
    #[test]
    fn colors_are_said_in_parts() {
        let of = |own: Value| in_parts(&own);
        assert_eq!(of(json!([[964_249_999, -50_001, 50_000], null])), json!([[9642, -1, 1], null]));
    }
}
