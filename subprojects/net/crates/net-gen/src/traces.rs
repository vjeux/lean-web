//! The connections that RFC 8448 prints, from the private keys to the last alert, each step with every value in it.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use crate::lean::comment;
use crate::registries::quoted;

pub const SOURCE: &str = "rfc8448";

/// A connection by its section, and our name for it.
const SECTIONS: [(&str, &str); 5] =
    [("3", "simple"), ("4", "resumed"), ("5", "retried"), ("6", "authenticated"), ("7", "compatible")];

/// `{client}  extract secret "early":`, with the values below it.
struct Step {
    side: String,
    what: String,
    values: Vec<(String, String)>,
}

/// The server's key: each number of it with the name that the text gives it, and its bytes in the lines in which the text has them.
pub struct Key {
    numbers: Vec<(String, String)>,
}

/// The numbers of the key in the order of the text, each below its name.
const NUMBERS: [&str; 8] = [
    "modulus (public)",
    "public exponent",
    "private exponent",
    "prime1",
    "prime2",
    "exponent1",
    "exponent2",
    "coefficient",
];

/// `public exponent:  01 00 01`, all eight of them.
pub fn key(text: &mut Reading) -> Result<Key> {
    let mut numbers = Vec::new();
    for name in NUMBERS {
        let paragraph = text.paragraph("§2", &format!("{name}:"))?;
        let lines = paragraph.lines.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
        let words = lines.collect::<Vec<_>>().join("\n");
        let digits = words.strip_prefix(name).and_then(|own| own.strip_prefix(": ")).context("its bytes")?;
        let is_byte = |own: &str| own.len() == 2 && own.bytes().all(|b| b.is_ascii_hexdigit());
        ensure!(digits.split([' ', '\n']).all(is_byte), "{name} has other things than bytes");
        numbers.push((name.to_string(), digits.to_string()));
    }
    Ok(Key { numbers })
}

pub struct Trace {
    section: &'static str,
    name: &'static str,
    title: String,
    steps: Vec<Step>,
}

pub fn read(text: &mut Reading) -> Result<Vec<Trace>> {
    SECTIONS.iter().map(|(section, name)| trace(text, section, name)).collect()
}

fn trace(text: &mut Reading, section: &'static str, name: &'static str) -> Result<Trace> {
    let own =
        text.sections().iter().find(|one| one.name == section).with_context(|| format!("no §{section}"))?;
    let title = own.title.clone();
    // Behind the first step everything is one of them or a value of it.
    let first = own.paragraphs.iter().position(|one| one.lines[0].trim_start().starts_with('{'));
    let (first, count) = (first.context("no step")?, own.paragraphs.len());
    let mut steps: Vec<Step> = Vec::new();
    for i in first..count {
        let paragraph = text.example_at(&format!("§{section}"), i)?;
        let lines = paragraph.lines.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
        let words = lines.collect::<Vec<_>>().join("\n");
        if words.starts_with('{') {
            // Where a page ends between two steps no empty line is left between them either.
            let words = words.replace('\n', " ");
            for own in words.replace(" {client} ", "\n{client} ").replace(" {server} ", "\n{server} ").lines()
            {
                let (side, what) =
                    own.strip_prefix('{').and_then(|own| own.split_once("} ")).context("who does it")?;
                // What the other side has computed already is only named again.
                let what = what.trim_end_matches(':').to_string();
                steps.push(Step { side: side.to_string(), what, values: vec![] });
            }
        } else {
            let step = steps.last_mut().context("a value of a step")?;
            step.values.extend(values(&words).with_context(|| format!("§{section}: {}", step.what))?);
        }
    }
    Ok(Trace { section, name, title, steps })
}

/// `PRK (32 octets): 33 ad …`: its name, and its bytes, as many as it says, in the lines in which the text has them. Where a page ends between two
/// values no empty line is left between them, so another one can stand behind that. `salt: 0 (all zero octets)` has no bytes.
fn values(words: &str) -> Result<Vec<(String, String)>> {
    let mut found = Vec::new();
    let mut rest = words;
    while !rest.is_empty() {
        if let Some(more) = rest.strip_prefix("salt: 0 (all zero octets)") {
            found.push(("salt".to_string(), String::new()));
            rest = more.trim_start();
            continue;
        }
        let (head, more) = rest.split_once(" octets):").with_context(|| format!("`{rest}` is no value"))?;
        let (name, size) = head.rsplit_once(" (").context("its size")?;
        let size: usize = size.parse().with_context(|| format!("`{size}` is no number"))?;
        ensure!(name.bytes().all(|b| b.is_ascii_alphabetic() || b == b' '), "`{name}` is no name");
        let more = more.trim_start();
        let (own, more) = match more.strip_prefix("(empty)") {
            Some(more) => ("", more),
            None => {
                // Two digits for each byte, and a space or the end of a line between them.
                let end = (3 * size).saturating_sub(1);
                more.split_at_checked(end).with_context(|| format!("{name} has fewer than {size} bytes"))?
            }
        };
        let bytes: Vec<&str> = own.split_whitespace().collect();
        let is_byte = |own: &&str| own.len() == 2 && own.bytes().all(|b| b.is_ascii_hexdigit());
        if bytes.len() != size || !bytes.iter().all(is_byte) {
            bail!("{name} is said to have {size} bytes, and has `{own}`");
        }
        ensure!(more.is_empty() || more.starts_with([' ', '\n']), "{name} has more than {size} bytes");
        found.push((name.to_string(), own.to_string()));
        rest = more.trim_start();
    }
    Ok(found)
}

/// All of them as a module, behind the key.
pub fn module(key: &Key, traces: &[Trace]) -> (String, String) {
    let mut body = "\n/-- A step of a connection: whose it is, what it does, and its values with the names that the text gives them. -/\nstructure Step where\n  \
        /-- `client` or `server`. -/\n  side : String\n  what : String\n  values : List (String × Bytes)\nderiving Repr\n"
        .to_string();
    let numbers =
        key.numbers.iter().map(|(name, digits)| format!("\n  ({}, hex \"{}\")", quoted(name), lines(digits)));
    let _ = write!(
        body,
        "\n/-- \"The server in most examples uses an RSA certificate with a private key of\" these numbers (RFC 8448, 2). -/\n\
        def serverKey : List (String × Bytes) := [{}]\n",
        numbers.collect::<Vec<_>>().join(",")
    );
    for trace in traces {
        let doc = comment(&format!("\"{}\" (RFC 8448, {})", trace.title, trace.section), 0);
        let mut parts = Vec::new();
        // A list of all steps would be one term that is too deep: each has a definition.
        for (i, step) in trace.steps.iter().enumerate() {
            let values = step
                .values
                .iter()
                .map(|(name, digits)| format!("\n    ({}, hex \"{}\")", quoted(name), lines(digits)));
            let values = values.collect::<Vec<_>>().join(",");
            let name = format!("{}{i}", trace.name);
            let _ = write!(
                body,
                "\ndef {name} : Step :=\n  {{ side := {}, what := {}, values := [{values}] }}\n",
                quoted(&step.side),
                quoted(&step.what)
            );
            parts.push(name);
        }
        let _ = write!(body, "\n{doc}def {} : List Step := [\n  {}]\n", trace.name, wrapped(&parts));
    }
    let imports = ["Compression.Bytes", "Net.Wire.Part"].map(str::to_string);
    let about = "The connections that RFC 8448 prints, with every key and every record in them.";
    crate::lean::module(
        "Examples/Rfc8448",
        &imports,
        about,
        "Net.Examples.Rfc8448",
        &["Compression (hex)"],
        &body,
    )
}

/// Bytes in the lines in which the text has them. So a line in another place is another module, also where both have the same bytes.
fn lines(digits: &str) -> String {
    let all: Vec<&str> = digits.lines().collect();
    if all.len() > 1 { format!("\n      {}", all.join("\n      ")) } else { all.join("") }
}

fn wrapped(names: &[String]) -> String {
    let all: Vec<String> = names.chunks(8).map(|some| some.join(", ")).collect();
    all.join(",\n  ")
}

pub fn count(key: &Key, traces: &[Trace]) -> String {
    let steps: usize = traces.iter().map(|trace| trace.steps.len()).sum();
    let values: usize = traces.iter().flat_map(|trace| &trace.steps).map(|step| step.values.len()).sum();
    let numbers = key.numbers.len();
    format!(
        "{} connections of RFC 8448: {steps} steps with {values} values, and a key of {numbers} numbers",
        traces.len()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR2, FR10: a value of a trace has its name and as many bytes as it says, in the lines of the text, also with another one behind it, and
    /// one with another number of them is refused.
    #[test]
    fn values_of_a_trace_have_their_size() {
        let read = |own: &str| -> Vec<String> {
            values(own).unwrap().iter().map(|(name, digits)| format!("{name}={digits}")).collect()
        };
        assert_eq!(read("PRK (3 octets): 33 ad 0a"), ["PRK=33 ad 0a"]);
        assert_eq!(
            read("payload (3 octets): 01 00\n00 complete record (1 octets): 17"),
            ["payload=01 00\n00", "complete record=17"]
        );
        assert_ne!(read("payload (3 octets): 00 00\n00"), read("payload (3 octets): 00\n00 00"));
        assert_eq!(lines("00 01"), "00 01");
        assert_eq!(lines("00 01\n02"), "\n      00 01\n      02");
        assert_eq!(read("hash (0 octets): (empty)"), ["hash="]);
        assert_eq!(read("salt: 0 (all zero octets)"), ["salt="]);
        for wrong in [
            "PRK (3 octets): 33 ad",
            "PRK (1 octets): 33 ad",
            "PRK: 33",
            "PRK (1 octets): 3g",
            "In this example",
        ] {
            assert!(values(wrong).is_err(), "{wrong}");
        }
    }
}
