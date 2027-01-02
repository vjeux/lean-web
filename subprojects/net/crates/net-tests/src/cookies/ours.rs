//! The cookies here in the place of a browser's: the same scripts, with a clock that stands still but for what a script waits.

use anyhow::{Context as _, Result, ensure};
use conformance::Over;
use serde_json::{Value, json};

use super::{Script, repeated, shortened};
use crate::sides::{Ask, show_hex, unhex};

/// Which domains of the examples are public suffixes: the list has `github.io` and `co.uk`, and of each other name its last label is one.
const SUFFIXES: [&str; 6] = ["example", "io", "github.io", "uk", "co.uk", "localhost"];

/// What a step does (`super`).
#[derive(Debug, PartialEq)]
enum Does<'a> {
    Waits(u64),
    /// A request, with the origins of whoever asks, from the document to that of the window; and the status and the `Set-Cookie` of its response, where the script has these.
    Asks {
        documents: Vec<&'a str>,
        navigates: bool,
        posts: bool,
        to: &'a str,
        sets: Option<(u16, Vec<&'a str>)>,
    },
    Reads(&'a str),
    Writes(&'a str, &'a str),
}

fn origin(address: &str) -> &str {
    let host = address.find("://").map_or(0, |at| at + 3);
    &address[..address[host..].find('/').map_or(address.len(), |at| host + at)]
}

fn read(step: &str) -> Result<Does<'_>> {
    if let Some(time) = step.strip_prefix("wait ") {
        return Ok(Does::Waits(time.parse()?));
    }
    let (first, rest) = step.split_once(' ').unwrap_or((step, ""));
    let (how, after) = rest.split_once(' ').unwrap_or((rest, ""));
    let (documents, to, rest) = if ["->", "=>", "=>>"].contains(&how) {
        let (to, rest) = after.split_once(' ').unwrap_or((after, ""));
        // `https://other.example(https://site.example)`: the second is a page in the first.
        let documents = match first.strip_suffix(')').and_then(|own| own.split_once('(')) {
            Some((outer, inner)) => vec![inner, outer],
            None => vec![first],
        };
        (documents, to, rest)
    } else {
        (vec![origin(first)], first, rest)
    };
    if rest == "?" {
        return Ok(Does::Reads(to));
    }
    if let Some(value) = rest.strip_prefix("! ") {
        return Ok(Does::Writes(to, value));
    }
    let sets = match rest.strip_prefix('<') {
        Some(own) => {
            let (status, sets) = own.split_once(' ').unwrap_or((own, ""));
            let status = if status.is_empty() { 200 } else { status.parse()? };
            Some((status, sets.split(" | ").collect()))
        }
        None => {
            ensure!(rest.is_empty(), "`{step}` is no step");
            None
        }
    };
    Ok(Does::Asks { documents, navigates: how == "=>" || how == "=>>", posts: how == "=>>", to, sets })
}

/// The bytes of a value, in which `\xff` is one byte.
fn bytes(text: &str) -> Result<Vec<u8>> {
    let mut pieces = text.split("\\x");
    let mut out = pieces.next().unwrap_or("").as_bytes().to_vec();
    for piece in pieces {
        out.extend(unhex(piece.get(..2).context("two digits")?)?);
        out.extend(piece[2..].bytes());
    }
    Ok(out)
}

/// Bytes as a text, with `\xff` for each that is not of ASCII where they are none.
fn shown(own: &[u8]) -> String {
    match std::str::from_utf8(own) {
        Ok(text) => text.to_string(),
        Err(_) => own
            .iter()
            .map(|b| if b.is_ascii() { char::from(*b).to_string() } else { format!("\\x{b:02x}") })
            .collect(),
    }
}

/// What the program here says to an example.
pub fn answer(ask: Ask<'_, Over>, request: &Value) -> Result<Value, Over> {
    let script: Script = serde_json::from_value(request.clone()).context("reading an example")?;
    // Jan 2 2027, and a list of numbers for bytes, as the program reads what is no text.
    let mut now = 1_798_848_000_000_u64;
    let numbers = |own: &[u8]| -> Value { own.iter().map(|b| json!(b)).collect() };
    ask(&json!({ "ask": "cookies", "do": "begin" }))?;
    let mut sent = Vec::new();
    for step in &script.cookies {
        let step = repeated(step);
        let mut question = json!({ "ask": "cookies", "now": now, "suffixes": SUFFIXES });
        match read(&step)? {
            Does::Waits(time) => now += time,
            Does::Reads(to) => {
                question["do"] = json!("read");
                question["uri"] = json!(to);
                let said = ask(&question)?;
                sent.push(json!(shown(&unhex(said["cookie"].as_str().unwrap_or(""))?)));
            }
            Does::Writes(to, value) => {
                question["do"] = json!("write");
                question["uri"] = json!(to);
                question["value"] = json!(show_hex(&bytes(value)?));
                ask(&question)?;
            }
            Does::Asks { documents, navigates, posts, to, sets } => {
                question["uri"] = json!(to);
                question["documents"] = json!(documents);
                question["isTopNavigation"] = json!(navigates);
                question["isSafe"] = json!(!posts);
                match sets {
                    Some((status, sets)) => {
                        question["do"] = json!("receive");
                        question["status"] = json!(status);
                        let fields: Result<Vec<Value>> =
                            sets.iter().map(|own| Ok(json!(["Set-Cookie", numbers(&bytes(own)?)]))).collect();
                        question["fields"] = json!(fields?);
                        ask(&question)?;
                    }
                    None => {
                        question["do"] = json!("send");
                        let said = ask(&question)?;
                        sent.push(match said["cookie"].as_str() {
                            Some(own) => json!(shown(&unhex(own)?)),
                            None => Value::Null,
                        });
                    }
                }
            }
        }
    }
    Ok(json!({ "sent": shortened(&json!(sent)) }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR13: a step says who asks, for what, and what the response sets.
    #[test]
    fn steps_are_read() {
        assert_eq!(read("wait 1100").unwrap(), Does::Waits(1100));
        assert_eq!(read("http://a.example/b ?").unwrap(), Does::Reads("http://a.example/b"));
        assert_eq!(
            read("http://a.example/b ! c=d; e").unwrap(),
            Does::Writes("http://a.example/b", "c=d; e")
        );
        let asks = read("https://o.example(https://a.example) -> https://a.example/b <404 c=d | e").unwrap();
        let documents = vec!["https://a.example", "https://o.example"];
        assert_eq!(
            asks,
            Does::Asks {
                documents,
                navigates: false,
                posts: false,
                to: "https://a.example/b",
                sets: Some((404, vec!["c=d", "e"]))
            }
        );
        let Does::Asks { documents, navigates, posts, sets, .. } =
            read("https://o.example =>> https://a.example/b").unwrap()
        else {
            panic!()
        };
        assert_eq!((documents, navigates, posts, sets), (vec!["https://o.example"], true, true, None));
        assert!(read("http://a.example/ x").is_err());
        assert_eq!(shown(&bytes("a\\xff").unwrap()), "a\\xff");
    }
}
