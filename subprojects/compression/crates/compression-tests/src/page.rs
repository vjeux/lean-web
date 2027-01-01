//! A page in one of the pinned browsers that decompresses (spec 062 FR5, FR16): with a `DecompressionStream`, or as the body of a response with content codings,
//! among them those with a dictionary (RFC 9842). A page does not see which error a body has or how much of it was used: it gets all of the output, or it fails. Of a stream, and of a `CompressionStream` (FR17), it gets every piece,
//! and what is wrong in the words of the browser.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use anyhow::Result;
use browsers::{Browser, Certificate, Kind, Request, Response, Site};
use conformance::{Limits, Outcome, Program};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest as _, Sha256};

use crate::case::{Hex, answer};
use crate::node;

const PAGE: &str = include_str!("page.js");

/// What the page throws when the browser does not offer a dictionary that it was given. Chromium was seen to stop offering any after some thousands of them.
const NOT_OFFERED: &str = "the browser offers no dictionary";

/// A browser takes longer than another program to start, and more memory.
const FOR_A_BROWSER: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 8_192 };

/// What a page is given.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    /// The format of a `DecompressionStream`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub format: Option<String>,
    /// The codings of a response's body, in the order in which they were applied.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub codings: Vec<String>,
    /// The media type of that body, `application/octet-stream` when a case has none.
    #[serde(default, rename = "type", skip_serializing_if = "Option::is_none")]
    pub media_type: Option<String>,
    /// What the browser has for `dcb` and `dcz`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dictionary: Option<Hex>,
    /// The format of a `CompressionStream`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub to: Option<String>,
    /// How many bytes each chunk has that is written to a stream, but for the last one, which has the rest.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub chunks: Vec<usize>,
    pub data: Hex,
}

impl Case {
    /// The chunks that a page writes.
    pub fn cut(&self) -> Vec<Hex> {
        let mut rest = &self.data.0[..];
        let mut cut: Vec<Hex> = Vec::new();
        for size in &self.chunks {
            let (chunk, more) = rest.split_at((*size).min(rest.len()));
            cut.push(Hex(chunk.to_vec()));
            rest = more;
        }
        cut.push(Hex(rest.to_vec()));
        cut
    }
}

/// What the page says.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
pub struct Seen {
    /// `done` or `error`.
    pub ended: String,
    pub size: usize,
    pub crc32: u32,
    /// The sizes of the pieces that a stream gives for each chunk, and those at the end. When it fails they are up to those of the chunk with which it does, of which the page gets the first one, and others only when it has asked for
    /// them before the stream is known to have failed.
    #[serde(default)]
    pub pieces: Vec<Vec<usize>>,
    /// What the error says.
    #[serde(default)]
    pub message: Option<String>,
}

impl Seen {
    /// What is seen by who asks only for all of the output: that, or that there is an error.
    pub fn whole(&self) -> Seen {
        let Seen { ended, size, crc32, .. } = self.clone();
        match ended.as_str() {
            "done" => Seen { ended, size, crc32, ..Seen::default() },
            _ => Seen { ended, ..Seen::default() },
        }
    }
}

/// What the browser can ask for.
#[derive(Default)]
struct There {
    /// The bodies, by the last part of their path.
    bodies: BTreeMap<String, Response>,
    /// The dictionary, with its number.
    dictionary: Option<(usize, Vec<u8>)>,
}

impl There {
    fn answer(&self, request: &Request) -> Response {
        let parts: Vec<&str> = request.path.split('/').skip(1).collect();
        let Some((number, dictionary)) = &self.dictionary else {
            return match parts[..] {
                ["body", name] => self.body(name),
                _ => Response::status(404),
            };
        };
        match parts[..] {
            ["body", name] => self.body(name),
            // Each dictionary is for all paths, so the newest one is the one that is offered: "If there are multiple dictionaries that match a given request
            // [...] the most recently fetched" (RFC 9842 §2.2.3).
            ["dictionary", own] if own == number.to_string() => {
                Response::new("text/plain", dictionary.clone())
                    .with("Use-As-Dictionary", "match=\"/*\"")
                    .with("Cache-Control", "max-age=3600")
            }
            ["offered", own, _] if own == number.to_string() => {
                let hash = format!(":{}:", base64(&Sha256::digest(dictionary)));
                let is_offered = request.header("available-dictionary") == Some(&hash);
                Response::new("application/json", is_offered.to_string())
            }
            _ => Response::status(404),
        }
    }

    fn body(&self, name: &str) -> Response {
        self.bodies.get(name).cloned().unwrap_or_else(|| Response::status(404))
    }
}

/// A browser with the page.
pub struct Page {
    pub kind: Kind,
    browser: Browser,
    there: Arc<Mutex<There>>,
    /// The number of the last body.
    number: usize,
    /// How many bytes the head of its response had.
    head: usize,
}

impl Page {
    /// The browser in the directory of its input. Node, whose input is the other one, stands in front of its page where that has to come over TLS. `libraries` are in front of the system's.
    pub fn new(kind: Kind, directory: &Path, node: &Path, libraries: Option<PathBuf>) -> Result<Page> {
        let there = Arc::new(Mutex::new(There::default()));
        let asked = Arc::clone(&there);
        // Isolated, so that it can make a `SharedArrayBuffer` and write it to a stream.
        let site = Site::new(PAGE)
            .with(move |request| asked.lock().unwrap_or_else(PoisonError::into_inner).answer(request))
            .isolated();
        let mut browser = Browser::new(kind, directory, site, FOR_A_BROWSER);
        if let Some(libraries) = libraries {
            browser = browser.with_libraries(libraries);
        }
        if kind == Kind::Firefox {
            // It keeps dictionaries only for a page that comes over TLS. The certificate is one of the tests of Node.
            let Program { path: program, .. } = node::program(node)?;
            let keys = node.join("test/fixtures/keys");
            let [certificate, key] = ["agent2-cert.pem", "agent2-key.pem"].map(|name| keys.join(name));
            browser = browser.over_tls(Certificate { node: program, certificate, key });
        }
        Ok(Page { kind, browser, there, number: 0, head: 0 })
    }

    /// How much of the last body WebKit has read with its head: it reads 8,192 bytes at a time.
    pub fn first(&self) -> usize {
        8_192 - self.head
    }

    /// What the page gets.
    pub fn ask(&mut self, case: &Case) -> Result<Seen> {
        let question = match (&case.to, &case.format) {
            (Some(to), _) => json!({ "to": to, "chunks": case.cut() }),
            (None, Some(format)) => json!({ "format": format, "chunks": case.cut() }),
            (None, None) => {
                self.number += 1;
                let media_type = case.media_type.as_deref().unwrap_or("application/octet-stream");
                let body = Response::new(media_type, case.data.0.clone())
                    .with("Content-Encoding", case.codings.join(", "));
                self.head = body.head().len();
                let mut there = self.there.lock().unwrap_or_else(PoisonError::into_inner);
                there.bodies = BTreeMap::from([(self.number.to_string(), body)]);
                if let Some(Hex(own)) = &case.dictionary {
                    let is_there = there.dictionary.as_ref().is_some_and(|(_, known)| known == own);
                    if !is_there {
                        there.dictionary = Some((self.number, own.clone()));
                    }
                }
                // WebKit knows no dictionaries and offers none, so its page does not wait for that.
                let has = case.dictionary.as_ref().filter(|_| self.kind != Kind::Webkit);
                let dictionary = has.and(there.dictionary.as_ref()).map(|(number, _)| *number);
                json!({ "path": format!("/body/{}", self.number), "dictionary": dictionary })
            }
        };
        let mut said = self.browser.ask(&question)?;
        // A new browser, which it is after anything but an answer, has room for one again.
        if matches!(&said, Outcome::Broken(why) if why.contains(NOT_OFFERED)) {
            said = self.browser.ask(&question)?;
        }
        answer(said)
    }
}

impl Page {
    /// What the browser throws for a name of a format or a chunk (`given` in `page.js`), if it throws anything.
    pub fn given(&mut self, question: &serde_json::Value) -> Result<Option<String>> {
        #[derive(Deserialize)]
        struct Thrown {
            thrown: Option<String>,
        }
        let Thrown { thrown } = answer(self.browser.ask(&json!({ "given": question }))?)?;
        Ok(thrown)
    }
}

/// RFC 4648 §4.
pub fn base64(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let digits = |chunk: &[u8]| {
        let number =
            (0..3).fold(0, |number, i| number << 8 | usize::from(chunk.get(i).copied().unwrap_or(0)));
        let digit =
            |i: usize| if i <= chunk.len() { char::from(DIGITS[number >> (18 - 6 * i) & 63]) } else { '=' };
        (0..4).map(digit).collect::<String>()
    };
    bytes.chunks(3).map(digits).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR15: the examples of RFC 4648 §10.
    #[test]
    fn digits_are_those_of_base64() {
        assert_eq!(
            ["", "f", "fo", "foo", "foob"].map(|text| base64(text.as_bytes())),
            ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg=="]
        );
    }

    /// spec 062 FR16: what the page throws when the browser offers no dictionary is what is looked for here.
    #[test]
    fn a_browser_that_offers_nothing_is_started_again() {
        assert!(PAGE.contains(&format!("throw new Error(\"{NOT_OFFERED}\")")));
    }

    /// spec 062 FR16: a body is there under its number, and a dictionary is offered when the browser sends its hash.
    #[test]
    fn dictionaries_are_offered_by_their_hash() {
        let mut there = There::default();
        there.bodies.insert("7".to_string(), Response::new("text/plain", "abc"));
        let ask = |there: &There, path: &str, hash: Option<&str>| {
            let headers = hash.map(|hash| ("available-dictionary".to_string(), hash.to_string()));
            let request = Request {
                path: path.to_string(),
                headers: headers.into_iter().collect(),
                ..Request::default()
            };
            let Response { status, body, .. } = there.answer(&request);
            (status, String::from_utf8(body).unwrap())
        };
        assert_eq!(ask(&there, "/body/7", None), (200, "abc".to_string()));
        assert_eq!(ask(&there, "/body/8", None).0, 404);
        assert_eq!(ask(&there, "/dictionary/3", None).0, 404);
        there.dictionary = Some((3, b"abc".to_vec()));
        assert_eq!(ask(&there, "/dictionary/3", None), (200, "abc".to_string()));
        // The first example of FIPS 180-2, SHA-256 of "abc".
        let hash = ":ungWv48Bz+pBQUDeXa4iI7ADYaOWF3qctBD/YfIAFa0=:";
        assert_eq!(ask(&there, "/offered/3/0", Some(hash)).1, "true");
        assert_eq!(ask(&there, "/offered/3/0", None).1, "false");
    }
}
