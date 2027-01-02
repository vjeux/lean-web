//! `fonts/woff` and `fonts/woff2`: the W3C's own test suites for WOFF 1.0 and WOFF 2.0 (spec 064 FR9, FR12).
//!
//! Each suite is an index of its cases, and a file for each: one that the format allows or forbids, one that a browser shows, with its metadata or without, or a font
//! that a tool turns into a file or refuses. The Lean program unpacks a file, or packs a font and unpacks it again. The cases of `tests/profiles/woff/` and
//! `tests/profiles/woff2/` are here too: files of which the suites, or the browsers' decoder, say something else than the text (spec 004 FR20).

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use conformance::{Case, Cause, GIVEN, Given, Inputs, Suite, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::rows::OURS;

/// A suite by its name, what its files are pinned as, and its parts: their directories, the request for a file, and the kinds of files.
pub struct Woff {
    name: &'static str,
    input: &'static str,
    parts: &'static [(&'static str, &'static str, &'static [&'static str])],
    version: u32,
}

pub const ONE: Woff = Woff {
    name: "woff",
    input: "woff-tests",
    parts: &[
        ("woff1/tests/Format", "unpacked", &["woff"]),
        ("woff1/tests/UserAgent", "unpacked", &["woff"]),
        ("woff1/tests/AuthoringTool", "packed", &["otf", "ttf"]),
    ],
    version: 1,
};
pub const TWO: Woff = Woff {
    name: "woff2",
    input: "woff2-tests",
    parts: &[
        ("Format", "unpacked", &["woff2"]),
        ("Decoder", "unpacked", &["woff2"]),
        ("AuthoringTool", "packed", &["otf", "ttf", "ttc"]),
    ],
    version: 2,
};

/// Where our own cases are, from the root of the checkout.
const PROFILES: &str = "tests/profiles";
/// The profiles that take any bytes behind a block, and the one of the suites themselves, of which the library has none.
const BROWSERS: [&str; 3] = ["chromium", "firefox", "webkit"];
const SUITES: &str = "w3c-suite";

/// The index of a part, below its directory.
const INDEX: &str = "Tests/xhtml1/testcaseindex.xht";

/// What the index says of a file.
#[derive(Debug, PartialEq, Serialize, Deserialize)]
enum Expected {
    /// Whether the format allows it, metadata and all.
    Valid(bool),
    /// Whether a browser shows the font, and what it can show of the metadata: `Display`, `None` or `Reject`.
    Shown(bool, String),
    /// Whether a tool turns the font into a file.
    Packed(bool),
    /// A file whose font the index says nothing else about than that it has to be a good one.
    Unpacked,
}

/// What the Lean program answers.
#[derive(Debug, Deserialize)]
struct Answer {
    fault: Option<String>,
    /// `ok`, or why the font that came out cannot be read.
    tables: Option<String>,
    /// `none`, `refused`, or what it says.
    metadata: Option<Value>,
}

impl Suite for Woff {
    fn name(&self) -> &str {
        self.name
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = self.read(inputs.directory(self.input)?)?.0;
        let own = inputs.own().join("../../..").join(PROFILES).join(self.name);
        let found = std::fs::read_dir(&own).with_context(|| format!("reading {}", own.display()))?;
        let mut paths = found.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
        paths.retain(|path| path.extension().is_some_and(|end| end == GIVEN));
        paths.sort();
        for path in paths {
            let name = path.file_stem().unwrap_or_default().to_string_lossy().to_string();
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
            all.extend(self.of_given(&name, &given).with_context(|| name)?);
        }
        Ok(all)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let found = self.read(inputs.directory(self.input)?)?.1;
        Ok(found.into_iter().map(|(id, why)| (id, Cause::left_out(why, None))).collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let read = Answer::deserialize(answer).context("no answer about a file");
        match read.and_then(|answer| Ok(judged(&Expected::deserialize(&case.expected)?, &answer))) {
            Ok(None) => Verdict::pass(),
            Ok(Some(why)) => Verdict::fail(why),
            Err(why) => Verdict::fail(format!("{why:#}")),
        }
    }
}

/// What is wrong with an answer.
fn judged(expected: &Expected, answer: &Answer) -> Option<String> {
    let refused = answer.fault.as_ref().map(|fault| format!("the file is refused: {fault}"));
    let broken = answer
        .tables
        .as_ref()
        .filter(|tables| *tables != "ok")
        .map(|why| format!("a font that cannot be read: {why}"));
    let is_good = refused.is_none() && broken.is_none();
    let said = match &answer.metadata {
        Some(Value::String(word)) if word == "none" => "None",
        Some(Value::String(_)) => "Reject",
        _ => "Display",
    };
    match expected {
        // Metadata that does not count leaves the font as it is, and makes the file one that nobody should write.
        Expected::Valid(true) if is_good && said == "Reject" => Some("the metadata is refused".to_string()),
        Expected::Valid(true) | Expected::Packed(true) | Expected::Unpacked => refused.or(broken),
        Expected::Valid(false) => (is_good && said == "Display").then(|| "the file is taken".to_string()),
        Expected::Packed(false) => refused.is_none().then(|| "the font is taken".to_string()),
        Expected::Shown(false, _) => is_good.then(|| "the file is taken".to_string()),
        Expected::Shown(true, metadata) => refused.or(broken).or_else(|| {
            let is_right = if metadata == "Reject" { said != "Display" } else { said == metadata };
            (!is_right).then(|| format!("the metadata is `{said}`, and has to be `{metadata}`"))
        }),
    }
}

/// What a case of our own says of a file: `font, metadata`, `font, no metadata` or `refused`.
fn said_of(lines: &[String]) -> Result<Expected> {
    Ok(match lines {
        [line] if line == "font, metadata" => Expected::Shown(true, "Display".to_string()),
        [line] if line == "font, no metadata" => Expected::Shown(true, "None".to_string()),
        [line] if line == "refused" => Expected::Shown(false, "Reject".to_string()),
        _ => bail!("{lines:?} is nothing that a file can give"),
    })
}

/// The cases of all parts, and what is none with why.
type Found = (Vec<Case>, Vec<(String, String)>);

impl Woff {
    /// A case of our own, once for the text and once for the browsers where they do otherwise.
    fn of_given(&self, name: &str, given: &Given) -> Result<Vec<Case>> {
        let (kind, bytes) = given.input.split_once(' ').context("no kind of file")?;
        ensure!(kind == self.name, "a file of {kind} among those of {}", self.name);
        let mut all = Vec::new();
        for (profile, lines) in &given.gives {
            let any = BROWSERS.contains(&profile.as_str());
            ensure!(any || profile == "standard" || profile == SUITES, "nobody is called {profile}");
            if profile == SUITES {
                said_of(lines)?;
                continue;
            }
            let slice = if profile == "standard" { OURS } else { "profiles" };
            all.push(Case {
                id: format!("{slice}/{name}/{profile}"),
                request: json!({ "unpacked": self.version, "file": bytes, "languages": ["en"], "anyPadding": any }),
                expected: serde_json::to_value(said_of(lines)?)?,
            });
        }
        Ok(all)
    }

    fn read(&self, root: &Path) -> Result<Found> {
        let (mut cases, mut left_out) = (Vec::new(), Vec::new());
        for (directory, asks, ends) in self.parts {
            let path = root.join(directory).join(INDEX);
            let index =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let part = directory.rsplit('/').next().unwrap_or(directory);
            let found = expected_of(&index).with_context(|| format!("in {}", path.display()))?;
            ensure!(!found.is_empty(), "no case in {}", path.display());
            for (id, expected) in found {
                let at = path.parent().unwrap_or(root);
                let files = [at.to_path_buf(), at.join("resources")];
                let names: Vec<String> = ends.iter().map(|end| format!("{id}.{end}")).collect();
                let file = files
                    .iter()
                    .flat_map(|at| names.iter().map(move |name| at.join(name)))
                    .find(|file| file.exists());
                let id = format!("{part}/{id}");
                let Some(file) = file else {
                    let why = "it has no font of its own: it asks what other documents see of one, which waits for CSS Fonts";
                    left_out.push((id, why.to_string()));
                    continue;
                };
                let request =
                    json!({ *asks: self.version, "of": file.to_string_lossy(), "languages": ["en"] });
                cases.push(Case { id, request, expected: serde_json::to_value(expected)? });
            }
        }
        Ok((cases, left_out))
    }
}

/// The cases of an index by their names, with what it says of each.
fn expected_of(index: &str) -> Result<Vec<(String, Expected)>> {
    index
        .split("class=\"testCase\" id=\"")
        .skip(1)
        .map(|part| {
            let id = part.split('"').next().unwrap_or_default().to_string();
            let words = words(part);
            let says = |key: &str| {
                let at = words.find(key)?;
                words[at + key.len()..].split_whitespace().next().map(str::to_string)
            };
            let yes = |word: &str| match word {
                "Yes" | "Display" => Ok(true),
                "No" | "Reject" => Ok(false),
                _ => Err(anyhow::anyhow!("{id}: neither yes nor no: `{word}`")),
            };
            let expected = if let Some(word) = says("Valid:") {
                Expected::Valid(yes(&word)?)
            } else if let Some(word) = says("SFNT Expectation:") {
                let metadata = says("Metadata Expectation:")
                    .with_context(|| format!("{id}: nothing of its metadata"))?;
                Expected::Shown(yes(&word)?, metadata)
            } else if let Some(word) = says("Should Convert to WOFF:") {
                Expected::Packed(yes(&word)?)
            } else {
                ensure!(words.contains("Round-Trip Test:"), "{id}: the index says nothing of it");
                Expected::Unpacked
            };
            Ok((id, expected))
        })
        .collect()
}

/// The words of a page, without its marks.
fn words(page: &str) -> String {
    let mut out = String::new();
    let mut is_mark = false;
    for c in page.chars() {
        match c {
            '<' => {
                is_mark = true;
                out.push(' ');
            }
            '>' => is_mark = false,
            c if !is_mark => out.push(c),
            _ => {}
        }
    }
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR12: what the index of a suite says of its files, in each of the four forms.
    #[test]
    fn expectations_of_the_indexes() {
        let one = |id: &str, says: &str| {
            format!("<div class=\"testCase\" id=\"{id}\"><h3>{id}</h3><p>{says}</p></div>")
        };
        let index = [
            one("a", "Valid: <span id=\"a-validity\">Yes</span>"),
            one("b", "SFNT Expectation: Display (<a href=\"#\">x</a>)</p><p>Metadata Expectation: Reject"),
            one("c", "Should Convert to WOFF: <span>No</span>"),
            one("d", "Round-Trip Test: <span>Yes</span>"),
        ];
        let found = expected_of(&index.concat()).unwrap();
        let shown = Expected::Shown(true, "Reject".to_string());
        let wanted = [Expected::Valid(true), shown, Expected::Packed(false), Expected::Unpacked];
        assert_eq!(found.iter().map(|(id, _)| id.as_str()).collect::<Vec<_>>(), ["a", "b", "c", "d"]);
        assert!(found.iter().map(|(_, expected)| expected).eq(wanted.iter()));
        assert!(expected_of(&one("e", "Something else")).is_err());
        assert!(expected_of(&one("f", "Valid: Perhaps")).is_err());
    }

    /// spec 064 FR9: an answer is wrong when a good file is refused, a bad one taken, or metadata shown that does not count.
    #[test]
    fn answers_that_are_wrong() {
        let answer = |fault: Option<&str>, tables: Option<&str>, metadata: Value| Answer {
            fault: fault.map(str::to_string),
            tables: tables.map(str::to_string),
            metadata: Some(metadata),
        };
        let good = || answer(None, Some("ok"), json!({ "vendor": "x" }));
        let without = || answer(None, Some("ok"), json!("none"));
        let bad_metadata = || answer(None, Some("ok"), json!("refused"));
        let refused = || answer(Some("why"), None, Value::Null);
        let broken = || answer(None, Some("why"), json!("none"));
        let shown = |metadata: &str| Expected::Shown(true, metadata.to_string());
        for (expected, right, wrong) in [
            (Expected::Valid(true), vec![good(), without()], vec![refused(), broken(), bad_metadata()]),
            (Expected::Valid(false), vec![refused(), broken(), bad_metadata(), without()], vec![good()]),
            (shown("Display"), vec![good()], vec![refused(), broken(), bad_metadata(), without()]),
            (shown("None"), vec![without()], vec![good(), bad_metadata(), refused()]),
            (shown("Reject"), vec![bad_metadata(), without()], vec![good(), refused()]),
            (
                Expected::Shown(false, "Reject".to_string()),
                vec![refused(), broken()],
                vec![good(), without()],
            ),
            (Expected::Packed(true), vec![good()], vec![refused()]),
            (Expected::Packed(false), vec![refused()], vec![good()]),
            (Expected::Unpacked, vec![good(), without()], vec![refused(), broken()]),
        ] {
            assert!(right.iter().all(|answer| judged(&expected, answer).is_none()), "{expected:?}");
            assert!(wrong.iter().all(|answer| judged(&expected, answer).is_some()), "{expected:?}");
        }
    }
}
