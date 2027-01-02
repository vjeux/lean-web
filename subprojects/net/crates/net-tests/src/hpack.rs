//! The cases of HPACK that the HTTP/2 community of Japan collects (http2jp/hpack-test-case): 32 stories, each the heads of the requests or the responses of one connection, as six programs of others have written them in
//! fourteen ways, and as the fields that they are. A story is one case, since its blocks share a table.
//!
//! - `decode/<encoder>/<story>`: the decoder here has to read each block as the fields beside it.
//! - `encode/<how>/<story>`: the encoder here writes the fields of the story, and the decoder here reads them again. That says less, for both are ours: what others make of our encoder is asked in `differential net/http2`.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

/// The input, and its directory with the fields alone.
const INPUT: &str = "hpack-test-case";
const RAW: &str = "raw-data";

/// How large a table is when nobody says it (RFC 9113, 6.5.2).
const SIZE: u64 = 4_096;

/// How our encoder writes a field: what it does to the table, and whether strings are in the code of HPACK.
const WAYS: [(&str, bool); 6] = [
    ("incremental", true),
    ("incremental", false),
    ("without", true),
    ("without", false),
    ("never", true),
    ("never", false),
];

#[derive(Deserialize)]
struct Story {
    cases: Vec<Block>,
}

/// One block of a story: its bytes, which the fields alone don't have, and how large the table may be from here on, where that has changed.
#[derive(Deserialize)]
struct Block {
    wire: Option<String>,
    header_table_size: Option<u64>,
    headers: Vec<serde_json::Map<String, Value>>,
}

impl Block {
    /// The fields in their order, each `[<name>, <value>]`. Each is an object with one name.
    fn fields(&self) -> Result<Vec<Value>> {
        let field = |own: &serde_json::Map<String, Value>| {
            ensure!(own.len() == 1, "a field has {} names", own.len());
            Ok(own.iter().map(|(name, value)| json!([name, value])).next())
        };
        self.headers.iter().filter_map(|own| field(own).transpose()).collect()
    }
}

fn read(path: &Path) -> Result<Story> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))
}

/// What is in a directory, by the names.
fn entries(directory: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut all: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    all.sort();
    Ok(all)
}

fn name(path: &Path) -> Result<&str> {
    path.file_stem().and_then(|name| name.to_str()).context("a file has a name")
}

/// The stories of a directory, each with its name.
fn stories(directory: &Path) -> Result<Vec<(String, Story)>> {
    let is_story = |path: &PathBuf| path.extension().is_some_and(|ending| ending == "json");
    let all = entries(directory)?.into_iter().filter(is_story);
    all.map(|path| Ok((name(&path)?.to_string(), read(&path)?))).collect()
}

/// What the decoder is asked for a story, and what it has to say.
fn decoding(story: &Story) -> Result<(Value, Value)> {
    let mut size = SIZE;
    let mut sizes = Vec::new();
    for block in &story.cases {
        size = block.header_table_size.unwrap_or(size);
        sizes.push(size);
    }
    let blocks: Option<Vec<&String>> = story.cases.iter().map(|block| block.wire.as_ref()).collect();
    let fields: Vec<Vec<Value>> = story.cases.iter().map(Block::fields).collect::<Result<_>>()?;
    let blocks = blocks.context("a block has no bytes")?;
    Ok((json!({ "ask": "hpack", "blocks": blocks, "sizes": sizes }), json!(fields)))
}

/// Whether these are the blocks' fields, and else what is not.
fn judged(answer: &Value, expected: &Value) -> Verdict {
    let (Some(ours), Some(theirs)) = (answer.as_array(), expected.as_array()) else {
        return Verdict::fail("no list of blocks");
    };
    if let Some(wrong) = ours.iter().find_map(|block| block.get("wrong")) {
        return Verdict::fail(format!("refuses a block: {wrong}"));
    }
    if ours.len() != theirs.len() {
        return Verdict::fail("another number of blocks");
    }
    match ours.iter().zip(theirs).all(|(ours, theirs)| ours["fields"] == *theirs) {
        true => Verdict::pass(),
        false => Verdict::fail("reads other fields"),
    }
}

pub struct Hpack;

impl Suite for Hpack {
    fn name(&self) -> &str {
        "hpack"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let directory = inputs.directory(INPUT)?;
        let mut cases = Vec::new();
        for encoder in entries(directory)?.iter().filter(|path| path.is_dir()) {
            let encoder_name = name(encoder)?;
            for (story, own) in stories(encoder)? {
                if encoder_name == RAW {
                    let fields: Vec<Vec<Value>> =
                        own.cases.iter().map(Block::fields).collect::<Result<_>>()?;
                    for (indexing, huffman) in WAYS {
                        let code = if huffman { "-huffman" } else { "" };
                        let request = json!({
                            "ask": "hpackEncode", "blocks": fields, "indexing": indexing, "huffman": huffman,
                            "sensitive": [],
                        });
                        let id = format!("encode/{indexing}{code}/{story}");
                        cases.push(Case { id, request, expected: json!(fields) });
                    }
                    continue;
                }
                let (request, expected) =
                    decoding(&own).with_context(|| format!("{encoder_name}/{story}"))?;
                cases.push(Case { id: format!("decode/{encoder_name}/{story}"), request, expected });
            }
        }
        Ok(cases)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let answer = program.ask(&case.request)?;
        if case.request["ask"] == "hpack" {
            return Ok(judged(&answer, &case.expected));
        }
        let is_block = |block: &Value| block.is_string();
        if !answer.as_array().is_some_and(|all| all.iter().all(is_block)) {
            return Ok(Verdict::fail("writes no block"));
        }
        let back = program.ask(&json!({ "ask": "hpack", "blocks": answer }))?;
        Ok(judged(&back, &case.expected))
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR8, FR21, spec 004 FR6: a story is asked with the size that the table has at each block, which stays until another one is said; and another field, another order, a block too few and one that is refused are wrong.
    #[test]
    fn stories_of_hpack() {
        let story: Story = serde_json::from_value(json!({ "cases": [
            { "seqno": 0, "wire": "82", "headers": [{ ":method": "GET" }] },
            { "seqno": 1, "wire": "3f", "header_table_size": 1365, "headers": [{ "a": "1" }, { "a": "2" }] },
            { "seqno": 2, "wire": "84", "headers": [] },
        ] }))
        .unwrap();
        let (request, expected) = decoding(&story).unwrap();
        assert_eq!(request["sizes"], json!([4096, 1365, 1365]));
        assert_eq!(request["blocks"], json!(["82", "3f", "84"]));
        assert_eq!(expected, json!([[[":method", "GET"]], [["a", "1"], ["a", "2"]], []]));
        let said = |second: Value| json!([{ "fields": [[":method", "GET"]] }, second, { "fields": [] }]);
        let right = said(json!({ "fields": [["a", "1"], ["a", "2"]] }));
        assert_eq!(judged(&right, &expected), Verdict::pass());
        for wrong in [
            said(json!({ "fields": [["a", "2"], ["a", "1"]] })),
            said(json!({ "fields": [["a", "1"], ["a", "3"]] })),
            said(json!({ "fields": [["a", "1"]] })),
            said(json!({ "wrong": "index" })),
            json!([{ "fields": [[":method", "GET"]] }]),
            json!("nothing"),
        ] {
            assert_ne!(judged(&wrong, &expected), Verdict::pass(), "{wrong}");
        }
        let two = json!({ "cases": [{ "headers": [{ "a": "1", "b": "2" }] }] });
        let two: Story = serde_json::from_value(two).unwrap();
        assert!(two.cases[0].fields().is_err() && decoding(&two).is_err());
    }
}
