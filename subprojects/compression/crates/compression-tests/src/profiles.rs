//! The cases of `tests/profiles/` that are about these formats (spec 004 FR20, spec 062 FR13): inputs for which not all decoders do the same, or
//! not what the text says, with what each profile gives.
//!
//! An input is a line with a format, a stream, and a dictionary if there is one: `zstd 28b5… with 3132…`; one of Brotli with shared dictionaries, each
//! bytes or a stream of RFC 9841 §5: `brotli-shared 82… with raw 6162, stream 9100…`; the body of a response with its content codings, as its header has them
//! but without spaces: `body gzip,br 0b02…`, `body gzip 1f8b… as application/gzip` with its media type, and `body dcb ff44… with 6162` with a dictionary; a file in the framing format of RFC 9841 §8: `brotli-file 910a…`; or the
//! images of a GIF, each with its minimum code size, how many values it has, and its codes: `gif 2 3 4c2a05, 2 2 8c05`. A profile gives a line, or one for each image or
//! resource of a file. A stream is `done` with its output, or an `error`, whose name only the text's own profile has, because implementations have other ones. An image has its
//! values, up to an error, and nobody sees the rest.
//!
//! What gives an answer does not judge: `answers` has what the library says and what the implementation does, each where there is one. The
//! suites `compression/vectors` and `compression/shared` hold both to the files, and each comparison with a browser that one, until `cargo xtask profiles` does.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, GIVEN, Given, Program, Verdict, Worker};
use serde_json::{Value, json};

use crate::case::{self, Decoded, Format, Hex, SHOWN, WINDOW, answer, crc32, read_hex};
use crate::containers;
use crate::driver::{self, Driver};
use crate::node::{self, LIMITS, Node};
use crate::page::{self, Page};
use crate::pages;
use crate::shared::{self, Dictionary};

/// What the names of these cases in the suite begin with.
pub const CASES: &str = "profiles/";

/// The folders of `tests/profiles/` that are about these formats, by the names of their texts in `external.toml`: those of the suite `vectors`, and those
/// of `shared`.
pub const TEXTS: [&str; 7] = ["gif89a", "rfc1951", "rfc7932", "rfc8878", "rfc9110", "rfc9659", "rfc9842"];
pub const OF_SHARED: [&str; 1] = ["rfc9841"];

/// The profile that does what the text says.
const STANDARD: &str = "standard";
/// Brotli's reference decoder, which takes more dictionaries than Node gives it.
const BROTLI: &str = "brotli";
/// mbrotli, the only program that reads the framing format.
const MBROTLI: &str = "mbrotli";
/// Node, whose decoders get their input in pieces; and Zstandard's when all of a frame is there at the first call, which has fewer checks.
const NODE: &str = "node";
const NODE_AT_ONCE: &str = "node-at-once";
/// The browsers, which have rules of their own for the body of a response.
const BROWSERS: [&str; 3] = ["chromium", "firefox", "webkit"];

/// What a case is about.
enum Input {
    Stream(case::Case),
    Shared(shared::Case),
    File(Hex),
    Body(page::Case),
    Images(Vec<Image>),
}

struct Image {
    size: u64,
    area: usize,
    codes: Hex,
}

impl Input {
    fn read(line: &str) -> Result<Input> {
        let (format, rest) = line.split_once(' ').with_context(|| format!("`{line}` has no input"))?;
        if format == "gif" {
            return Ok(Input::Images(rest.split(", ").map(Image::read).collect::<Result<_>>()?));
        }
        if format == "brotli-file" {
            return Ok(Input::File(Hex(read_hex(rest)?)));
        }
        if format == "body" {
            let (codings, rest) = rest.split_once(' ').unwrap_or((rest, ""));
            let (rest, media_type) = match rest.split_once(" as ") {
                Some((rest, media_type)) => (rest, Some(media_type.to_string())),
                None => (rest, None),
            };
            let (data, dictionary) = match rest.split_once(" with ") {
                Some((data, dictionary)) => (data, Some(Hex(read_hex(dictionary)?))),
                None => (rest, None),
            };
            let codings = codings.split(',').map(str::to_string).collect();
            return Ok(Input::Body(page::Case {
                codings,
                media_type,
                dictionary,
                data: Hex(read_hex(data)?),
                ..page::Case::default()
            }));
        }
        if format == "brotli-shared" {
            let (data, dictionaries) = rest.split_once(" with ").context("no dictionaries")?;
            let dictionary = |one: &str| -> Result<Dictionary> {
                let (kind, data) =
                    one.split_once(' ').with_context(|| format!("`{one}` is no dictionary"))?;
                ensure!(["raw", "stream"].contains(&kind), "no kind of dictionary is called `{kind}`");
                Ok(Dictionary { serialized: kind == "stream", data: Hex(read_hex(data)?) })
            };
            let dictionaries = dictionaries.split(", ").map(dictionary).collect::<Result<_>>()?;
            return Ok(Input::Shared(shared::Case {
                dictionaries,
                large: false,
                data: Hex(read_hex(data)?),
            }));
        }
        let format: Format =
            serde_json::from_value(json!(format)).with_context(|| format!("no format `{format}`"))?;
        let (data, dictionary) = match rest.split_once(" with ") {
            Some((data, dictionary)) => (data, Some(Hex(read_hex(dictionary)?))),
            None => (rest, None),
        };
        Ok(Input::Stream(case::Case { format, data: Hex(read_hex(data)?), dictionary }))
    }

    /// What the library is asked for a profile, if it has it.
    fn request(&self, profile: &str) -> Option<Value> {
        match self {
            Input::Stream(stream) => {
                // A browser decodes a stream of Zstandard as the body that has it (`of_page`), and is asked so.
                if stream.format.is_zstd() && BROWSERS.contains(&profile) {
                    let body = Input::Stream(stream.clone()).body().map(Input::Body);
                    return if profile == "webkit" { None } else { body?.request(profile) };
                }
                let (rules, window) = match profile {
                    STANDARD => ("standard", None),
                    // The window is looked at only in a frame that comes in pieces.
                    NODE_AT_ONCE if stream.format.is_zstd() => ("reference", None),
                    NODE => ("reference", stream.format.is_zstd().then_some(WINDOW)),
                    _ if BROWSERS.contains(&profile) => ("reference", None),
                    _ => return None,
                };
                let mut request = json!(stream);
                request["rules"] = json!(rules);
                request["show"] = json!(SHOWN);
                if profile == NODE_AT_ONCE {
                    request["atOnce"] = json!(true);
                }
                if let Some(window) = window {
                    request["window"] = json!(window);
                }
                Some(request)
            }
            Input::Shared(stream) => {
                let rules = match profile {
                    STANDARD => "standard",
                    BROTLI => "reference",
                    _ => return None,
                };
                let mut request = json!(stream);
                request["format"] = json!("brotli-shared");
                request["rules"] = json!(rules);
                request["show"] = json!(SHOWN);
                Some(request)
            }
            Input::File(data) if profile == STANDARD => {
                let mut request = containers::request(&[], data);
                request["rules"] = json!(STANDARD);
                Some(request)
            }
            // Nothing here does as mbrotli.
            Input::File(_) => None,
            Input::Body(body) => {
                if profile != STANDARD && !BROWSERS.contains(&profile) {
                    return None;
                }
                let mut request = pages::request(body, profile, pages::Comes::Whole);
                request["show"] = json!(SHOWN);
                Some(request)
            }
            Input::Images(images) => {
                let rules = match profile {
                    "chromium" => "wuffs",
                    STANDARD | "firefox" | "webkit" => profile,
                    _ => return None,
                };
                let of =
                    |image: &Image| json!({ "size": image.size, "area": image.area, "data": image.codes });
                let images: Vec<Value> = images.iter().map(of).collect();
                Some(json!({ "format": "gif", "images": images, "rules": rules }))
            }
        }
    }

    /// What a page can be given that shows the same: a body as it is, a raw stream of DEFLATE in `DecompressionStream("deflate-raw")`, which every browser has
    /// and no content coding is, and another stream as the body of the coding that has it.
    fn body(self) -> Option<page::Case> {
        match self {
            Input::Body(body) => Some(body),
            Input::Stream(case::Case { format: Format::Deflate, data, dictionary: None }) => {
                Some(page::Case { format: Some("deflate-raw".to_string()), data, ..page::Case::default() })
            }
            Input::Stream(case::Case { format, data, dictionary: None }) => {
                let coding = match format {
                    Format::Brotli => "br",
                    Format::Deflate | Format::Zlib => "deflate",
                    Format::Gzip => "gzip",
                    Format::Zstd | Format::ZstdFile => "zstd",
                    Format::BrotliLarge => return None,
                };
                Some(page::Case { codings: vec![coding.to_string()], data, ..page::Case::default() })
            }
            _ => None,
        }
    }

    /// What the implementation of a profile gives, if it is one that runs here.
    fn of(&self, programs: &mut Programs, profile: &str) -> Result<Option<Vec<String>>> {
        let said = match (self, profile, programs) {
            (Input::File(data), MBROTLI, Programs { mbrotli: Some(program), .. }) => {
                return Ok(Some(containers::ask(program, &[], data)?.lines(false)));
            }
            (Input::Stream(stream), NODE | NODE_AT_ONCE, Programs { node: Some(node), .. }) => {
                node.shown(stream, profile == NODE_AT_ONCE)?
            }
            (Input::Shared(stream), BROTLI, Programs { brotli: Some(brotli), .. }) => {
                match stream.asked(brotli)? {
                    Some(decoded) => decoded,
                    None => return Ok(Some(vec!["error".to_string()])),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(vec![line(profile, &said)]))
    }
}

/// Hold a browser to what the cases say of its profile: a body as it is, and a stream as the coding that has it, if there is one. An output that is too long to be
/// shown is compared by its size and its CRC-32, as everywhere. Gives how many cases there are.
pub fn held(browser: &str, page: &mut Page) -> Result<usize> {
    let own = Path::new("tests/profiles");
    let mut held = 0;
    for text in TEXTS {
        for path in files(&own.join(text))? {
            let shown = path.display().to_string();
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| shown.clone())?;
            let Some(gives) = given.gives.get(browser) else { continue };
            let Some(body) = Input::read(&given.input).with_context(|| shown.clone())?.body() else {
                continue;
            };
            let seen = page.ask(&body).with_context(|| format!("asking about {shown}"))?;
            let output = gives
                .first()
                .and_then(|line| if line == "done" { Some("") } else { line.strip_prefix("done ") });
            let is_so = match output {
                None => seen.ended == "error",
                Some(output) => match read_hex(output) {
                    Ok(bytes) => {
                        (seen.size, seen.crc32) == (bytes.len(), crc32(&bytes)) && seen.ended == "done"
                    }
                    Err(_) => format!("{} bytes, CRC-32 {:08x}", seen.size, seen.crc32) == output,
                },
            };
            ensure!(is_so, "{shown}: it gives {seen:?}, and not {gives:?}");
            held += 1;
        }
    }
    ensure!(held > 0, "no case in {} is about {browser}", own.display());
    Ok(held)
}

/// The cases of a folder, in the order of their names.
fn files(folder: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))?;
    let mut files: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    files.sort();
    Ok(files)
}

/// The implementations that some profiles are about.
#[derive(Default)]
pub struct Programs {
    pub node: Option<Node>,
    pub brotli: Option<Driver>,
    pub mbrotli: Option<Driver>,
}

impl Image {
    fn read(text: &str) -> Result<Image> {
        let parts: Vec<&str> = text.split(' ').collect();
        let [size, area, codes] = parts[..] else { anyhow::bail!("`{text}` is no image") };
        Ok(Image { size: size.parse()?, area: area.parse()?, codes: Hex(read_hex(codes)?) })
    }
}

/// What a decoder gives for a stream. An output that is too long to be shown has its size and its CRC-32.
fn line(profile: &str, decoded: &Decoded) -> String {
    match (decoded.ended.as_str(), &decoded.output) {
        // An empty output is `done` alone, which no line has a space after.
        ("done", Some(Hex(bytes))) if bytes.is_empty() => "done".to_string(),
        ("done", Some(Hex(bytes))) => {
            format!("done {}", bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>())
        }
        ("done", None) => format!("done {} bytes, CRC-32 {:08x}", decoded.size, decoded.crc32),
        // An implementation that wants more of a body which has come whole fails it, and the page sees an error.
        ("needsInput", _) if profile == STANDARD || !BROWSERS.contains(&profile) => "needs input".to_string(),
        (ended, _) if profile == STANDARD => ended.to_string(),
        _ => "error".to_string(),
    }
}

/// What the library gives, a line for a stream and one for each image.
fn lines(profile: &str, answer: &Value) -> Result<Vec<String>> {
    if answer.get("used").is_none() && answer.get("images").is_none() {
        let file: containers::File = serde_json::from_value(answer.clone())?;
        return Ok(file.lines(profile == STANDARD));
    }
    let Some(images) = answer.get("images").and_then(Value::as_array) else {
        return Ok(vec![line(profile, &serde_json::from_value(answer.clone())?)]);
    };
    let of = |image: &Value| -> Result<String> {
        let digits = image["output"].as_str().context("an image has no values")?;
        let mut said: Vec<String> = read_hex(digits)?.iter().map(u8::to_string).collect();
        let ended = image["ended"].as_str().context("an image has no end")?;
        if profile == STANDARD && ended.starts_with("error.") {
            said.push(ended.to_string());
        } else if said.is_empty() {
            said.push("nothing".to_string());
        }
        Ok(said.join(" "))
    };
    images.iter().map(of).collect()
}

/// The cases of a suite about some of the texts, a run for each profile that the library has. What the implementation of a profile gives has to be what
/// the file says.
pub fn cases(own: &Path, texts: &[&str], programs: &mut Programs) -> Result<Vec<Case>> {
    let profiles = own.join("../../../tests/profiles");
    let mut cases = Vec::new();
    for text in texts {
        let folder = profiles.join(text);
        let entries = std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))?;
        for entry in entries {
            let path = entry?.path();
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
            let id = format!("{CASES}{text}/{name}");
            cases.extend(cases_of(&id, &path, programs).with_context(|| id.clone())?);
        }
    }
    ensure!(!cases.is_empty(), "no case in {}", profiles.display());
    cases.sort_by(|one: &Case, other| one.id.cmp(&other.id));
    Ok(cases)
}

fn cases_of(id: &str, path: &Path, programs: &mut Programs) -> Result<Vec<Case>> {
    let given = Given::read(&std::fs::read_to_string(path)?)?;
    let input = Input::read(&given.input)?;
    let mut cases = Vec::new();
    for (profile, gives) in &given.gives {
        if let Some(theirs) = input.of(programs, profile)? {
            ensure!(theirs == *gives, "{profile} gives {theirs:?}, and not {gives:?}");
        }
        let is_not_yet = given.not_yet.contains(profile);
        match input.request(profile) {
            Some(request) => cases.push(Case {
                id: format!("{id}/{profile}"),
                request,
                expected: json!({ "profile": profile, "gives": gives, "notYet": is_not_yet }),
            }),
            // mbrotli stands beside the text here, and nothing has its rules.
            None => ensure!(
                is_not_yet || profile == MBROTLI,
                "the library has no profile `{profile}` for this, and it does not say so"
            ),
        }
    }
    Ok(cases)
}

/// Whether the library gives what the file says of a profile, or something else where it says `not yet`.
pub fn judge(case: &Case, answer: &Value) -> Verdict {
    let profile = case.expected["profile"].as_str().unwrap_or_default();
    let ours = match lines(profile, answer) {
        Ok(ours) => ours,
        Err(why) => return Verdict::fail(format!("no answer: {why}")),
    };
    match (json!(ours) == case.expected["gives"], case.expected["notYet"] == true) {
        (true, false) | (false, true) => Verdict::pass(),
        (true, true) => Verdict::fail("does so by now, and the file says `not yet`"),
        (false, false) => Verdict::fail(format!("gives {}", ours.join(", "))),
    }
}

/// `profiles --runner <program> [--input node=<directory>] [--input brotli-source=<directory>] [--input mbrotli=<directory>] <file>…`: a line of JSON for each case and profile, with
/// what the library gives and what the implementation does. One of the two is missing where there is none.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match run(arguments) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(mut arguments: impl Iterator<Item = String>) -> Result<()> {
    let (mut runner, mut inputs, mut files) = (PathBuf::new(), BTreeMap::new(), Vec::<PathBuf>::new());
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--runner" => runner = arguments.next().context("--runner has no value")?.into(),
            "--input" => {
                let value = arguments.next().context("--input has no value")?;
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                inputs.insert(name.to_string(), PathBuf::from(directory));
            }
            _ => files.push(argument.into()),
        }
    }
    let mut lean = Worker::new(Program { path: runner, args: Vec::new() }, LIMITS);
    let mut programs = Programs {
        node: inputs
            .get("node")
            .map(|input| Ok::<_, anyhow::Error>(Node::new(node::program(input)?, LIMITS)))
            .transpose()?,
        brotli: inputs
            .get("brotli-source")
            .map(|input| driver::BROTLI.build(input).map(Driver::new))
            .transpose()?,
        mbrotli: inputs.get("mbrotli").map(|input| driver::mbrotli(input).map(Driver::new)).transpose()?,
    };
    for path in files {
        let part = |path: Option<&Path>| -> Result<String> {
            let name = path.and_then(Path::file_stem).and_then(|name| name.to_str());
            Ok(name
                .with_context(|| {
                    format!("{} is in no folder of a text", path.map_or(Path::new(""), |p| p).display())
                })?
                .to_string())
        };
        let name = format!("{}/{}", part(path.parent())?, part(Some(&path))?);
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let given = Given::read(&text).with_context(|| name.clone())?;
        let input = Input::read(&given.input).with_context(|| name.clone())?;
        for profile in given.gives.keys() {
            let mut said = json!({ "case": name, "profile": profile });
            if let Some(request) = input.request(profile) {
                let ours: Value = answer(lean.ask(&request)?)?;
                said["ours"] = json!(lines(profile, &ours)?);
            }
            if let Some(theirs) = input.of(&mut programs, profile)? {
                said["theirs"] = json!(theirs);
            }
            println!("{said}");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR13, spec 004 FR20: an input is a stream, with a dictionary or without one, or the images of a GIF; what a profile gives is a line
    /// for the stream or for each image; and an implementation has no names for its errors.
    #[test]
    fn cases_say_what_a_profile_gives() {
        let stream = Input::read("zstd 28b5 with 3132").unwrap();
        let request = stream.request(NODE).unwrap();
        assert_eq!((&request["dictionary"], &request["window"]), (&json!("3132"), &json!(WINDOW)));
        assert!(stream.request("webkit").is_none() && stream.request("chromium").is_none());
        let request = stream.request(NODE_AT_ONCE).unwrap();
        assert_eq!((&request["window"], &request["atOnce"]), (&Value::Null, &json!(true)));
        let request = Input::read("zstd 28b5").unwrap().request("chromium").unwrap();
        assert_eq!((&request["format"], &request["codings"]), (&json!("body"), &json!(["zstd"])));
        assert_eq!(Input::read("brotli 21").unwrap().request("webkit").unwrap()["rules"], "reference");
        let images = Input::read("gif 2 3 4c2a05, 9 2 00").unwrap();
        assert_eq!(
            images.request("chromium").unwrap()["images"][1],
            json!({ "size": 9, "area": 2, "data": "00" })
        );
        let body = Input::read("body gzip,dcb ff44 with 3132").unwrap();
        assert!(body.request("node").is_none() && body.request("webkit").unwrap()["rules"] == "webkit");
        let request = body.request("chromium").unwrap();
        assert_eq!((&request["codings"], &request["dictionary"]), (&json!(["gzip", "dcb"]), &json!("3132")));
        assert_eq!(body.body().unwrap().codings, ["gzip", "dcb"]);
        assert!(Input::read("body gzip").unwrap().body().unwrap().data.0.is_empty());
        assert_eq!(Input::read("zstd 28b5").unwrap().body().unwrap().codings, ["zstd"]);
        let raw = Input::read("deflate 0300").unwrap().body().unwrap();
        assert_eq!((raw.format.as_deref(), raw.codings.len()), (Some("deflate-raw"), 0));
        for wrong in ["zstd", "lz4 00", "zstd 0", "body gzip 0", "gif 2 4c", "gif 2 3 4c 5"] {
            assert!(Input::read(wrong).is_err(), "{wrong}");
        }
        let decoded = |ended: &str, output: Value| json!({ "ended": ended, "used": 1, "seen": 1, "size": 2, "crc32": 255, "output": output });
        let said = |profile: &str, ended: &str, output: Value| {
            lines(profile, &decoded(ended, output)).unwrap().join("|")
        };
        assert_eq!(said(NODE, "done", json!("6162")), "done 6162");
        assert_eq!(said(NODE, "done", Value::Null), "done 2 bytes, CRC-32 000000ff");
        assert_eq!(
            (said(STANDARD, "error.offset", Value::Null), said(NODE, "error.offset", Value::Null)),
            ("error.offset".into(), "error".into())
        );
        assert_eq!(
            (said(NODE, "limit.window", Value::Null), said(NODE, "needsInput", Value::Null)),
            ("error".into(), "needs input".into())
        );
        let file = json!({ "images": [{ "ended": "error.firstCode", "output": "0102" }, { "ended": "error.codeSize", "output": "" }] });
        assert_eq!(lines(STANDARD, &file).unwrap(), ["1 2 error.firstCode", "error.codeSize"]);
        assert_eq!(lines("chromium", &file).unwrap(), ["1 2", "nothing"]);
    }

    /// spec 062 FR13, spec 004 FR20: a case passes when the library gives what it says, and one that is `not yet` when it does not.
    #[test]
    fn a_case_that_is_not_yet_has_to_be_another_one() {
        let case = |gives: &str, is_not_yet: bool| Case {
            id: "a".into(),
            request: Value::Null,
            expected: json!({ "profile": NODE, "gives": [gives], "notYet": is_not_yet }),
        };
        let answer = json!({ "ended": "error.offset", "used": 0, "seen": 1, "size": 0, "crc32": 0 });
        let is_right =
            |gives: &str, is_not_yet: bool| judge(&case(gives, is_not_yet), &answer) == Verdict::pass();
        assert!(is_right("error", false) && is_right("done 00", true));
        assert!(!is_right("error", true) && !is_right("done 00", false));
    }
}
