//! The streams that others publish with what they decode to, or with what is wrong with them (spec 062 FR15).

use std::path::Path;

use anyhow::{Context as _, Result, anyhow, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value, json};

use crate::case::{Format, Hex, crc32, read_hex};
use crate::node::{self, LIMITS, Node, name_of};
use crate::{edges, errata, golden, profiles, rfc7692, wuffs};

pub struct Vectors;

impl Suite for Vectors {
    fn name(&self) -> &str {
        "vectors"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let zlib = inputs.directory("zlib")?;
        let mut cases = infcover(&read(&zlib.join("test/infcover.c"))?)?.cases;
        let mut node = Node::new(node::program(inputs.directory("node")?)?, LIMITS);
        for case in cases.iter_mut().filter(|case| case.expected.is_null()) {
            case.expected = of_reference(&mut node, &case.request)?;
        }
        cases.extend(errata::cases(&mut node)?);
        cases.extend(puff(&read(&zlib.join("contrib/puff/Makefile"))?)?);
        cases.push(zeros(std::fs::read(zlib.join("contrib/puff/zeros.raw")).context("reading zeros.raw")?));
        cases.extend(rfc7692::cases(&read(&inputs.directory("rfc7692")?.join("rfc7692.txt"))?)?);
        let brotli = inputs.directory("brotli")?;
        cases.extend(testdata(&brotli.join("tests/testdata"))?);
        cases.extend(synthetic(&read(&brotli.join("js/decode_synth_test.ts"))?)?);
        cases.extend(archived(&brotli.join("js/test_data.tar"))?);
        cases.extend(wuffs::cases(&inputs.directory("wuffs")?.join("test/data"))?);
        cases.extend(golden::cases(inputs.directory("zstd")?, &mut node)?);
        cases.extend(edges::cases(&mut node)?);
        let mut programs = profiles::Programs { node: Some(node), ..profiles::Programs::default() };
        cases.extend(profiles::cases(inputs.own(), &profiles::TEXTS, &mut programs)?);
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.id.starts_with(profiles::CASES) {
            return profiles::judge(case, answer);
        }
        judge(case, answer)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let mut left_out = infcover(&read(&inputs.directory("zlib")?.join("test/infcover.c"))?)?.left_out;
        left_out.extend(golden::left_out(inputs.directory("zstd")?)?);
        Ok(left_out)
    }
}

/// Whether a stream ends as it is expected to, with the output that is.
pub fn judge(case: &Case, answer: &Value) -> Verdict {
    let ended = answer.get("ended").and_then(Value::as_str).unwrap_or("no answer");
    let expected = case.expected["ended"].as_str().unwrap_or_default();
    let is_right = match expected {
        // Some say only that there is an error, and some only that this is no stream.
        "error" => ended.starts_with("error."),
        "no stream" => ended.starts_with("error.") || ended == "needsInput",
        _ => ended == expected,
    };
    if !is_right {
        return Verdict::fail(format!("ends with {ended}, not {expected}"));
    }
    // Not all say how much is used, how much shows an error, and what the output is.
    let is_other = |field: &str| !case.expected[field].is_null() && case.expected[field] != answer[field];
    match ["used", "seen", "size", "crc32", "crc64"].into_iter().find(|field| is_other(field)) {
        Some(field) => Verdict::fail(format!("another `{field}`")),
        None => Verdict::pass(),
    }
}

pub fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

pub fn case(id: String, format: Format, data: Vec<u8>, expected: Value) -> Case {
    // What is published here is about reference decoders, and so their rules are the ones to follow.
    Case { id, request: json!({ "format": format, "data": Hex(data), "rules": "reference" }), expected }
}

/// What is expected when an output is known.
pub fn output(bytes: &[u8]) -> Value {
    json!({ "ended": "done", "size": bytes.len(), "crc32": crc32(bytes) })
}

/// A name for a case, from its place in the file and what the file says about it.
fn id(file: &str, number: usize, about: &str) -> String {
    let words = about.split(|c: char| !c.is_ascii_alphanumeric()).filter(|word| !word.is_empty());
    format!("zlib/{file}/{number:02}-{}", words.collect::<Vec<_>>().join("-").to_lowercase())
}

struct Infcover {
    cases: Vec<Case>,
    left_out: Vec<(String, Cause)>,
}

/// What the pinned reference decoder makes of a stream, when nothing else says it: zlib's tests have some of which they say
/// nothing, or only how the first of several calls ends, and Zstandard's say only that a frame is one.
pub fn of_reference(node: &mut Node, request: &Value) -> Result<Value> {
    let decoded = node.decode(&serde_json::from_value(json!({
        "format": request["format"], "data": request["data"], "dictionary": request["dictionary"],
    }))?)?;
    Ok(match decoded.ended.as_str() {
        "done" | "needsInput" => {
            json!({ "ended": decoded.ended, "used": decoded.used, "size": decoded.size, "crc32": decoded.crc32 })
        }
        _ => json!({ "ended": decoded.ended, "seen": decoded.seen }),
    })
}

/// The calls of zlib's `test/infcover.c`: `try("4 0 fe ff", "invalid code lengths set", 1)` says what zlib's message
/// is, if there is one, and `inf("3 0", "use fixed blocks", 0, -15, 1, Z_STREAM_END)` how the first call of `inflate`
/// ends, for a kind of stream that the fourth argument names. Where that is not the end, nothing is expected yet.
fn infcover(source: &str) -> Result<Infcover> {
    let mut found = Infcover { cases: Vec::new(), left_out: Vec::new() };
    let mut rest = source;
    let mut number = 0;
    while let Some(start) = ["    try(\"", "    inf(\""].iter().filter_map(|call| rest.find(call)).min() {
        let call = &rest[start + 4..];
        let is_try = call.starts_with("try");
        let end = call.find(");").context("a call without an end")?;
        let arguments = arguments(&call[4..end])?;
        rest = &call[end..];
        number += 1;
        let [data, about] = [0, 1].map(|i| arguments.get(i).cloned().unwrap_or_default());
        let id = id("infcover", number, &about);
        let data = spaced_hex(&data)?;
        let is_gzip = data.starts_with(&[0x1f, 0x8b]);
        let last = arguments.last().map_or("", String::as_str);
        let (format, ended) = if is_try {
            match last {
                "0" => (Format::Deflate, None),
                "1" | "-1" => {
                    let format = if last == "1" { Format::Deflate } else { Format::Gzip };
                    let name = name_of(format, &about).with_context(|| format!("no name for `{about}`"))?;
                    (format, Some(format!("error.{name}")))
                }
                _ => anyhow::bail!("`{last}` is no result of a call of try"),
            }
        } else {
            let window = arguments.get(3).map_or("", String::as_str);
            let format = match window {
                "-15" | "-8" => Format::Deflate,
                "31" | "47" if is_gzip => Format::Gzip,
                "15" | "47" | "0" | "8" => Format::Zlib,
                "1" => {
                    let why = "is about what zlib takes for a window parameter, and has no stream";
                    found.left_out.push((id, Cause::left_out(why, Some(NO_TEST))));
                    continue;
                }
                _ => anyhow::bail!("`{window}` is no window of a call of inf"),
            };
            let ended = match last {
                "Z_STREAM_END" => Some("done"),
                "Z_NEED_DICT" => Some("error.dictionary"),
                // The parameter is 8, for a window of 256 bytes, and the stream asks for one of 32 KiB.
                "Z_DATA_ERROR" if about == "bad zlib window size" => Some("limit.window"),
                "Z_DATA_ERROR" => Some("error"),
                "Z_OK" => None,
                _ => anyhow::bail!("`{last}` is no result of a call of inf"),
            };
            (format, ended.map(str::to_string))
        };
        let mut case = case(id, format, data, ended.map_or(Value::Null, |ended| json!({ "ended": ended })));
        if case.expected["ended"] == "limit.window" {
            case.request["window"] = json!(256);
        }
        found.cases.push(case);
    }
    ensure!(found.cases.len() > 20, "only {} calls in infcover.c", found.cases.len());
    Ok(found)
}

/// The arguments of a call in C: strings, of which several in a row are one, and words.
fn arguments(text: &str) -> Result<Vec<String>> {
    let mut found = vec![String::new()];
    let mut parts = text.split('"');
    // What is outside of quotes, and then what is inside.
    while let Some(outside) = parts.next() {
        for (i, word) in outside.split(',').enumerate() {
            if i > 0 {
                found.push(String::new());
            }
            found.last_mut().context("there is one")?.push_str(word.trim());
        }
        if let Some(inside) = parts.next() {
            ensure!(!inside.contains('\\'), "an escape in a string: {inside}");
            found.last_mut().context("there is one")?.push_str(inside);
        }
    }
    Ok(found)
}

/// Bytes as infcover.c and puff's Makefile have them: one or two digits each, with spaces between.
fn spaced_hex(text: &str) -> Result<Vec<u8>> {
    let bytes = text.split_whitespace().map(|digits| read_hex(&format!("{digits:0>2}")));
    Ok(bytes.collect::<Result<Vec<_>>>()?.concat())
}

/// What the statuses of puff mean, by the comment above `puff` in puff.c.
const PUFF: [(i32, &str); 13] = [
    (2, "needsInput"),
    (0, "done"),
    (-1, "error.reservedBlockType"),
    (-2, "error.storedLengths"),
    (-3, "error.tooManySymbols"),
    (-4, "error.codeLengthCode"),
    // See `puff`.
    (-5, "error.lengthRepeat"),
    (-6, "error.lengthRepeat"),
    (-7, "error.literalLengths"),
    (-8, "error.distanceLengths"),
    (-9, "error.noEndOfBlock"),
    // It has one for both codes.
    (-10, "error"),
    (-11, "error.distanceTooFar"),
];

/// The lines of puff's `Makefile` such as `@echo '04' | xxd -r -p | puft 2> /dev/null || test $$? -eq 2`: bytes, and the
/// status that puff ends with, modulo 256.
fn puff(makefile: &str) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for line in makefile.lines().filter(|line| line.contains("@echo '") && line.contains("-eq")) {
        let (_, rest) = line.split_once("@echo '").context("a line without bytes")?;
        let (digits, rest) = rest.split_once('\'').context("a line without an end of its bytes")?;
        let status: i32 = rest.rsplit(' ').next().unwrap_or_default().trim().parse()?;
        let status = if status > 127 { status - 256 } else { status };
        let ended = PUFF.iter().find(|(code, _)| *code == status);
        let (_, ended) = ended.with_context(|| format!("puff has no status {status}"))?;
        let data = spaced_hex(digits)?;
        // Puff sees that there is nothing to repeat before it reads how often. zlib, and so the decoder here, sees it after
        // that, and asks for it here: infcover.c has the same stream with a byte more, and the error.
        let ended = if status == -5 { "needsInput" } else { ended };
        let id = id("puff", cases.len() + 1, digits);
        cases.push(case(id, Format::Deflate, data, json!({ "ended": ended })));
    }
    ensure!(cases.len() > 10, "only {} lines in puff's Makefile", cases.len());
    Ok(cases)
}

/// The stream that puff's Makefile has it write (`puff zeros.raw`), and does not say what to: 1,234,567 bytes of zero. zlib
/// gives the same.
fn zeros(stream: Vec<u8>) -> Case {
    let mut expected = output(&vec![0; 1_234_567]);
    expected["used"] = json!(stream.len());
    case("zlib/puff/zeros-raw".to_string(), Format::Deflate, stream, expected)
}

/// The streams of `tests/testdata` in google/brotli: `<name>.compressed`, or with a number after it, is what `<name>`
/// comes from.
fn testdata(directory: &Path) -> Result<Vec<Case>> {
    let mut names = Vec::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        names.push(entry?.file_name().into_string().map_err(|name| anyhow!("the name {}", name.display()))?);
    }
    names.sort();
    let mut cases = Vec::new();
    for name in names {
        if let Some((text, _)) = name.split_once(".compressed") {
            let expected =
                output(&std::fs::read(directory.join(text)).with_context(|| format!("reading {text}"))?);
            let stream = std::fs::read(directory.join(&name))?;
            cases.push(case(format!("brotli/testdata/{name}"), Format::Brotli, stream, expected));
        }
    }
    ensure!(cases.len() > 40, "only {} streams in {}", cases.len(), directory.display());
    Ok(cases)
}

/// The tests of google/brotli's `decode_synth_test.ts`, which are made by a program: a name, the bytes of a stream, whether it
/// is one, and what it gives.
fn synthetic(source: &str) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for test in source.split("\ntest").skip(1) {
        let name = test.split('(').next().unwrap_or_default();
        let part = |from: &str, to: &str| -> Result<&str> {
            let (_, rest) = test.split_once(from).with_context(|| format!("no `{from}` in {name}"))?;
            Ok(rest.split_once(to).with_context(|| format!("no `{to}` in {name}"))?.0)
        };
        let bytes =
            part("const compressed = [", "]")?.split(',').map(str::trim).filter(|byte| !byte.is_empty());
        let bytes = bytes.map(|byte| u8::from_str_radix(byte.trim_start_matches("0x"), 16));
        let stream = bytes.collect::<Result<Vec<_>, _>>().with_context(|| format!("the bytes of {name}"))?;
        let arguments = part("*/\n    compressed,\n", "\n  );")?;
        let (is_stream, text) = arguments.split_once(",\n").context("two more arguments")?;
        let expected = match is_stream.trim() {
            "true" => output(&javascript(text).with_context(|| format!("the text of {name}"))?),
            "false" => json!({ "ended": "no stream" }),
            other => anyhow::bail!("`{other}` in {name}"),
        };
        cases.push(case(format!("brotli/synthetic/{name}"), Format::Brotli, stream, expected));
    }
    ensure!(cases.len() > 40, "only {} tests in decode_synth_test.ts", cases.len());
    Ok(cases)
}

/// The value of an expression such as `'a\n' + times(10, 'b')`, a byte for each character.
fn javascript(expression: &str) -> Result<Vec<u8>> {
    let mut found = Vec::new();
    let mut rest = expression;
    loop {
        rest = rest.trim_start_matches([' ', '\n', '+']);
        if let Some(comment) = rest.strip_prefix("//") {
            rest = comment.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(call) = rest.strip_prefix("times(") {
            let (count, text) = call.split_once(',').context("a call without a second argument")?;
            let (bytes, after) = quoted(text.trim_start())?;
            found.extend(bytes.repeat(count.trim().parse()?));
            rest = after.strip_prefix(')').context("a call without an end")?;
        } else if rest.is_empty() {
            return Ok(found);
        } else {
            let (bytes, after) = quoted(rest)?;
            found.extend(bytes);
            rest = after;
        }
    }
}

/// A string in single quotes, and what is after it.
fn quoted(text: &str) -> Result<(Vec<u8>, &str)> {
    let mut found = Vec::new();
    let mut characters = text.strip_prefix('\'').with_context(|| format!("no string: {text}"))?.chars();
    loop {
        let mut character = characters.next().context("a string without an end")?;
        if character == '\'' {
            return Ok((found, characters.as_str()));
        }
        if character == '\\' {
            let escape = characters.next().context("an escape without an end")?;
            let mut coded = |digits: usize| -> Result<char> {
                let digits: String = characters.by_ref().take(digits).collect();
                char::from_u32(u32::from_str_radix(&digits, 16)?).context("no character")
            };
            character = match escape {
                'n' => '\n',
                't' => '\t',
                'r' => '\r',
                'x' => coded(2)?,
                'u' => coded(4)?,
                '\'' | '"' | '\\' => escape,
                _ => anyhow::bail!("the escape \\{escape}"),
            };
        }
        found.push(u8::try_from(character).with_context(|| format!("`{character}` is no byte"))?);
    }
}

/// The files of a tar archive that are streams by the name `<CRC-64 of the output>.<name>.br`: google/brotli's
/// `js/test_data.tar`.
fn archived(path: &Path) -> Result<Vec<Case>> {
    let archive = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let mut cases = Vec::new();
    let mut place = 0;
    // A header of 512 bytes begins with the name, and has the size in octal digits after 124 bytes; the file follows, up to
    // the next multiple of 512. A header of zeros ends the archive.
    while let Some(header) = archive.get(place..place + 512)
        && header[0] != 0
    {
        let field = |bytes: &[u8]| -> Result<String> {
            let end = bytes.iter().position(|byte| *byte == 0).unwrap_or(bytes.len());
            Ok(std::str::from_utf8(&bytes[..end])?.trim().to_string())
        };
        let (name, size) = (field(&header[..100])?, usize::from_str_radix(&field(&header[124..136])?, 8)?);
        let stream = archive.get(place + 512..place + 512 + size).context("a file that is cut")?;
        let (check, _) = name.split_once('.').with_context(|| format!("the name {name}"))?;
        let mut one = case(
            format!("brotli/archived/{name}"),
            Format::Brotli,
            stream.to_vec(),
            json!({ "ended": "done", "crc64": check }),
        );
        one.request["crc64"] = json!(true);
        cases.push(one);
        place += 512 + size.next_multiple_of(512);
    }
    ensure!(cases.len() > 10, "only {} files in {}", cases.len(), path.display());
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR15: expressions of JavaScript give the bytes that they stand for.
    #[test]
    fn expressions_are_read_as_javascript_has_them() {
        let read = |text: &str| javascript(text).ok();
        assert_eq!(read("// typo:off\n    'a\\n\\'' + times(3, 'bc')\n + '\\xc2\\u00a0|'"), {
            Some(b"a\n'bcbcbc\xc2\xa0|".to_vec())
        });
        assert_eq!(read("''"), Some(Vec::new()));
        assert!(read("'a").is_none() && read("b").is_none() && read("'\u{100}'").is_none());
    }

    /// spec 062 FR15: calls are read with strings that go over several lines, and what says nothing is named.
    #[test]
    fn calls_are_read_as_c_has_them() {
        assert_eq!(
            arguments("\"5 c0\"\n   \" ff\", \"a, b\", 0, -15, Z_OK").unwrap(),
            ["5 c0 ff", "a, b", "0", "-15", "Z_OK"]
        );
        assert_eq!(spaced_hex("5 c0 ff").unwrap(), [5, 0xc0, 0xff]);
        assert!(spaced_hex("5g").is_err() && spaced_hex("123").is_err());
        assert_eq!(
            id("infcover", 3, "invalid code -- missing end-of-block"),
            "zlib/infcover/03-invalid-code-missing-end-of-block"
        );
    }

    /// A line of puff's Makefile.
    fn line(digits: &str, status: u8) -> String {
        format!("\t@echo '{digits}' | xxd -r -p | puft 2> /dev/null || test $$? -eq {status}\n")
    }

    /// spec 062 FR15: a stream has the bytes that puff's Makefile gives it, also where puff sees what is wrong a byte before
    /// zlib does.
    #[test]
    fn streams_of_puff_are_as_published() {
        let cases = puff(&line("04 00 24 49", 251).repeat(11)).unwrap();
        assert_eq!(
            cases[0].request,
            json!({ "format": "deflate", "data": "04002449", "rules": "reference" })
        );
        assert_eq!(cases[0].expected, json!({ "ended": "needsInput" }));
    }

    /// spec 062 FR15: a status above 127 is a negative one, and names an error.
    #[test]
    fn statuses_of_puff_are_errors() {
        let mut makefile = line("04", 2) + &line("0c c0", 245);
        makefile += &line("00", 2).repeat(9);
        let cases = puff(&makefile).unwrap();
        assert_eq!(
            (&cases[0].expected, &cases[1].expected),
            (&json!({ "ended": "needsInput" }), &json!({ "ended": "error.distanceTooFar" }))
        );
        assert_eq!(cases[1].request, json!({ "format": "deflate", "data": "0cc0", "rules": "reference" }));
        assert!(puff(&makefile.replace("245", "200")).is_err());
    }
}
