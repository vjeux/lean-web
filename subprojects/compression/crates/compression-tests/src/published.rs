//! What others publish of shared Brotli (RFC 9841) and of the content codings with a dictionary (RFC 9842), as two suites (spec 062 FR9, FR15).
//!
//! `shared` has the tests of dictionaries in Brotli's reference implementation, all files in the framing format and all streams that mbrotli has beside its
//! tests, and the stream with a large window of web-platform-tests. `dictionary-codings` has every body in `dcb` and `dcz` of web-platform-tests.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

use crate::case::{Hex, crc32, read_hex};
use crate::containers::{self, File, Own};
use crate::driver::{BROTLI, Driver, mbrotli, word};
use crate::node::{self, LIMITS, Node};
use crate::page::base64;
use crate::profiles;
use crate::shared::{self, Dictionary, word_of};
use crate::vectors::{self, output, read};

/// What the names of files in the framing format begin with.
const FRAMING: &str = "mbrotli/framing/";

/// The crate among those of its input.
const MBROTLI: &str = "mbrotli/mbrotli-0.5.23";

pub struct Shared;

impl Suite for Shared {
    fn name(&self) -> &str {
        "shared"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let source = inputs.directory("brotli-source")?;
        let mut cases = pieces(&read(&source.join("java/org/brotli/dec/CompoundDictionaryTest.java"))?)?;
        let program = inputs.directory("mbrotli")?;
        let own = crate_of(program)?;
        let mut follower = Driver::new(mbrotli(program)?);
        cases.extend(files(&own, &mut follower)?);
        cases.extend(streams(&own.join("tests/fixtures/decompress"))?);
        let wpt = inputs.directory("wpt-dictionaries")?;
        cases.push(large_window(&read(
            &wpt.join("compression/decompression-brotli-large-window.tentative.any.js"),
        )?)?);
        let mut reference = Driver::new(BROTLI.build(source)?);
        cases.extend(triplets(&mut reference, &mut follower)?);
        let node = Node::new(node::program(inputs.directory("node")?)?, LIMITS);
        let mut programs =
            profiles::Programs { node: Some(node), brotli: Some(reference), mbrotli: Some(follower) };
        cases.extend(profiles::cases(inputs.own(), &profiles::OF_SHARED, &mut programs)?);
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.id.starts_with(profiles::CASES) {
            return profiles::judge(case, answer);
        }
        if case.id.starts_with(FRAMING) {
            let read = |value: &Value| serde_json::from_value::<File>(value.clone());
            return match (read(answer), read(&case.expected)) {
                (Ok(ours), Ok(theirs)) if ours.is(&theirs) => Verdict::pass(),
                (Ok(ours), Ok(_)) => {
                    Verdict::fail(format!("ends with {}, with another content or another end", ours.ended))
                }
                _ => Verdict::fail("no file"),
            };
        }
        vectors::judge(case, answer)
    }

    /// mbrotli's tests that are programs: each makes its bytes as it runs, and asks its own functions about them.
    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let own = crate_of(inputs.directory("mbrotli")?)?;
        let mut found = Vec::new();
        for name in ["framed_decoder", "serialized_dictionary", "large_window"] {
            let source = read(&own.join(format!("tests/{name}.rs")))?;
            let tests = source.split("#[test]\n").skip(1);
            for test in tests {
                let test = test
                    .split_once("fn ")
                    .and_then(|(_, rest)| rest.split_once('('))
                    .context("a test has a name")?
                    .0;
                let why = "a program about mbrotli's own functions, which makes its bytes as it runs";
                found.push((format!("mbrotli/{name}/{test}"), Cause::left_out(why, Some(NO_TEST))));
            }
        }
        Ok(found)
    }
}

/// A dictionary of one transformation, FermentFirst with "<" behind the word, and a stream that asks for its first word: once with the three bytes in the
/// order of Brotli's C and mbrotli, and once in that of RFC 9841 §5 (`docs/spec-issues/brotli-transform-triplets.md`). Each case is there only while both
/// programs do what it says, and while mbrotli writes the first of the two.
fn triplets(reference: &mut Driver, follower: &mut Driver) -> Result<Vec<Case>> {
    const STREAM: &str = "820000000440081210";
    let dictionary = |triplet: &str| format!("9100000001030001{}01{triplet}01000000", "3c00");
    let written = follower.ask("serialize -:10:3c")?;
    ensure!(written == dictionary("010a00"), "mbrotli writes the dictionary as {written}");
    let cases = [
        ("in-the-order-of-the-programs", "010a00", Some("Time<")),
        ("in-the-order-of-the-text", "01000a", None),
    ];
    let case = |(name, triplet, says): (&str, &str, Option<&str>)| -> Result<Case> {
        let own = Dictionary { serialized: true, data: Hex(read_hex(&dictionary(triplet))?) };
        let asked = shared::Case { dictionaries: vec![own], large: false, data: Hex(read_hex(STREAM)?) };
        let expected =
            says.map_or_else(|| json!({ "ended": "refused.stringletIndex" }), |says| output(says.as_bytes()));
        let theirs = asked.asked(reference)?.map(|decoded| (decoded.ended, decoded.size, decoded.crc32));
        let is_so = theirs == says.map(|says| ("done".to_string(), says.len(), crc32(says.as_bytes())));
        ensure!(is_so, "{name}: Brotli's C gives {theirs:?}");
        let theirs = follower.ask(&format!("decode {} {STREAM}", word_of(&asked.dictionaries)))?;
        let is_so =
            theirs == says.map_or("refused".to_string(), |says| format!("done {}", word(says.as_bytes())));
        ensure!(is_so, "{name}: mbrotli gives {theirs}");
        let mut request = json!(asked);
        request["format"] = json!("brotli-shared");
        Ok(Case { id: format!("triplets/{name}"), request, expected })
    };
    cases.into_iter().map(case).collect()
}

/// The directory of mbrotli itself, the only one that its archive has.
fn crate_of(input: &Path) -> Result<std::path::PathBuf> {
    let own = input.join(MBROTLI);
    ensure!(own.is_dir(), "no {}", own.display());
    Ok(own)
}

/// What is between two texts, after the first place where the first one is.
fn between<'a>(source: &'a str, from: &str, to: &str) -> Result<&'a str> {
    let (_, rest) = source.split_once(from).with_context(|| format!("no `{from}`"))?;
    Ok(rest.split_once(to).with_context(|| format!("no `{to}` after `{from}`"))?.0)
}

/// The numbers in a list, `0xa1` or `17`.
fn numbers(list: &str) -> Result<Vec<u8>> {
    let word = |word: &str| -> Result<u8> {
        let number =
            word.strip_prefix("0x").map_or_else(|| word.parse(), |digits| u8::from_str_radix(digits, 16));
        number.with_context(|| format!("`{word}` is no byte"))
    };
    let words = list.split([',', ' ', '\n', '(', ')']).filter(|word| !word.is_empty() && *word != "byte");
    words.map(word).collect()
}

/// The tests in Brotli's `CompoundDictionaryTest.java`: a stream, `ONE_COPY`, with the pieces of `TEXT` that each test attaches, and what comes out.
fn pieces(source: &str) -> Result<Vec<Case>> {
    let stream = numbers(between(source, "ONE_COPY = {", "}")?)?;
    let text = between(source, "TEXT = \"", "\";")?;
    let piece = |piece: &str| -> Result<String> {
        let own = between(piece, "TEXT", ".getBytes(\"US-ASCII\")")?;
        let Some(range) = own.strip_prefix(".substring(").and_then(|own| own.strip_suffix(')')) else {
            ensure!(own.is_empty(), "`{own}` is no piece of the text");
            return Ok(text.to_string());
        };
        let ends: Vec<usize> = range.split(", ").map(str::parse).collect::<Result<_, _>>()?;
        let part = match ends[..] {
            [from] => text.get(from..),
            [from, to] => text.get(from..to),
            _ => None,
        };
        Ok(part.with_context(|| format!("`{range}` is no range"))?.to_string())
    };
    let mut cases = Vec::new();
    for test in source.split("  @Test\n").skip(1) {
        let name = between(test, "public void ", "()")?;
        let pieces = test.split("attachDictionaryChunk(").skip(1).map(piece).collect::<Result<Vec<_>>>()?;
        let pieces: Vec<Dictionary> = pieces
            .into_iter()
            .map(|piece| Dictionary { serialized: false, data: Hex(piece.into_bytes()) })
            .collect();
        let (said, _) = test.split_once(", new String(buffer").context("a test says what comes out")?;
        let said = said.rsplit_once("assertEquals(").context("a test compares")?.1;
        let expected = match said.strip_prefix('"').and_then(|said| said.strip_suffix('"')) {
            Some(said) => said.replace("\\\"", "\""),
            None => {
                ensure!(said == "TEXT", "`{said}` is no text");
                text.to_string()
            }
        };
        cases.push(Case {
            id: format!("brotli/CompoundDictionaryTest/{name}"),
            request: json!({ "format": "brotli-shared", "dictionaries": pieces, "data": Hex(stream.clone()) }),
            expected: output(expected.as_bytes()),
        });
    }
    ensure!(!cases.is_empty(), "no tests");
    Ok(cases)
}

/// The files in the framing format that mbrotli keeps, each of which a test of its writer has written. What is in one is what mbrotli reads: the test says
/// it as a program. The dictionaries that a test names by a number are those that it has compressed with.
fn files(own: &Path, theirs: &mut Driver) -> Result<Vec<Case>> {
    let tests = read(&own.join("tests/framing.rs"))?;
    let directory = own.join("testdata/framing-legacy");
    let mut cases = Vec::new();
    for entry in std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a name is not UTF-8")?;
        if path.extension().is_none_or(|ending| ending != "hex") {
            continue;
        }
        let test = tests.split_once(&format!("fn {name}()")).with_context(|| format!("no test `{name}`"))?.1;
        let known = known(test.split_once("\n}\n").context("a test without its end")?.0)?;
        for (i, line) in read(&path)?.lines().enumerate() {
            let data = Hex(read_hex(line)?);
            let expected = containers::ask(theirs, &known, &data)?;
            cases.push(Case {
                id: format!("{FRAMING}{name}/{}", i + 1),
                request: containers::request(&known, &data),
                expected: json!(expected),
            });
        }
    }
    ensure!(!cases.is_empty(), "no files in {}", directory.display());
    Ok(cases)
}

/// The dictionaries that a test of the writer names by a hash code, `PrefixId(DictionaryId([7; 32]))`, which has the same byte 32 times.
fn known(test: &str) -> Result<Vec<Own>> {
    let mut known = Vec::new();
    for (kind, is_stream) in [("PrefixId(DictionaryId([", false), ("SerializedId(DictionaryId([", true)] {
        for one in test.split(kind).skip(1) {
            let byte: u8 = one.split_once("; 32]").context("a hash code of 32 bytes")?.0.parse()?;
            let contents = ["let source = b\"", "let prefix = b\""]
                .iter()
                .find_map(|from| between(test, from, "\";").ok());
            let contents = contents.context("a test says what it compresses with")?.as_bytes();
            let contents =
                if is_stream { crate::shared::Known::of(contents).serialized(1) } else { contents.to_vec() };
            known.push(Own { hash: Hex(vec![byte; 32]), data: Hex(contents) });
        }
    }
    Ok(known)
}

/// The streams of Brotli that mbrotli keeps beside its tests, by its list of them.
fn streams(directory: &Path) -> Result<Vec<Case>> {
    let all: Vec<Value> = serde_json::from_str(&read(&directory.join("manifest.json"))?)?;
    let bytes = |name: &str| std::fs::read(directory.join(name)).with_context(|| format!("reading {name}"));
    let one = |one: &Value| -> Result<Case> {
        let name = one["file"].as_str().context("a stream without a file")?;
        let expected = match (one["payload"].as_str(), &one["payload_recipe"]) {
            (Some(payload), _) => bytes(payload)?,
            (None, recipe) => {
                let text = recipe["ascii"].as_str().context("a recipe repeats a text")?;
                text.repeat(usize::try_from(recipe["repeat"].as_u64().context("how often")?)?).into_bytes()
            }
        };
        let digest = |bytes: &[u8]| Hex(Sha256::digest(bytes).to_vec());
        ensure!(
            json!(digest(&expected)) == one["payload_sha256"],
            "{name} has another content than its list says"
        );
        let format = if one["large_window"] == true { "brotli-large" } else { "brotli" };
        Ok(Case {
            id: format!("mbrotli/streams/{name}"),
            request: json!({ "format": format, "data": Hex(bytes(name)?) }),
            expected: output(&expected),
        })
    };
    all.iter().map(one).collect()
}

/// `const LARGE_WINDOW_CHUNK = new Uint8Array([17, 25, …]);`, and what the test compares its output with.
fn large_window(source: &str) -> Result<Case> {
    let stream = numbers(between(source, "new Uint8Array([", "])")?)?;
    let expected = between(source, "assert_equals(text, \"", "\")")?;
    let request = json!({ "format": "brotli-large", "data": Hex(stream) });
    Ok(Case { id: "wpt/large-window".to_string(), request, expected: output(expected.as_bytes()) })
}

pub struct Codings;

impl Suite for Codings {
    fn name(&self) -> &str {
        "dictionary-codings"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let own = inputs.directory("wpt-dictionaries")?.join("fetch/compression-dictionary/resources");
        let mut cases = handler(
            &read(&own.join("compressed-data.py"))?,
            &read(&own.join("compression-dictionary-util.sub.js"))?,
        )?;
        cases.extend(resources(&own.join("static"))?);
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        vectors::judge(case, answer)
    }
}

/// A body in one of the codings. Whoever has a dictionary has its SHA-256.
fn body(id: String, format: &str, dictionary: &[u8], data: Vec<u8>, expected: Value) -> Case {
    let hash = Hex(Sha256::digest(dictionary).to_vec());
    let request =
        json!({ "format": format, "dictionary": Hex(dictionary.to_vec()), "hash": hash, "data": Hex(data) });
    Case { id, request, expected }
}

/// The bodies in the handler `compressed-data.py`: a short and a large one in each coding, and each again with another hash of the dictionary, which the
/// tests want to fail. The text of the large one is in the command by which it was made.
fn handler(source: &str, helpers: &str) -> Result<Vec<Case>> {
    let dictionary = between(helpers, "kDefaultDictionaryContent = '", "\\n';")?.to_string() + "\n";
    let short = between(helpers, "kExpectedCompressedData =\n    `", "`;")?.to_string();
    let command = between(source, "sys.stdout.write(\n", ")\" > /tmp/large_data")?;
    let parts: Vec<&str> = command.split('\'').skip(1).step_by(2).collect();
    let [again, first, second] = parts[..] else { bail!("the large text has {} parts", parts.len()) };
    let count: usize = between(command, "' * ", " +")?.parse()?;
    let large = again.repeat(count) + first + second;
    let size: usize = between(source, "larger input (", " bytes)")?.parse()?;
    ensure!(large.len() == size, "the large text has {} bytes, and not {size}", large.len());
    let mut cases = Vec::new();
    for (format, magic) in [("dcb", 4), ("dcz", 8)] {
        for (name, kind, text) in [("short", "", &short), ("large", "large_", &large)] {
            let digits = between(source, &format!("    {kind}{format}_data = b\""), "\"\n")?;
            let data = read_hex(&digits.replace("\\x", ""))?;
            let id = format!("wpt/handler/{name}/{format}");
            let mut other = data.clone();
            other.get_mut(magic..magic + 32).context("a header has a hash")?.fill(0);
            cases.push(body(
                format!("{id}/right"),
                format,
                dictionary.as_bytes(),
                data,
                output(text.as_bytes()),
            ));
            cases.push(body(
                format!("{id}/hash_mismatch"),
                format,
                dictionary.as_bytes(),
                other,
                json!({ "ended": "error" }),
            ));
        }
    }
    Ok(cases)
}

/// The files that are compressed with a file: `self-compressed-<file>.dcb` with itself, and `<name>-compressed-by-<other>.<ending>.dcb` with another
/// one. `dictionary-hashes.js` has the hash of each that is a dictionary.
fn resources(directory: &Path) -> Result<Vec<Case>> {
    let bytes = |name: &str| std::fs::read(directory.join(name)).with_context(|| format!("reading {name}"));
    let hashes = read(&directory.join("dictionary-hashes.js"))?;
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut names: Vec<String> = entries
        .map(|entry| {
            entry?.file_name().into_string().map_err(|name| anyhow::anyhow!("{name:?} is not UTF-8"))
        })
        .collect::<Result<_>>()?;
    names.sort();
    let mut cases = Vec::new();
    for name in &names {
        let Some((file, format)) =
            name.rsplit_once('.').filter(|(_, format)| ["dcb", "dcz"].contains(format))
        else {
            continue;
        };
        let (own, dictionary) = match file.strip_prefix("self-compressed-") {
            Some(own) => (own.to_string(), own.to_string()),
            None => {
                let (own, by) =
                    file.split_once("-compressed-by-").with_context(|| format!("`{file}` by whom?"))?;
                let (by, ending) = by.rsplit_once('.').context("a file has an ending")?;
                let dictionary = names
                    .iter()
                    .find(|name| name.strip_prefix(by).is_some_and(|rest| rest.matches('.').count() == 1));
                (format!("{own}.{ending}"), dictionary.with_context(|| format!("no file `{by}`"))?.clone())
            }
        };
        let contents = bytes(&dictionary)?;
        let hash = between(&hashes, &format!("'{dictionary}': ':"), ":'")?;
        ensure!(
            hash == base64(&Sha256::digest(&contents)),
            "`{dictionary}` has another hash than the tests say"
        );
        cases.push(body(
            format!("wpt/static/{name}"),
            format,
            &contents,
            bytes(name)?,
            output(&bytes(&own)?),
        ));
    }
    ensure!(!cases.is_empty(), "no bodies in {}", directory.display());
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR15: the tests of dictionaries in Java are read as they are written: a stream, the pieces of a text, and what comes out.
    #[test]
    fn pieces_are_read_as_java_has_them() {
        let source = "byte[] ONE_COPY = {\n      (byte) 0xa1, (byte) 0x00\n    };\n  String TEXT = \"abcdef\";\n\n  @Test\n  public void testNone() {\n    \
                      assertEquals(TEXT.length(), length);\n    assertEquals(\"x\\\"y\", new String(buffer, 0));\n  }\n\n  @Test\n  public void testTwo() {\n    \
                      d.attachDictionaryChunk(TEXT.substring(0, 2).getBytes(\"US-ASCII\"));\n    d.attachDictionaryChunk(TEXT.substring(2).getBytes(\"US-ASCII\"));\n    \
                      assertEquals(TEXT, new String(buffer, 0));\n  }\n";
        let cases = pieces(source).unwrap();
        assert_eq!(cases.len(), 2);
        assert_eq!((&cases[0].request["data"], &cases[0].expected), (&json!("a100"), &output(b"x\"y")));
        let pieces =
            json!([{ "serialized": false, "data": "6162" }, { "serialized": false, "data": "63646566" }]);
        assert_eq!((&cases[1].request["dictionaries"], &cases[1].expected), (&pieces, &output(b"abcdef")));
        assert!(super::pieces("no test").is_err());
    }

    /// spec 062 FR15: a test of mbrotli names a dictionary by a number, for bytes or for a stream that has them.
    #[test]
    fn dictionaries_of_mbrotli_have_numbers() {
        let test = "let source = b\"ab\";\n for r in [PrefixId(DictionaryId([7; 32])), SerializedId(DictionaryId([8; 32]))] {}";
        let known = known(test).unwrap();
        assert_eq!((&known[0].hash.0[..], &known[0].data.0[..]), (&[7; 32][..], &b"ab"[..]));
        assert_eq!(
            (&known[1].hash.0[..], &known[1].data.0[..]),
            (&[8; 32][..], &[0x91, 0, 2, b'a', b'b', 0, 0][..])
        );
    }
}
