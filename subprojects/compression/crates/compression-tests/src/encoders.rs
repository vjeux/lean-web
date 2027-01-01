//! The streams that the encoders of a reference write, at every level and with every other setting (spec 062 FR5): each
//! has to decode to what went in. The texts are some that make an encoder do each thing that it does, and the ones that
//! Brotli's own tests have (FR15).

use std::borrow::Cow;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result, anyhow};
use conformance::{Case, Inputs, Limits, Program, Suite, Verdict};
use serde_json::{Map, Value, json};

use crate::case::{Format, Hex, crc32};
use crate::golden::files;
use crate::node::{self, Node};
use crate::random::Random;

/// A suite: its name, and where its texts come from.
pub struct Encoders {
    name: &'static str,
    texts: fn(&Inputs) -> Result<Vec<Text>>,
    kit: OnceLock<Kit>,
}

/// What the streams are made with. Together they are too much to have all of them at once, so each is made when it is asked
/// for.
struct Kit {
    jobs: Vec<Job>,
    node: Program,
    /// The programs that have nothing to do. There is one for each thread that asks.
    idle: Mutex<Vec<Node>>,
}

struct Job {
    format: Format,
    text: Arc<Vec<u8>>,
    options: Map<String, Value>,
    flush: Option<&'static str>,
    dictionary: Option<Hex>,
    /// Whether the rules are those of the reference decoder. Without them they are the text's.
    is_by_reference: bool,
}

pub struct Text {
    name: String,
    bytes: Vec<u8>,
    /// The number of bits of the window that it is about, if it is about one.
    window: Option<usize>,
    /// The dictionary that Zstandard's tests have for it.
    dictionary: Option<Vec<u8>>,
}

impl Text {
    fn of(name: impl Into<String>, bytes: Vec<u8>) -> Text {
        Text { name: name.into(), bytes, window: None, dictionary: None }
    }
}

/// From this size on a text has only every level, and every large window: the other settings would take minutes. One that is about
/// a window has the settings with that.
const LARGE: usize = 1_000_000;

/// How an encoder can be told to give out what it has, by the names of Node's constants.
pub const ZLIB_FLUSHES: [&str; 4] = ["Z_PARTIAL_FLUSH", "Z_SYNC_FLUSH", "Z_FULL_FLUSH", "Z_BLOCK"];
pub const BROTLI_FLUSHES: [&str; 2] = ["BROTLI_OPERATION_FLUSH", "BROTLI_OPERATION_EMIT_METADATA"];
pub const ZSTD_FLUSHES: [&str; 1] = ["ZSTD_e_flush"];

impl Encoders {
    pub fn of(name: &'static str, texts: fn(&Inputs) -> Result<Vec<Text>>) -> Encoders {
        Encoders { name, texts, kit: OnceLock::new() }
    }
}

impl Suite for Encoders {
    fn name(&self) -> &str {
        self.name
    }

    /// The cases, whose requests are the numbers of their jobs.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (mut jobs, mut cases) = (Vec::new(), Vec::new());
        for Text { name, bytes, window, dictionary } in (self.texts)(inputs)? {
            let expected = json!({ "size": bytes.len(), "crc32": crc32(&bytes) });
            // A dictionary is something that the text has too.
            let from = bytes.len() / 3;
            let part = bytes[from..(from + 5_000).min(2 * from)].to_vec();
            let is_large = bytes.len() >= LARGE;
            let text = Arc::new(bytes);
            for (format, folder) in FORMATS {
                let mut settings = settings(format);
                settings.retain(|setting| match window {
                    _ if !is_large => true,
                    Some(bits) => setting.name.ends_with(&format!("window-{bits}")),
                    None => setting.is_for_large,
                });
                if format.is_zstd() && dictionary.is_some() {
                    settings.extend(own_dictionary_settings());
                }
                for Setting { name: setting, options, dictionary: known, flush, .. } in settings {
                    let dictionary = match known {
                        Known::Nothing => None,
                        Known::Part => Some(Hex(part.clone())),
                        Known::Own => dictionary.clone().map(Hex),
                    };
                    // RFC 8878 does not allow the tree of `http-dict-missing-symbols`, which has codes of 12 bits (§4.2.1), and raw
                    // content of fewer than eight bytes (§5), which the part of a short text is.
                    let is_short = format.is_zstd() && known == Known::Part && part.len() < 8;
                    let is_by_reference = known == Known::Own || is_short;
                    let id = format!("{folder}/{name}/{setting}");
                    cases.push(Case { id, request: json!(jobs.len()), expected: expected.clone() });
                    let text = Arc::clone(&text);
                    jobs.push(Job { format, text, options, flush, dictionary, is_by_reference });
                }
            }
        }
        let node = node::program(inputs.directory("node")?)?;
        let kit = Kit { jobs, node, idle: Mutex::new(Vec::new()) };
        self.kit.set(kit).map_err(|_| anyhow!("the cases are read twice"))?;
        Ok(cases)
    }

    fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
        let kit = self.kit.get().context("no cases are read")?;
        let job = case.request.as_u64().and_then(|i| kit.jobs.get(usize::try_from(i).ok()?));
        let request = kit.request(job.context("no such job")?)?;
        Ok(Cow::Owned(Case { id: case.id.clone(), request, expected: case.expected.clone() }))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ended = answer.get("ended").and_then(Value::as_str).unwrap_or("no answer");
        if ended != "done" {
            return Verdict::fail(format!("ends with {ended}"));
        }
        let size = case.request["data"].as_str().map_or(0, str::len) / 2;
        if answer["used"].as_u64() != u64::try_from(size).ok() {
            return Verdict::fail("does not use all of the stream");
        }
        if ["size", "crc32"].iter().any(|field| answer[field] != case.expected[field]) {
            return Verdict::fail("is another output");
        }
        let is_not = |field: &str| answer[field] != json!(true);
        let is_zstd = case.request["format"] == json!(Format::Zstd);
        match case.request["written"] == json!(true) && (is_not("written") || is_zstd && is_not("public")) {
            true => Verdict::fail("is no stream that a compressor may write"),
            false => Verdict::pass(),
        }
    }
}

impl Kit {
    /// What the Lean program is asked: to decode what Node's encoder writes.
    fn request(&self, job: &Job) -> Result<Value> {
        let idle = || self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        let limits = Limits { steps: 0, time: Duration::from_secs(300), memory: 4_096 };
        let waiting = idle().pop();
        let mut node = waiting.unwrap_or_else(|| Node::new(self.node.clone(), limits));
        let (options, dictionary) = (job.options.clone(), job.dictionary.as_ref());
        let stream = node.encode(job.format, options, job.flush, dictionary, job.text.to_vec())?;
        idle().push(node);
        let mut request = json!({ "format": job.format, "data": Hex(stream) });
        if let Some(dictionary) = dictionary {
            request["dictionary"] = json!(dictionary);
        }
        if job.is_by_reference {
            request["rules"] = json!("reference");
        } else if RELATIONS.contains(&job.format) {
            request["written"] = json!(true);
        }
        Ok(request)
    }
}

/// Texts that make an encoder do each thing that it does: nothing at all, what a stored block and one of Zstandard just hold and
/// just do not, what cannot be made smaller, what is one long repetition, and what is about as large as a window (`around`).
pub fn made(_: &Inputs) -> Result<Vec<Text>> {
    let mut random = Random(63);
    let mut words = Vec::new();
    while words.len() < 100_000 {
        let word = random.next() % 700;
        words.extend(format!("w{word} ").bytes());
    }
    let mut noise = |size: usize| -> Vec<u8> { (0..size).map(|_| random.byte()).collect() };
    let texts = [
        ("nothing", Vec::new()),
        ("one-byte", b"a".to_vec()),
        ("letters-65535", letters(65_535)),
        ("noise-70000", noise(70_000)),
        ("noise-131073", noise(131_073)),
        ("words-100000", words),
        ("zeros-300000", vec![0; 300_000]),
    ];
    let texts = texts.map(|(name, bytes)| Text::of(name, bytes));
    Ok(texts.into_iter().chain((9..19).flat_map(around)).collect())
}

/// Some letters at random, a few of them more often.
fn letters(size: usize) -> Vec<u8> {
    let mut random = Random(62);
    (0..size).map(|_| *random.pick(b"aaaaaaaabbbbccde     \n")).collect()
}

/// Texts about a window of `1 << bits` bytes: as many letters, one more, and bytes that come again after about as many.
fn around(bits: usize) -> [Text; 3] {
    let window = 1 << bits;
    let text = |name: &str, size: usize, bytes: Vec<u8>| Text {
        window: Some(bits),
        ..Text::of(format!("{name}-{size}"), bytes)
    };
    [
        text("letters", window, letters(window)),
        text("letters", window + 1, letters(window + 1)),
        text("again-after", window, again(window)),
    ]
}

/// Bytes of which 40 come again after each of these distances, with zeros between them.
fn again(window: usize) -> Vec<u8> {
    let mut random = Random(64);
    let mut bytes = vec![0; window + 600];
    for (i, distance) in distances(window).into_iter().enumerate() {
        for at in 100 * i..100 * i + 40 {
            bytes[at] = random.byte();
            bytes[at + distance] = bytes[at];
        }
    }
    bytes
}

/// The farthest that the encoders copy from in a window, and one byte farther: zlib's goes 262 bytes less far than the window
/// does, Brotli's 16, which a window has less there (RFC 7932 §9.1), and Zstandard's as far as the window.
fn distances(window: usize) -> [usize; 6] {
    [window - 262, window - 261, window - 16, window - 15, window, window + 1]
}

/// The texts and other files that Brotli's and Zstandard's tests encode, the dictionaries that Zstandard's have for them, and texts
/// for the larger windows.
pub fn published(inputs: &Inputs) -> Result<Vec<Text>> {
    let of_brotli = files(&inputs.directory("brotli")?.join("tests/testdata"))?;
    let of_brotli = of_brotli.into_iter().filter(|(name, _)| !name.contains(".compressed"));
    let mut texts: Vec<Text> = of_brotli.map(|(name, bytes)| Text::of(name, bytes)).collect();
    let zstd = inputs.directory("zstd")?.join("tests");
    let dictionary = |path: &str| std::fs::read(zstd.join(path)).with_context(|| format!("reading {path}"));
    for (name, bytes) in files(&zstd.join("golden-compression"))? {
        // tests/cli-tests/dictionaries/golden.sh
        let own = if name == "http" {
            Some(dictionary("golden-dictionaries/http-dict-missing-symbols")?)
        } else {
            None
        };
        texts.push(Text { dictionary: own, ..Text::of(name, bytes) });
    }
    // tests/playTests.sh, "zero weight dict test"
    let zero = dictionary("dict-files/zero-weight-dict")?;
    let zeros = b"0000000000000000000000000\n".to_vec();
    for (name, bytes) in [("zero-weight-dict", zero.clone()), ("zeros-26", zeros)] {
        texts.push(Text { dictionary: Some(zero.clone()), ..Text::of(name, bytes) });
    }
    texts.extend((19..25).flat_map(around));
    Ok(texts)
}

const FORMATS: [(Format, &str); 6] = [
    (Format::Deflate, "deflate"),
    (Format::Zlib, "zlib"),
    (Format::Gzip, "gzip"),
    (Format::Brotli, "brotli"),
    (Format::BrotliLarge, "brotli-large"),
    (Format::Zstd, "zstd"),
];

/// The formats of which a compressor may write less than a decoder takes, and whose streams are held to that too where they are held to the text (spec 062 FR3).
const RELATIONS: [Format; 3] = [Format::Deflate, Format::Zlib, Format::Zstd];

/// What both sides know before the text.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Known {
    Nothing,
    /// A part of the text.
    Part,
    /// The dictionary that is published with it.
    Own,
}

struct Setting {
    name: String,
    options: Map<String, Value>,
    dictionary: Known,
    flush: Option<&'static str>,
    /// Whether texts of a megabyte and more have it.
    is_for_large: bool,
}

impl Setting {
    fn of(name: impl Into<String>, options: &[(&str, i32)]) -> Setting {
        let options =
            options.iter().map(|(name, value)| ((*name).to_string(), Value::from(*value))).collect();
        Setting { name: name.into(), options, dictionary: Known::Nothing, flush: None, is_for_large: false }
    }

    fn for_large(self) -> Setting {
        Setting { is_for_large: true, ..self }
    }

    /// One for each kind of flush.
    fn flushed(kinds: &'static [&'static str], options: &[(&str, i32)]) -> Vec<Setting> {
        let of = |kind: &&'static str| {
            let name =
                ["BROTLI_OPERATION_", "ZSTD_e_", "Z_"].iter().find_map(|start| kind.strip_prefix(start));
            let name = name.unwrap_or(kind);
            let name = name.to_lowercase().replace('_', "-");
            Setting { flush: Some(kind), ..Setting::of(name, options) }
        };
        kinds.iter().map(of).collect()
    }
}

fn settings(format: Format) -> Vec<Setting> {
    let mut settings = match format {
        Format::Deflate | Format::Zlib | Format::Gzip => zlib_settings(),
        Format::Brotli => brotli_settings(),
        Format::BrotliLarge => large_settings(),
        Format::Zstd | Format::ZstdFile => zstd_settings(),
    };
    if format != Format::Gzip {
        let own: &[(&str, &str, i32)] = match format {
            Format::Deflate | Format::Zlib => {
                &[("dictionary", "level", 6), ("dictionary-level-1", "level", 1)]
            }
            Format::Zstd | Format::ZstdFile => &[
                ("dictionary", "ZSTD_c_compressionLevel", 3),
                ("dictionary-level-19", "ZSTD_c_compressionLevel", 19),
            ],
            _ => &[
                ("dictionary", "BROTLI_PARAM_QUALITY", 11),
                ("dictionary-quality-5", "BROTLI_PARAM_QUALITY", 5),
            ],
        };
        for (name, option, value) in own {
            let mut setting = Setting::of(*name, &[(option, *value)]);
            if format == Format::BrotliLarge {
                setting.options.insert("BROTLI_PARAM_LARGE_WINDOW".to_string(), Value::from(1));
            }
            settings.push(Setting { dictionary: Known::Part, ..setting });
        }
    }
    settings
}

/// Three levels with the dictionary that a text of Zstandard's tests has.
fn own_dictionary_settings() -> Vec<Setting> {
    let of = |level: i32| {
        let name = format!("own-dictionary-level-{level}");
        Setting { dictionary: Known::Own, ..Setting::of(name, &[("ZSTD_c_compressionLevel", level)]) }
    };
    [1, 3, 19].map(of).into()
}

/// Every level; every strategy with a level of each of zlib's three algorithms; every window and amount of memory; and every
/// kind of flush.
fn zlib_settings() -> Vec<Setting> {
    let levels = (0..10).map(|level| Setting::of(format!("level-{level}"), &[("level", level)]).for_large());
    let strategies = (1..5).flat_map(|strategy| {
        [1, 5, 9].map(|level| {
            let options = [("level", level), ("strategy", strategy)];
            Setting::of(format!("level-{level}-strategy-{strategy}"), &options)
        })
    });
    let windows = (9..15).map(|bits| Setting::of(format!("window-{bits}"), &[("windowBits", bits)]));
    let memory = (1..10).map(|level| Setting::of(format!("memory-{level}"), &[("memLevel", level)]));
    let flushes = Setting::flushed(&ZLIB_FLUSHES, &[("level", 6)]);
    levels.chain(strategies).chain(windows).chain(memory).chain(flushes).collect()
}

/// Every quality; and with one of those that look for repetitions, and one that weighs what they cost, every window and
/// block size, every kind of text, distances with every number of postfix bits, a size that is said before, and every
/// kind of flush.
fn brotli_settings() -> Vec<Setting> {
    let quality = |quality: i32| ("BROTLI_PARAM_QUALITY", quality);
    let qualities = (0..12).map(|q| Setting::of(format!("quality-{q}"), &[quality(q)]).for_large());
    let windows = (10..25)
        .map(|bits| Setting::of(format!("window-{bits}"), &[quality(5), ("BROTLI_PARAM_LGWIN", bits)]));
    let blocks = (16..25)
        .map(|bits| Setting::of(format!("block-{bits}"), &[quality(5), ("BROTLI_PARAM_LGBLOCK", bits)]));
    let modes = [(1, 5), (2, 5), (1, 10), (2, 10)].map(|(mode, q)| {
        Setting::of(format!("quality-{q}-mode-{mode}"), &[quality(q), ("BROTLI_PARAM_MODE", mode)])
    });
    let distances = (0..4).flat_map(|postfix| {
        [(0, 5), (15, 5), (15, 10)].map(|(direct, q)| {
            let options =
                [quality(q), ("BROTLI_PARAM_NPOSTFIX", postfix), ("BROTLI_PARAM_NDIRECT", direct << postfix)];
            Setting::of(format!("quality-{q}-postfix-{postfix}-direct-{}", direct << postfix), &options)
        })
    });
    let plain = [("BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING", 1), quality(5)];
    let plain = [Setting::of("no-context-modeling", &plain)];
    let hints = [(1, 5), (1 << 30, 5), (1 << 30, 9)].map(|(size, q)| {
        Setting::of(format!("quality-{q}-size-hint-{size}"), &[quality(q), ("BROTLI_PARAM_SIZE_HINT", size)])
    });
    let flushes = Setting::flushed(&BROTLI_FLUSHES, &[quality(5)]);
    let all = qualities.chain(windows).chain(blocks).chain(modes).chain(distances);
    all.chain(plain).chain(hints).chain(flushes).collect()
}

/// Large windows (RFC 9841 §6), as far as the reference decoder takes them.
fn large_settings() -> Vec<Setting> {
    let of = |(bits, quality): (i32, i32)| {
        let options = [
            ("BROTLI_PARAM_LARGE_WINDOW", 1),
            ("BROTLI_PARAM_LGWIN", bits),
            ("BROTLI_PARAM_QUALITY", quality),
        ];
        Setting::of(format!("quality-{quality}-window-{bits}"), &options).for_large()
    };
    [10, 16, 24, 25, 26, 27, 28, 29, 30].into_iter().flat_map(|bits| [(bits, 1), (bits, 9)]).map(of).collect()
}

/// Every level, with some of those below 0, whose number is how much faster they are; every strategy, window and shortest
/// match; the other parameters of a search, and those of the search for long distances, at their least and most; the parts
/// of a frame that may be there or not; two threads; and a flush.
fn zstd_settings() -> Vec<Setting> {
    let level = |level: i32| ("ZSTD_c_compressionLevel", level);
    let levels = [-131_072, -100, -5, -1].into_iter().chain(1..23);
    let levels = levels.map(|n| Setting::of(format!("level-{n}"), &[level(n)]).for_large());
    let of = |(name, option, value, n): (&str, &str, i32, i32)| {
        Setting::of(format!("level-{n}-{name}-{value}"), &[level(n), (option, value)])
    };
    let strategies = (1..10).map(|n| ("strategy", "ZSTD_c_strategy", n, 3));
    let windows = (10..28).flat_map(|bits| [3, 19].map(|n| ("window", "ZSTD_c_windowLog", bits, n)));
    let shortest = (3..8).flat_map(|size| [1, 6, 16].map(|n| ("shortest", "ZSTD_c_minMatch", size, n)));
    let others = [
        ("hashes", "ZSTD_c_hashLog", 6, 5),
        ("hashes", "ZSTD_c_hashLog", 30, 5),
        ("chains", "ZSTD_c_chainLog", 6, 9),
        ("chains", "ZSTD_c_chainLog", 30, 9),
        ("searches", "ZSTD_c_searchLog", 1, 9),
        ("searches", "ZSTD_c_searchLog", 30, 9),
        ("target", "ZSTD_c_targetLength", 1, 16),
        ("target", "ZSTD_c_targetLength", 131_072, 16),
        ("size", "ZSTD_c_contentSizeFlag", 0, 3),
        ("checksum", "ZSTD_c_checksumFlag", 1, 3),
        ("threads", "ZSTD_c_nbWorkers", 2, 3),
    ];
    let one_by_one = strategies.chain(windows).chain(shortest).chain(others).map(of);
    // The largest table for long distances has 2^30 entries, and takes 8 GB.
    let long = [("least", [6, 4, 1, 0]), ("most", [24, 4_096, 8, 25]), ("some", [12, 32, 3, 4])].map(
        |(name, values)| {
            let names = ["HashLog", "MinMatch", "BucketSizeLog", "HashRateLog"]
                .map(|name| format!("ZSTD_c_ldm{name}"));
            let mut options = vec![level(3), ("ZSTD_c_enableLongDistanceMatching", 1)];
            options.extend(names.iter().map(String::as_str).zip(values));
            Setting::of(format!("long-distances-{name}"), &options)
        },
    );
    let flushes = Setting::flushed(&ZSTD_FLUSHES, &[level(3)]);
    levels.chain(one_by_one).chain(long).chain(flushes).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5, FR15: every setting is another one, and the texts are what their names say.
    #[test]
    fn settings_are_all_there_is() {
        let count = |format: Format| {
            let settings = settings(format);
            for (i, one) in settings.iter().enumerate() {
                let is_new = |other: &Setting| {
                    other.name != one.name
                        && (&other.options, other.dictionary, other.flush)
                            != (&one.options, one.dictionary, one.flush)
                };
                assert!(settings[..i].iter().all(is_new), "{}", one.name);
            }
            settings.len()
        };
        assert_eq!(FORMATS.map(|(format, _)| count(format)), [43, 43, 41, 60, 20, 103]);
        let of_large = |format: Format| settings(format).iter().filter(|one| one.is_for_large).count();
        assert_eq!(FORMATS.map(|(format, _)| of_large(format)), [10, 10, 10, 12, 18, 26]);
        for Text { name, bytes, window, .. } in made(&Inputs::default()).unwrap() {
            let size = name.rsplit('-').next().and_then(|size| size.parse::<usize>().ok());
            if name.starts_with("again-after-") {
                let window = 1 << window.unwrap();
                assert_eq!((size, bytes.len()), (Some(window), window + 600), "{name}");
                for (i, distance) in distances(window).into_iter().enumerate() {
                    let first = &bytes[100 * i..][..40];
                    assert_eq!(first, &bytes[100 * i + distance..][..40], "{name}, {distance}");
                    // There is no other place that they could be copied from.
                    let places = bytes.windows(40).filter(|bytes| *bytes == first).count();
                    assert_eq!(places, 2, "{name}, {distance}");
                }
            } else if let Some(size) = size {
                assert!((size..size + 5).contains(&bytes.len()), "{name}: {}", bytes.len());
            }
        }
    }

    /// spec 062 FR3: a stream that decodes to the text is still wrong when no compressor may write it by the text, and a frame of Zstandard when nobody may give it to the public. An answer that doesn't say so is no answer.
    #[test]
    fn streams_that_nobody_writes_are_no_pass() {
        let passes = |format: Format, more: Value| {
            let case = Case {
                id: "one".to_string(),
                request: json!({ "format": format, "data": "789c0300", "written": true }),
                expected: json!({ "size": 1, "crc32": 7 }),
            };
            let mut answer = json!({ "ended": "done", "used": 4, "seen": 4, "size": 1, "crc32": 7 });
            for (field, value) in more.as_object().unwrap() {
                answer[field] = value.clone();
            }
            Encoders::of("encoders", made).judge(&case, &answer) == Verdict::pass()
        };
        assert!(
            passes(Format::Deflate, json!({ "written": true }))
                && !passes(Format::Zlib, json!({ "written": false }))
        );
        assert!(passes(Format::Zstd, json!({ "written": true, "public": true })));
        for wrong in [
            json!({}),
            json!({ "written": true }),
            json!({ "written": true, "public": false }),
            json!({ "written": false, "public": true }),
        ] {
            assert!(!passes(Format::Zstd, wrong.clone()), "{wrong}");
        }
    }

    /// spec 062 FR5, spec 002 FR13: only the whole text is right, from all of the stream.
    #[test]
    fn another_output_is_no_pass() {
        let case = Case {
            id: "zlib/one-byte/level-6".to_string(),
            request: json!({ "format": "zlib", "data": "789c0300" }),
            expected: json!({ "size": 1, "crc32": 7 }),
        };
        let answer = json!({ "ended": "done", "used": 4, "seen": 4, "size": 1, "crc32": 7 });
        let passes = |field: &str, value: Value| {
            let mut answer = answer.clone();
            answer[field] = value;
            Encoders::of("encoders", made).judge(&case, &answer) == Verdict::pass()
        };
        assert!(passes("ended", json!("done")));
        assert!(!passes("ended", json!("needsInput")) && !passes("used", json!(3)));
        assert!(!passes("size", json!(2)) && !passes("crc32", json!(8)) && !passes("crc32", Value::Null));
    }
}
