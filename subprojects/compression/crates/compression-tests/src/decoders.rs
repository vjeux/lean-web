//! The decoders of the pinned Node on streams that nobody wrote (spec 062 FR5): the ones that its encoders write from random
//! texts with random settings, and ones that no encoder writes, most of them damaged. Both have to end in the same way, after the
//! same bytes, with the same output.

use anyhow::Result;
use conformance::{Program, Worker};
use serde_json::{Map, Value};

use crate::case::{Case, Decoded, Format, Hex, ask, crc32};
use crate::compare::{self, Compared, Difference, Options};
use crate::encoders::{BROTLI_FLUSHES, ZLIB_FLUSHES, ZSTD_FLUSHES};
use crate::node::{self, LIMITS, Node};
use crate::random::{Random, damage, text};
use crate::shared::Known;
use crate::{brotli, deflate, zstd};

pub fn run(options: &Options) -> Result<bool> {
    let node = node::program(options.input("node")?)?;
    let versions = Node::new(node.clone(), LIMITS).versions()?;
    let version = |name: &str| versions.get(name).map_or("unknown", String::as_str);
    println!(
        "which has zlib {}, Brotli {}, Zstandard {}",
        version("zlib"),
        version("brotli"),
        version("zstd")
    );
    compare::run(options, || Ok(Sides::new(&options.runner(), &node)))
}

pub struct Sides {
    pub ours: Worker,
    theirs: Node,
}

impl compare::Sides for Sides {
    type Case = Case;

    fn fresh(&mut self, random: &mut Random) -> Result<(Case, Compared)> {
        let (case, content) = self.next(random)?;
        let compared = match self.compare(&case)? {
            Compared::Alike(_) | Compared::Known(_) if !self.gives(&case, content.as_deref())? => {
                let (ours, theirs) = self.ask(&case)?;
                different("content than was written", &ours, &theirs)
            }
            compared => compared,
        };
        Ok((case, compared))
    }

    fn compare(&mut self, case: &Case) -> Result<Compared> {
        judged(case, &mut |case| self.ask(case))
    }

    fn kind(case: &Case) -> String {
        format!("{:?}", case.format).to_lowercase()
    }

    fn bytes(case: &mut Case) -> &mut Vec<u8> {
        &mut case.data.0
    }
}

/// What two answers about a case come to. `ask` gives both for any case: of an error the bytes before it are asked about too.
fn judged(case: &Case, ask: &mut impl FnMut(&Case) -> Result<(Decoded, Decoded)>) -> Result<Compared> {
    let (ours, theirs) = ask(case)?;
    let output = |decoded: &Decoded| (decoded.size, decoded.crc32);
    // Node takes what follows a member or a frame for the next one: it is asked about this one.
    let is_one = matches!(case.format, Format::Gzip | Format::Zstd);
    if is_one && ours.ended == "done" && ours.used < case.data.0.len() {
        return judged(&cut(case, ours.used), ask);
    }
    let what = match ours.ended.as_str() {
        ended
            if known(ended).is_some()
                && (theirs.seen > ours.seen || !node::is_called(ended, &theirs.ended)) =>
        {
            return Ok(Compared::Known(known(ended).unwrap_or_default()));
        }
        ended if !node::is_called(ended, &theirs.ended) => "end",
        "done" if ours.used != theirs.used => "number of bytes used",
        "done" | "needsInput" if output(&ours) != output(&theirs) => "output",
        "done" | "needsInput" => return Ok(Compared::Alike(ours.ended)),
        _ if ours.seen != theirs.seen => "place where the error is seen",
        // The bytes before the one that shows the error ask for more, and give the same output.
        _ => {
            let before = cut(case, ours.seen.saturating_sub(1));
            let is_first = ours.seen == 0;
            match if is_first { Compared::Alike(String::new()) } else { judged(&before, ask)? } {
                Compared::Known(name) => return Ok(Compared::Known(name)),
                // A part of a file may be a whole one.
                Compared::Alike(ended)
                    if is_first
                        || ended == "needsInput"
                        || case.format == Format::ZstdFile && ended == "done" =>
                {
                    return Ok(Compared::Alike(ours.ended));
                }
                Compared::Alike(_) => "end before the error",
                Compared::Different(difference) => return Ok(Compared::Different(difference)),
            }
        }
    };
    Ok(different(what, &ours, &theirs))
}

/// The case of `tests/profiles/` that says what Zstandard's reference decoder lets through where the text has this error: Node's section of `DIFFERENCES.md` has them.
fn known(ended: &str) -> Option<&'static str> {
    match ended {
        "error.literalsStream" => Some("rfc8878/literals-left-over"),
        "error.windowOffset" => Some("rfc8878/offset-beyond-the-window"),
        "error.tableEnd" => Some("rfc8878/table-after-its-block"),
        _ => None,
    }
}

fn different(what: &str, ours: &Decoded, theirs: &Decoded) -> Compared {
    let shown = |decoded: &Decoded| format!("{decoded:?}");
    Compared::Different(Difference { what: what.to_string(), ours: shown(ours), theirs: shown(theirs) })
}

impl Sides {
    pub fn new(runner: &Program, node: &Program) -> Sides {
        Sides { ours: Worker::new(runner.clone(), LIMITS), theirs: Node::new(node.clone(), LIMITS) }
    }

    /// A stream that nobody wrote, and what it decodes to when that is known from writing it.
    fn next(&mut self, random: &mut Random) -> Result<(Case, Option<Vec<u8>>)> {
        let formats = [
            Format::Deflate,
            Format::Zlib,
            Format::Gzip,
            Format::Brotli,
            Format::Brotli,
            Format::BrotliLarge,
            Format::Zstd,
            Format::Zstd,
            Format::ZstdFile,
        ];
        let format = *random.pick(&formats);
        let has_dictionary = format != Format::Gzip && random.percent(if format.is_zstd() { 40 } else { 15 });
        self.write(random, format, has_dictionary)
    }

    /// A stream of a format, with a dictionary or without one.
    pub fn write(
        &mut self,
        random: &mut Random,
        format: Format,
        has_dictionary: bool,
    ) -> Result<(Case, Option<Vec<u8>>)> {
        if format.is_zstd() {
            return self.write_zstd(random, format, has_dictionary);
        }
        let is_brotli = matches!(format, Format::Brotli | Format::BrotliLarge);
        let dictionary = has_dictionary.then(|| Hex(text(random)));
        let mut content = None;
        let mut stream = if format == Format::Deflate && random.percent(70) {
            deflate::stream(random)
        } else if is_brotli && random.percent(5) {
            // A word of the static dictionary; one transformation in ten is none.
            let length = random.within(4, 24);
            let index = random.below(1 << brotli::WORD_BITS[length]);
            brotli::words(length, random.below(brotli::TRANSFORMS + 12), std::iter::once(index))
        } else if is_brotli && random.percent(70) {
            let known = Known::of(dictionary.as_ref().map_or(&[][..], |Hex(known)| known));
            brotli::stream(random, format == Format::BrotliLarge, &known)
        } else {
            let text = text(random);
            content = Some(text.clone());
            self.encode(random, format, dictionary.as_ref(), text)?
        };
        if format == Format::Gzip && random.percent(50) {
            stream = with_fields(random, &stream);
        }
        if random.percent(60) {
            stream = damage(random, &stream);
            content = None;
        }
        // Now and then the reader has another dictionary than the writer, or none.
        let dictionary = match dictionary {
            Some(_) if random.percent(20) => {
                content = None;
                random.percent(50).then(|| Hex(text(random)))
            }
            own => own,
        };
        Ok((Case { format, data: Hex(stream), dictionary }, content))
    }

    /// Frames of Zstandard, one or for a file up to three.
    fn write_zstd(
        &mut self,
        random: &mut Random,
        format: Format,
        has_dictionary: bool,
    ) -> Result<(Case, Option<Vec<u8>>)> {
        let mut dictionary =
            if has_dictionary { zstd::Dictionary::random(random) } else { zstd::Dictionary::none() };
        let count = if format == Format::ZstdFile { random.within(1, 3) } else { 1 };
        let (mut stream, mut content) = (Vec::new(), Some(Vec::new()));
        for _ in 0..count {
            let frame = if random.percent(75) {
                zstd::frame(random, &dictionary)
            } else {
                let known = (!dictionary.bytes.is_empty()).then(|| Hex(dictionary.bytes.clone()));
                let text = text(random);
                let bytes = self.encode(random, Format::Zstd, known.as_ref(), text.clone())?;
                zstd::Frame { bytes, content: Some(text) }
            };
            stream.extend(frame.bytes);
            content = content.zip(frame.content).map(|(before, after)| [before, after].concat());
        }
        if random.percent(50) {
            stream = damage(random, &stream);
            content = None;
        }
        // Now and then the reader has another dictionary, or a damaged one.
        if has_dictionary && random.percent(15) {
            content = None;
            match random.percent(50) {
                true => dictionary = zstd::Dictionary::random(random),
                false => dictionary.bytes = damage(random, &dictionary.bytes),
            }
        }
        let bytes = dictionary.bytes;
        let case = Case { format, data: Hex(stream), dictionary: (!bytes.is_empty()).then_some(Hex(bytes)) };
        Ok((case, content))
    }

    /// What Node's encoder of a format makes of a text, with random settings.
    pub fn encode(
        &mut self,
        random: &mut Random,
        format: Format,
        dictionary: Option<&Hex>,
        text: Vec<u8>,
    ) -> Result<Vec<u8>> {
        let is_brotli = matches!(format, Format::Brotli | Format::BrotliLarge);
        let (format, flushes) = match is_brotli {
            true => (format, &BROTLI_FLUSHES[..]),
            false if format.is_zstd() => (Format::Zstd, &ZSTD_FLUSHES[..]),
            false => (format, &ZLIB_FLUSHES[..]),
        };
        let flush = random.percent(20).then(|| *random.pick(flushes));
        let options = match is_brotli {
            true => brotli_options(random, format, flush.is_some()),
            false if format.is_zstd() => zstd_options(random),
            false => zlib_options(random),
        };
        self.theirs.encode(format, options, flush, dictionary, text)
    }

    /// Whether a stream decodes to what it was written from, if that is known.
    fn gives(&mut self, case: &Case, content: Option<&[u8]>) -> Result<bool> {
        let Some(content) = content else { return Ok(true) };
        let ours = ask(&mut self.ours, case, "reference")?;
        Ok((ours.ended.as_str(), ours.size, ours.crc32) == ("done", content.len(), crc32(content)))
    }

    /// What both make of a case.
    fn ask(&mut self, case: &Case) -> Result<(Decoded, Decoded)> {
        Ok((ask(&mut self.ours, case, "reference")?, self.theirs.decode(case)?))
    }
}

/// Settings for zlib's encoder.
fn zlib_options(random: &mut Random) -> Map<String, Value> {
    let options = [
        ("level", random.below(10)),
        ("strategy", random.below(5)),
        ("memLevel", random.within(1, 9)),
        ("windowBits", random.within(9, 15)),
    ];
    options.into_iter().map(|(name, value)| (name.to_string(), Value::from(value))).collect()
}

/// Settings for Zstandard's, by the names of Node's constants.
fn zstd_options(random: &mut Random) -> Map<String, Value> {
    let level = match random.below(10) {
        0 => -*random.pick(&[1, 5, 50]),
        _ => i32::try_from(random.within(1, 22)).unwrap_or(1),
    };
    let mut options = vec![("compressionLevel", level)];
    let others = [
        ("windowLog", 10, 20),
        ("strategy", 1, 9),
        ("minMatch", 3, 7),
        ("checksumFlag", 0, 1),
        ("contentSizeFlag", 0, 1),
    ];
    for (name, least, most) in others {
        if random.percent(35) {
            options.push((name, i32::try_from(random.within(least, most)).unwrap_or(0)));
        }
    }
    if random.percent(10) {
        options.push(("enableLongDistanceMatching", 1));
    }
    options.into_iter().map(|(name, value)| (format!("ZSTD_c_{name}"), Value::from(value))).collect()
}

/// Settings for Brotli's, by the names of Node's constants. With one of the two highest qualities, an encoder that does not
/// get all of a text at once takes memory for all of its window: 8 GB for one of 30 bits.
fn brotli_options(random: &mut Random, format: Format, is_flushed: bool) -> Map<String, Value> {
    let is_large = format == Format::BrotliLarge;
    let postfix = random.below(4);
    let options = [
        ("BROTLI_PARAM_QUALITY", random.below(if is_large && is_flushed { 10 } else { 12 })),
        ("BROTLI_PARAM_MODE", random.below(3)),
        ("BROTLI_PARAM_LGWIN", random.within(10, if is_large { 30 } else { 24 })),
        ("BROTLI_PARAM_LARGE_WINDOW", usize::from(is_large)),
        ("BROTLI_PARAM_NPOSTFIX", postfix),
        ("BROTLI_PARAM_NDIRECT", random.below(16) << postfix),
        ("BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING", random.below(2)),
    ];
    options.into_iter().map(|(name, value)| (name.to_string(), Value::from(value))).collect()
}

/// The case with only the first `size` bytes.
fn cut(case: &Case, size: usize) -> Case {
    let mut case = case.clone();
    case.data.0.truncate(size);
    case
}

/// A gzip member with other fields in its header (RFC 1952 §2.3), and most of the time their right CRC.
fn with_fields(random: &mut Random, member: &[u8]) -> Vec<u8> {
    let flags = u8::try_from(random.below(32)).unwrap_or(0);
    let mut header = vec![0x1f, 0x8b, 8, flags];
    header.extend((0..6).map(|_| random.byte()));
    if flags & 4 != 0 {
        let size = random.below(6);
        header.extend([u8::try_from(size).unwrap_or(0), 0]);
        header.extend((0..size).map(|_| random.byte()));
    }
    for flag in [8, 16] {
        if flags & flag != 0 {
            header.extend((0..random.below(6)).map(|_| random.byte().max(1)));
            header.push(0);
        }
    }
    if flags & 2 != 0 {
        header.extend(&crc32(&header).to_le_bytes()[..2]);
    }
    header.extend(&member[10..]);
    header
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: a case is written as it is read, so that `--case` runs what was found.
    #[test]
    fn cases_are_kept_whole() {
        let case = Case {
            format: Format::Zlib,
            data: Hex(vec![0x78, 0x9c, 0]),
            dictionary: Some(Hex(b"Hello".to_vec())),
        };
        let text = serde_json::to_string(&case).unwrap();
        assert_eq!(text, r#"{"format":"zlib","data":"789c00","dictionary":"48656c6c6f"}"#);
        assert_eq!(serde_json::from_str::<Case>(&text).unwrap(), case);
        assert_eq!(cut(&case, 1).data.0, [0x78]);
        assert!(crate::case::read_hex("0g").is_err() && crate::case::read_hex("000").is_err());
    }

    /// spec 004 FR6, spec 062 FR5: of two answers that are the same but for one thing this says what it is: how the stream ends, how much of it was used, what came out, and where an error is seen, of which the bytes before
    /// it are asked about too.
    #[test]
    fn wrong_decodings_are_refused() {
        let answer = |ended: &str, used: usize, seen: usize| Decoded {
            ended: ended.to_string(),
            used,
            seen,
            size: 3,
            crc32: 7,
            output: None,
        };
        let case = Case { format: Format::Zlib, data: Hex(vec![0; 9]), dictionary: None };
        // What is said of all of the data, and of less of it.
        let ask = |whole: [&Decoded; 2], less: [&Decoded; 2]| {
            let compared = judged(&case, &mut |own| {
                let [ours, theirs] = if own.data.0.len() == 9 { whole } else { less };
                Ok((ours.clone(), theirs.clone()))
            });
            match compared.unwrap() {
                Compared::Alike(_) => "alike".to_string(),
                Compared::Known(name) => name.to_string(),
                Compared::Different(difference) => difference.what,
            }
        };
        let done = answer("done", 5, 5);
        let more = answer("needsInput", 9, 9);
        assert_eq!(ask([&done, &done], [&more, &more]), "alike");
        for (theirs, what) in [
            (Decoded { used: 6, ..done.clone() }, "number of bytes used"),
            (Decoded { size: 4, ..done.clone() }, "output"),
            (Decoded { crc32: 8, ..done.clone() }, "output"),
            (answer("error.window", 0, 5), "end"),
            (more.clone(), "end"),
        ] {
            assert_eq!(ask([&done, &theirs], [&more, &more]), what);
            assert_eq!(ask([&theirs, &done], [&more, &more]), what);
        }
        let error = answer("error.window", 0, 5);
        assert_eq!(ask([&error, &error], [&more, &more]), "alike");
        assert_eq!(
            ask([&error, &answer("error.window", 0, 6)], [&more, &more]),
            "place where the error is seen"
        );
        assert_eq!(ask([&error, &answer("error.checksum", 0, 5)], [&more, &more]), "end");
        assert_eq!(ask([&error, &error], [&done, &done]), "end before the error");
        assert_eq!(ask([&error, &error], [&more, &Decoded { size: 4, ..more.clone() }]), "output");
        // What is known of Zstandard is that Node goes on, and not that it stops elsewhere.
        let left = answer("error.literalsStream", 0, 5);
        assert_eq!(ask([&left, &done], [&more, &more]), "rfc8878/literals-left-over");
        assert_eq!(
            ask([&left, &Decoded { seen: 4, ..left.clone() }], [&more, &more]),
            "place where the error is seen"
        );
        assert_eq!(ask([&done, &left], [&more, &more]), "end");
    }
}
