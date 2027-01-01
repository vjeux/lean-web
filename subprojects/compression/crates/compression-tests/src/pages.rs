//! The comparison with the pinned browsers (spec 062 FR5, FR13, FR16): what a page gets of streams and bodies that nobody wrote, and what the library gives by the
//! rules of that browser. Before that, each browser is held to what the cases of `tests/profiles/` say of it. And what a page gets when it compresses (FR17): the same bytes as here, in the same pieces.

use anyhow::{Context as _, Result};
use browsers::Kind;
use serde::Deserialize;
use serde_json::json;
use sha2::{Digest as _, Sha256};

use crate::case::{Decoded, Format, Hex, answer, crc32};
use crate::compare::{self, Compared, Difference, Options};
use crate::page::{Case, Page, Seen};
use crate::random::{Random, damage, text};
use crate::shared::Known;
use crate::{brotli, decoders, driver, node, profiles, zstd};

/// The names of `DecompressionStream` for its formats, and which browsers have them.
const STREAMS: [(&str, Format, &[Kind]); 4] = [
    ("deflate", Format::Zlib, &[Kind::Chromium, Kind::Firefox, Kind::Webkit]),
    ("deflate-raw", Format::Deflate, &[Kind::Chromium, Kind::Firefox, Kind::Webkit]),
    ("gzip", Format::Gzip, &[Kind::Chromium, Kind::Firefox, Kind::Webkit]),
    ("brotli", Format::Brotli, &[Kind::Firefox]),
];

/// The names of `CompressionStream` for its formats in the browsers.
const ENCODERS: [(Kind, &[&str]); 3] = [
    (Kind::Chromium, &["deflate", "deflate-raw", "gzip"]),
    (Kind::Firefox, &["deflate", "deflate-raw", "gzip", "brotli"]),
    (Kind::Webkit, &["deflate", "deflate-raw", "gzip"]),
];

/// Those for which the decoder of `DecompressionStream` is here with its pieces: all that there are.
const WITH_PIECES: [&str; 4] = ["deflate", "deflate-raw", "gzip", "brotli"];

/// The names of codings, with a format whose streams are bodies in them.
const CODINGS: [(&str, Format); 13] = [
    ("gzip", Format::Gzip),
    ("gzip", Format::Gzip),
    ("x-gzip", Format::Gzip),
    ("GZip", Format::Gzip),
    ("deflate", Format::Zlib),
    // Without its wrapper.
    ("deflate", Format::Deflate),
    ("br", Format::Brotli),
    ("br", Format::Brotli),
    ("zstd", Format::ZstdFile),
    ("zstd", Format::ZstdFile),
    ("Zstd", Format::Zstd),
    // No browser has these.
    ("compress", Format::Zlib),
    ("identity", Format::Gzip),
];

/// The media types of bodies: two that say of a body in `gzip` that it is a file, which WebKit then gives as it came, as they are written and not quite so, and others.
const MEDIA_TYPES: [&str; 12] = [
    "application/gzip",
    "application/x-gzip",
    "application/gzip; charset=utf-8",
    "application/gzip ;x",
    "Application/GZIP",
    "application/x-gzip;",
    "application/gzip2",
    "application/x-gunzip",
    "application/x-compress",
    "text/html",
    "text/plain; application/gzip",
    "application/gzip, text/plain",
];

/// The first bytes of the codings with a dictionary (RFC 9842 §4, §5).
const DCB: [u8; 4] = [0xff, 0x44, 0x43, 0x42];
const DCZ: [u8; 8] = [0x5e, 0x2a, 0x4d, 0x18, 0x20, 0, 0, 0];

/// How many bodies get the same dictionary: a browser takes some time to keep one.
const FOR_ONE_DICTIONARY: usize = 60;

/// What the library gives for the chunks of a page: the pieces for each and for the end, up to where the stream fails, and what is said then.
#[derive(Deserialize)]
struct Pieces {
    pieces: Vec<Vec<Hex>>,
    #[serde(default)]
    message: Option<String>,
}

/// What Chromium puts before the message of an error with which a stream of so many chunks fails while a method of the page's writer runs. The first chunk waits until the stream has started, and so nobody's call runs any more when it
/// is transformed; each one after it is transformed within `write`, for the page has asked for a piece by then, and the end is made within `close`.
fn call_of(failed: usize, chunks: usize) -> String {
    let method = match failed {
        0 => return String::new(),
        _ if failed < chunks => "write",
        _ => "close",
    };
    format!("Failed to execute '{method}' on 'WritableStreamDefaultWriter': ")
}

impl Pieces {
    /// What a page of a browser sees of it that wrote so many chunks and got so many pieces of the last one. It always waits for one, so it gets the first; the others are lost when the stream fails before it has asked for them.
    fn seen(self, kind: Kind, chunks: usize, last: usize) -> Seen {
        let Pieces { mut pieces, message } = self;
        let call =
            if kind == Kind::Chromium { call_of(pieces.len().max(1) - 1, chunks) } else { String::new() };
        if let Some(own) = pieces.last_mut().filter(|_| message.is_some()) {
            own.truncate(last.max(1));
        }
        let all: Vec<u8> = pieces.iter().flatten().flat_map(|Hex(piece)| piece).copied().collect();
        Seen {
            ended: if message.is_some() { "error" } else { "done" }.to_string(),
            size: all.len(),
            crc32: crc32(&all),
            pieces: pieces.iter().map(|all| all.iter().map(|Hex(piece)| piece.len()).collect()).collect(),
            message: message.map(|message| format!("TypeError: {call}{message}")),
        }
    }
}

struct Sides {
    /// The name of the rules of the browser's content codings.
    rules: String,
    decoders: decoders::Sides,
    page: Page,
    /// The dictionary that is written with, and for how many more bodies.
    own: Option<(Vec<u8>, usize)>,
}

pub fn run(options: &Options) -> Result<bool> {
    let kind = Kind::named(&options.name)?;
    let node = options.input("node")?;
    let program = node::program(node)?;
    let directory = options.input(&options.name)?;
    // Its streams are zlib's, and zlib is the system's (spec 062 FR14).
    let libraries = match kind {
        Kind::Webkit => Some(driver::zlib_of_the_system(options.input("ubuntu-zlib")?)?),
        _ => None,
    };
    let page = || Page::new(kind, directory, node, libraries.clone());
    if options.cases.is_empty() {
        let held = profiles::held(&options.name, &mut page()?)
            .with_context(|| format!("{} does not do what a case says of it", options.name))?;
        println!("{held} cases of tests/profiles say what it does, and it does so");
        let told =
            told(kind, &options.name, &mut page()?, &mut decoders::Sides::new(&options.runner(), &program))?;
        println!("{told} names of formats and chunks of each kind are told what the library says");
    }
    let sides = || {
        let decoders = decoders::Sides::new(&options.runner(), &program);
        Ok(Sides { rules: options.name.clone(), decoders, page: page()?, own: None })
    };
    let is_same = !options.cases.is_empty() || in_one_chunk(&mut sides()?)?;
    Ok(compare::run(options, sides)? && is_same)
}

/// So many bytes, when there is hardly anything to copy, are more than two of Brotli's meta-blocks, which end at 2²⁰ literals and where a block of 2¹⁸ bytes does.
const LONG: usize = 2_700_000;

/// Hold the encoders to a browser's for one chunk that is longer than any text of the search, where a call ends several meta-blocks (spec 062 FR17).
fn in_one_chunk(sides: &mut Sides) -> Result<bool> {
    let mut random = Random(1);
    let data: Vec<u8> = (0..LONG).map(|_| b'0' + random.byte() % 64).collect();
    let kind = sides.page.kind;
    let formats = ENCODERS.iter().find(|(own, _)| *own == kind).map_or(&[][..], |(_, formats)| formats);
    let mut is_same = true;
    for format in formats {
        let case = Case { to: Some(format.to_string()), data: Hex(data.clone()), ..Case::default() };
        match compare::Sides::compare(sides, &case)? {
            Compared::Different(own) => {
                println!("{LONG} bytes in one chunk come to another {} in {format}", own.what);
                is_same = false;
            }
            _ => println!("{LONG} bytes in one chunk come to the same pieces in {format}"),
        }
    }
    Ok(is_same)
}

impl Sides {
    /// What the page would see by the rules here, and how the decoding ended, for a body that comes so.
    fn ours(&mut self, case: &Case, comes: Comes) -> Result<(Seen, String)> {
        let request = match &case.format {
            Some(name) => {
                let format = STREAMS.iter().find(|(known, ..)| known == name).map(|(_, format, _)| format);
                json!({ "format": format, "data": case.data, "rules": "reference" })
            }
            None => {
                let mut request = request(case, &self.rules, comes);
                if self.page.kind == Kind::Webkit {
                    request["first"] = json!(self.page.first());
                }
                request
            }
        };
        let Decoded { ended, used, size, crc32, .. } = answer(self.decoders.ours.ask(&request)?)?;
        // "If the end of the compressed input has been reached and there is additional input, throw a TypeError."
        let is_whole = ended == "done" && (case.format.is_none() || used == case.data.0.len());
        let seen = match is_whole {
            true => Seen { ended: ended.clone(), size, crc32, ..Seen::default() },
            false => Seen { ended: "error".to_string(), ..Seen::default() },
        };
        Ok((seen, ended))
    }

    /// What the encoder or the decoder here gives for the chunks of a page.
    fn through(&mut self, case: &Case) -> Result<Pieces> {
        let mut request = json!({ "rules": self.rules, "chunks": case.cut() });
        match &case.to {
            Some(to) => (request["format"], request["to"]) = (json!("compress"), json!(to)),
            None => (request["format"], request["from"]) = (json!("decompress"), json!(case.format)),
        }
        answer(self.decoders.ours.ask(&request)?)
    }

    /// A long body in a coding, often with less than all of it or with a damage somewhere.
    fn long(&mut self, random: &mut Random, format: Format) -> Result<Vec<u8>> {
        let size = random.within(4_000, 60_000);
        let mut content = Vec::new();
        while content.len() < size {
            content.extend(text(random));
            content.push(random.byte());
        }
        let mut body = self.decoders.encode(random, format, None, content)?;
        if random.percent(60) {
            body.truncate(random.below(body.len() + 1));
        }
        if random.percent(15) {
            body = damage(random, &body);
        }
        Ok(body)
    }

    /// A body in one of the codings with a dictionary, which is one that others before it had.
    fn with_dictionary(&mut self, random: &mut Random) -> Case {
        let (dictionary, left) = match self.own.take() {
            Some((own, left)) if left > 0 => (own, left - 1),
            _ => {
                let mut own = text(random);
                // A browser keeps no empty one.
                own.push(random.byte());
                (own, FOR_ONE_DICTIONARY)
            }
        };
        self.own = Some((dictionary.clone(), left));
        let is_brotli = random.percent(50);
        let stream = if is_brotli {
            brotli::stream(random, false, &Known::of(&dictionary))
        } else {
            let known = zstd::Dictionary::raw(&dictionary);
            (0..random.within(1, 3)).flat_map(|_| zstd::frame(random, &known).bytes).collect()
        };
        let mut hash = Sha256::digest(&dictionary).to_vec();
        if random.percent(5) {
            hash = damage(random, &hash);
        }
        let magic = if is_brotli { &DCB[..] } else { &DCZ[..] };
        let magic = if random.percent(4) { damage(random, magic) } else { magic.to_vec() };
        let stream = if random.percent(50) { damage(random, &stream) } else { stream };
        let data = Hex([magic, hash, stream].concat());
        let coding = if is_brotli { "dcb" } else { "dcz" };
        Case { codings: vec![coding.to_string()], dictionary: Some(Hex(dictionary)), data, ..Case::default() }
    }
}

/// A text that a page compresses. What an encoder does depends on how far back something came before, so it has copies from everywhere, more than a window back too, and some texts are longer than two windows; and
/// on where a chunk ends.
fn to_compress(random: &mut Random, formats: &[&str]) -> Case {
    let size = match random.below(20) {
        0..12 => random.below(3_000),
        12..18 => random.within(3_000, 50_000),
        _ => random.within(50_000, 220_000),
    };
    let mut data: Vec<u8> = Vec::with_capacity(size);
    // How much of it is new.
    let new = *random.pick(&[2, 20, 50, 90]);
    while data.len() < size {
        if data.is_empty() || random.percent(new) {
            let own = text(random);
            let most = random.within(1, 3_000).min(own.len());
            data.extend(&own[..most]);
        } else {
            let least = *random.pick(&[1, 1, 100, 4_000, 32_000]);
            let distance = random.within(least.min(data.len()), data.len());
            let length = *random.pick(&[3, 4, 5, 10, 40, 130, 300, 3_000]);
            let from = data.len() - distance;
            (0..random.within(3, length)).for_each(|i| data.push(data[from + i]));
        }
    }
    data.truncate(size);
    let chunks = cuts(random, size);
    Case { to: Some(random.pick(formats).to_string()), chunks, data: Hex(data), ..Case::default() }
}

/// The names of formats that a page gives to `CompressionStream` and `DecompressionStream`: those that there are, in other letters, and those that there aren't.
const NAMES: [&str; 12] = [
    "gzip",
    "deflate",
    "deflate-raw",
    "brotli",
    "zstd",
    "GZIP",
    "Brotli",
    "gz\u{130}p",
    "",
    "x'y",
    "undefined",
    "deflate ",
];

/// Chunks of each kind, as `page.js` makes them: its kind, how many bytes, whether it is a view. The large ones are those at the limit of a browser's bindings.
const CHUNKS: [(&str, usize, bool, Option<Kind>); 12] = [
    ("buffer", 3, false, None),
    ("buffer", 3, true, None),
    ("buffer", 0, true, None),
    ("shared", 3, false, None),
    ("shared", 3, true, None),
    ("resizable", 3, false, None),
    ("resizable", 3, true, None),
    ("other", 0, false, None),
    ("hasBuffer", 0, false, None),
    ("buffer", 2_145_386_497, true, Some(Kind::Chromium)),
    ("buffer", 2_147_483_648, false, Some(Kind::Firefox)),
    ("buffer", 2_147_483_648, true, Some(Kind::Firefox)),
];

/// Hold a browser to what the library says it throws for each name and each chunk (spec 062 FR17): every question is asked of both. Gives how many there were.
fn told(kind: Kind, rules: &str, page: &mut Page, decoders: &mut decoders::Sides) -> Result<usize> {
    let names = NAMES
        .iter()
        .flat_map(|name| ["compress", "decompress"].map(|side| json!({ "side": side, "name": name })));
    let chunks = CHUNKS.iter().filter(|(.., only)| only.is_none_or(|own| own == kind));
    let chunks =
        chunks.map(|(own, size, view, _)| json!({ "chunk": { "kind": own, "size": size, "view": view } }));
    let mut told = 0;
    for question in names.chain(chunks) {
        let theirs = page.given(&question)?;
        let mut request = question.clone();
        (request["format"], request["rules"]) = (json!("given"), json!(rules));
        #[derive(Deserialize)]
        struct Thrown {
            thrown: Option<String>,
        }
        let Thrown { thrown: ours } = answer(decoders.ours.ask(&request)?)?;
        anyhow::ensure!(ours == theirs, "for {question} it throws {theirs:?}, and the library says {ours:?}");
        told += 1;
    }
    Ok(told)
}

/// Where a page cuts so many bytes into chunks: often nowhere, at a few places, or into many of the same size.
fn cuts(random: &mut Random, size: usize) -> Vec<usize> {
    match random.below(5) {
        0 | 1 => Vec::new(),
        2 => (0..random.within(1, 4)).map(|_| random.below(size + 1)).collect(),
        3 => (0..random.within(1, 60)).map(|_| random.below(900)).collect(),
        _ => {
            let each = *random.pick(&[1, 7, 262, 4_096, 16_384, 65_274]);
            vec![each; (size / each).min(400)]
        }
    }
}

/// What a page gets of a stream chunk by chunk, beside what the encoder or the decoder here gives.
fn written(ours: &Seen, theirs: &Seen) -> Compared {
    let bytes = |seen: &Seen| (seen.ended.clone(), seen.size, seen.crc32);
    let what = if bytes(ours) != bytes(theirs) {
        "stream"
    } else if ours.pieces != theirs.pieces {
        "pieces of the same bytes"
    } else if ours.message != theirs.message {
        "error"
    } else {
        return Compared::Alike(ours.ended.clone());
    };
    Compared::Different(Difference {
        what: what.to_string(),
        ours: format!("{ours:?}"),
        theirs: format!("{theirs:?}"),
    })
}

/// How a body comes over the network, which is not the page's to say.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Comes {
    /// All of it is there when the decoder begins.
    Whole,
    InPieces,
    /// In the smallest ones: Zstandard's reference decoder puts what it has of a Raw_Block into its buffer, which may begin again behind each.
    ByBytes,
}

/// What the library is asked about a body, by the rules of a browser or of the text.
pub fn request(case: &Case, rules: &str, comes: Comes) -> serde_json::Value {
    let mut request = json!({ "format": "body", "codings": case.codings, "data": case.data, "rules": rules });
    if let Some(media_type) = &case.media_type {
        request["type"] = json!(media_type);
    }
    if comes != Comes::Whole {
        request["inPieces"] = json!(true);
    }
    if comes == Comes::ByBytes {
        request["piece"] = json!(1);
    }
    if let Some(Hex(own)) = &case.dictionary {
        request["hash"] = json!(Hex(Sha256::digest(own).to_vec()));
        request["dictionary"] = json!(case.dictionary);
    }
    request
}

/// What a page saw comes to, beside what it would see by the rules here for a body that comes so: how a body came in pieces is not the page's to say.
fn judged(
    theirs: &Seen,
    is_stream: bool,
    mut ours: impl FnMut(Comes) -> Result<(Seen, String)>,
) -> Result<Compared> {
    let (whole, ended) = ours(Comes::Whole)?;
    if whole == *theirs {
        return Ok(Compared::Alike(whole.ended));
    }
    for comes in [Comes::InPieces, Comes::ByBytes] {
        if !is_stream && ours(comes)?.0 == *theirs {
            return Ok(Compared::Alike(format!("{}, since it came in pieces", theirs.ended)));
        }
    }
    let what = if whole.ended == theirs.ended { "output" } else { "end" };
    let (ours, theirs) = (format!("{whole:?} for {ended}"), format!("{theirs:?}"));
    Ok(Compared::Different(Difference { what: what.to_string(), ours, theirs }))
}

impl compare::Sides for Sides {
    type Case = Case;

    /// A browser is several programs.
    const PROCESSORS: usize = 4;

    fn fresh(&mut self, random: &mut Random) -> Result<(Case, Compared)> {
        let kind = self.page.kind;
        let encoder = ENCODERS.iter().find(|(own, _)| *own == kind);
        let case = if let Some((_, formats)) = encoder.filter(|_| random.percent(25)) {
            to_compress(random, formats)
        } else if random.percent(30) {
            let known: Vec<_> = STREAMS.iter().filter(|(.., kinds)| kinds.contains(&kind)).collect();
            let (name, format, _) = **random.pick(&known);
            // The pieces have 16,384 bytes at least, and 65,536 in Chromium, so only a long output shows where they end.
            let data = match random.percent(25) {
                true => self.long(random, format)?,
                false => self.decoders.write(random, format, false)?.0.data.0,
            };
            let chunks = cuts(random, data.len());
            Case { format: Some(name.to_string()), chunks, data: Hex(data), ..Case::default() }
        } else if kind != Kind::Webkit && random.percent(30) {
            self.with_dictionary(random)
        } else {
            let (name, format) = *random.pick(&CODINGS);
            let body = match format {
                // zlib's and Brotli's decoders are called for so many bytes at a time, which only a long body shows.
                Format::Gzip | Format::Zlib | Format::Deflate | Format::Brotli if random.percent(10) => {
                    self.long(random, format)?
                }
                _ => self.decoders.write(random, format, false)?.0.data.0,
            };
            let (mut codings, mut body) = (vec![name.to_string()], body);
            // Few responses have several, and most of those are encoded again as they are.
            while random.percent(15) && codings.len() < 4 {
                let (name, format) = *random.pick(&CODINGS);
                body = self.decoders.encode(random, format, None, body)?;
                codings.push(name.to_string());
                if random.percent(20) {
                    body = damage(random, &body);
                }
            }
            let media_type = random.percent(25).then(|| random.pick(&MEDIA_TYPES).to_string());
            Case { codings, media_type, data: Hex(body), ..Case::default() }
        };
        let compared = self.compare(&case)?;
        Ok((case, compared))
    }

    fn compare(&mut self, case: &Case) -> Result<Compared> {
        let theirs = self.page.ask(case)?;
        let format = case.format.as_deref().unwrap_or_default();
        if case.to.is_some() || WITH_PIECES.contains(&format) {
            let last = theirs.pieces.last().map_or(0, Vec::len);
            let ours = self.through(case)?.seen(self.page.kind, case.cut().len(), last);
            return Ok(written(&ours, &theirs));
        }
        judged(&theirs.whole(), case.format.is_some(), |comes| self.ours(case, comes))
    }

    fn kind(case: &Case) -> String {
        if let Some(to) = &case.to {
            return format!("a text to {to}");
        }
        match (&case.format, &case.codings[..]) {
            (Some(format), _) => format!("a stream of {format}"),
            (_, [coding]) => format!("a body in {coding}"),
            (_, codings) => format!("a body in {} codings", codings.len()),
        }
    }

    fn bytes(case: &mut Case) -> &mut Vec<u8> {
        &mut case.data.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6, spec 062 FR5, FR16: what a page sees otherwise than the rules of its browser say is a difference: another end, another size and another check value. Only a body can have come in pieces, and then what it is
    /// in pieces counts.
    #[test]
    fn what_a_page_sees_otherwise_is_refused() {
        let seen =
            |ended: &str, size, crc32| Seen { ended: ended.to_string(), size, crc32, ..Seen::default() };
        let done = seen("done", 3, 7);
        let what = |theirs: &Seen, is_stream: bool, pieces: &Seen| {
            let ours =
                |comes| Ok((if comes == Comes::Whole { &done } else { pieces }.clone(), "done".to_string()));
            match judged(theirs, is_stream, ours).unwrap() {
                Compared::Alike(ended) => ended,
                Compared::Known(name) => name.to_string(),
                Compared::Different(difference) => difference.what,
            }
        };
        let error = seen("error", 0, 0);
        for is_stream in [false, true] {
            assert_eq!(what(&done, is_stream, &done), "done");
            assert_eq!(what(&error, is_stream, &done), "end");
            assert_eq!(what(&seen("done", 4, 7), is_stream, &done), "output");
            assert_eq!(what(&seen("done", 3, 8), is_stream, &done), "output");
            assert_eq!(what(&seen("done", 2, 7), is_stream, &error), "output");
        }
        assert_eq!(what(&error, false, &error), "error, since it came in pieces");
        assert_eq!(what(&error, true, &error), "end");
    }

    /// spec 004 FR6, spec 062 FR5, FR17: another byte in what a `CompressionStream` gives is a difference, and so is another size, an error, and the same bytes in other pieces or for another chunk.
    #[test]
    fn another_stream_is_refused() {
        let of = |size, crc32, pieces: &[&[usize]]| Seen {
            ended: "done".to_string(),
            size,
            crc32,
            pieces: pieces.iter().map(|own| own.to_vec()).collect(),
            message: None,
        };
        let what = |theirs: &Seen| match written(&of(5, 7, &[&[], &[3, 2]]), theirs) {
            Compared::Different(difference) => difference.what,
            _ => "alike".to_string(),
        };
        assert_eq!(what(&of(5, 7, &[&[], &[3, 2]])), "alike");
        assert_eq!(what(&of(5, 8, &[&[], &[3, 2]])), "stream");
        assert_eq!(what(&of(6, 7, &[&[], &[3, 3]])), "stream");
        assert_eq!(what(&Seen { ended: "error".to_string(), ..of(5, 7, &[&[], &[3, 2]]) }), "stream");
        assert_eq!(what(&Seen { message: Some("bad".to_string()), ..of(5, 7, &[&[], &[3, 2]]) }), "error");
        for pieces in [&[&[][..], &[5]][..], &[&[3], &[2]], &[&[3, 2], &[]], &[&[], &[3, 2], &[]]] {
            assert_eq!(what(&of(5, 7, pieces)), "pieces of the same bytes");
        }
    }

    /// spec 062 FR5: when a stream fails, a page has the first piece of the last chunk, and of the others as many as it got; before that every chunk has all of its own. Chromium says which method of the writer was running, but not for the
    /// first chunk, which waits for the start of the stream.
    #[test]
    fn streams_that_fail_lose_pieces() {
        let of = |pieces: &[&[usize]], message: Option<&str>| Pieces {
            pieces: pieces.iter().map(|all| all.iter().map(|size| Hex(vec![0; *size])).collect()).collect(),
            message: message.map(str::to_string),
        };
        let bad = || of(&[&[1, 2], &[3, 4, 5]], Some("bad"));
        for (last, pieces) in [(0, vec![3]), (1, vec![3]), (2, vec![3, 4]), (3, vec![3, 4, 5])] {
            assert_eq!(bad().seen(Kind::Webkit, 2, last).pieces, [vec![1, 2], pieces]);
        }
        let whole = of(&[&[1, 2], &[3, 4]], None).seen(Kind::Webkit, 1, 0);
        assert_eq!((whole.ended.as_str(), whole.size, whole.message), ("done", 10, None));
        let says = |kind, chunks| bad().seen(kind, chunks, 0).message.unwrap();
        assert_eq!(says(Kind::Webkit, 2), "TypeError: bad");
        assert_eq!(
            says(Kind::Chromium, 2),
            "TypeError: Failed to execute 'write' on 'WritableStreamDefaultWriter': bad"
        );
        assert_eq!(
            says(Kind::Chromium, 1),
            "TypeError: Failed to execute 'close' on 'WritableStreamDefaultWriter': bad"
        );
        assert_eq!(of(&[&[]], Some("bad")).seen(Kind::Chromium, 1, 0).message.unwrap(), "TypeError: bad");
    }

    /// spec 062 FR17: each browser is asked of every name and of every kind of chunk, and the limits of the bindings are asked only of the browser that has them.
    #[test]
    fn names_and_chunks_are_told_as_in_the_browser() {
        assert!(NAMES.contains(&"brotli") && NAMES.contains(&"GZIP") && NAMES.contains(&"zstd"));
        for kind in ["buffer", "shared", "resizable", "other", "hasBuffer"] {
            assert!(CHUNKS.iter().any(|(own, ..)| *own == kind), "{kind}");
        }
        let large =
            |kind| CHUNKS.iter().filter(|(_, size, _, only)| *size > 1 << 20 && *only == Some(kind)).count();
        assert_eq!((large(Kind::Chromium), large(Kind::Firefox), large(Kind::Webkit)), (1, 2, 0));
    }

    /// spec 062 FR17: the chunks of a case have the sizes that it says, and the last one has the rest. One that has been made smaller still has as many.
    #[test]
    fn texts_are_cut_into_chunks() {
        let case = |size| Case { chunks: vec![2, 0, 3], data: Hex((0..size).collect()), ..Case::default() };
        let sizes = |size| case(size).cut().iter().map(|Hex(chunk)| chunk.len()).collect::<Vec<_>>();
        assert_eq!((sizes(9), sizes(4), sizes(0)), (vec![2, 0, 3, 4], vec![2, 0, 2, 0], vec![0; 4]));
        assert_eq!(
            case(9).cut().into_iter().flat_map(|Hex(chunk)| chunk).collect::<Vec<_>>(),
            case(9).data.0
        );
    }
}
