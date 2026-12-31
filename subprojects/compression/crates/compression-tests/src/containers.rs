//! Files in the framing format of Brotli (RFC 9841 §8) that nobody wrote, read here and by mbrotli, the only program that is known to read them (spec 062
//! FR5, FR9). Half of them are written here chunk after chunk, with streams of the reference encoder, and some break a rule; mbrotli writes the others.

use anyhow::{Context as _, Result, ensure};
use conformance::Worker;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::brotli;
use crate::case::{Hex, answer};
use crate::compare::{self, Compared, Difference, Options};
use crate::driver::{BROTLI, Driver, mbrotli, unword, word};
use crate::node::LIMITS;
use crate::random::{Random, damage, text};
use crate::shared::{Dictionary, Known, varint, word_of};

/// CHUNK_TYPE (§8.2).
const PADDING: u8 = 0;
const METADATA: u8 = 1;
const DATA: u8 = 2;
const FIRST: u8 = 3;
const MIDDLE: u8 = 4;
const LAST: u8 = 5;
const FOOTER_METADATA: u8 = 6;
const GLOBAL_METADATA: u8 = 7;
const REPEAT_METADATA: u8 = 8;
const DIRECTORY: u8 = 9;
const FOOTER: u8 = 10;

/// CODEC (§8.2).
const UNCOMPRESSED: u8 = 0;
const KEEP_DECODER: u8 = 1;
const PLAIN: u8 = 2;
const SHARED: u8 = 3;

/// How many bytes a hash code has (§8.2).
const HASH: usize = 32;

/// A dictionary that the user has, by its hash code.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Own {
    pub hash: Hex,
    pub data: Hex,
}

/// A file, and what its reader has.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    known: Vec<Own>,
    data: Hex,
}

/// A chunk that is not compressed yet.
struct Planned {
    kind: u8,
    /// What stands between the codec with its dictionaries and the contents: the flags of data, or the type of a repeated chunk.
    extra: Vec<u8>,
    contents: Vec<u8>,
    /// Whether it begins a resource, or goes on with one, or neither.
    is_first: bool,
    is_part: bool,
}

/// A chunk of a file.
struct Written {
    kind: u8,
    start: usize,
    /// All before its contents.
    header: Vec<u8>,
    contents: Vec<u8>,
}

/// Whether something goes wrong here, which is rare: a file has many places for it.
fn mistake(random: &mut Random) -> bool {
    random.below(400) == 0
}

/// Fields of metadata (§8.3): their codes, and what they have.
type Fields = Vec<(Vec<u8>, Vec<u8>)>;

fn fields(random: &mut Random, kind: u8) -> Fields {
    let mut all = Fields::new();
    if kind == METADATA && random.percent(70) {
        let name = *random.pick(&["a", "b/c.txt", "d/", "größe", "", "/e"]);
        all.push((b"id".to_vec(), if mistake(random) { vec![0xff] } else { name.as_bytes().to_vec() }));
    }
    if kind == METADATA && random.percent(40) {
        let size = if mistake(random) { random.below(12) } else { 8 };
        all.push((b"mt".to_vec(), (0..size).map(|_| random.byte()).collect()));
    }
    for _ in 0..random.below(3) {
        let code = *random.pick(&[&b"AB"[..], b"AB", b"XY", b"ZZ"]);
        all.push((code.to_vec(), text(random).into_iter().take(200).collect()));
    }
    if mistake(random) {
        let code = *random.pick(&[&b"id"[..], b"ab", b"Ab", b"1A", b"\xc3\xa4", b"mt"]);
        all.push((code.to_vec(), vec![0; 8]));
    }
    if random.percent(30) {
        all.reverse();
    }
    all
}

fn written(random: &mut Random, fields: &Fields) -> Vec<u8> {
    let mut all = Vec::new();
    for (code, value) in fields {
        all.extend(code);
        let size = if mistake(random) { value.len() + 1 } else { value.len() };
        all.extend(varint(size, width(random)));
        all.extend(value);
    }
    all
}

/// How many bytes a number has at least: few have more than they need.
fn width(random: &mut Random) -> usize {
    if random.percent(97) { 1 } else { random.within(2, 9) }
}

struct Writer<'a> {
    random: &'a mut Random,
    encoder: &'a mut Driver,
    known: Vec<Own>,
    file: Vec<u8>,
    chunks: Vec<Written>,
    /// Where the resources begin that are whole, and what they have.
    resources: Vec<(usize, Vec<u8>)>,
    /// The one that is not.
    part: Option<(usize, Vec<u8>)>,
}

impl Writer<'_> {
    fn hash(&mut self) -> Vec<u8> {
        (0..HASH).map(|_| self.random.byte()).collect()
    }

    /// Bytes that are worth compressing with what stood in the file before.
    fn contents(&mut self) -> Vec<u8> {
        let mut own = text(self.random);
        if let Some((_, before)) = self.resources.last().filter(|_| self.random.percent(50)) {
            own.extend(before.iter().take(500));
        }
        if self.random.percent(7) {
            own = Known::small(self.random, own).serialized(1);
        }
        own
    }

    /// The flags of data (§8.4.3 to §8.4.6), and the hash code that they say is there.
    fn flags(&mut self, kind: u8, is_hidden: bool) -> Vec<u8> {
        let has_hash = matches!(kind, DATA | LAST) && self.random.percent(25);
        let mut flags = u8::from(is_hidden) | u8::from(has_hash) << 1;
        if mistake(self.random) {
            flags = self.random.byte();
        }
        let mut all = vec![flags];
        if has_hash {
            all.push(if mistake(self.random) { 2 } else { 3 });
            all.extend(self.hash());
        }
        all
    }

    /// The chunks of a resource: one, or some parts, with its metadata before and behind it.
    fn resource(&mut self, has_metadata: bool) -> Vec<Planned> {
        let mut all = Vec::new();
        let metadata = |writer: &mut Self, kind: u8| {
            let fields = fields(writer.random, kind);
            let contents = written(writer.random, &fields);
            Planned { kind, extra: vec![], contents, is_first: false, is_part: false }
        };
        if has_metadata && self.random.percent(60) {
            all.push(metadata(self, METADATA));
        }
        let is_hidden = self.random.percent(15);
        if self.random.percent(65) {
            let (extra, contents) = (self.flags(DATA, is_hidden), self.contents());
            all.push(Planned { kind: DATA, extra, contents, is_first: true, is_part: false });
        } else {
            let count = self.random.within(2, 4);
            for i in 0..count {
                let kind = [FIRST, MIDDLE, LAST][usize::from(i > 0) + usize::from(i == count - 1)];
                let (extra, contents) = (self.flags(kind, is_hidden && i == 0), self.contents());
                all.push(Planned { kind, extra, contents, is_first: i == 0, is_part: i < count - 1 });
            }
        }
        if has_metadata && self.random.percent(30) {
            all.push(metadata(self, FOOTER_METADATA));
        }
        all
    }

    /// Dictionaries for a chunk: their references (§8.2), and what they are.
    fn references(&mut self, kind: u8) -> (Vec<u8>, Vec<Dictionary>) {
        let is_repeat = kind == REPEAT_METADATA;
        let (mut words, mut dictionaries, mut has_stream) = (Vec::new(), Vec::new(), false);
        let count =
            if self.random.percent(97) { self.random.within(0, 3) } else { self.random.within(4, 17) };
        for _ in 0..count {
            let is_misplaced = mistake(self.random);
            let chunks: Vec<&Written> = self
                .chunks
                .iter()
                .filter(|chunk| chunk.kind <= REPEAT_METADATA && chunk.kind != PADDING)
                .collect();
            let chunks: Vec<&Written> = chunks
                .into_iter()
                .filter(|chunk| !is_repeat || is_misplaced || chunk.kind == REPEAT_METADATA)
                .collect();
            let (source, mut place, contents) = match self.random.below(3) {
                0 if !self.resources.is_empty() && (!is_repeat || is_misplaced) => {
                    let (start, contents) = self.random.pick(&self.resources);
                    (0, varint(*start, 1), contents.clone())
                }
                1 if !chunks.is_empty() => {
                    let chunk = self.random.pick(&chunks);
                    (1, varint(chunk.start, 1), chunk.contents.clone())
                }
                _ => {
                    let Own { hash, data } = self.random.pick(&self.known);
                    (2, [&[3][..], &hash.0].concat(), data.0.clone())
                }
            };
            let serialized =
                !has_stream && source != 1 && contents.starts_with(&[0x91, 0]) && self.random.percent(80);
            has_stream |= serialized;
            let mut flags = source | u8::from(serialized) << 2;
            if mistake(self.random) {
                flags = self.random.byte();
            }
            if mistake(self.random) {
                place = if source == 2 {
                    [&[3][..], &[9; HASH]].concat()
                } else {
                    varint(self.random.below(self.file.len() + 9), 1)
                };
            }
            words.extend([&[flags][..], &place].concat());
            dictionaries.push(Dictionary { serialized, data: Hex(contents) });
        }
        ([&[u8::try_from(count).unwrap_or(0)][..], &words].concat(), dictionaries)
    }

    /// Write some chunks, the ones behind each other that can have one stream with one.
    fn write(&mut self, planned: Vec<Planned>) -> Result<()> {
        let mut rest = &planned[..];
        while let Some(first) = rest.first() {
            if self.random.percent(12) {
                self.padding();
            }
            let has_codec = |one: &Planned| !matches!(one.kind, PADDING | DIRECTORY | FOOTER);
            let codec = *self.random.pick(&[UNCOMPRESSED, UNCOMPRESSED, PLAIN, PLAIN, SHARED, SHARED]);
            if !has_codec(first) || codec == UNCOMPRESSED {
                self.chunk(first, UNCOMPRESSED, &[], first.contents.len(), &first.contents);
                rest = &rest[1..];
                continue;
            }
            // A stream for repeated metadata has only that (§8.4.9).
            let is_one = |one: &&Planned| {
                has_codec(one) && (one.kind == REPEAT_METADATA) == (first.kind == REPEAT_METADATA)
            };
            let most = rest.iter().take_while(is_one).count();
            let count = if self.random.percent(50) { 1 } else { self.random.within(1, most) };
            let (own, others) = rest.split_at(count);
            rest = others;
            let (references, dictionaries) =
                if codec == SHARED { self.references(first.kind) } else { (vec![], vec![]) };
            let is_large = if codec == SHARED { self.random.percent(30) } else { mistake(self.random) };
            let window = self.random.within(10, if is_large { 30 } else { 24 });
            let pieces: Vec<String> = own.iter().map(|one| word(&one.contents)).collect();
            let question = format!(
                "encode {} {window} {} {} {}",
                self.random.below(10),
                u8::from(is_large),
                word_of(&dictionaries),
                pieces.join(" ")
            );
            // Its encoder takes no dictionary that is none, and fewer of them than there can be.
            let said = self.encoder.ask(&question).with_context(|| format!("its encoder, for {question}"))?;
            if said == "refused" {
                own.iter()
                    .for_each(|one| self.chunk(one, UNCOMPRESSED, &[], one.contents.len(), &one.contents));
                continue;
            }
            let mut streams: Vec<Vec<u8>> = said.split(' ').map(unword).collect::<Result<_>>()?;
            ensure!(streams.len() == own.len(), "{} pieces of {}", streams.len(), own.len());
            // A stream can be cut at any byte, and the last chunk may have nothing of it.
            if own.len() > 1 && self.random.percent(5) {
                let i = self.random.below(own.len() - 1);
                let place = self.random.within(0, streams[i].len());
                let more = streams[i].split_off(place);
                streams[i + 1] = [more, streams[i + 1].clone()].concat();
            }
            for (i, (one, stream)) in own.iter().zip(&streams).enumerate() {
                if i > 0 && self.random.percent(5) {
                    self.padding();
                }
                let codec = if i == 0 { codec } else { KEEP_DECODER };
                let codec = if mistake(self.random) {
                    u8::try_from(self.random.below(5)).unwrap_or(0)
                } else {
                    codec
                };
                let references = if i == 0 { &references[..] } else { &[] };
                let mut size = one.contents.len();
                if mistake(self.random) {
                    size += 1;
                }
                self.chunk(one, codec, references, size, stream);
            }
        }
        Ok(())
    }

    fn padding(&mut self) {
        let mut size = *self.random.pick(&[0, 0, 1, 2, 5, 130]);
        let mut chunk = varint(size, width(self.random));
        while size > 0 {
            chunk.push(if mistake(self.random) { 1 } else { 0 });
            size -= 1;
        }
        self.file.extend(chunk);
    }

    fn chunk(&mut self, one: &Planned, codec: u8, references: &[u8], size: usize, stream: &[u8]) {
        let mut header = vec![if mistake(self.random) {
            u8::try_from(self.random.below(12)).unwrap_or(0)
        } else {
            one.kind
        }];
        if !matches!(one.kind, DIRECTORY | FOOTER) {
            header.push(codec);
            if codec != UNCOMPRESSED {
                header.extend(varint(size, width(self.random)));
            }
            if codec == SHARED {
                header.extend(references);
            }
            header.extend(&one.extra);
        }
        let length = varint(header.len() + stream.len(), width(self.random));
        let start = self.file.len();
        let header = [length, header].concat();
        self.file.extend(&header);
        self.file.extend(stream);
        self.chunks.push(Written { kind: one.kind, start, header, contents: one.contents.clone() });
        if one.is_first {
            self.part = Some((start, Vec::new()));
        }
        if matches!(one.kind, DATA | FIRST | MIDDLE | LAST)
            && let Some((start, before)) = self.part.take()
        {
            let contents = [before, one.contents.clone()].concat();
            if one.is_part {
                self.part = Some((start, contents));
            } else {
                self.resources.push((start, contents));
            }
        }
    }

    /// The whole file.
    fn all(&mut self) -> Result<Vec<u8>> {
        let has_footer = self.random.percent(80);
        let mut flags = if has_footer { 4 } else { 0 };
        if self.random.percent(3) {
            flags |= *self.random.pick(&[1, 2, 8, 16, 128, 4]);
        }
        self.file = vec![0x91, 0x0a, 0x42, 0x52, flags];
        if !has_footer {
            let is_wrong = self.random.percent(3);
            let own = self.resource(is_wrong);
            self.write(own)?;
            if self.random.percent(20) {
                self.padding();
            }
            return Ok(std::mem::take(&mut self.file));
        }
        let mut planned = Vec::new();
        for _ in 0..self.random.within(0, 4) {
            if self.random.percent(25) {
                let fields = fields(self.random, GLOBAL_METADATA);
                let contents = written(self.random, &fields);
                planned.push(Planned {
                    kind: GLOBAL_METADATA,
                    extra: vec![],
                    contents,
                    is_first: false,
                    is_part: false,
                });
            }
            planned.extend(self.resource(true));
        }
        if !planned.is_empty() && self.random.percent(3) {
            // Chunks in another order, or without one of them.
            let (a, b) = (self.random.below(planned.len()), self.random.below(planned.len()));
            if a == b { drop(planned.remove(a)) } else { planned.swap(a, b) }
        }
        self.write(planned)?;
        let mut repeats = 0;
        if self.random.percent(35) {
            repeats = self.repeats()?;
        }
        let mut directory = 0;
        if self.random.percent(50) {
            directory = self.file.len();
            let mut all = varint(if mistake(self.random) { repeats + 1 } else { repeats }, 1);
            for one in self.chunks.iter().filter(|_| !mistake(self.random)) {
                all.extend(varint(one.start, 1));
                all.extend(varint(one.header.len(), 1));
                all.extend(&one.header);
            }
            let one =
                Planned { kind: DIRECTORY, extra: vec![], contents: all, is_first: false, is_part: false };
            self.write(vec![one])?;
        }
        // Both numbers backwards, so that they are read from the end of the file, and the size of the file has them in it.
        let backwards = |n: usize| varint(n, 1).into_iter().rev().collect::<Vec<u8>>();
        let mut size = 0;
        if self.random.percent(60) {
            while size != self.file.len() + 2 + backwards(size).len() + backwards(directory).len() {
                size = self.file.len() + 2 + backwards(size).len() + backwards(directory).len();
            }
        }
        if mistake(self.random) {
            size += 1;
        }
        if mistake(self.random) {
            directory = self.random.below(size + 2);
        }
        let contents = [backwards(size), backwards(directory)].concat();
        let length = u8::try_from(contents.len() + 1).context("a footer is short")?;
        self.file.extend([&[length, FOOTER][..], &contents].concat());
        if self.random.percent(2) {
            self.padding();
        }
        Ok(std::mem::take(&mut self.file))
    }

    /// Metadata again (§8.4.9): of each chunk the fields with some codes. It gives the place of the first.
    fn repeats(&mut self) -> Result<usize> {
        let codes: Vec<Vec<u8>> = [&b"id"[..], b"mt", b"AB", b"XY", b"ZZ"]
            .iter()
            .filter(|_| self.random.percent(60))
            .map(|code| code.to_vec())
            .collect();
        let own: Vec<(u8, Vec<u8>)> = self
            .chunks
            .iter()
            .filter(|chunk| matches!(chunk.kind, METADATA | FOOTER_METADATA))
            .map(|chunk| (chunk.kind, chunk.contents.clone()))
            .collect();
        let mut planned = Vec::new();
        for (kind, contents) in own {
            let mut again = Vec::new();
            let mut rest = &contents[..];
            // Fields with a wrong length are not looked for.
            while let [a, b, behind @ ..] = rest {
                let Some(digits) = behind.iter().position(|byte| *byte < 128) else { break };
                let size =
                    behind[..=digits].iter().rev().fold(0, |size, byte| size << 7 | usize::from(byte & 127));
                let end = 2 + digits + 1 + size;
                if end > rest.len() {
                    break;
                }
                if codes.contains(&vec![*a, *b]) != mistake(self.random) {
                    again.extend(&rest[..end]);
                }
                rest = &rest[end..];
            }
            let kind = if mistake(self.random) { self.random.byte() } else { kind };
            planned.push(Planned {
                kind: REPEAT_METADATA,
                extra: vec![kind],
                contents: again,
                is_first: false,
                is_part: false,
            });
        }
        if mistake(self.random) {
            planned.pop();
        }
        if planned.is_empty() {
            return Ok(0);
        }
        let before = self.chunks.len();
        self.write(planned)?;
        Ok(self.chunks[before].start)
    }
}

/// What is in a file, as both sides say it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Resource {
    data: Hex,
    hidden: bool,
    hash: Option<Hex>,
    metadata: Vec<(Hex, Hex)>,
    footer: Vec<(Hex, Hex)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct File {
    pub ended: String,
    #[serde(default)]
    metadata: Vec<(Hex, Hex)>,
    #[serde(default)]
    resources: Vec<Resource>,
    /// The types of its chunks but for padding, which only the Lean program says.
    #[serde(default)]
    chunks: Vec<u8>,
}

impl File {
    /// Whether two say the same of a file: that it is none, or what is in it. Which of several mistakes one names is not compared, for they look at it in
    /// another order, and neither are the types of its chunks.
    pub fn is(&self, other: &File) -> bool {
        match (self.ended.as_str(), other.ended.as_str()) {
            ("done", "done") => (&self.metadata, &self.resources) == (&other.metadata, &other.resources),
            (ours, theirs) => ours != "done" && theirs != "done",
        }
    }
}

impl File {
    /// A line for each resource, and one for an error, whose name only the text has.
    pub fn lines(&self, is_named: bool) -> Vec<String> {
        if self.ended != "done" {
            return vec![if is_named { self.ended.clone() } else { "error".to_string() }];
        }
        let shown = |resource: &Resource| -> String {
            resource.data.0.iter().map(|byte| format!("{byte:02x}")).collect()
        };
        std::iter::once("done".to_string()).chain(self.resources.iter().map(shown)).collect()
    }
}

/// What mbrotli says of a file.
pub fn ask(theirs: &mut Driver, known: &[Own], data: &Hex) -> Result<File> {
    read(&theirs.ask(&format!("read {} {}", word_of_known(known), word(&data.0)))?)
}

/// Whether mbrotli refuses a file for the order of its chunks, which the text allows: it takes nothing but the final footer behind the central directory,
/// and repeated metadata only in one piece right before one, so that it is behind what it repeats.
fn is_refused(chunks: &[u8]) -> bool {
    let mut behind = chunks.iter().skip_while(|kind| **kind != DIRECTORY).skip(1);
    let mut repeats = chunks.iter().skip_while(|kind| **kind != REPEAT_METADATA);
    behind.any(|kind| *kind != FOOTER)
        || repeats.find(|kind| **kind != REPEAT_METADATA).is_some_and(|kind| *kind != DIRECTORY)
}

/// What mbrotli's driver says.
fn read(said: &str) -> Result<File> {
    if let Some(name) = said.strip_prefix("error ") {
        return Ok(File {
            ended: format!("error.{name}"),
            metadata: vec![],
            resources: vec![],
            chunks: vec![],
        });
    }
    let fields = |word: &str| -> Result<Vec<(Hex, Hex)>> {
        let own = word.split(',').filter(|_| word != "-");
        own.map(|own| {
            let (code, value) = own.split_once('=').context("a field without its value")?;
            Ok((Hex(unword(code)?), Hex(unword(value)?)))
        })
        .collect()
    };
    let mut parts = said.split('|');
    ensure!(parts.next() == Some("done"), "`{said}` is no answer");
    let metadata = fields(parts.next().context("no metadata")?)?;
    let resources = parts.map(|part| {
        let words: Vec<&str> = part.split(' ').collect();
        let [hidden, hash, before, behind, data] = words[..] else {
            anyhow::bail!("`{part}` is no resource")
        };
        Ok(Resource {
            data: Hex(unword(data)?),
            hidden: hidden == "1",
            hash: if hash == "-" { None } else { Some(Hex(unword(hash)?)) },
            metadata: fields(before)?,
            footer: fields(behind)?,
        })
    });
    Ok(File {
        ended: "done".to_string(),
        metadata,
        resources: resources.collect::<Result<_>>()?,
        chunks: vec![],
    })
}

struct Sides {
    ours: Worker,
    theirs: Driver,
    encoder: Driver,
}

pub fn run(options: &Options) -> Result<bool> {
    let reference = mbrotli(options.input("mbrotli")?)?;
    let encoder = BROTLI.build(options.input("brotli-source")?)?;
    compare::run(options, || {
        Ok(Sides {
            ours: Worker::new(options.runner(), LIMITS),
            theirs: Driver::new(reference.clone()),
            encoder: Driver::new(encoder.clone()),
        })
    })
}

fn word_of_known(known: &[Own]) -> String {
    let all: Vec<String> =
        known.iter().map(|one| format!("{}={}", word(&one.hash.0), word(&one.data.0))).collect();
    if all.is_empty() { "-".to_string() } else { all.join(",") }
}

/// What the Lean program is asked about a file.
pub fn request(known: &[Own], data: &Hex) -> Value {
    json!({ "format": "container", "known": known, "data": data, "rules": "reference" })
}

impl Sides {
    /// A file that mbrotli writes.
    fn of_mbrotli(&mut self, random: &mut Random, known: &[Own]) -> Result<Option<Vec<u8>>> {
        let has_footer = random.percent(85);
        let is_large = random.percent(20);
        let flags = u8::from(is_large)
            | u8::from(has_footer) << 1
            | u8::from(has_footer && random.percent(70)) << 2
            | u8::from(has_footer && random.percent(50)) << 3;
        let window = random.within(10, if is_large { 30 } else { 24 });
        let codes: Vec<u8> =
            [b"id", b"mt", b"AB"].iter().filter(|_| random.percent(25)).copied().flatten().copied().collect();
        let mut items: Vec<String> = Vec::new();
        // Which of the items are resources.
        let mut resources = Vec::new();
        let hash = |random: &mut Random| {
            let own: Vec<u8> = (0..HASH).map(|_| random.byte()).collect();
            if random.percent(25) { word(&own) } else { "-".to_string() }
        };
        let metadata = |random: &mut Random, kind: usize| {
            let own = fields(random, [METADATA, FOOTER_METADATA, GLOBAL_METADATA][kind]);
            let own: Vec<String> =
                own.iter().map(|(code, value)| format!("{}={}", word(code), word(value))).collect();
            let own = if own.is_empty() { "-".to_string() } else { own.join(",") };
            format!("metadata:{kind}:{}:{own}", random.below(2))
        };
        for _ in 0..if has_footer { random.within(0, 4) } else { 1 } {
            if has_footer && random.percent(20) {
                items.push(metadata(random, 2));
            }
            if has_footer && random.percent(50) {
                items.push(metadata(random, 0));
            }
            if random.percent(15) {
                items.push(format!("padding:{}", random.within(1, 200)));
            }
            let (hidden, hash, data) = (u8::from(random.percent(15)), hash(random), word(&text(random)));
            let own = random.pick(known);
            let how = if own.data.0.starts_with(&[0x91, 0]) { 's' } else { 'i' };
            let of_the_user = format!("{how}{}", word(&own.hash.0));
            items.push(match (random.below(4), resources.is_empty()) {
                (0, _) => format!("raw:{hidden}:{hash}:{data}"),
                (1, _) => format!("shared:{hidden}:{hash}:{of_the_user}:{data}"),
                (2, false) => {
                    let place = random.pick(&resources);
                    format!("shared:{hidden}:{hash}:{}{place}:{data}", random.pick(&["r", "c"]))
                }
                _ => format!("brotli:{hidden}:{hash}:{data}"),
            });
            resources.push(items.len() - 1);
            if has_footer && random.percent(30) {
                items.push(metadata(random, 1));
            }
        }
        let most = *random.pick(&[7, 100, 1_000, 65_536]);
        let question = format!(
            "write {} {window} {flags} {most} {} {} {}",
            random.below(10),
            word(&codes),
            word_of_known(known),
            items.join(" ")
        );
        let said = self.theirs.ask(question.trim_end()).with_context(|| format!("there, for {question}"))?;
        Ok(if said == "refused" { None } else { Some(unword(&said)?) })
    }

    fn ask(&mut self, case: &Case) -> Result<(File, File)> {
        let shown = || json!(case).to_string();
        let ours = answer(self.ours.ask(&request(&case.known, &case.data))?)
            .with_context(|| format!("here, for {}", shown()))?;
        let theirs = ask(&mut self.theirs, &case.known, &case.data)
            .with_context(|| format!("there, for {}", shown()))?;
        Ok((ours, theirs))
    }
}

impl compare::Sides for Sides {
    type Case = Case;

    fn fresh(&mut self, random: &mut Random) -> Result<(Case, Compared)> {
        let mut known = Vec::new();
        for i in 0..random.within(1, 3) {
            let hash: Vec<u8> = (0..HASH).map(|_| random.byte()).collect();
            let data = text(random);
            // A stream of a dictionary, or bytes before the output.
            let data =
                if i == 0 && random.percent(60) { Known::small(random, data).serialized(1) } else { data };
            known.push(Own { hash: Hex(hash), data: Hex(data) });
        }
        let of_theirs = if random.percent(40) { self.of_mbrotli(random, &known)? } else { None };
        let mut data = match of_theirs {
            Some(data) => data,
            None => {
                let mut writer = Writer {
                    random,
                    encoder: &mut self.encoder,
                    known: known.clone(),
                    file: vec![],
                    chunks: vec![],
                    resources: vec![],
                    part: None,
                };
                writer.all()?
            }
        };
        if random.percent(25) {
            data = damage(random, &data);
        }
        if random.percent(2) {
            // A stream of Brotli is no file.
            data = brotli::stream(random, false, &Known::default());
        }
        let case = Case { known, data: Hex(data) };
        let compared = self.compare(&case)?;
        Ok((case, compared))
    }

    fn compare(&mut self, case: &Case) -> Result<Compared> {
        let (ours, theirs) = self.ask(case)?;
        Ok(judged(&ours, &theirs))
    }

    fn kind(case: &Case) -> String {
        match case.data.0.get(4) {
            Some(flags) if flags & 4 != 0 => "a file with a footer".to_string(),
            Some(_) => "a file without a footer".to_string(),
            None => "less than a header".to_string(),
        }
    }

    fn bytes(case: &mut Case) -> &mut Vec<u8> {
        &mut case.data.0
    }
}

/// Whether both read it, and what they find.
fn judged(ours: &File, theirs: &File) -> Compared {
    let is_refused = is_refused(&ours.chunks);
    let what = match (ours.ended.as_str(), theirs.ended.as_str()) {
        ("done", "error.InvalidOrder" | "error.InvalidMetadata") if is_refused => {
            return Compared::Known("rfc9841/chunks-in-another-order");
        }
        ("done", "done") if is_refused => "order of chunks",
        _ if ours.is(theirs) => return Compared::Alike(ours.ended.clone()),
        ("done", "done") => "content",
        _ => "end",
    };
    let shown = |file: &File| conformance::excerpt(&format!("{file:?}"));
    Compared::Different(Difference { what: what.to_string(), ours: shown(ours), theirs: shown(theirs) })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR13: a case of `tests/profiles/` has a line for each resource of a file behind `done`, and the name of an error only where the text gives it.
    #[test]
    fn files_have_a_line_for_each_resource() {
        let file = |said: &str| read(said).unwrap();
        assert_eq!(file("error order").lines(true), ["error.order"]);
        assert_eq!(file("error order").lines(false), ["error"]);
        let resource = |data: &[u8]| Resource {
            data: Hex(data.to_vec()),
            hidden: false,
            hash: None,
            metadata: vec![],
            footer: vec![],
        };
        let resources = vec![resource(b"x"), resource(b""), resource(b"yz")];
        let done = File { ended: "done".into(), metadata: vec![], resources, chunks: vec![] };
        assert_eq!(done.lines(true), ["done", "78", "", "797a"]);
    }

    /// spec 062 FR5, FR9: what mbrotli's driver says is read as the Lean program has it.
    #[test]
    fn files_are_said_alike() {
        let said = read("done|4142=78|0 - 6964=61 - 6869|1 0303 - 5a5a=- -").unwrap();
        let ours = json!({
            "ended": "done", "metadata": [["4142", "78"]],
            "resources": [
                { "data": "6869", "hidden": false, "hash": null, "metadata": [["6964", "61"]], "footer": [] },
                { "data": "", "hidden": true, "hash": "0303", "metadata": [], "footer": [["5a5a", ""]] },
            ],
        });
        assert_eq!(said, serde_json::from_value(ours).unwrap());
        assert_eq!(read("error InvalidOrder").unwrap().ended, "error.InvalidOrder");
        assert!(read("nothing").is_err());
    }

    /// spec 062 FR5, FR13: which orders of chunks only mbrotli refuses.
    #[test]
    fn orders_that_mbrotli_refuses() {
        for (chunks, is_one) in [
            (&[1, 2, 8, 9, 10][..], false),
            (&[2, 10], false),
            (&[1, 2, 8, 10], true),
            (&[2, 9, 2, 10], true),
            (&[8, 1, 2, 9, 10], true),
            (&[1, 2, 9, 8, 10], true),
        ] {
            assert_eq!(is_refused(chunks), is_one, "{chunks:?}");
        }
    }

    /// spec 004 FR6, spec 062 FR5: of two files that are the same but for one thing this says so: a byte, a field, a check value, a resource that is hidden or is not there, and an error on one side.
    #[test]
    fn other_files_are_refused() {
        let resource = Resource {
            data: Hex(b"x".to_vec()),
            hidden: false,
            hash: Some(Hex(vec![3, 3])),
            metadata: vec![(Hex(b"id".to_vec()), Hex(b"a".to_vec()))],
            footer: vec![],
        };
        let file = |resources: Vec<Resource>, chunks: &[u8]| File {
            ended: "done".into(),
            metadata: vec![(Hex(b"AB".to_vec()), Hex(b"x".to_vec()))],
            resources,
            chunks: chunks.to_vec(),
        };
        let what = |ours: &File, theirs: &File| match judged(ours, theirs) {
            Compared::Alike(_) => "alike".to_string(),
            Compared::Known(name) => name.to_string(),
            Compared::Different(difference) => difference.what,
        };
        let ours = file(vec![resource.clone()], &[1, 2, 10]);
        assert_eq!(what(&ours, &ours), "alike");
        for other in [
            Resource { data: Hex(b"y".to_vec()), ..resource.clone() },
            Resource { hidden: true, ..resource.clone() },
            Resource { hash: None, ..resource.clone() },
            Resource { metadata: vec![], ..resource.clone() },
            Resource { footer: resource.metadata.clone(), ..resource.clone() },
        ] {
            assert_eq!(what(&ours, &file(vec![other], &[])), "content");
        }
        assert_eq!(what(&ours, &file(vec![], &[])), "content");
        assert_eq!(what(&ours, &File { metadata: vec![], ..ours.clone() }), "content");
        let error = |name: &str| File {
            ended: format!("error.{name}"),
            metadata: vec![],
            resources: vec![],
            chunks: vec![],
        };
        assert_eq!(what(&ours, &error("InvalidOrder")), "end");
        assert_eq!(what(&error("order"), &ours), "end");
        // What is known is that mbrotli refuses an order, and nothing else of such a file.
        let other = file(vec![resource], &[1, 2, 8, 10]);
        assert_eq!(what(&other, &error("InvalidOrder")), "rfc9841/chunks-in-another-order");
        assert_eq!(what(&other, &error("Truncated")), "end");
        assert_eq!(what(&other, &other), "order of chunks");
    }
}
