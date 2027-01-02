//! The steps of a script, as `mod.rs` beside this file says them, in bytes; and what came on the client's streams in words. For a browser and for the client here alike.

use anyhow::{Context as _, Result, bail};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::cookies::repeated;
use crate::sides::{show_hex, unhex};

/// The frames of HTTP/3, and their types (RFC 9114, 7.2; RFC 9218, 7.2; RFC 9412).
const FRAMES: &[(&str, u64)] = &[
    ("DATA", 0),
    ("HEADERS", 1),
    ("CANCEL_PUSH", 3),
    ("SETTINGS", 4),
    ("PUSH_PROMISE", 5),
    ("GOAWAY", 7),
    ("ORIGIN", 12),
    ("MAX_PUSH_ID", 13),
    ("PRIORITY_UPDATE", 0xf0700),
];

/// The one-way streams, and their types (RFC 9114, 6.2; RFC 9204, 4.2).
const STREAMS: &[(&str, u64)] = &[("control", 0), ("push", 1), ("encoder", 2), ("decoder", 3)];

/// What the server does to one stream, or to its connection.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Does {
    /// Which connection of the client it is, from 0.
    pub connection: usize,
    /// The stream: a number, or the name of one that the server opens.
    pub name: String,
    pub bytes: Vec<u8>,
    pub is_end: bool,
    pub reset: Option<u64>,
    pub stop: Option<u64>,
    pub close: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Server(Does),
    /// What the page does, in its own words.
    Page(String),
    Wait(u64),
}

pub fn varint(n: u64) -> Vec<u8> {
    match n {
        0..64 => vec![n as u8],
        64..16384 => (n as u16 | 0x4000).to_be_bytes().to_vec(),
        16384..0x4000_0000 => (n as u32 | 0x8000_0000).to_be_bytes().to_vec(),
        _ => (n | 0xc000_0000_0000_0000).to_be_bytes().to_vec(),
    }
}

fn read_varint(own: &[u8]) -> Option<(u64, &[u8])> {
    let first = *own.first()?;
    let size = 1usize << (first >> 6);
    let bytes = own.get(..size)?;
    let value = bytes.iter().fold(0u64, |sum, byte| (sum << 8) | u64::from(*byte));
    Some((value & (u64::MAX >> (66 - 8 * size as u32)), &own[size..]))
}

fn frame(kind: u64, payload: &[u8]) -> Vec<u8> {
    [varint(kind), varint(payload.len() as u64), payload.to_vec()].concat()
}

/// A number behind some bits, as HPACK has it (RFC 7541, 5.1).
fn prefixed(flags: u8, bits: u32, n: usize) -> Vec<u8> {
    let most = (1usize << bits) - 1;
    if n < most {
        return vec![flags | n as u8];
    }
    let mut out = vec![flags | most as u8];
    let mut rest = n - most;
    while rest >= 128 {
        out.push((rest % 128) as u8 | 128);
        rest /= 128;
    }
    out.push(rest as u8);
    out
}

/// The fields behind a frame's name, `a: b | c: d`.
fn fields(own: &str) -> Result<Vec<(String, String)>> {
    let one = |line: &str| {
        // A name may begin with a colon.
        let at =
            line.get(1..).and_then(|rest| rest.find(':')).with_context(|| format!("no field: `{line}`"))? + 1;
        Ok((repeated(&line[..at]), repeated(line[at + 1..].trim_start_matches(' '))))
    };
    own.split(" | ").filter(|line| !line.is_empty()).map(one).collect()
}

/// A field section of literals alone, for which nobody needs a table (RFC 9204, 4.5.6).
fn section(fields: &[(String, String)]) -> Result<Vec<u8>> {
    let mut out = vec![0, 0];
    for (name, value) in fields {
        let (name, value) = (bytes_in(name)?, bytes_in(value)?);
        out.extend([prefixed(0x20, 3, name.len()), name, prefixed(0, 7, value.len()), value].concat());
    }
    Ok(out)
}

/// The bytes of a text, in which `\x0a` is one of them.
fn bytes_in(own: &str) -> Result<Vec<u8>> {
    let mut parts = own.split("\\x");
    let mut out = parts.next().unwrap_or("").as_bytes().to_vec();
    for part in parts {
        let digits = part.get(..2).with_context(|| format!("no byte: `{own}`"))?;
        out.extend(unhex(digits)?);
        out.extend(&part.as_bytes()[2..]);
    }
    Ok(out)
}

fn number(own: &str) -> Result<u64> {
    let read = match own.strip_prefix("0x") {
        Some(digits) => u64::from_str_radix(digits, 16),
        None => own.parse(),
    };
    read.with_context(|| format!("no number: `{own}`"))
}

/// What a page of another origin has to be allowed, so that it sees an answer.
fn response(status: &str, more: &str) -> Result<Vec<(String, String)>> {
    let first =
        [(":status", status), ("access-control-allow-origin", "*"), ("access-control-expose-headers", "*")];
    let mut all: Vec<(String, String)> =
        first.map(|(name, value)| (name.to_string(), value.to_string())).into();
    all.extend(fields(more)?);
    Ok(all)
}

impl Does {
    fn add(&mut self, item: &str) -> Result<()> {
        let (name, rest) = item.split_once(' ').unwrap_or((item, ""));
        if let Some(digits) = item.strip_prefix("0x") {
            self.bytes.extend(unhex(&repeated(digits).replace(' ', ""))?);
            return Ok(());
        }
        match name {
            "FIN" => self.is_end = true,
            "RESET" => self.reset = Some(number(rest)?),
            "STOP" => self.stop = Some(number(rest)?),
            "DATA" => self.bytes.extend(frame(0, &bytes_in(&repeated(rest))?)),
            "HEADERS" => {
                let (first, more) = rest.split_once(" | ").unwrap_or((rest, ""));
                let all = if first.len() == 3 && first.bytes().all(|own| own.is_ascii_digit()) {
                    response(first, more)?
                } else {
                    fields(rest)?
                };
                self.bytes.extend(frame(1, &section(&all)?));
            }
            "PUSH_PROMISE" => {
                let (id, more) = rest.split_once(" | ").context("a push ID and a request")?;
                self.bytes.extend(frame(5, &[varint(number(id)?), section(&fields(more)?)?].concat()));
            }
            "SETTINGS" => {
                let all: Result<Vec<Vec<u8>>> = rest
                    .split([' ', '='])
                    .filter(|own| !own.is_empty())
                    .map(|own| Ok(varint(number(own)?)))
                    .collect();
                self.bytes.extend(frame(4, &all?.concat()));
            }
            _ => {
                let (_, kind) = FRAMES
                    .iter()
                    .find(|(own, _)| *own == name)
                    .with_context(|| format!("what is `{item}`?"))?;
                let payload = if rest.is_empty() { vec![] } else { varint(number(rest)?) };
                self.bytes.extend(frame(*kind, &payload));
            }
        }
        Ok(())
    }
}

/// The steps of a script. One that says nothing of the server's control stream has the usual one in front.
pub fn steps(all: &[String]) -> Result<Vec<Step>> {
    let mut out = Vec::new();
    let mut opened: Vec<(usize, String)> = Vec::new();
    for step in all {
        if let Some(page) = step.strip_prefix("> ") {
            out.push(Step::Page(repeated(page)));
            continue;
        }
        if let Some(time) = step.strip_prefix("wait ") {
            out.push(Step::Wait(time.parse().context("a time")?));
            continue;
        }
        let own = step.strip_prefix("< ").with_context(|| format!("who does `{step}`?"))?;
        let (connection, own) = match own.split_once('/') {
            Some((number, rest)) if number.bytes().all(|own| own.is_ascii_digit()) => {
                (number.parse::<usize>()? - 1, rest)
            }
            _ => (0, own),
        };
        if let Some(code) = own.strip_prefix("close ") {
            out.push(Step::Server(Does { connection, close: Some(number(code)?), ..Does::default() }));
            continue;
        }
        let words = if own.starts_with("push ") { 2 } else { 1 };
        let at = own.match_indices(' ').nth(words - 1).map_or(own.len(), |(at, _)| at);
        let (name, rest) = (&own[..at], own.get(at + 1..).unwrap_or(""));
        let mut does = Does { connection, name: name.to_string(), ..Does::default() };
        if !name.starts_with(|own: char| own.is_ascii_digit())
            && !opened.contains(&(connection, name.to_string()))
        {
            opened.push((connection, name.to_string()));
            let (kind, id) =
                name.split_once(' ').unwrap_or((name.trim_end_matches(|own: char| own.is_ascii_digit()), ""));
            if let Some((_, number)) = STREAMS.iter().find(|(own, _)| *own == kind) {
                does.bytes.extend(varint(*number));
            }
            if !id.is_empty() {
                does.bytes.extend(varint(number(id)?));
            }
        }
        for item in rest.split("; ").filter(|own| !own.is_empty()) {
            does.add(item)?;
        }
        out.push(Step::Server(does));
    }
    let connections = out
        .iter()
        .filter_map(|step| if let Step::Server(own) = step { Some(own.connection) } else { None })
        .max()
        .unwrap_or(0);
    for connection in 0..=connections {
        if opened.iter().any(|(own, name)| *own == connection && name == "control") {
            continue;
        }
        let usual = Does { connection, name: "control".to_string(), bytes: vec![0, 4, 0], ..Does::default() };
        // In front of all that the server does on this connection, or else behind the first thing that the page does.
        let at =
            out.iter().position(|step| matches!(step, Step::Server(own) if own.connection == connection));
        let first =
            out.iter().position(|step| matches!(step, Step::Page(_))).map_or(out.len(), |own| own + 1);
        out.insert(at.unwrap_or(first), Step::Server(usual));
    }
    Ok(out)
}

/// The same for `server.js`.
pub fn told(all: &[Step]) -> Value {
    all.iter()
        .map(|step| match step {
            Step::Page(own) => json!({ "page": own }),
            Step::Wait(time) => json!({ "wait": time }),
            Step::Server(own) => {
                let mut out = json!({ "connection": own.connection, "name": own.name, "bytes": show_hex(&own.bytes), "isEnd": own.is_end });
                for (name, code) in [("reset", own.reset), ("stop", own.stop), ("close", own.close)] {
                    if let Some(code) = code {
                        out[name] = json!(code);
                    }
                }
                out
            }
        })
        .collect()
}

/// A stream as the client left it.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Left {
    pub id: u64,
    pub came: String,
    pub is_end: bool,
    pub reset: Option<u64>,
    pub stop: Option<u64>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Closed {
    pub code: u64,
    pub is_quics: bool,
}

/// A connection as the client left it.
#[derive(Clone, Debug, Default, Deserialize)]
pub struct Seen {
    pub streams: Vec<Left>,
    pub closed: Option<Closed>,
}

/// The frames that some bytes begin with.
fn frames(mut own: &[u8]) -> Vec<(u64, &[u8])> {
    let mut out = Vec::new();
    while let Some((kind, rest)) = read_varint(own) {
        let Some((size, rest)) = read_varint(rest) else { break };
        let Some(payload) = usize::try_from(size).ok().and_then(|size| rest.get(..size)) else { break };
        out.push((kind, payload));
        own = &rest[payload.len()..];
    }
    out
}

/// What a client did on all its connections, in words: how it ended them, and what it gave up or wanted no more of.
pub fn server(all: &[Seen]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, own) in all.iter().enumerate() {
        let of = if i == 0 { String::new() } else { format!("{}/", i + 1) };
        for stream in &own.streams {
            out.extend(stream.reset.map(|code| format!("{of}{} reset {code:#x}", stream.id)));
            out.extend(stream.stop.map(|code| format!("{of}{} stop {code:#x}", stream.id)));
        }
        out.extend(
            own.closed
                .as_ref()
                .map(|own| format!("{of}close {}{:#x}", if own.is_quics { "quic " } else { "" }, own.code)),
        );
    }
    out
}

/// The fields of a section, by whoever knows QPACK.
type Sections<'a> = dyn FnMut(&[u8]) -> Result<Vec<(String, String)>> + 'a;

/// What an example wants to see besides, each under its name.
pub fn shown(all: &[Seen], show: &[String], section: &mut Sections<'_>) -> Result<Value> {
    let mut out = json!({});
    let bytes: Vec<Vec<(&Left, Vec<u8>)>> = all
        .iter()
        .map(|one| one.streams.iter().map(|own| Ok((own, unhex(&own.came)?))).collect())
        .collect::<Result<_>>()?;
    let own = bytes.first().cloned().unwrap_or_default();
    let control = own
        .iter()
        .find(|(stream, came)| stream.id % 4 == 2 && came.first() == Some(&0))
        .map_or(&[][..], |(_, came)| &came[1..]);
    let requests: Vec<&(&Left, Vec<u8>)> =
        bytes.iter().flatten().filter(|(stream, _)| stream.id % 4 == 0).collect();
    let mut names: Vec<&str> = Vec::new();
    for name in show {
        match name.as_str() {
            "connections" => out[name] = json!(all.len()),
            "settings" => {
                let all = frames(control).into_iter().enumerate().filter(|(_, (kind, _))| *kind == 4);
                out[name] = all.map(|(at, _)| at).collect();
            }
            "streams" => {
                let kinds = own
                    .iter()
                    .filter(|(stream, _)| stream.id % 4 == 2)
                    .filter_map(|(_, came)| read_varint(came));
                let mut all: Vec<&str> = kinds
                    .filter_map(|(kind, _)| {
                        STREAMS.iter().find(|(_, own)| *own == kind).map(|(name, _)| *name)
                    })
                    .collect();
                all.sort_unstable();
                out[name] = json!(all);
            }
            "answers" => {
                let came = own
                    .iter()
                    .find(|(stream, came)| stream.id % 4 == 2 && came.first() == Some(&3))
                    .map_or(&[][..], |(_, came)| &came[1..]);
                out[name] = json!(super::qpack::answers(came)?);
            }
            "reserved" => {
                let mut rest = frames(control).first().map_or(&[][..], |(_, payload)| payload);
                let mut is_there = false;
                while let Some((id, behind)) = read_varint(rest) {
                    is_there |= id >= 0x21 && (id - 0x21) % 0x1f == 0;
                    rest = read_varint(behind).map_or(&[][..], |(_, rest)| rest);
                }
                out[name] = json!(is_there);
            }
            "content" => {
                let of = |came: &[u8]| {
                    frames(came)
                        .iter()
                        .filter(|(kind, _)| *kind == 0)
                        .map(|(_, own)| own.len())
                        .sum::<usize>()
                };
                out[name] = requests.iter().map(|(_, came)| of(came)).collect();
            }
            "end" => out[name] = requests.iter().map(|(stream, _)| stream.is_end).collect(),
            _ => names.push(name),
        }
    }
    if !names.is_empty() {
        let mut head = Vec::new();
        for (_, came) in requests {
            let Some((_, block)) = frames(came).into_iter().find(|(kind, _)| *kind == 1) else {
                head.push(vec![]);
                continue;
            };
            let all = section(block)?;
            let of = |name: &&str| {
                all.iter()
                    .filter(move |(own, _)| own == name)
                    .map(|(name, value)| format!("{name}: {}", without_port(value)))
                    .collect::<Vec<String>>()
            };
            head.push(names.iter().flat_map(of).collect::<Vec<String>>());
        }
        out["head"] = json!(head);
    }
    Ok(out)
}

/// The server's host and its port are others each time.
fn without_port(value: &str) -> String {
    let is_digit = |own: char| own.is_ascii_digit();
    match value.split_once("localhost:") {
        Some((before, rest)) => {
            let before = before
                .strip_suffix('.')
                .map_or(before, |own| own.trim_end_matches(is_digit).trim_end_matches('h'));
            format!("{before}localhost{}", rest.trim_start_matches(is_digit))
        }
        None => value.to_string(),
    }
}

/// How a script begins that the page of an example can do: what the steps of the page are.
pub fn is_known(page: &str) -> Result<()> {
    match page.split(' ').next() {
        Some("GET" | "POST" | "HEAD" | "PUT" | "OPTIONS" | "abort") => Ok(()),
        _ => bail!("no page does `{page}`"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(own: &[&str]) -> Vec<Step> {
        steps(&own.iter().map(|step| step.to_string()).collect::<Vec<_>>()).unwrap()
    }

    fn server_step(name: &str, bytes: &[u8]) -> Step {
        Step::Server(Does { name: name.to_string(), bytes: bytes.to_vec(), ..Does::default() })
    }

    /// spec 069 FR9: the bytes of frames, of a stream's kind in front of the first ones, and the control stream that nobody has written down.
    #[test]
    fn steps_of_http3_are_bytes() {
        let own = all(&["> GET /a", "< push 3 DATA hi; GOAWAY 64", "< push 3 0x21 00; FIN"]);
        assert_eq!(own[0], Step::Page("GET /a".to_string()));
        assert_eq!(own[1], server_step("control", &[0, 4, 0]));
        assert_eq!(own[2], server_step("push 3", &[1, 3, 0, 2, b'h', b'i', 7, 2, 0x40, 64]));
        let Step::Server(last) = &own[3] else { panic!("the server does it") };
        assert_eq!((last.bytes.as_slice(), last.is_end), (&[0x21, 0][..], true));
        assert_eq!(
            all(&["< control SETTINGS 1=100 51=1"])[0],
            server_step("control", &[0, 4, 5, 1, 0x40, 100, 51, 1])
        );
        assert_eq!(all(&["< 0 HEADERS a: b"])[1], server_step("0", &[1, 6, 0, 0, 0x21, b'a', 1, b'b']));
        let Step::Server(closed) = &all(&["> GET /", "< 2/close 0x100"])[3] else {
            panic!("the server does it")
        };
        assert_eq!((closed.connection, closed.close), (1, Some(256)));
    }

    #[test]
    fn numbers_of_all_sizes_are_read_again() {
        for n in [0, 63, 64, 16383, 16384, 0x3fff_ffff, 0x4000_0000, (1 << 62) - 1] {
            assert_eq!(read_varint(&varint(n)), Some((n, &[][..])), "{n}");
        }
        assert_eq!(read_varint(&[0x40]), None);
    }

    /// spec 069 FR9: every script of the three texts is one: nobody asks a browser for hours to hear of a word in the last one.
    #[test]
    fn examples_of_http3_are_scripts() {
        let of = concat!(env!("CARGO_MANIFEST_DIR"), "/../../spec-data/");
        for text in ["rfc9114/2022-06", "rfc9204/2022-06", "rfc9297/2022-08"] {
            let Ok(own) = std::fs::read_to_string(format!("{of}{text}/examples.txt")) else { continue };
            for line in own.lines().filter(|line| line.contains("{\"http3\":")) {
                let script: super::super::Script = serde_json::from_str(line).unwrap();
                steps(&script.http3).unwrap_or_else(|why| panic!("{text}: {line}: {why:#}"));
            }
        }
    }

    /// What a client did, in words.
    #[test]
    fn what_a_client_did_is_told() {
        let left = |id, reset, stop| Left { id, reset, stop, ..Left::default() };
        let one = Seen {
            streams: vec![left(0, Some(0x10c), Some(0x10c))],
            closed: Some(Closed { code: 0x105, is_quics: false }),
        };
        let two = Seen { streams: vec![], closed: Some(Closed { code: 10, is_quics: true }) };
        assert_eq!(server(&[one, two]), ["0 reset 0x10c", "0 stop 0x10c", "close 0x105", "2/close quic 0xa"]);
    }
}
