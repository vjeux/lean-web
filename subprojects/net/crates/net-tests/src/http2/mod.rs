//! HTTP/2 between the client here and a server, beside Node's client and its nghttp2.
//!
//! Most cases have the frames of a server that nobody wrote: both clients send the same requests and read the same bytes, and have to tell the same of each stream, and to refuse the
//! same. In the others the client here speaks with Node's server, which has to read the requests that were asked for, and whose answers have to come out as they were given.

mod case;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Result, bail};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::compare::{Comparison, Options};
use crate::random::Random;
use crate::sides::{Ask, END, Side, Stop, hex, show_hex, unhex};
pub use case::{ALTSVC, Case, Frame, GOAWAY, Goaway, HEADERS, ORIGIN, RST_STREAM, Request, Step};

/// A field with the bytes of its name and of its value.
type Field = (Vec<u8>, Vec<u8>);

/// What an end of a connection says: the last stream that it takes, and the bytes for who looks for a fault.
type Gone = (u32, Vec<u8>);

/// What a client begins with (RFC 9113, 3.4).
pub const PREFACE: &[u8] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";

/// What a client gets to know of a stream.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stream {
    /// The request that the server has made for it.
    request: Vec<Field>,
    /// The heads, interim or not, and the trailers, each with its fields; the status is one of them.
    parts: Vec<(String, Vec<Field>)>,
    /// The names of the fields that are never to be indexed, those of each head, of the trailers and of the request that the server has made.
    sensitive: Vec<Vec<u8>>,
    content: Vec<u8>,
    is_done: bool,
    /// The code with which it ended.
    code: Option<u64>,
}

/// What a frame of an extension has said.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Said {
    /// ALTSVC (RFC 7838, 4): a stream or an origin, and the value.
    Alternatives(String, Vec<u8>),
    /// ORIGIN (RFC 8336, 2).
    Origins(Vec<String>),
}

/// How far one client is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seen {
    said: Vec<Said>,
    streams: BTreeMap<u64, Stream>,
    /// The code with which the connection has failed on this side.
    failed: Option<u64>,
    /// The codes of the streams that this side has reset, the first one of each.
    refused: BTreeMap<u64, u64>,
    /// What this side has said of the end when its program asked for it.
    gone: Vec<Gone>,
    /// With what the server has said that it ends the connection: a code, and more for who looks for a fault.
    left: Vec<(u64, Vec<u8>)>,
    /// What its PINGs had in them.
    pings: Vec<Vec<u8>>,
    /// How often it has said settings, and how often it has acknowledged ours.
    settings: (usize, usize),
    /// What Node calls the error of its session, and the codes that it can stand for.
    error: Option<(String, Vec<u64>)>,
    is_over: bool,
}

fn text(own: &[u8]) -> String {
    let own = String::from_utf8_lossy(own).escape_debug().to_string();
    if own.len() > 60 {
        format!("{}… ({} bytes)", own.chars().take(50).collect::<String>(), own.len())
    } else {
        own
    }
}

fn show_fields(own: &[Field]) -> String {
    own.iter().map(|(name, value)| format!("{}: {}", text(name), text(value))).collect::<Vec<_>>().join("; ")
}

/// An error code (RFC 9113, 7).
fn name_of(code: u64) -> String {
    const NAMES: [&str; 14] = [
        "NO_ERROR",
        "PROTOCOL_ERROR",
        "INTERNAL_ERROR",
        "FLOW_CONTROL_ERROR",
        "SETTINGS_TIMEOUT",
        "STREAM_CLOSED",
        "FRAME_SIZE_ERROR",
        "REFUSED_STREAM",
        "CANCEL",
        "COMPRESSION_ERROR",
        "CONNECT_ERROR",
        "ENHANCE_YOUR_CALM",
        "INADEQUATE_SECURITY",
        "HTTP_1_1_REQUIRED",
    ];
    let name = usize::try_from(code).ok().and_then(|code| NAMES.get(code));
    name.map_or_else(|| format!("the code {code}"), |name| name.to_string())
}

impl Stream {
    fn shown(&self, is_over: bool) -> String {
        let mut out: Vec<String> = Vec::new();
        if !self.request.is_empty() {
            out.push(format!("pushed [{}]", show_fields(&self.request)));
        }
        out.extend(self.parts.iter().map(|(what, fields)| format!("{what} [{}]", show_fields(fields))));
        if !self.sensitive.is_empty() {
            let names: Vec<String> = self.sensitive.iter().map(|name| text(name)).collect();
            out.push(format!("never indexed: {}", names.join(", ")));
        }
        if !self.content.is_empty() {
            out.push(format!("\"{}\"", text(&self.content)));
        }
        out.push(match (self.is_done, self.code) {
            (true, _) => "done".to_string(),
            (false, _) if is_over => "not done".to_string(),
            (false, Some(code)) => format!("reset with {}", name_of(code)),
            (false, None) => "open".to_string(),
        });
        out.join(", ")
    }
}

impl Seen {
    /// What a program has said with `goaway`, in the frames that went out for it.
    fn leave(&mut self, frames: &[Frame]) {
        let all = frames.iter().filter(|frame| frame.kind == GOAWAY && frame.payload.len() >= 8);
        self.gone.extend(all.map(|frame| (frame.number(0), frame.payload[8..].to_vec())));
    }

    /// The code of an error that this side has told the other one.
    fn look(&mut self, frames: &[Frame]) {
        let mut codes =
            frames.iter().filter(|frame| frame.kind == GOAWAY).map(|frame| u64::from(frame.number(4)));
        self.failed = codes.rfind(|code| *code != 0).or(self.failed);
        for frame in frames.iter().filter(|frame| frame.kind == RST_STREAM) {
            self.refused.entry(u64::from(frame.stream)).or_insert(u64::from(frame.number(0)));
        }
    }

    /// What a client gets to know. One that has failed says nothing for sure of the streams that were still open.
    fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        for id in self.streams.keys().chain(self.refused.keys()).collect::<BTreeSet<_>>() {
            // Of a stream that the server wanted to open and could not, nobody hears more than that.
            let told = self.streams.get(id).filter(|own| id % 2 == 1 || !own.request.is_empty());
            let refused = self.refused.get(id).map(|code| format!("refused with {}", name_of(*code)));
            let parts: Vec<String> =
                told.map(|own| own.shown(self.is_over)).into_iter().chain(refused).collect();
            if !parts.is_empty() {
                out.push(format!("{id}: {}", parts.join(", ")));
            }
        }
        out.extend(self.said.iter().map(|said| match said {
            Said::Alternatives(of, value) => format!("alternatives of {of}: {}", text(value)),
            Said::Origins(all) => format!("origins {}", all.join(", ")).trim_end().to_string(),
        }));
        out.extend(self.gone.iter().map(|(last, data)| {
            let data = if data.is_empty() { String::new() } else { format!(": {}", text(data)) };
            format!("the client leaves with streams up to {last}{data}")
        }));
        out.extend(self.pings.iter().map(|data| format!("a ping of {}", text(data))));
        let told = self.left.iter().filter(|(_, data)| !data.is_empty());
        out.extend(
            told.map(|(code, data)| format!("the server leaves with {}: {}", name_of(*code), text(data))),
        );
        out.push(match (self.failed, self.is_over) {
            (Some(code), _) => format!("the connection fails with {}", name_of(code)),
            (None, true) => "the connection is over".to_string(),
            (None, false) => "the connection goes on".to_string(),
        });
        out
    }

    fn shown(&self) -> String {
        self.lines().join(" | ")
    }
}

/// A request as Node's server has read it.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
struct Read {
    stream: u64,
    fields: Vec<(String, String)>,
    #[serde(with = "hex")]
    content: Vec<u8>,
    trailers: Vec<(String, String)>,
    is_ended: bool,
    error: Option<String>,
}

pub struct Http2 {
    ours: Side,
    theirs: Side,
}

pub struct Ran {
    case: Case,
    ours: Seen,
    theirs: Seen,
    wrong: Option<String>,
}

fn bytes_of(own: &Value) -> Vec<u8> {
    match own {
        Value::String(text) => text.clone().into_bytes(),
        Value::Array(all) => {
            all.iter().filter_map(Value::as_u64).filter_map(|n| u8::try_from(n).ok()).collect()
        }
        _ => Vec::new(),
    }
}

fn fields_of(own: &Value) -> Vec<Field> {
    own.as_array().into_iter().flatten().map(|pair| (bytes_of(&pair[0]), bytes_of(&pair[1]))).collect()
}

fn hex_fields(own: &Value) -> Result<Vec<Field>> {
    let bytes = |own: &Value| unhex(own.as_str().unwrap_or(""));
    own.as_array().into_iter().flatten().map(|pair| Ok((bytes(&pair[0])?, bytes(&pair[1])?))).collect()
}

/// Where the client here is.
#[derive(Default)]
struct Ours {
    seen: Seen,
    /// The frames that it has sent, all of them.
    frames: Vec<Frame>,
    next: u64,
    /// How many bytes of content can be given back for each stream, which whoever reads them does at once.
    unread: Vec<(Option<u64>, u64)>,
    /// The server ends the connection in order, and Node's client says that it does so too.
    leaves: bool,
}

impl Ours {
    fn add(&mut self, said: &Value) -> Result<()> {
        let frames = Frame::read(&unhex(said["out"].as_str().unwrap_or(""))?);
        self.seen.look(&frames);
        self.frames.extend(frames);
        self.next = said["next"].as_u64().unwrap_or(self.next);
        for own in said["events"].as_array().into_iter().flatten() {
            let id = own["stream"].as_u64();
            let is = own["is"].as_str().unwrap_or("");
            let mut head = |what: &str| {
                let mut fields = fields_of(&own["fields"]);
                if let Some(status) = own["status"].as_u64() {
                    fields.insert(0, (b":status".to_vec(), format!("{status:03}").into_bytes()));
                }
                let stream = self.seen.streams.entry(id.unwrap_or(0)).or_default();
                stream.parts.push((what.to_string(), fields));
            };
            match is {
                "interim" => head("interim"),
                "response" => head("final"),
                "trailers" => head("trailers"),
                "data" => {
                    let bytes = unhex(own["bytes"].as_str().unwrap_or(""))?;
                    self.unread.push((id, bytes.len() as u64));
                    self.seen.streams.entry(id.unwrap_or(0)).or_default().content.extend(bytes);
                }
                "leaving" => {
                    self.leaves |= own["code"] == 0;
                    let data = unhex(own["bytes"].as_str().unwrap_or(""))?;
                    self.seen.left.extend(own["code"].as_u64().map(|code| (code, data)));
                }
                "ping" => self.seen.pings.push(unhex(own["bytes"].as_str().unwrap_or(""))?),
                "settings" => self.seen.settings.0 += 1,
                "acknowledged" => self.seen.settings.1 += 1,
                "sensitive" => {
                    let names = own["names"].as_array().into_iter().flatten().map(bytes_of);
                    self.seen.streams.entry(id.unwrap_or(0)).or_default().sensitive.extend(names);
                }
                "unread" => self.unread.push((id, own["size"].as_u64().unwrap_or(0))),
                "alternatives" => {
                    let of = id.map_or_else(|| text(&bytes_of(&own["origin"])), |id| id.to_string());
                    self.seen.said.push(Said::Alternatives(of, bytes_of(&own["value"])));
                }
                "origins" => {
                    let all = own["origins"].as_array().into_iter().flatten();
                    self.seen.said.push(Said::Origins(all.map(|own| text(&bytes_of(own))).collect()));
                }
                "done" => self.seen.streams.entry(id.unwrap_or(0)).or_default().is_done = true,
                "reset" => self.seen.streams.entry(id.unwrap_or(0)).or_default().code = own["code"].as_u64(),
                "promised" => {
                    let request = &own["request"];
                    let names = [":method", ":scheme", ":authority", ":path"];
                    let mut fields: Vec<Field> = names
                        .iter()
                        .map(|name| (name.as_bytes().to_vec(), bytes_of(&request[&name[1..]])))
                        .collect();
                    fields.extend(fields_of(&request["fields"]));
                    self.seen.streams.entry(id.unwrap_or(0)).or_default().request = fields;
                }
                // The frames that go out say how a connection fails, and nobody has to do anything for these.
                "failed" | "pong" | "room" => {}
                // The request has no stream then, and whoever sends it looks at that.
                "noTarget" | "isRefused" | "notNow" => {}
                other => bail!("no event `{other}`"),
            }
        }
        // Behind a `GOAWAY` of the server and all streams the connection is over, and Node closes it then, but not behind one that a program has asked for.
        let is_left = !self.seen.left.is_empty();
        self.seen.is_over |= said["isClosed"] == true || is_left && said["isDone"] == true;
        Ok(())
    }
}

/// The fields of a request as they go out, in the order that the client here has.
fn sent_fields(request: &Request) -> Vec<(String, String)> {
    let own = [
        (":method", request.method.as_str()),
        (":scheme", "http"),
        (":authority", "a.test"),
        (":path", &request.path),
    ];
    let more = request.fields.iter().cloned();
    own.iter().map(|(a, b)| (a.to_string(), b.to_string())).chain(more).collect()
}

/// Whoever reads the content gives its room back, and says goodbye when the server does.
fn give_back<E: From<anyhow::Error>>(ask: Ask<'_, E>, ours: &mut Ours) -> Result<(), E> {
    if std::mem::take(&mut ours.leaves) && !ours.seen.is_over {
        ours.add(&ask(&json!({ "ask": "leave" }))?)?;
    }
    for (stream, size) in std::mem::take(&mut ours.unread) {
        if size == 0 || ours.seen.is_over {
            continue;
        }
        ours.add(&ask(&json!({ "ask": "room", "size": size }))?)?;
        if let Some(stream) = stream {
            ours.add(&ask(&json!({ "ask": "room", "stream": stream, "size": size }))?)?;
        }
    }
    Ok(())
}

/// A request of the client here, with the number of its stream when it goes out.
fn send_request<E: From<anyhow::Error>>(
    ask: Ask<'_, E>,
    ours: &mut Ours,
    request: &Request,
) -> Result<Option<u64>, E> {
    let said = ask(&json!({
        "ask": "request", "method": request.method, "uri": format!("http://a.test{}", request.path), "fields": request.fields,
        "hasContent": request.content.is_some(),
    }))?;
    ours.add(&said)?;
    let id = said["stream"].as_u64();
    if let Some(id) = id {
        ours.seen.streams.entry(id).or_default();
    }
    Ok(id)
}

/// The bytes of some frames as they come: each frame alone, for Node goes on reading what came with a wrong one, or in pieces. Each piece is a question to both programs, so behind the
/// first 200 what is left of a frame comes at once.
fn pieces(frames: &[Frame], size: usize) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = Vec::new();
    for bytes in frames.iter().map(Frame::write) {
        let (start, rest) = bytes.split_at((size * 200_usize.saturating_sub(out.len())).min(bytes.len()));
        out.extend(start.chunks(size.max(1)).map(<[u8]>::to_vec));
        out.extend((!rest.is_empty()).then(|| rest.to_vec()));
    }
    out
}

/// What the client here has seen behind a whole case, with a profile, and how many of its steps there were: a request that has to wait for another
/// stream to end is one that nobody waits for here, and the case is over then. Node's client may not send it either (`refuses_in_node`).
fn seen_here<E: From<anyhow::Error>>(
    ask: Ask<'_, E>,
    case: &Case,
    profile: &str,
) -> Result<(Seen, usize), E> {
    let mut ours = Ours::default();
    let choices = if profile.is_empty() { json!({ "takesPushes": true }) } else { json!({}) };
    ours.add(&ask(
        &json!({ "ask": "http2", "settings": case.settings, "profile": profile, "choices": choices }),
    )?)?;
    for (i, step) in case.steps.iter().enumerate() {
        if ours.seen.is_over {
            break;
        }
        match step {
            Step::Request(request) => {
                if send_request(ask, &mut ours, request)?.is_none() {
                    return Ok((ours.seen, i));
                }
            }
            Step::Goaway(own) => {
                let mut asked = json!({ "ask": "leave", "code": own.code, "bytes": show_hex(&own.data) });
                if own.last != 0 {
                    asked["last"] = json!(own.last);
                }
                let at = ours.frames.len();
                ours.add(&ask(&asked)?)?;
                ours.seen.leave(&ours.frames[at..]);
            }
            Step::Frames(frames) => {
                for piece in pieces(frames, case.piece) {
                    if ours.seen.is_over {
                        break;
                    }
                    ours.add(&ask(&json!({ "ask": "receive", "bytes": show_hex(&piece) }))?)?;
                    give_back(ask, &mut ours)?;
                }
            }
        }
    }
    Ok((ours.seen, case.steps.len()))
}

/// Whether Node's client does not send a request either: it keeps it until another stream has ended, or refuses it. The stream has its number at once, so only the frames say it.
fn refuses_in_node(theirs: &mut Side, request: &Request) -> Result<bool> {
    let asked =
        json!({ "ask": "request", "fields": sent_fields(request), "isEnd": request.content.is_none() });
    let said: Value = theirs.ask(&asked)?;
    let frames = Frame::read(&unhex(said["out"].as_str().unwrap_or(""))?);
    Ok(!frames.iter().any(|frame| frame.kind == HEADERS))
}

/// And what Node's client has seen behind so many steps.
fn seen_in_node(theirs: &mut Side, case: &Case, steps: usize) -> Result<Seen> {
    let mut settings = serde_json::Map::new();
    for (id, value) in &case.settings {
        let name = match id {
            1 => "headerTableSize",
            4 => "initialWindowSize",
            5 => "maxFrameSize",
            _ => continue,
        };
        settings.insert(name.to_string(), json!(value));
    }
    let mut said: Value = theirs.ask(&json!({ "ask": "begin", "settings": settings }))?;
    let mut refused = BTreeMap::new();
    let mut left = Seen::default();
    for step in &case.steps[..steps] {
        if said["isOver"] == true {
            break;
        }
        match step {
            Step::Request(request) => {
                said = theirs.ask(&json!({
                    "ask": "request", "fields": sent_fields(request), "isEnd": request.content.is_none(),
                }))?;
            }
            Step::Goaway(own) => {
                let data = show_hex(&own.data);
                let asked = json!({ "ask": "goaway", "code": own.code, "last": own.last, "data": data });
                said = theirs.ask(&asked)?;
                left.leave(&Frame::read(&unhex(said["out"].as_str().unwrap_or(""))?));
            }
            Step::Frames(frames) => {
                let pieces: Vec<String> =
                    pieces(frames, case.piece).iter().map(|piece| show_hex(piece)).collect();
                said = theirs.ask(&json!({ "ask": "receive", "pieces": pieces }))?;
            }
        }
        // The bytes of each step are said once.
        let mut own = Seen::default();
        own.look(&Frame::read(&unhex(said["out"].as_str().unwrap_or(""))?));
        for (id, code) in own.refused {
            refused.entry(id).or_insert(code);
        }
    }
    let mut seen = seen_there(&said)?;
    (seen.refused, seen.gone) = (refused, left.gone);
    Ok(seen)
}

/// What a client sees of a whole case, a line for each stream and one for the connection: that here with a profile.
pub fn lines<E: From<anyhow::Error>>(ask: Ask<'_, E>, case: &Case, profile: &str) -> Result<Vec<String>, E> {
    Ok(seen_here(ask, case, profile)?.0.lines())
}

/// And that of Node.
pub fn lines_there(theirs: &mut Side, case: &Case) -> Result<Vec<String>> {
    Ok(seen_in_node(theirs, case, case.steps.len())?.lines())
}

pub fn node(directory: &Path) -> Result<Side> {
    Side::node(directory, &format!("{END}{}", include_str!("node.js")))
}

impl Http2 {
    fn ask_ours(&mut self, ran: &mut Ran, ours: &mut Ours, request: &Value) -> Result<Option<Value>> {
        match self.ours.try_ask::<Value>(request)? {
            Ok(said) => {
                ours.add(&said)?;
                Ok(Some(said))
            }
            Err(why) => {
                ran.wrong = Some(format!("the program of the client ended: {why}"));
                Ok(None)
            }
        }
    }

    fn request(&mut self, ours: &mut Ours, request: &Request) -> Result<Option<u64>> {
        send_request(&mut |asked| self.ours.ask::<Value>(asked), ours, request)
    }

    /// With Node's server.
    fn between(&mut self, ran: &mut Ran, ours: &mut Ours) -> Result<()> {
        let case = ran.case.clone();
        let first = ours.frames.clone();
        let mut there: Value =
            self.theirs.ask(&json!({ "ask": "serve", "settings": {}, "answers": case.answers }))?;
        // The server begins with its settings, whatever comes.
        let at = ours.frames.len();
        self.ask_ours(ran, ours, &json!({ "ask": "receive", "bytes": there["out"] }))?;
        let first = [&first, &ours.frames[at..]].concat();
        self.carry(ran, ours, &mut there, &first)?;
        let mut requests = Vec::new();
        for step in &case.steps {
            let Step::Request(request) = step else { continue };
            let at = ours.frames.len();
            let Some(id) = self.request(ours, request)? else {
                ran.wrong = Some("the client did not send a request".to_string());
                return Ok(());
            };
            requests.push((id, request.clone()));
            if case.settings.iter().any(|(id, _)| *id == 4) {
                self.ask_ours(ran, ours, &json!({ "ask": "room", "stream": id, "size": 100_000 }))?;
            }
            let first = ours.frames[at..].to_vec();
            self.carry(ran, ours, &mut there, &first)?;
            let is_answered = ours.seen.streams.get(&id).is_some_and(|own| own.is_done);
            if let Some(size) = request.content.filter(|_| !is_answered) {
                self.send(ran, ours, &mut there, id, size, &request.trailers)?;
            }
        }
        let read: Vec<Read> = serde_json::from_value(there["requests"].clone())?;
        for ((id, request), answer) in requests.iter().zip(&case.answers) {
            let Some(own) = read.iter().find(|own| own.stream == *id) else {
                ran.wrong = Some("Node's server has not read a request".to_string());
                return Ok(());
            };
            let latin = |all: &[(String, String)]| -> Vec<(String, String)> {
                all.iter().map(|(a, b)| (show_hex(a.as_bytes()), show_hex(b.as_bytes()))).collect()
            };
            // The pieces of a cookie go out one by one (RFC 9113, 8.2.3).
            let mut fields: Vec<(String, String)> = Vec::new();
            for (name, value) in sent_fields(request) {
                let pieces: Vec<&str> =
                    if name == "cookie" { value.split("; ").collect() } else { vec![&value] };
                fields.extend(pieces.iter().map(|piece| (name.clone(), piece.to_string())));
            }
            let is_whole = own.content == vec![b'x'; request.content.unwrap_or(0)]
                && own.is_ended
                && own.trailers == latin(&request.trailers);
            let is_right =
                own.fields == latin(&fields) && (is_whole || answer.is_early && request.content.is_some());
            if !is_right {
                ran.wrong =
                    Some(format!("Node's server has read another request: {own:?}, and not {request:?}"));
                return Ok(());
            }
            // And what it has answered has to come out here.
            let stream = ours.seen.streams.get(id).cloned().unwrap_or_default();
            let status = |own: &str, status: u16| (own.to_string(), status.to_string());
            let mut heads: Vec<(String, String)> =
                answer.interim.iter().map(|one| status("interim", *one)).collect();
            heads.push(status("final", answer.status));
            let had: Vec<(String, String)> = stream
                .parts
                .iter()
                .filter(|(what, _)| what != "trailers")
                .map(|(what, fields)| (what.clone(), text(&fields.first().cloned().unwrap_or_default().1)))
                .collect();
            let size = if request.method == "HEAD" { 0 } else { answer.size };
            let content: Vec<u8> = (b'a'..=b'z').cycle().take(size).collect();
            let has_fields = answer.fields.iter().all(|(name, value)| {
                let value: Vec<u8> =
                    value.chars().map(|c| u8::try_from(u32::from(c)).unwrap_or(b'?')).collect();
                let last = stream.parts.iter().find(|(what, _)| what == "final");
                last.is_some_and(|(_, fields)| fields.contains(&(name.clone().into_bytes(), value)))
            });
            let trailers = stream.parts.iter().any(|(what, _)| what == "trailers");
            let has_trailers = answer.trailer.is_some() && request.method != "HEAD";
            if had != heads
                || stream.content != content
                || !stream.is_done
                || !has_fields
                || trailers != has_trailers
            {
                ran.wrong = Some(format!(
                    "the answer of Node's server has come out as {}, and not as {answer:?}",
                    stream.shown(false)
                ));
                return Ok(());
            }
        }
        if ours.seen.failed.is_some() || there["isOver"] == true || read.iter().any(|own| own.error.is_some())
        {
            ran.wrong = Some("a connection between two right ones has failed".to_string());
        }
        Ok(())
    }

    /// Give Node's server the frames of ours, and ours what comes back, until nothing goes any more.
    fn carry(&mut self, ran: &mut Ran, ours: &mut Ours, there: &mut Value, first: &[Frame]) -> Result<()> {
        let mut bytes: Vec<u8> = first.iter().flat_map(Frame::write).collect();
        // The client's preface is no frame.
        if first.len() == ours.frames.len() {
            bytes = [PREFACE, &bytes].concat();
        }
        loop {
            *there = self.theirs.ask(&json!({ "ask": "feed", "bytes": show_hex(&bytes) }))?;
            let out = there["out"].as_str().unwrap_or("").to_string();
            if out.is_empty() || ran.wrong.is_some() || ours.seen.is_over {
                return Ok(());
            }
            let at = ours.frames.len();
            self.ask_ours(ran, ours, &json!({ "ask": "receive", "bytes": out }))?;
            give_back(&mut |asked| self.ours.ask::<Value>(asked), ours)?;
            bytes = ours.frames[at..].iter().flat_map(Frame::write).collect();
        }
    }

    /// A content as far as there is room for it, and more when the server says so.
    fn send(
        &mut self,
        ran: &mut Ran,
        ours: &mut Ours,
        there: &mut Value,
        id: u64,
        size: usize,
        trailers: &[(String, String)],
    ) -> Result<()> {
        let mut left = size;
        loop {
            // An answer without content says what each stream has room for.
            let part = left.min(9_000);
            let is_last = part == left;
            let at = ours.frames.len();
            let asked = json!({ "ask": "data", "stream": id, "content": "x".repeat(part), "isEnd": is_last && trailers.is_empty() });
            let Some(said) = self.ask_ours(ran, ours, &asked)? else { return Ok(()) };
            if said["events"][0]["is"] == "notNow" {
                ran.wrong = Some("there was no room for a content".to_string());
                return Ok(());
            }
            if is_last && !trailers.is_empty() {
                let asked =
                    json!({ "ask": "trailers", "stream": id, "fields": trailers, "mayTrail": ["x-trailer"] });
                self.ask_ours(ran, ours, &asked)?;
            }
            let frames = ours.frames[at..].to_vec();
            self.carry(ran, ours, there, &frames)?;
            left -= part;
            if is_last || ran.wrong.is_some() {
                return Ok(());
            }
        }
    }
}

fn seen_there(said: &Value) -> Result<Seen> {
    let mut seen = Seen { is_over: said["isOver"] == true, ..Seen::default() };
    seen.look(&Frame::read(&unhex(said["out"].as_str().unwrap_or(""))?));
    for own in said["others"].as_array().into_iter().flatten() {
        match own[0].as_str().unwrap_or("") {
            "leaving" => {
                let data = unhex(own[3].as_str().unwrap_or(""))?;
                seen.left.extend(own[1].as_u64().map(|code| (code, data)));
            }
            "ping" => seen.pings.push(unhex(own[1].as_str().unwrap_or(""))?),
            "settings" => seen.settings.0 += 1,
            "acknowledged" => seen.settings.1 += 1,
            "alternatives" => {
                let origin = unhex(own[2].as_str().unwrap_or(""))?;
                let of = if own[1] == 0 { text(&origin) } else { own[1].to_string() };
                seen.said.push(Said::Alternatives(of, unhex(own[3].as_str().unwrap_or(""))?));
            }
            "origins" => {
                let all = own[1].as_array().into_iter().flatten();
                let all: Result<Vec<String>> =
                    all.map(|own| Ok(text(&unhex(own.as_str().unwrap_or(""))?))).collect();
                seen.said.push(Said::Origins(all?));
            }
            "error" => {
                // The numbers are those of `nghttp2_error` in nghttp2.h. With that of PROTOCOL_ERROR Node ends a session for an answer that nobody has asked for, too, and it
                // tells the server INTERNAL_ERROR then (`onSessionInternalError`).
                let codes = match own[2].as_i64() {
                    None => vec![],
                    // And with ENHANCE_YOUR_CALM for a frame with too many settings.
                    Some(-505) => vec![1, 2, 11],
                    // Too many frames for a head: Node says INTERNAL_ERROR for all of these numbers below -900.
                    Some(-905) => vec![2],
                    Some(-524) => vec![3],
                    Some(-510) => vec![5],
                    Some(-522) => vec![6],
                    Some(-523) => vec![9],
                    Some(other) => bail!("no error {other} of nghttp2 is known here"),
                };
                seen.error = Some((own[1].as_str().unwrap_or("").to_string(), codes));
            }
            other => bail!("no event `{other}` of a session of Node"),
        }
    }
    for (id, own) in said["streams"].as_object().into_iter().flatten() {
        let Ok(id) = id.parse() else { continue };
        let mut parts = Vec::new();
        for part in own["parts"].as_array().into_iter().flatten() {
            parts.push((part[0].as_str().unwrap_or("").to_string(), hex_fields(&part[1])?));
        }
        let stream = Stream {
            request: hex_fields(&own["request"])?,
            sensitive: own["sensitive"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|own| own.as_str().unwrap_or("").into())
                .collect(),
            parts,
            content: unhex(own["content"].as_str().unwrap_or(""))?,
            is_done: own["isEnded"] == true,
            code: own["code"].as_u64().filter(|code| *code != 0),
        };
        // It says the end of a stream that was cancelled, too.
        let stream = Stream { is_done: stream.is_done && stream.code != Some(8), ..stream };
        seen.streams.insert(id, stream);
    }
    Ok(seen)
}

impl Comparison for Http2 {
    type Case = Case;
    type Ran = Ran;

    fn new(options: &Options) -> Result<Http2> {
        Ok(Http2 { ours: Side::ours(&options.runner), theirs: node(&options.node)? })
    }

    fn versions(&mut self) -> Result<String> {
        let versions: Value = self.theirs.ask(&json!({ "ask": "versions" }))?;
        Ok(format!("Node {} and its nghttp2 {}", versions["node"], versions["nghttp2"]))
    }

    fn random(random: &mut Random) -> Case {
        Case::random(random)
    }

    fn smaller(case: &Case) -> Vec<Case> {
        case.smaller()
    }

    fn run(&mut self, case: &Case) -> Result<Option<Ran>> {
        let mut ran = Ran { case: case.clone(), ours: Seen::default(), theirs: Seen::default(), wrong: None };
        if !case.answers.is_empty() {
            let mut ours = Ours::default();
            let begin = json!({ "ask": "http2", "settings": case.settings, "profile": "node" });
            self.ask_ours(&mut ran, &mut ours, &begin)?;
            self.between(&mut ran, &mut ours)?;
            ran.ours = ours.seen;
            return Ok(Some(ran));
        }
        if !case.is_whole() {
            return Ok(None);
        }
        let mut steps = case.steps.len();
        match seen_here(&mut |asked| self.ours.answer(asked), case, "node") {
            Ok(own) => (ran.ours, steps) = own,
            Err(Stop::Ended(why)) => ran.wrong = Some(format!("the program of the client ended: {why}")),
            Err(Stop::Other(why)) => return Err(why),
        }
        ran.theirs = seen_in_node(&mut self.theirs, case, steps)?;
        if let Some(Step::Request(request)) = case.steps.get(steps)
            && ran.wrong.is_none()
            && !ran.theirs.is_over
            && !refuses_in_node(&mut self.theirs, request)?
        {
            ran.wrong = Some("only Node's client sends a request".to_string());
        }
        Ok(Some(ran))
    }
}

impl crate::compare::Ran for Ran {
    fn wrong(&self) -> Option<String> {
        if let Some(why) = &self.wrong {
            return Some(why.split(':').next().unwrap_or("").to_string());
        }
        if !self.case.answers.is_empty() {
            return None;
        }
        let (ours, theirs) = (&self.ours, &self.theirs);
        if ours.is_over != theirs.is_over {
            let (who, code) = if ours.is_over { ("here", ours.failed) } else { ("in Node", theirs.failed) };
            return Some(format!("the connection is over only {who}, with {code:?}"));
        }
        // Node does not get to say its code when it is writing something else, and then the error of its session is there.
        let told = match (theirs.failed, &theirs.error) {
            (Some(code), _) => vec![code],
            (None, Some((_, codes))) => codes.clone(),
            (None, None) => vec![],
        };
        // When a block comes in pieces, nghttp2 refuses its stream before the rest is there, and a connection that the server has left is over then. The client here reads the whole block, and
        // may find that it can't be decoded, that it has too many pieces, or that something else stands between them.
        let is_cut_off = matches!(ours.failed, Some(1 | 2)) && self.case.is_interrupted();
        let is_left = self.case.has_pieces()
            && (ours.failed == Some(9) || is_cut_off)
            && theirs.left.iter().any(|(code, _)| *code == 0)
            && !theirs.refused.is_empty();
        if ours.failed.is_some() && told.is_empty() && !is_left {
            return Some(format!("the connection fails only here, with {:?}", ours.failed));
        }
        if ours.left != theirs.left {
            return Some("the server has said other ends of the connection".to_string());
        }
        if ours.said != theirs.said {
            return Some("the server has said something else of origins".to_string());
        }
        // The last stream that Node says is one of which it has told its program something. The one here can be one that was refused, too.
        let is_same = |(a, b): (&Gone, &Gone)| {
            a.1 == b.1 && (a.0 == b.0 || b.0 < a.0 && ours.refused.contains_key(&u64::from(a.0)))
        };
        if ours.gone.len() != theirs.gone.len() || !ours.gone.iter().zip(&theirs.gone).all(is_same) {
            return Some("the clients have said another last stream".to_string());
        }
        if ours.pings != theirs.pings {
            return Some("the server has sent other pings".to_string());
        }
        // And in a block that something else interrupts, one of the two may have found another error before that.
        let is_earlier = told == [9] && self.case.is_interrupted() || self.case.is_twice_wrong();
        if !told.is_empty() && !ours.failed.is_some_and(|code| told.contains(&code)) && !is_earlier {
            return Some(format!("the connection fails with {:?} here and {told:?} in Node", ours.failed));
        }
        // What came before a failure has been told by both, whatever they say of the streams that end with it.
        let is_failed = ours.failed.is_some() || theirs.failed.is_some() || theirs.error.is_some();
        for (id, a) in &ours.streams {
            // Nobody has to hear of a stream that the server wanted to open and could not.
            if id % 2 == 0 && a.request.is_empty() && !theirs.streams.contains_key(id) {
                continue;
            }
            let Some(b) = theirs.streams.get(id) else { return Some("a stream is only here".to_string()) };
            // Behind a whole response Node still says how the stream has ended.
            let is_done = a.is_done && (b.is_done || b.code.is_some());
            let what = if a.request != b.request {
                "request"
            } else if a.parts != b.parts {
                "head"
            } else if a.sensitive != b.sensitive {
                "field that is never to be indexed"
            } else if a.content != b.content
                && !(is_failed && a.content.starts_with(&b.content) | b.content.starts_with(&a.content))
            {
                "content"
            } else if a.is_done != b.is_done && !is_done && !is_failed {
                "end"
            } else if a.code != b.code && !is_done && !is_failed {
                "code"
            } else {
                continue;
            };
            return Some(format!(
                "a stream has another {what}{}",
                if is_failed { ", and the connection fails" } else { "" }
            ));
        }
        if theirs.streams.keys().any(|id| !ours.streams.contains_key(id)) {
            return Some("a stream is only in Node".to_string());
        }
        // Node tells a program of settings a turn later, and not at all when the session is over by then.
        if !is_failed && !ours.is_over && ours.settings != theirs.settings {
            return Some(
                "the server has said settings or acknowledged some another number of times".to_string(),
            );
        }
        // Which streams each has reset, and with what: nobody hears of it behind the end of the connection.
        (!is_failed && ours.refused != theirs.refused)
            .then(|| "the clients have refused different streams".to_string())
    }

    fn ended(&self) -> String {
        if !self.case.answers.is_empty() {
            return "with Node's server".to_string();
        }
        let over = if self.ours.is_over { ", and the connection ends in order" } else { "" };
        match (self.ours.failed, self.ours.streams.values().any(|own| own.code.is_some())) {
            (Some(code), _) => format!("the connection fails with {code}"),
            (None, true) => format!("a stream fails{over}"),
            (None, false) => format!("whole{over}"),
        }
    }

    fn shown(&self) -> String {
        let mut out = format!("  settings {:?}, pieces of {}\n", self.case.settings, self.case.piece);
        for step in &self.case.steps {
            match step {
                Step::Request(own) => {
                    out += &format!("  request {} {} {:?}\n", own.method, own.path, own.fields)
                }
                Step::Goaway(own) => {
                    out += &format!("  goaway {} {} {} bytes\n", own.code, own.last, own.data.len());
                }
                Step::Frames(all) => {
                    for own in all {
                        let mut payload = show_hex(&own.payload);
                        payload.truncate(120);
                        out += &format!(
                            "    kind {} flags {} stream {} {payload}\n",
                            own.kind, own.flags, own.stream
                        );
                    }
                }
            }
        }
        out += &format!("     here   {}\n", self.ours.shown());
        out += &format!("     Node   {}\n", self.theirs.shown());
        if let Some(why) = &self.wrong {
            out += &format!("     {why}\n");
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR21: an event by a name that nobody knows ends the comparison, so that nothing that the client says is passed over.
    #[test]
    fn unknown_events_of_http2_are_refused() {
        let said = |is: &str| json!({ "events": [{ "is": is }] });
        assert!(Ours::default().add(&said("pong")).is_ok());
        assert!(Ours::default().add(&said("odd")).is_err());
    }

    /// spec 069 FR21: nghttp2 has refused a head by its first piece, and its connection is over behind the server's GOAWAY. What the client here finds in the later pieces is no difference then, and it is one
    /// where the head has no such pieces, where nothing was refused, or where the server has not left.
    #[test]
    fn heads_that_node_has_refused_already() {
        let frame = |kind, flags, payload: &[u8]| Frame { kind, flags, stream: 1, payload: payload.to_vec() };
        let head = |more: usize| {
            let parts = (0..more)
                .map(|i| frame(case::CONTINUATION, if i + 1 == more { case::END_HEADERS } else { 0 }, b""));
            let first =
                frame(case::HEADERS, if more == 0 { case::END_HEADERS } else { 0 }, &[8, 2, 0x39, 0x39]);
            let frames = [first].into_iter().chain(parts).collect();
            Case { settings: Vec::new(), steps: vec![Step::Frames(frames)], answers: Vec::new(), piece: 0 }
        };
        let wrong = |case: Case, code: u64, is_refused: bool, is_left: bool| {
            let left = if is_left { vec![(0, Vec::new())] } else { Vec::new() };
            let refused = if is_refused { BTreeMap::from([(1, 1)]) } else { BTreeMap::new() };
            let ours = Seen { failed: Some(code), left: left.clone(), is_over: true, ..Seen::default() };
            let theirs = Seen { refused, left, is_over: true, ..Seen::default() };
            crate::compare::Ran::wrong(&Ran { case, ours, theirs, wrong: None })
        };
        assert_eq!(wrong(head(9), 2, true, true), None);
        assert_eq!(wrong(head(1), 9, true, true), None);
        assert!(wrong(head(1), 2, true, true).is_some() && wrong(head(0), 9, true, true).is_some());
        assert!(wrong(head(9), 2, false, true).is_some() && wrong(head(9), 2, true, false).is_some());
        assert!(wrong(head(9), 3, true, true).is_some());
    }

    /// spec 069 FR21: a first frame that acknowledges settings is no beginning of a server (RFC 9113, 3.4), and with something in it its size is wrong too (RFC 9113, 6.5). Which of the two a client names is no difference; without anything in
    /// it, or as a later frame, it is one.
    #[test]
    fn first_frames_that_are_wrong_twice() {
        let acknowledges =
            |payload: &[u8]| Frame { kind: case::SETTINGS, flags: 1, stream: 0, payload: payload.to_vec() };
        let wrong = |frames: Vec<Frame>| {
            let case = Case {
                settings: Vec::new(),
                steps: vec![Step::Frames(frames)],
                answers: Vec::new(),
                piece: 0,
            };
            let ours = Seen { failed: Some(6), is_over: true, ..Seen::default() };
            let theirs = Seen {
                error: Some(("ERR_HTTP2_ERROR".to_string(), vec![1])),
                is_over: true,
                ..Seen::default()
            };
            crate::compare::Ran::wrong(&Ran { case, ours, theirs, wrong: None })
        };
        let settings = Frame { kind: case::SETTINGS, flags: 0, stream: 0, payload: Vec::new() };
        assert_eq!(wrong(vec![acknowledges(&[0])]), None);
        assert!(
            wrong(vec![acknowledges(&[])]).is_some() && wrong(vec![settings, acknowledges(&[0])]).is_some()
        );
    }
}
