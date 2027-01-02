//! Requests on one connection of HTTP/2, and the frames of a server that nobody wrote, or the answers that Node's server is to give.

use serde::{Deserialize, Serialize};

use crate::random::Random;
use crate::sides::hex;

pub const DATA: u8 = 0;
pub const HEADERS: u8 = 1;
pub const PRIORITY: u8 = 2;
pub const RST_STREAM: u8 = 3;
pub const SETTINGS: u8 = 4;
pub const PUSH_PROMISE: u8 = 5;
pub const PING: u8 = 6;
pub const GOAWAY: u8 = 7;
pub const WINDOW_UPDATE: u8 = 8;
pub const CONTINUATION: u8 = 9;
pub const ALTSVC: u8 = 10;
pub const ORIGIN: u8 = 12;

const END_STREAM: u8 = 1;
const ACK: u8 = 1;
pub const END_HEADERS: u8 = 4;
const PADDED: u8 = 8;
const PRIORITIZED: u8 = 32;

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Frame {
    pub kind: u8,
    pub flags: u8,
    pub stream: u32,
    #[serde(with = "hex")]
    pub payload: Vec<u8>,
}

impl Frame {
    pub fn write(&self) -> Vec<u8> {
        let size = u32::try_from(self.payload.len()).unwrap_or(0).to_be_bytes();
        [&size[1..], &[self.kind, self.flags], &self.stream.to_be_bytes(), &self.payload].concat()
    }

    /// All whole frames of some bytes, behind a client's preface if there is one.
    pub fn read(bytes: &[u8]) -> Vec<Frame> {
        let mut left = bytes.strip_prefix(b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n").unwrap_or(bytes);
        let mut out = Vec::new();
        while let [a, b, c, kind, flags, s0, s1, s2, s3, rest @ ..] = left {
            let size = u32::from_be_bytes([0, *a, *b, *c]) as usize;
            let Some((payload, more)) = rest.split_at_checked(size) else { break };
            out.push(Frame {
                kind: *kind,
                flags: *flags,
                stream: u32::from_be_bytes([*s0, *s1, *s2, *s3]),
                payload: payload.to_vec(),
            });
            left = more;
        }
        out
    }

    /// The number that some bytes of the payload are.
    pub fn number(&self, at: usize) -> u32 {
        self.payload.get(at..at + 4).map_or(0, |own| u32::from_be_bytes([own[0], own[1], own[2], own[3]]))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Request {
    pub method: String,
    pub path: String,
    pub fields: Vec<(String, String)>,
    /// How many bytes of content it has; nothing for one that ends with its fields.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub content: Option<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub trailers: Vec<(String, String)>,
}

impl Request {
    fn random(random: &mut Random) -> Request {
        let method = random.pick(&["GET", "GET", "GET", "HEAD", "POST", "PUT", "OPTIONS"]);
        let has_content = ["POST", "PUT"].contains(&method);
        let content = has_content.then(|| random.pick(&[0, 1, 300, 17_000]));
        let all = [
            ("accept", "*/*"),
            ("cookie", "a=b; c=d"),
            ("x-empty", ""),
            ("user-agent", "net-tests (x)"),
            ("te", "trailers"),
            ("x", "\u{e9}"),
        ];
        let fields = all.iter().filter(|_| random.percent(35)).map(|(a, b)| (a.to_string(), b.to_string()));
        let fields = fields.collect();
        let mut own = Request {
            method: method.to_string(),
            path: random.pick(&["/", "/a/b?c=d&e", "/%C3%A9;x", "/a:b@c"]).to_string(),
            fields,
            content,
            trailers: Vec::new(),
        };
        if content.is_some() && random.percent(30) {
            own.trailers.push(("x-trailer".to_string(), "a b".to_string()));
        }
        own
    }
}

/// What Node's server does with a request.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Answer {
    pub status: u16,
    pub fields: Vec<(String, String)>,
    pub size: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trailer: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub interim: Vec<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub push: Option<String>,
    /// Whether it comes before the end of the request.
    #[serde(default)]
    pub is_early: bool,
}

impl Answer {
    fn random(random: &mut Random) -> Answer {
        let status = random.pick(&[200, 200, 201, 204, 206, 304, 404, 500, 599]);
        let all = [
            ("content-type", "text/plain"),
            ("etag", "\"abc\""),
            ("x-empty", ""),
            ("x-latin", "\u{fc}\u{e9}"),
            ("x-long", LONG),
            ("cache-control", "max-age=60, no-transform"),
        ];
        let fields = all.iter().filter(|_| random.percent(30)).map(|(a, b)| (a.to_string(), b.to_string()));
        let fields = fields.collect();
        let size =
            if [204, 304].contains(&status) { 0 } else { random.pick(&[0, 1, 100, 16_384, 16_385, 80_000]) };
        Answer {
            status,
            fields,
            size,
            trailer: (size > 0 && random.percent(30)).then(|| "z".to_string()),
            interim: if random.percent(20) { vec![random.pick(&[100, 102, 103])] } else { Vec::new() },
            push: random.percent(20).then(|| "/pushed?a=b".to_string()),
            is_early: random.percent(20),
        }
    }
}

const LONG: &str = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ !\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Step {
    Request(Request),
    /// Frames of the server.
    Frames(Vec<Frame>),
    /// The program itself says that the connection ends.
    Goaway(Goaway),
}

/// What `goaway` of a session of Node takes.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Goaway {
    pub code: u32,
    /// The last stream that is still taken, and the one that was taken last when it is 0.
    pub last: u32,
    #[serde(with = "hex")]
    pub data: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Case {
    /// The settings of the client.
    pub settings: Vec<(u16, u32)>,
    /// With frames that somebody has made up; without any, Node's server gives these answers.
    pub steps: Vec<Step>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub answers: Vec<Answer>,
    /// How many bytes come at a time, and all at once when it is 0.
    pub piece: usize,
}

/// An integer with a prefix of so many bits (RFC 7541, 5.1).
fn integer(first: u8, bits: u32, value: usize) -> Vec<u8> {
    let most = (1 << bits) - 1;
    if value < most {
        return vec![first | u8::try_from(value).unwrap_or(0)];
    }
    let mut out = vec![first | u8::try_from(most).unwrap_or(0)];
    let mut left = value - most;
    while left >= 128 {
        out.push(u8::try_from(left % 128 + 128).unwrap_or(0));
        left /= 128;
    }
    out.push(u8::try_from(left).unwrap_or(0));
    out
}

/// Strings in Huffman's code, from RFC 7541, C.4 and C.6.
const HUFFMAN: [&str; 6] =
    ["f1e3c2e5f23a6ba0ab90f4ff", "a8eb10649cbf", "25a849e95ba97d7f", "aec3771a4b", "9bd9ab", "640eff"];

fn string(random: &mut Random, own: &str) -> Vec<u8> {
    if random.percent(6) {
        let mut bytes = crate::sides::unhex(random.pick(&HUFFMAN)).unwrap_or_default();
        if random.percent(30) {
            // An end that is no padding, or that is too long.
            bytes.push(random.pick(&[0xff, 0x00, 0xfe, 0x07]));
        }
        return [integer(0x80, 7, bytes.len()), bytes].concat();
    }
    // One character is one byte.
    let bytes: Vec<u8> = own.chars().map(|c| u8::try_from(u32::from(c)).unwrap_or(b'?')).collect();
    [integer(0, 7, bytes.len()), bytes].concat()
}

/// Where the static table has a name (RFC 7541, A).
const PLACES: [(&str, usize); 14] = [
    (":authority", 1),
    (":method", 2),
    (":path", 4),
    (":scheme", 6),
    (":status", 8),
    ("cache-control", 24),
    ("content-length", 28),
    ("content-type", 31),
    ("date", 33),
    ("etag", 34),
    ("location", 46),
    ("server", 54),
    ("set-cookie", 55),
    ("vary", 59),
];

const STATUSES: [(&str, usize); 7] =
    [("200", 8), ("204", 9), ("206", 10), ("304", 11), ("400", 12), ("404", 13), ("500", 14)];

fn block(random: &mut Random, fields: &[(String, String)]) -> Vec<u8> {
    let mut out = Vec::new();
    if random.percent(3) {
        out.extend(integer(0x20, 5, random.pick(&[0, 100, 4_096, 4_097, 100_000])));
    }
    for (name, value) in fields {
        if name == ":status"
            && random.percent(80)
            && let Some((_, place)) = STATUSES.iter().find(|(own, _)| own == value)
        {
            out.extend(integer(0x80, 7, *place));
            continue;
        }
        let (first, bits) = random.pick(&[(0x40, 6), (0x00, 4), (0x10, 4)]);
        match PLACES.iter().find(|(own, _)| own == name) {
            Some((_, place)) if random.percent(80) => out.extend(integer(first, bits, *place)),
            _ => {
                out.push(first);
                out.extend(string(random, name));
            }
        }
        out.extend(string(random, value));
    }
    if random.percent(8) {
        // One that was put into the table before, or one that nobody has put there.
        out.extend(integer(0x80, 7, random.pick(&[62, 63, 64, 70, 61, 0, 5])));
    }
    out
}

/// Fields that say nothing of the message, and some that no message may have.
const FIELDS: [(&str, &str); 24] = [
    ("content-type", "text/plain"),
    ("date", "Tue, 15 Nov 1994 08:12:31 GMT"),
    ("etag", "\"abc\""),
    ("set-cookie", "a=b"),
    ("set-cookie", "c=d"),
    ("vary", "accept"),
    ("server", "x"),
    ("location", "/a"),
    ("cache-control", "no-store"),
    ("x-empty", ""),
    ("x-latin", "\u{fc}\u{e9}"),
    ("priority", "u=3, i"),
    ("x-long", LONG),
    ("content-type", "a/b"),
    ("etag", "\"d\""),
    ("te", "trailers"),
    ("X-Upper", "a"),
    ("connection", "close"),
    ("transfer-encoding", "chunked"),
    ("x space", "a"),
    ("x", " a"),
    ("x", "a\r\nb"),
    (":path", "/"),
    ("", "a"),
];

fn some_fields(random: &mut Random) -> Vec<(String, String)> {
    // The last eight are wrong.
    let most = if random.percent(6) { FIELDS.len() } else { FIELDS.len() - 8 };
    (0..random.below(4))
        .map(|_| random.pick(&FIELDS[..most]))
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

/// A field block in as many frames as it is cut into, with padding and a priority at times.
fn headers(random: &mut Random, stream: u32, fields: &[(String, String)], is_end: bool) -> Vec<Frame> {
    let mut block = block(random, fields);
    if random.percent(1) {
        // More fields than Node takes, or nearly so.
        for _ in 0..120 + random.below(16) {
            block.extend(b"\0\x01a\x01b");
        }
    }
    if random.percent(1) {
        // And longer ones, together or alone.
        for size in random.pick(&[&[65_000][..], &[65_536], &[65_537], &[30_000, 40_000], &[60_000]]) {
            block.extend(b"\0\x01c");
            block.extend(integer(0, 7, *size));
            block.extend(std::iter::repeat_n(b'd', *size));
        }
    }
    let mut flags = if is_end { END_STREAM } else { 0 };
    let cut = if random.percent(8) { random.below(block.len() + 1) } else { block.len() };
    let (first, rest) = block.split_at(cut);
    let mut payload = first.to_vec();
    if random.percent(8) {
        flags |= PRIORITIZED;
        let on = random.pick(&[0, 1, 3, stream, 0x8000_0000]);
        payload = [&on.to_be_bytes()[..], &[random.pick(&[0, 15, 255])], &payload].concat();
    }
    if random.percent(8) {
        flags |= PADDED;
        let size = random.pick(&[0, 1, 200]);
        let own = if random.percent(8) { 255 } else { size };
        payload = [&[own], &payload[..], &vec![random.pick(&[0, 0, 1]); usize::from(size)]].concat();
    }
    // The largest frame that everybody takes has 16,384 bytes.
    let is_long = block.len() > 16_000;
    let (first, rest) = if is_long { block.split_at(16_000) } else { (first, rest) };
    if is_long {
        payload = first.to_vec();
        flags &= END_STREAM;
    }
    let is_whole = rest.is_empty() && !random.percent(3);
    let mut out = vec![Frame {
        kind: HEADERS,
        flags: if is_whole { flags | END_HEADERS } else { flags },
        stream,
        payload,
    }];
    if !is_whole {
        // In several frames, some of them empty: Node takes eight.
        let mut left = rest;
        while left.len() > 16_000 {
            out.push(Frame { kind: CONTINUATION, flags: 0, stream, payload: left[..16_000].to_vec() });
            left = &left[16_000..];
        }
        for _ in 0..if random.percent(20) { random.below(12) } else { 0 } {
            out.push(Frame { kind: CONTINUATION, flags: 0, stream, payload: Vec::new() });
        }
        out.push(Frame { kind: CONTINUATION, flags: END_HEADERS, stream, payload: left.to_vec() });
    }
    out
}

fn data(random: &mut Random, stream: u32, content: &[u8], is_end: bool) -> Frame {
    let mut flags = if is_end { END_STREAM } else { 0 };
    let mut payload = content.to_vec();
    if random.percent(10) {
        flags |= PADDED;
        let size = random.pick(&[0, 1, 200]);
        let own = if random.percent(8) { 255 } else { size };
        payload = [&[own], &payload[..], &vec![random.pick(&[0, 0, 1]); usize::from(size)]].concat();
    }
    Frame { kind: DATA, flags, stream, payload }
}

/// The answer to one request, frame by frame.
fn answer(random: &mut Random, stream: u32, method: &str) -> Vec<Vec<Frame>> {
    let mut out = Vec::new();
    let of = |status: u16, more: Vec<(String, String)>| {
        let mut all = vec![(":status".to_string(), status.to_string())];
        all.extend(more);
        all
    };
    while random.percent(12) {
        let status = random.pick(&[100, 103, 103, 199, 101]);
        let more = some_fields(random);
        let is_end = random.percent(3);
        out.push(headers(random, stream, &of(status, more), is_end));
    }
    let status = random.pick(&[200, 200, 200, 204, 206, 304, 404, 500, 299, 600, 99, 999]);
    let is_empty = method == "HEAD" || [204, 304].contains(&status);
    let size = if is_empty && !random.percent(4) { 0 } else { random.pick(&[0, 1, 5, 300, 16_384, 16_385]) };
    let mut more = some_fields(random);
    if random.percent(40) {
        let said = if random.percent(8) || is_empty { random.pick(&[size + 1, 5]) } else { size };
        let place = random.below(more.len() + 1);
        let value = if random.percent(3) {
            random.pick(&["x", "", "-1", "+1", "1, 1"]).to_string()
        } else {
            said.to_string()
        };
        more.insert(place, ("content-length".to_string(), value));
    }
    let has_trailers = random.percent(15);
    let mut fields = of(status, more);
    if random.percent(2) {
        let place = random.below(fields.len());
        fields.swap(0, place);
    }
    if random.percent(1) {
        fields.remove(0);
    }
    let is_end = size == 0 && !has_trailers && random.percent(80);
    out.push(headers(random, stream, &fields, is_end));
    if is_end {
        return out;
    }
    let content: Vec<u8> = random.bytes(size).iter().map(|b| b'a' + b % 26).collect();
    let parts = if content.is_empty() {
        vec![Vec::new()]
    } else {
        content.chunks(random.pick(&[16_384, 16_384, 100])).take(20).map(<[u8]>::to_vec).collect()
    };
    let count = parts.len();
    for (i, part) in parts.iter().enumerate() {
        out.push(vec![data(random, stream, part, i + 1 == count && !has_trailers)]);
    }
    if has_trailers {
        let mut fields = some_fields(random);
        if random.percent(5) {
            fields.push((":status".to_string(), "200".to_string()));
        }
        let is_end = !random.percent(6);
        out.push(headers(random, stream, &fields, is_end));
    }
    out
}

/// Origins as a frame has them. One that is none Node hands on as it is, which `tests/profiles/rfc8336/` has.
const ORIGINS: [&str; 5] =
    ["https://a.test", "https://b.test:8443", "http://c.test", "https://[::1]:1", "https://192.0.2.1"];

/// A text with its length in two bytes in front (RFC 7838, 4; RFC 8336, 2.1).
fn sized(own: &str) -> Vec<u8> {
    [&u16::try_from(own.len()).unwrap_or(0).to_be_bytes()[..], own.as_bytes()].concat()
}

/// A frame of the connection, or a wrong one.
fn other(random: &mut Random, last: u32) -> Vec<Frame> {
    let frame = |kind, flags, stream, payload: Vec<u8>| vec![Frame { kind, flags, stream, payload }];
    let stream = random.pick(&[0, 1, last, last + 2, 2, 4]);
    let code = random.pick(&[0_u32, 1, 2, 5, 7, 8, 11, 99]).to_be_bytes().to_vec();
    match random.below(18) {
        0 | 1 => frame(PING, 0, 0, random.bytes(8)),
        2 => frame(PING, ACK, 0, random.bytes(8)),
        3 | 4 => frame(
            WINDOW_UPDATE,
            0,
            random.pick(&[0, last]),
            random.pick(&[1_u32, 1_000, 0x7fff_ffff, 0, 0x8000_0001]).to_be_bytes().to_vec(),
        ),
        5 | 6 => {
            let one = random.pick(&[
                (1, 0),
                (1, 4_096),
                (2, 0),
                (3, 0),
                (3, 100),
                (4, 0),
                (4, 65_535),
                (5, 16_384),
                (6, 100),
                (8, 1),
                (9, 1),
                (99, 7),
                (2, 1),
                (2, 2),
                (4, 0x8000_0000),
                (5, 16_383),
                (5, 16_777_216),
                (8, 2),
            ]);
            let (id, value): (u16, u32) = one;
            // Node takes 32 of them.
            let times = if random.percent(10) { 30 + random.below(5) } else { 1 };
            frame(SETTINGS, 0, 0, [&id.to_be_bytes()[..], &value.to_be_bytes()].concat().repeat(times))
        }
        7 => frame(SETTINGS, ACK, 0, Vec::new()),
        8 => frame(RST_STREAM, 0, last, code),
        9 => frame(
            GOAWAY,
            0,
            0,
            [&random.pick(&[0, 1, last, last + 2, 0x7fff_ffff]).to_be_bytes()[..], &code, b"why"].concat(),
        ),
        10 => frame(PRIORITY, 0, stream, [&random.pick(&[0, 1, stream]).to_be_bytes()[..], &[15]].concat()),
        11 => {
            let host = random.pick(&[
                "a.test",
                "a.test",
                "a.test",
                "a_b!~*'().test:80",
                "a%zz",
                "a b",
                "a/b",
                "[::1]",
                "",
                "u@a",
                "a\"",
            ]);
            let path =
                random.pick(&["/p", "/p", "/p", "/p?a={b}|\"", "/\u{e9}", "/a b", "p", "*", "", "/%zz#c"]);
            let method = random.pick(&["GET", "GET", "GET", "POST", "HEAD", "G T", ""]);
            let fields = [(":method", method), (":scheme", "http"), (":authority", host), (":path", path)]
                .map(|(a, b)| (a.to_string(), b.to_string()));
            let block = block(random, &fields);
            frame(
                PUSH_PROMISE,
                END_HEADERS,
                last,
                [&random.pick(&[2_u32, 4, 3, 0]).to_be_bytes()[..], &block].concat(),
            )
        }
        // Types that nobody knows, and that of RFC 9218.
        12 | 13 => {
            let size = random.below(20);
            let payload = random.bytes(size);
            frame(random.pick(&[16, 11, 0x42, 255]), random.pick(&[0, 1, 255]), stream, payload)
        }
        14 => frame(CONTINUATION, END_HEADERS, stream, Vec::new()),
        // Where else an origin is, mostly in its place, and for which origins the connection is.
        15 => {
            let origin = random.pick(&ORIGINS);
            let value = random.pick(&["h2=\":1\"", "clear", "h3=\"b.test:2\"; ma=5", "", "\u{e9}", "?"]);
            let (stream, origin) = match random.below(20) {
                0 => (0, ""),
                1 => (stream, origin),
                2..=10 => (0, origin),
                _ => (stream.max(1), ""),
            };
            let mut payload = [sized(origin), value.as_bytes().to_vec()].concat();
            if random.percent(5) {
                payload.truncate(random.below(4));
            }
            frame(ALTSVC, random.pick(&[0, 0, 1, 255]), stream, payload)
        }
        16 => {
            let mut payload: Vec<u8> = (0..random.below(5))
                .flat_map(|_| sized(if random.percent(10) { "" } else { random.pick(&ORIGINS) }))
                .collect();
            if random.percent(10) {
                payload.truncate(random.below(payload.len() + 1));
            }
            let stream = if random.percent(90) { 0 } else { stream };
            frame(ORIGIN, random.pick(&[0, 0, 0, 0, 1, 8, 16, 128, 255]), stream, payload)
        }
        _ => {
            // Of the wrong size, or in the wrong place: one fault at a time, for which of two one names is one's own choice.
            let sizes = [
                (PRIORITY, 5, last),
                (RST_STREAM, 4, last),
                (SETTINGS, 6, 0),
                (PING, 8, 0),
                (WINDOW_UPDATE, 4, 0),
                (GOAWAY, 8, 0),
            ];
            let (kind, size, place) = random.pick(&sizes);
            let (size, place) = if random.percent(50) {
                (random.pick(&[0, size - 1, if kind == GOAWAY { 1 } else { size + 1 }]), place)
            } else {
                (size, u32::from(place == 0))
            };
            frame(kind, 0, place, vec![0; size])
        }
    }
}

impl Case {
    /// Whether the last field block is whole. What one says of the beginning of one is nobody's business.
    pub fn is_whole(&self) -> bool {
        let frames = self.steps.iter().filter_map(|step| match step {
            Step::Frames(all) => Some(all),
            Step::Request(_) | Step::Goaway(_) => None,
        });
        let is_of_block = |own: &&Frame| [HEADERS, PUSH_PROMISE, CONTINUATION].contains(&own.kind);
        frames.flatten().rfind(is_of_block).is_none_or(|own| own.flags & END_HEADERS != 0)
    }

    /// Whether a head can come in pieces, in bytes or in frames. nghttp2 finds what is wrong with such a one before all of it is there.
    pub fn has_pieces(&self) -> bool {
        let is_cut = |own: &Frame| own.kind == HEADERS && own.flags & END_HEADERS == 0;
        self.piece > 0
            || self.steps.iter().any(|step| matches!(step, Step::Frames(all) if all.iter().any(is_cut)))
    }

    /// Whether a frame is wrong in two ways, for which one a client names is its own choice: too short for its priority, and too long in its padding; or the first one of all, which is no beginning since it acknowledges settings, and
    /// has something in it.
    pub fn is_twice_wrong(&self) -> bool {
        let is_twice = |own: &Frame| {
            own.kind == HEADERS
                && own.flags & PADDED != 0
                && own.flags & PRIORITIZED != 0
                && own.payload.len() < 6
        };
        let of = |step: &Step| if let Step::Frames(all) = step { all.clone() } else { Vec::new() };
        let frames: Vec<Frame> = self.steps.iter().flat_map(of).collect();
        let is_no_beginning =
            |own: &Frame| own.kind == SETTINGS && own.flags & ACK != 0 && !own.payload.is_empty();
        frames.first().is_some_and(is_no_beginning) || frames.iter().any(is_twice)
    }

    /// Whether something else stands behind a part of a block than the next one, or there are so many parts that Node takes no more, nine behind the first one.
    pub fn is_interrupted(&self) -> bool {
        let frames: Vec<&Frame> = self
            .steps
            .iter()
            .filter_map(|step| match step {
                Step::Frames(all) => Some(all),
                Step::Request(_) | Step::Goaway(_) => None,
            })
            .flatten()
            .collect();
        let is_part = |own: &Frame| {
            [HEADERS, PUSH_PROMISE, CONTINUATION].contains(&own.kind) && own.flags & END_HEADERS == 0
        };
        let is_other = frames
            .windows(2)
            .any(|two| is_part(two[0]) && (two[1].kind != CONTINUATION || two[1].stream != two[0].stream));
        is_other || frames.windows(9).any(|all| all.iter().all(|own| own.kind == CONTINUATION))
    }

    pub fn random(random: &mut Random) -> Case {
        let mut settings = Vec::new();
        if random.percent(30) {
            settings.push((4, random.pick(&[0_u32, 10, 20_000, 65_535, 200_000])));
        }
        if random.percent(20) {
            settings.push((1, random.pick(&[0, 100, 4_096, 10_000])));
        }
        if random.percent(10) {
            settings.push((5, random.pick(&[16_384, 20_000])));
        }
        let piece = random.pick(&[0, 0, 0, 1, 7, 9, 100]);
        if random.percent(25) {
            let count = 1 + random.below(4);
            let steps = (0..count).map(|_| Step::Request(Request::random(random))).collect();
            let answers = (0..count).map(|_| Answer::random(random)).collect();
            return Case { settings, steps, answers, piece };
        }
        let mut steps = Vec::new();
        let mut own: Vec<Frame> = Vec::new();
        if random.percent(97) {
            own.push(Frame { kind: SETTINGS, flags: 0, stream: 0, payload: Vec::new() });
        }
        if random.percent(50) {
            own.push(Frame { kind: SETTINGS, flags: ACK, stream: 0, payload: Vec::new() });
        }
        steps.push(Step::Frames(own));
        let mut last = 1;
        let mut left: Vec<Vec<Vec<Frame>>> = Vec::new();
        for i in 0..1 + random.below(3) {
            last = 2 * u32::try_from(i).unwrap_or(0) + 1;
            let request = Request { trailers: Vec::new(), ..Request::random(random) };
            left.push(answer(random, last, &request.method));
            steps.push(Step::Request(request));
            if piece == 0 && random.percent(2) {
                // What Node does against the text with other values is in `tests/profiles/rfc9113/`.
                let size = random.pick(&[0, 3, 16_376, 16_377]);
                let last = random.pick(&[0, 10, 3]);
                steps.push(Step::Goaway(Goaway { code: 0, last, data: random.bytes(size) }));
            }
            // Some of the frames, those of several streams between each other.
            let mut out = Vec::new();
            for _ in 0..random.below(12) {
                if random.percent(15) {
                    out.extend(other(random, last));
                }
                let place = random.below(left.len());
                if !left[place].is_empty() {
                    out.extend(left[place].remove(0));
                }
            }
            steps.push(Step::Frames(out));
        }
        let mut rest: Vec<Frame> = left.into_iter().flatten().flatten().collect();
        if random.percent(30) {
            let own = other(random, last);
            let place = random.below(rest.len() + 1);
            rest.splice(place..place, own);
        }
        steps.push(Step::Frames(rest));
        if random.percent(10)
            && let Some(Step::Frames(all)) =
                steps.iter_mut().rev().find(|step| matches!(step, Step::Frames(all) if !all.is_empty()))
        {
            let place = random.below(all.len());
            match random.below(4) {
                0 => drop(all.remove(place)),
                1 => all[place].flags ^= random.pick(&[1, 4, 8, 32]),
                2 => all[place].stream ^= random.pick(&[1, 2, 3]),
                _ => drop(all[place].payload.pop()),
            }
        }
        let mut own = Case { settings, steps, answers: Vec::new(), piece };
        // Where nothing is left to do behind such an end nghttp2 stops, in the middle of a head too.
        if own.has_pieces() {
            own.steps.retain(|step| !matches!(step, Step::Goaway(_)));
        }
        own
    }

    pub fn smaller(&self) -> Vec<Case> {
        let mut out = Vec::new();
        let mut with = |change: &dyn Fn(&mut Case)| {
            let mut own = self.clone();
            change(&mut own);
            if own != *self {
                out.push(own);
            }
        };
        with(&|own| own.piece = 0);
        with(&|own| own.settings.clear());
        for i in (0..self.steps.len()).rev() {
            with(&|own| drop(own.steps.remove(i)));
            match &self.steps[i] {
                Step::Goaway(_) => {}
                Step::Request(request) => {
                    let change = |change: &dyn Fn(&mut Request)| {
                        let mut request = request.clone();
                        change(&mut request);
                        Step::Request(request)
                    };
                    with(&|own| own.steps[i] = change(&|request| request.fields.clear()));
                    with(&|own| own.steps[i] = change(&|request| request.trailers.clear()));
                    with(&|own| {
                        own.steps[i] = change(&|request| {
                            request.method = "GET".to_string();
                            request.path = "/".to_string();
                            request.content = None;
                            request.trailers.clear();
                        });
                    });
                }
                Step::Frames(frames) => {
                    for size in [frames.len() / 2, frames.len() / 4, 1] {
                        for at in (0..frames.len()).step_by(size.max(1)).take(20) {
                            with(&|own| {
                                let mut frames = frames.clone();
                                frames.drain(at..(at + size.max(1)).min(frames.len()));
                                own.steps[i] = Step::Frames(frames);
                            });
                        }
                    }
                    for at in 0..frames.len().min(20) {
                        for size in [frames[at].payload.len() / 2, 1] {
                            with(&|own| {
                                let mut frames = frames.clone();
                                let left = frames[at].payload.len().saturating_sub(size);
                                frames[at].payload.truncate(left);
                                own.steps[i] = Step::Frames(frames);
                            });
                        }
                    }
                }
            }
        }
        for i in 0..self.answers.len() {
            with(&|own| {
                own.answers[i].fields.clear();
                own.answers[i].interim.clear();
            });
            with(&|own| own.answers[i].push = None);
            with(&|own| own.answers[i].trailer = None);
            with(&|own| own.answers[i].size /= 2);
        }
        out
    }
}
