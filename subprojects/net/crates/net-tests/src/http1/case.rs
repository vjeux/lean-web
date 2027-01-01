//! Requests that nobody wrote, and what a server answers to them.

use serde::{Deserialize, Serialize};

use crate::random::Random;
use crate::sides::{show_hex, unhex};

/// Pieces of bytes, as digits in a file.
pub mod pieces {
    use serde::{Deserialize as _, Deserializer, Serialize as _, Serializer, de::Error as _};

    pub fn serialize<S: Serializer>(own: &[Vec<u8>], to: S) -> Result<S::Ok, S::Error> {
        own.iter().map(|piece| super::show_hex(piece)).collect::<Vec<_>>().serialize(to)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(from: D) -> Result<Vec<Vec<u8>>, D::Error> {
        Vec::<String>::deserialize(from)?
            .iter()
            .map(|own| super::unhex(own).map_err(D::Error::custom))
            .collect()
    }
}

/// A request, and what comes back.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Exchange {
    pub method: String,
    pub target: String,
    pub fields: Vec<(String, String)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub content: Option<String>,
    /// The content goes out in chunks of this, with these trailers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub parts: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub trailers: Vec<(String, String)>,
    /// The bytes of the server, cut where they came.
    #[serde(with = "pieces")]
    pub pieces: Vec<Vec<u8>>,
    /// Whether the server ends the connection behind them.
    pub is_ended: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Case {
    pub exchanges: Vec<Exchange>,
    /// Whether the bytes of the last response are not as they were made.
    pub is_changed: bool,
}

const METHODS: [&str; 10] =
    ["GET", "GET", "GET", "GET", "HEAD", "POST", "PUT", "DELETE", "OPTIONS", "CONNECT"];

const REASONS: [(u16, &str); 22] = [
    (200, "OK"),
    (200, "OK"),
    (200, ""),
    (201, "Created"),
    (204, "No Content"),
    (205, "Reset Content"),
    (206, "Partial Content"),
    (301, "Moved Permanently"),
    (304, "Not Modified"),
    (400, "Bad Request"),
    (404, "Not Found"),
    (404, "Not  Found "),
    (500, "Internal\tServer Error"),
    (503, "Service Unavailable"),
    (101, "Switching Protocols"),
    (299, "\u{fc}ber"),
    (599, "x"),
    (600, "x"),
    (999, "x"),
    (199, "x"),
    (99, "x"),
    (0, "x"),
];

/// Fields that say nothing of the message.
const FIELDS: [(&str, &str); 17] = [
    ("X-Fold", "a\r\n b"),
    ("X-Fold", "a \r\n\t \r\n b"),
    ("Proxy-Connection", "close"),
    ("Content-Type", "text/plain; charset=utf-8"),
    ("Date", "Tue, 15 Nov 1994 08:12:31 GMT"),
    ("ETag", "\"abc\""),
    ("Set-Cookie", "a=b; Path=/"),
    ("Set-Cookie", "c=d"),
    ("Vary", "Accept"),
    ("X-Empty", ""),
    ("X-Spaces", "  a  b\t"),
    ("X-Latin", "\u{fc}\u{e9}"),
    ("x_y.z!#$%&'*+-^`|~", "1"),
    ("Link", "</a>; rel=\"next\", </b>; rel=prev"),
    ("X-Quoted", "\"a, b\" \\"),
    ("Upgrade", "h2c"),
    ("Keep-Alive", "timeout=5"),
];

const CONNECTIONS: [&str; 12] = [
    "close",
    "keep-alive",
    "Keep-Alive",
    "CLOSE",
    "x, close",
    "upgrade",
    "keep-alive, x",
    ", close",
    "keep-alive, close",
    "Upgrade",
    "\"a, close, b\"",
    "close;a",
];

/// Pieces that a message can have in the wrong place.
pub const ODD: [&[u8]; 26] = [
    b"\r",
    b"\n",
    b"\r\n",
    b" ",
    b"\t",
    b"\0",
    b":",
    b";",
    b",",
    b"\"",
    b"\x7f",
    b"\x0b",
    b"\x0c",
    b"\x80",
    b"\r\n\r\n",
    b"0",
    b"-",
    b"+1",
    b"0x",
    b"g",
    b"Content-Length: 5\r\n",
    b"Transfer-Encoding: chunked\r\n",
    b"Transfer-Encoding: gzip\r\n",
    b"Connection: close\r\n",
    b" a: b\r\n",
    b"HTTP/1.1 200 OK\r\n",
];

/// The fields that say where a request goes, how long its content is and what becomes of its connection. Whoever asks for a request gives the last one only.
pub const ABOUT: [&str; 5] = ["Host", "Connection", "Trailer", "Content-Length", "Transfer-Encoding"];

impl Exchange {
    /// The fields that say nothing of the message.
    pub fn own_fields(&self) -> Vec<(String, String)> {
        self.fields.iter().filter(|(name, _)| !ABOUT.contains(&name.as_str())).cloned().collect()
    }

    /// The others that this request has to have, by RFC 9112: `Host` (3.2); `Connection` as Node says it, `keep-alive` unless the last request says `close` (9.6); and for a content its length, or
    /// chunks with the names of the trailers (6.1, 6.2; RFC 9110, 6.6.2). One without content says so where its method expects some (RFC 9110, 8.6).
    pub fn fields_about(&self) -> Vec<(String, String)> {
        let own = |name: &str, value: &str| (name.to_string(), value.to_string());
        // The authority of the address that was asked for, which has its port in a request for a tunnel.
        let mut all = vec![own("Host", if self.method == "CONNECT" { "a.test:80" } else { "a.test" })];
        let said = self.fields.iter().find(|(name, _)| name == "Connection");
        all.push(said.cloned().unwrap_or_else(|| own("Connection", "keep-alive")));
        if self.is_in_chunks() {
            all.extend(self.trailers.iter().map(|(name, _)| own("Trailer", name)));
            all.push(own("Transfer-Encoding", "chunked"));
        } else if self.content.is_some() || ["POST", "PUT"].contains(&self.method.as_str()) {
            all.push(own("Content-Length", &self.whole_content().len().to_string()));
        }
        all
    }

    pub fn is_in_chunks(&self) -> bool {
        !self.parts.is_empty() || !self.trailers.is_empty()
    }

    /// All of its content, without the chunks.
    pub fn whole_content(&self) -> String {
        if self.is_in_chunks() { self.parts.concat() } else { self.content.clone().unwrap_or_default() }
    }

    /// The target as Node's client is told.
    pub fn target_there(&self) -> &str {
        if self.method == "CONNECT" { "a.test:80" } else { &self.target }
    }

    fn random(random: &mut Random, is_last: bool) -> Exchange {
        let method = random.pick(&METHODS);
        // A tunnel or another protocol is the last that a connection has.
        let method = if method == "CONNECT" && !is_last { "GET" } else { method };
        let targets: &[&str] = if method == "OPTIONS" {
            &["*", "/", "/a?b=c"]
        } else {
            &["/", "/a/b?c=d&e", "/%C3%A9;x", "/a:b@c", "/?"]
        };
        let mut fields = Vec::new();
        for (name, value) in
            [("Accept", "*/*"), ("User-Agent", "net-tests (x)"), ("X-Empty", ""), ("Cookie", "a=b; c=d")]
        {
            if random.percent(30) {
                fields.push((name.to_string(), value.to_string()));
            }
        }
        // The last one can say that it is.
        if is_last && random.percent(10) {
            fields.push(("Connection".to_string(), "close".to_string()));
        }
        let has_content = ["POST", "PUT"].contains(&method) || method == "DELETE" && random.percent(20);
        let content = has_content.then(|| "x".repeat(random.pick(&[0, 1, 5, 300])));
        let (mut parts, mut trailers) = (Vec::new(), Vec::new());
        if content.is_some() && random.percent(40) {
            parts = (0..random.below(4)).map(|_| "y".repeat(random.pick(&[0, 1, 15, 16, 300]))).collect();
            if random.percent(50) {
                trailers.push(("X-Trailer".to_string(), "a b".to_string()));
            }
        }
        let content = if parts.is_empty() && trailers.is_empty() { content } else { None };
        let (bytes, is_ended) = answer(random, method, is_last);
        Exchange {
            method: method.to_string(),
            target: random.pick(targets).to_string(),
            fields,
            content,
            parts,
            trailers,
            pieces: random.pieces(&bytes),
            is_ended,
        }
    }
}

/// A field in any of the ways in which one can write it.
pub fn field(random: &mut Random, name: &str, value: &str) -> Vec<u8> {
    let name = match random.below(6) {
        0 => name.to_lowercase(),
        1 => name.to_uppercase(),
        _ => name.to_string(),
    };
    let before = random.pick(&["", " ", " ", " ", "\t", "  \t"]);
    let behind = random.pick(&["", "", "", " ", "\t "]);
    // One character is one byte here, which is more than ASCII has.
    let value: Vec<u8> = value.chars().map(|c| u8::try_from(u32::from(c)).unwrap_or(b'?')).collect();
    [name.as_bytes(), b":", before.as_bytes(), &value, behind.as_bytes(), b"\r\n"].concat()
}

/// A list of a few of these words, with what can stand between the items of one and around them, or cannot.
pub fn list(random: &mut Random, words: &[&str]) -> String {
    let mut out = random.pick(&["", "", "", "", ",", " , "]).to_string();
    for i in 0..1 + random.below(3) {
        if i > 0 {
            out += random.pick(&[", ", ",", " ,", "\t,\t", ",,", ", ,", " ", ";"]);
        }
        let word = random.pick(words);
        out += &match random.below(5) {
            0 => word.to_uppercase(),
            _ => word.to_string(),
        };
        out += random.pick(&["", "", "", "", "", "", " x", "\tx", "x", ";a=b", " ;a", ";a=\"b,c\"", "\""]);
    }
    out + random.pick(&["", "", "", "", ",", ", ", ",,"])
}

const OPTIONS: [&str; 8] = ["close", "keep-alive", "upgrade", "close", "keep-alive", "x", "keep", "te"];
const CODINGS: [&str; 7] = ["chunked", "chunked", "gzip", "identity", "x-gzip", "chunke", "x"];

pub fn chunks(random: &mut Random, content: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for piece in random.pieces(content) {
        let size = piece.len();
        let digits = match random.below(4) {
            0 => format!("{size:X}"),
            1 => format!("00{size:x}"),
            _ => format!("{size:x}"),
        };
        let extension = random.pick(&["", "", "", ";a", ";a=b", ";a=\"b c\"", ";a=b;c=d"]);
        out.extend([digits.as_bytes(), extension.as_bytes(), b"\r\n", &piece, b"\r\n"].concat());
    }
    out.extend(random.pick(&[&b"0\r\n"[..], b"0\r\n", b"000\r\n", b"0;a=b\r\n"]));
    if random.percent(30) {
        out.extend(field(random, "X-Trailer", "a"));
    }
    if random.percent(1) && random.percent(30) {
        // Node has a limit for the number of fields here too, 1,000.
        (0..998 + random.below(5)).for_each(|i| out.extend(format!("a:{i}\r\n").bytes()));
    }
    if random.percent(10) {
        let own = random.pick(&[
            ("Expires", "Tue, 15 Nov 1994 08:12:31 GMT"),
            ("Content-Length", "5"),
            ("Transfer-Encoding", "x"),
            ("X-Fold", "a\r\n b"),
            ("Connection", "x, close"),
            ("Connection", "keep-alive"),
            ("Proxy-Connection", "close"),
        ]);
        out.extend(field(random, own.0, own.1));
    }
    out.extend(b"\r\n");
    out
}

/// What a server says, and whether it ends the connection behind that.
pub fn answer(random: &mut Random, method: &str, is_last: bool) -> (Vec<u8>, bool) {
    let mut out = Vec::new();
    while random.percent(12) {
        let (status, reason) =
            random.pick(&[(100, "Continue"), (103, "Early Hints"), (102, "Processing"), (150, "x")]);
        out.extend(format!("HTTP/1.1 {status} {reason}\r\n").bytes());
        if random.percent(50) {
            out.extend(field(random, "Link", "</a>; rel=preload"));
        }
        out.extend(b"\r\n");
    }
    let (major, minor) = match random.below(100) {
        0..12 => (1, 0),
        12 | 13 => random.pick(&[(1, 2), (0, 9), (2, 0), (3, 0), (0, 0)]),
        _ => (1, 1),
    };
    let version = format!("{major}.{minor}");
    // What llhttp takes for the same.
    let name = if random.percent(1) { random.pick(&["RTSP", "ICE", "http", "HTTPS"]) } else { "HTTP" };
    let (status, reason) = random.pick(&REASONS);
    let (status, reason) = if status == 101 && !is_last { (200, "OK") } else { (status, reason) };
    out.extend(format!("{name}/{version} {status:03} ").bytes());
    out.extend(reason.chars().map(|c| u8::try_from(u32::from(c)).unwrap_or(b'?')));
    out.extend(b"\r\n");
    let size = random.pick(&[0, 1, 2, 10, 17, 300, 5_000]);
    let content: Vec<u8> = random.bytes(size).iter().map(|b| b'a' + b % 26).collect();
    let mut lines: Vec<Vec<u8>> = Vec::new();
    for _ in 0..random.below(5) {
        let (name, value) = random.pick(&FIELDS);
        lines.push(field(random, name, value));
    }
    if random.percent(1) {
        // Node has a limit for the whole head, 16 KiB.
        let size = 16_000 + random.below(500);
        lines.push(field(random, "X-Long", &"a".repeat(size)));
    }
    if random.percent(1) && random.percent(30) {
        // And one for the number of fields, 1,000.
        (0..999 + random.below(4)).for_each(|i| lines.push(format!("a:{i}\r\n").into_bytes()));
    }
    if status == 101 && random.percent(70) {
        lines.push(field(random, "Upgrade", "websocket"));
        lines.push(field(random, "Connection", "Upgrade"));
    }
    if random.percent(25) {
        let own = random.pick(&CONNECTIONS);
        lines.push(field(random, "Connection", own));
    }
    if random.percent(12) {
        let name = random.pick(&["Connection", "Connection", "Proxy-Connection"]);
        let own = list(random, &OPTIONS);
        lines.push(field(random, name, &own));
    }
    let is_empty = method == "HEAD" || [204, 304].contains(&status) || status < 200;
    let mut body = Vec::new();
    let mut needs_end = false;
    match random.below(10) {
        0..=4 => {
            lines.push(field(random, "Content-Length", &size.to_string()));
            body.clone_from(&content);
        }
        5..=7 => {
            let coding = random.pick(&["chunked", "chunked", "Chunked", "gzip, chunked"]);
            lines.push(field(random, "Transfer-Encoding", coding));
            body = chunks(random, &content);
        }
        8 if random.percent(50) => {
            body.clone_from(&content);
            needs_end = true;
        }
        8 => {
            let own = list(random, &CODINGS);
            lines.push(field(random, "Transfer-Encoding", &own));
            body = if random.percent(60) { chunks(random, &content) } else { content.clone() };
            needs_end = random.percent(70);
        }
        _ => {
            // What a careful reader refuses, or reads to the end.
            let odd = random.pick(&[
                ("Content-Length", "5, 5"),
                ("Content-Length", "+5"),
                ("Content-Length", "5 5"),
                ("Content-Length", ""),
                ("Content-Length", "0x5"),
                ("Content-Length", "99999999999999999999999999"),
                ("Transfer-Encoding", "gzip"),
                ("Transfer-Encoding", "chunked, gzip"),
                ("Transfer-Encoding", "identity"),
                ("Transfer-Encoding", "chunked, chunked"),
                ("Transfer-Encoding", ""),
                ("Transfer-Encoding", ","),
                ("Transfer-Encoding", "chunked;a=b"),
                ("Transfer-Encoding", "gzip;a=\", chunked"),
                ("Content-Length", "18446744073709551615"),
                ("Content-Length", "18446744073709551616"),
            ]);
            lines.push(field(random, odd.0, odd.1));
            body.clone_from(&content);
            needs_end = true;
        }
    }
    for i in (1..lines.len()).rev() {
        lines.swap(i, random.below(i + 1));
    }
    lines.iter().for_each(|line| out.extend(line));
    out.extend(b"\r\n");
    if !is_empty || random.percent(5) {
        out.extend(body);
    }
    (out, needs_end || is_last && random.percent(40))
}

impl Case {
    pub fn random(random: &mut Random) -> Case {
        let count = 1 + random.below(3);
        let mut exchanges: Vec<Exchange> =
            (1..=count).map(|i| Exchange::random(random, i == count)).collect();
        // A piece of another response can come with the last one, or all of it.
        if random.percent(3)
            && let Some(last) = exchanges.last_mut()
        {
            let (more, _) = answer(random, "GET", true);
            let mut bytes = last.pieces.concat();
            bytes.extend(&more[..random.below(more.len().min(300) + 1)]);
            last.pieces = random.pieces(&bytes);
        }
        let is_changed = random.percent(50);
        if is_changed && let Some(last) = exchanges.last_mut() {
            let mut bytes = last.pieces.concat();
            for _ in 0..1 + random.below(3) {
                // Most of what can be wrong is in front of the content.
                let most = if random.percent(80) { bytes.len().min(200) } else { bytes.len() };
                let at = random.below(most + 1);
                let odd = random.pick(&ODD);
                match random.below(4) {
                    0 => drop(bytes.splice(at..at, odd.iter().copied())),
                    1 => drop(bytes.splice(at..(at + odd.len()).min(bytes.len()), odd.iter().copied())),
                    2 => drop(bytes.drain(at..(at + 1 + random.below(4)).min(bytes.len()))),
                    _ => bytes.truncate(at),
                }
            }
            last.pieces = random.pieces(&bytes);
            last.is_ended |= random.percent(50);
        }
        Case { exchanges, is_changed }
    }

    /// The same with less of something, the largest steps first.
    pub fn smaller(&self) -> Vec<Case> {
        let mut out = Vec::new();
        let mut with = |change: &dyn Fn(&mut Case)| {
            let mut own = self.clone();
            change(&mut own);
            if own != *self && !own.exchanges.is_empty() {
                out.push(own);
            }
        };
        for i in 0..self.exchanges.len() {
            with(&|own| drop(own.exchanges.remove(i)));
        }
        for i in 0..self.exchanges.len() {
            with(&|own| own.exchanges[i].fields.clear());
            with(&|own| {
                own.exchanges[i].parts.clear();
                own.exchanges[i].trailers.clear();
            });
            with(&|own| own.exchanges[i].pieces = vec![own.exchanges[i].pieces.concat()]);
            with(&|own| {
                if own.exchanges[i].method != "CONNECT" {
                    own.exchanges[i].method = "GET".to_string();
                    own.exchanges[i].content = None;
                }
                own.exchanges[i].target = "/".to_string();
            });
            let bytes = self.exchanges[i].pieces.concat();
            // Whole lines, and then pieces of bytes, larger ones first.
            let mut at = 0;
            for line in bytes.split_inclusive(|b| *b == b'\n') {
                let (from, to) = (at, at + line.len());
                at = to;
                with(&|own| {
                    let mut bytes = bytes.clone();
                    bytes.drain(from..to);
                    own.exchanges[i].pieces = vec![bytes];
                });
            }
            let mut size = bytes.len() / 2;
            while size > 0 && self.exchanges[i].pieces.len() == 1 {
                for from in (0..bytes.len()).step_by(size).take(60) {
                    with(&|own| {
                        let mut bytes = bytes.clone();
                        bytes.drain(from..(from + size).min(bytes.len()));
                        own.exchanges[i].pieces = vec![bytes];
                    });
                }
                size /= 2;
            }
        }
        out
    }
}
