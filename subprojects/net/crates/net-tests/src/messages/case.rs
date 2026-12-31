//! Messages that nobody wrote, for who reads them: requests one behind the other, or responses.

use serde::{Deserialize, Serialize};

use crate::http1::case::{ODD, answer, chunks, field, list, pieces};
use crate::random::Random;

/// What comes on a connection, and what is answered behind each head.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Case {
    /// They are requests, and a server reads them.
    pub is_server: bool,
    /// Behind each head in turn: 0 to go on, 1 for no content, 2 for no content and another protocol.
    pub answers: Vec<u8>,
    /// The bytes, cut where they come.
    #[serde(with = "pieces")]
    pub pieces: Vec<Vec<u8>>,
    /// Whether the connection ends behind them.
    pub is_ended: bool,
    /// Whether the bytes are not as they were made.
    pub is_changed: bool,
}

const METHODS: [&str; 22] = [
    "GET", "GET", "GET", "HEAD", "POST", "POST", "PUT", "DELETE", "OPTIONS", "CONNECT", "PATCH", "TRACE",
    "PROPFIND", "M-SEARCH", "QUERY", "SOURCE", "DESCRIBE", "FLUSH", "FOO", "get", "GETT", "GE",
];

/// Targets of all four forms, some that no grammar has, and what each parser has to say of every character.
const TARGETS: [&str; 34] = [
    "/",
    "/",
    "/",
    "/a/b?c=d&e",
    "*",
    "a.test:80",
    "http://a.test/b?c",
    "http://a.test",
    "https://u:p@a.test:8/",
    "ftp://x/",
    "/%C3%A9;x",
    "/%zz",
    "/a#b",
    "/?",
    "//a//",
    "",
    "a",
    "a:b",
    "a.test",
    "a.test:",
    ":80",
    "a.test:0",
    "a.test:65536",
    "a.test:x",
    "[::1]:80",
    "http://[::1]/",
    "http://a@b@c/",
    "http://",
    "http:/a",
    "x-y://a/",
    "?a",
    "/a\"b<c>d\\e^f`g{h|i}j",
    "/[a]",
    "/\u{e9}",
];

const CODINGS: [&str; 14] = [
    "chunked",
    "chunked",
    "chunked",
    "Chunked",
    "gzip, chunked",
    "foo, chunked",
    "chunked, gzip",
    "gzip",
    "chunked, chunked",
    "",
    ",",
    "chunked,",
    "chunked;a=b",
    "identity",
];

const LENGTHS: [&str; 9] =
    ["5", "0", "05", "x", "+5", "5, 5", "", "18446744073709551615", "18446744073709551616"];

/// A request as somebody could have written it, or nearly so.
fn request(random: &mut Random) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    if random.percent(10) {
        out.extend(random.pick(&[&b"\r\n"[..], b"\r\n\r\n", b"\n", b"\r", b"\r\r\n"]));
    }
    // One word of the first line is out of the ordinary at most, so that the next ones are looked at too.
    let odd = random.below(6);
    let method = if odd == 0 { random.pick(&METHODS) } else { random.pick(&METHODS[..14]) };
    let target = match (method, odd) {
        ("CONNECT", 1) => random.pick(&TARGETS),
        ("CONNECT", _) => "a.test:80",
        (_, 1) => random.pick(&TARGETS),
        _ => random.pick(&TARGETS[..4]),
    };
    let version = match random.below(100) {
        0..12 => "HTTP/1.0",
        12 | 13 => random.pick(&[
            "HTTP/1.2",
            "HTTP/0.9",
            "HTTP/2.0",
            "HTTP/3.0",
            "http/1.1",
            "HTTP/1",
            "HTTP/11.1",
            "",
        ]),
        14 | 15 => random.pick(&["RTSP/1.0", "RTSP/1.1", "ICE/1.0", "ICE/1.1", "rtsp/1.0", "RTSP/2.1"]),
        _ => "HTTP/1.1",
    };
    let between =
        |random: &mut Random| if random.percent(3) { random.pick(&["  ", "   ", "\t", ""]) } else { " " };
    out.extend([method, between(random)].concat().bytes());
    // One character is one byte here.
    out.extend(target.chars().map(|c| u8::try_from(u32::from(c)).unwrap_or(b'?')));
    out.extend([if version.is_empty() { "" } else { between(random) }, version, "\r\n"].concat().bytes());
    let size = random.pick(&[0, 1, 5, 5, 17, 300]);
    let content: Vec<u8> = random.bytes(size).iter().map(|b| b'a' + b % 26).collect();
    let hosts: &[&str] =
        if random.percent(5) { random.pick(&[&[][..], &[""], &["a", "a"], &["a b/c"]]) } else { &["a.test"] };
    let mut lines: Vec<Vec<u8>> = hosts.iter().map(|host| field(random, "Host", host)).collect();
    for _ in 0..random.below(4) {
        let (name, value) = random.pick(&[
            ("Accept", "*/*"),
            ("X-Empty", ""),
            ("X-Fold", "a\r\n b"),
            ("Cookie", "a=b; c=d"),
            ("X-Latin", "\u{e9}"),
            ("Expect", "100-continue"),
            ("Keep-Alive", "timeout=5"),
        ]);
        lines.push(field(random, name, value));
    }
    if random.percent(1) {
        // Node has a limit for the whole head, 16 KiB, with the target.
        let size = 16_300 + random.below(100);
        lines.push(field(random, "X-Long", &"a".repeat(size)));
    }
    if random.percent(1) && random.percent(30) {
        // And one for the number of fields, 1,000.
        (0..997 + random.below(5)).for_each(|i| lines.push(format!("a:{i}\r\n").into_bytes()));
    }
    if random.percent(25) {
        let own = list(random, &["close", "keep-alive", "upgrade", "close", "keep-alive", "x"]);
        let name = random.pick(&["Connection", "Connection", "Connection", "Proxy-Connection"]);
        lines.push(field(random, name, &own));
    }
    if random.percent(10) {
        lines.push(field(random, "Connection", "upgrade"));
        let own = random.pick(&["websocket", "h2c, x", "", ","]);
        lines.push(field(random, "Upgrade", own));
    }
    let mut body = Vec::new();
    match random.below(10) {
        0..=3 => {}
        4..=5 => {
            lines.push(field(random, "Content-Length", &size.to_string()));
            body.clone_from(&content);
        }
        6..=7 => {
            lines.push(field(random, "Transfer-Encoding", "chunked"));
            body = chunks(random, &content);
        }
        8 => {
            let own = random.pick(&CODINGS);
            lines.push(field(random, "Transfer-Encoding", own));
            body = chunks(random, &content);
            if random.percent(30) {
                lines.push(field(random, "Content-Length", &body.len().to_string()));
            }
        }
        _ => {
            let own = random.pick(&LENGTHS);
            lines.push(field(random, "Content-Length", own));
            body = b"abcde".to_vec();
        }
    }
    for i in (1..lines.len()).rev() {
        lines.swap(i, random.below(i + 1));
    }
    lines.iter().for_each(|line| out.extend(line));
    out.extend(b"\r\n");
    out.extend(body);
    out
}

impl Case {
    pub fn random(random: &mut Random) -> Case {
        let is_server = random.percent(65);
        let count = 1 + random.below(3);
        let mut bytes = Vec::new();
        for i in 1..=count {
            bytes.extend(if is_server {
                request(random)
            } else {
                let method = random.pick(&["GET", "GET", "HEAD"]);
                answer(random, method, i == count).0
            });
        }
        let is_changed = random.percent(50);
        if is_changed {
            for _ in 0..1 + random.below(3) {
                // Most of what can be wrong is in front of the content.
                let most = if random.percent(70) { bytes.len().min(120) } else { bytes.len() };
                let at = random.below(most + 1);
                let odd = random.pick(&ODD);
                match random.below(4) {
                    0 => drop(bytes.splice(at..at, odd.iter().copied())),
                    1 => drop(bytes.splice(at..(at + odd.len()).min(bytes.len()), odd.iter().copied())),
                    2 => drop(bytes.drain(at..(at + 1 + random.below(4)).min(bytes.len()))),
                    _ => bytes.truncate(at),
                }
            }
        }
        let answers = (0..4).map(|_| random.pick(&[0, 0, 0, 0, 0, 1, 2])).collect();
        Case { is_server, answers, pieces: random.pieces(&bytes), is_ended: random.percent(40), is_changed }
    }

    /// The same with less of something, the largest steps first.
    pub fn smaller(&self) -> Vec<Case> {
        let bytes = self.pieces.concat();
        let mut out = Vec::new();
        let mut with = |change: &dyn Fn(&mut Case)| {
            let mut own = self.clone();
            change(&mut own);
            if own != *self {
                out.push(own);
            }
        };
        with(&|own| own.pieces = vec![bytes.clone()]);
        with(&|own| own.is_ended = false);
        with(&|own| own.answers = vec![0]);
        with(&|own| own.answers.truncate(1));
        if self.pieces.len() > 1 {
            return out;
        }
        let mut at = 0;
        for line in bytes.split_inclusive(|b| *b == b'\n') {
            let (from, to) = (at, at + line.len());
            at = to;
            with(&|own| drop(own.pieces[0].drain(from..to)));
        }
        let mut size = bytes.len() / 2;
        while size > 0 {
            for from in (0..bytes.len()).step_by(size).take(80) {
                with(&|own| drop(own.pieces[0].drain(from..(from + size).min(bytes.len()))));
            }
            size /= 2;
        }
        out
    }
}
