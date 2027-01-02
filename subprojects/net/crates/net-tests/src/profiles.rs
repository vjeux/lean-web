//! The cases of `tests/profiles/` that are about HTTP and TLS (spec 004 FR20, spec 069 FR22): what a server sends for which Node's client does not do as the text says, or where the text
//! leaves something open, with what each profile gives.
//!
//! A case is one line. For HTTP/1.1 it has requests, each with the bytes that come back for it, in quotes as in Rust, `*` behind a string for how often it comes, and `end` when the
//! server ends the connection then: `GET / "HTTP/1.1 200 OK\r\n\r\nabc" end; GET /b "…"`. `then` stands between bytes that come one after the other, and a string behind `+` is a piece of the
//! request's own content, which goes out in chunks. What a server reads stands behind `requests`, `requests "GET / HTTP/1.1\r\n\r\n"`, and behind `answers` where the case is about the status codes
//! with which it answers: a server that has the methods of RFC 9110, and Node's own. For HTTP/2 a case has requests and the frames of the server, by their names in RFC 9113 with
//! their flags, their stream and what is in them: a number, some numbers, bytes in quotes or in digits behind `0x`, each with `*` behind it for how often it comes, or fields: `SETTINGS; GET /; HEADERS+END_HEADERS 1 {:status: 200}`.
//! `goaway 2 0 "why"` is the program itself, which ends the connection with a code, the last stream that it takes, or 0 for the one that came last, and bytes for who looks for a fault.
//!
//! A profile gives a line for each request of HTTP/1.1, or for each message that a server reads, and for HTTP/2 one for each stream and one for the connection. A case of TLS is an offer, `1.0 c013 ECDHE-RSA-AES128-SHA`, and says
//! what becomes of it; with `1024` behind it, the server's group for Diffie-Hellman has so few bits. Or it is one ClientHello and the server that gets it (`openssl::Greeting`), and says what that
//! answers: `server 1.2 rsa AES128-SHA X25519; hello 1.2 002f; signature_algorithms 0403`. `back 002f AES128-SHA` is a connection with this suite, in whose second handshake one end goes
//! back to the older way of the MAC, and says what a server and a client make of that (`openssl::Back`). `client c02f ECDHE-RSA-AES128-GCM-SHA256 before 0170 behind 01 70` has a server that says such records
//! of alerts before its ServerHello and behind the handshake, and says what a client makes of them (`openssl::Strange`): the one here, Node's, or a browser (`pages`). `ticket c030 ECDHE-RSA-AES256-GCM-SHA384` says
//! what the ticket of a server of TLS 1.2 is sealed with (`openssl::Ticket`).

use std::path::Path;
use std::sync::{Mutex, PoisonError};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Asked, Case, GIVEN, Given, Inputs, Over, Suite, Verdict};
use serde_json::{Value, json};

use crate::compare::Options;
use crate::sides::Side;
use crate::{http1, http2, messages, openssl};

/// The profile that does what the text says, and the one of Node.
const STANDARD: &str = "standard";
const NODE: &str = "node";
/// Those of the browsers, each with the name that the program here has for it, which are for a client of TLS. The comparison with each holds the browser itself to them.
const BROWSERS: [&str; 3] = ["chromium", "firefox", "webkit"];

/// What Node does against a text and its profile here has nothing for, since that is for the comparison alone and these would be Lean for nobody (spec 069 DEC-15): only Node itself is held to them. So is
/// what its server of TLS answers to a ClientHello.
const ONLY_IN_NODE: [&str; 13] = [
    "rfc9325/a-ticket-below-its-suite",
    "rfc9846/a-key-for-dsa",
    "rfc8336/a-set-of-129-origins",
    "rfc8336/an-origin-that-is-none",
    "rfc8996/tls-1-0",
    "rfc8996/tls-1-1",
    "rfc9112/a-method-that-nobody-has",
    "rfc9112/a-target-of-70-kib",
    "rfc9112/the-beginning-of-another-response",
    "rfc9113/our-goaway-below-a-stream-that-was-taken",
    "rfc9113/our-goaway-with-an-error",
    "rfc9325/a-prime-of-1024-bits",
    "rfc9325/a-suite-that-encrypts-nothing",
];

/// The folders of `tests/profiles/` that these are in.
const TEXTS: [&str; 13] = [
    "rfc5246", "rfc7366", "rfc7838", "rfc7919", "rfc8336", "rfc8422", "rfc8449", "rfc8996", "rfc9001",
    "rfc9112", "rfc9113", "rfc9325", "rfc9846",
];

/// What a case is about.
enum Input {
    Http1(http1::Case),
    Requests(messages::Case),
    Answers(messages::Case),
    Http2(http2::Case),
    Tls(openssl::Offer),
    Hello(openssl::Greeting),
    Back(openssl::Back),
    Strange(openssl::Strange),
    Ticket(openssl::Ticket),
}

/// The words of a line: strings, blocks in braces, and what is between spaces.
fn words(line: &str) -> Result<Vec<String>> {
    let mut out = Vec::new();
    let mut left = line.trim_start();
    while let Some(first) = left.chars().next() {
        let start = usize::from(left.starts_with("+\""));
        let size = match first {
            _ if left[start..].starts_with('"') => {
                let mut escaped = false;
                let end = left.char_indices().skip(start + 1).find(|(_, c)| {
                    let is_end = *c == '"' && !escaped;
                    escaped = *c == '\\' && !escaped;
                    is_end
                });
                end.context("a string has no end")?.0 + 1
            }
            '{' => left.find('}').context("a block has no end")? + 1,
            _ => left.find([' ', ';']).unwrap_or(left.len()).max(1),
        };
        out.push(left[..size].to_string());
        left = left[size..].trim_start();
    }
    Ok(out)
}

/// The bytes of a string as Rust writes it: `\r`, `\n`, `\t`, `\0`, `\\`, `\"` and `\x7f`.
fn string(word: &str) -> Result<Vec<u8>> {
    let own = word
        .strip_prefix('"')
        .and_then(|own| own.strip_suffix('"'))
        .with_context(|| format!("`{word}` is no string"))?;
    let mut out = Vec::new();
    let mut left = own.chars();
    while let Some(c) = left.next() {
        if c != '\\' {
            out.extend(c.to_string().bytes());
            continue;
        }
        out.push(match left.next().context("a `\\` stands at the end")? {
            'r' => b'\r',
            'n' => b'\n',
            't' => b'\t',
            '0' => 0,
            'x' => {
                let digits: String = left.by_ref().take(2).collect();
                u8::from_str_radix(&digits, 16).with_context(|| format!("no digits: `{digits}`"))?
            }
            c @ ('\\' | '"') => u8::try_from(u32::from(c))?,
            c => bail!("no `\\{c}`"),
        });
    }
    Ok(out)
}

/// The statements of a line, which `;` ends.
fn statements(line: &str) -> Result<Vec<Vec<String>>> {
    let words = words(line)?;
    Ok(words.split(|word| word == ";").map(<[String]>::to_vec).collect())
}

fn exchange(words: &[String]) -> Result<http1::Exchange> {
    let [method, target, rest @ ..] = words else { bail!("a request has a method and a target") };
    let mut own = http1::Exchange {
        method: method.clone(),
        target: target.clone(),
        fields: Vec::new(),
        content: None,
        parts: Vec::new(),
        trailers: Vec::new(),
        pieces: Vec::new(),
        is_ended: false,
    };
    let mut bytes = Vec::new();
    let mut last = Vec::new();
    for word in rest {
        if word == "end" {
            own.is_ended = true;
        } else if word == "then" {
            own.pieces.push(std::mem::take(&mut bytes));
        } else if let Some(part) = word.strip_prefix('+') {
            own.parts.push(String::from_utf8(string(part)?)?);
        } else if let Some(fields) = word.strip_prefix('{') {
            own.fields = self::fields(fields)?;
        } else if let Some(times) = word.strip_prefix('*') {
            // The string is there once already.
            for _ in 1..times.parse::<usize>()? {
                bytes.extend_from_slice(&last);
            }
        } else {
            last = string(word)?;
            bytes.extend_from_slice(&last);
        }
    }
    own.pieces.push(bytes);
    Ok(own)
}

/// The bytes that a server reads, in the same words as those of a server's answer.
fn requests(words: &[String]) -> Result<messages::Case> {
    let own = exchange(&[&["-".to_string(), "-".to_string()], words].concat())?;
    ensure!(own.fields.is_empty() && own.parts.is_empty(), "requests are their bytes");
    Ok(messages::Case {
        is_server: true,
        answers: vec![0],
        pieces: own.pieces,
        is_ended: own.is_ended,
        is_changed: false,
    })
}

/// Fields as `name: value, name: value}`.
fn fields(block: &str) -> Result<Vec<(String, String)>> {
    let own = block.trim_end_matches('}').trim();
    let one = |field: &str| {
        let (name, value) = field[1..].split_once(": ").with_context(|| format!("`{field}` is no field"))?;
        Ok((format!("{}{name}", &field[..1]), value.to_string()))
    };
    own.split(", ").filter(|field| !field.is_empty()).map(one).collect()
}

/// A field block without the table and without Huffman's code.
fn block(fields: &[(String, String)]) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    for (name, value) in fields {
        out.push(0);
        for own in [name, value] {
            ensure!(own.len() < 127, "`{own}` is too long here");
            out.push(u8::try_from(own.len())?);
            out.extend(own.bytes());
        }
    }
    Ok(out)
}

const TYPES: [&str; 10] = [
    "DATA",
    "HEADERS",
    "PRIORITY",
    "RST_STREAM",
    "SETTINGS",
    "PUSH_PROMISE",
    "PING",
    "GOAWAY",
    "WINDOW_UPDATE",
    "CONTINUATION",
];

/// The type of a frame by its name, or by its number: `TYPE_11`.
fn kind_of(name: &str) -> Option<u8> {
    match name {
        "ALTSVC" => Some(http2::ALTSVC),
        "ORIGIN" => Some(http2::ORIGIN),
        _ => match TYPES.iter().position(|own| *own == name) {
            Some(kind) => u8::try_from(kind).ok(),
            None => name.strip_prefix("TYPE_")?.parse().ok(),
        },
    }
}

const FLAGS: [(&str, u8); 5] =
    [("END_STREAM", 1), ("ACK", 1), ("END_HEADERS", 4), ("PADDED", 8), ("PRIORITY", 32)];

/// `<type>+<flag>+<flag> <stream> <what is in it>…`.
fn frame(words: &[String]) -> Result<http2::Frame> {
    let mut names = words[0].split('+');
    let name = names.next().unwrap_or("");
    let kind = kind_of(name).with_context(|| format!("no frame `{name}`"))?;
    let mut own = http2::Frame { kind, flags: 0, stream: 0, payload: Vec::new() };
    let mut last = 0;
    for name in names {
        // One without a name is a number: `+0x10`.
        let flag = match name.strip_prefix("0x") {
            Some(digits) => u8::from_str_radix(digits, 16).ok(),
            None => FLAGS.iter().find(|(own, _)| *own == name).map(|own| own.1),
        };
        own.flags |= flag.with_context(|| format!("no flag `{name}`"))?;
    }
    for (i, word) in words[1..].iter().enumerate() {
        if let Some(times) = word.strip_prefix('*') {
            let one = own.payload[last..].to_vec();
            own.payload.extend(one.repeat(times.parse::<usize>()?.saturating_sub(1)));
            continue;
        }
        last = own.payload.len();
        if i == 0 && word.bytes().all(|b| b.is_ascii_digit()) {
            own.stream = word.parse()?;
        } else if let Some(fields) = word.strip_prefix('{') {
            own.payload.extend(block(&self::fields(fields)?)?);
        } else if let Some(digits) = word.strip_prefix("0x") {
            own.payload.extend(crate::sides::unhex(digits)?);
        } else if word.starts_with('"') {
            own.payload.extend(string(word)?);
        } else {
            // A number has four bytes, as most of them do.
            own.payload
                .extend(word.parse::<u32>().with_context(|| format!("no number `{word}`"))?.to_be_bytes());
        }
    }
    Ok(own)
}

impl Input {
    fn read(text: &str, line: &str) -> Result<Input> {
        if line.starts_with("server ") {
            return Ok(Input::Hello(openssl::Greeting::read(&statements(line)?)?));
        }
        if line.starts_with("back ") {
            return Ok(Input::Back(openssl::Back::read(&words(line)?)?));
        }
        if line.starts_with("client ") {
            return Ok(Input::Strange(openssl::Strange::read(&words(line)?)?));
        }
        if line.starts_with("ticket ") {
            return Ok(Input::Ticket(openssl::Ticket::read(&words(line)?)?));
        }
        if ["rfc8996", "rfc9325", "rfc9846"].contains(&text) {
            return Ok(Input::Tls(openssl::Offer::read(line)?));
        }
        let statements = statements(line)?;
        if let [words] = &statements[..]
            && let Some((kind, words)) = words.split_first()
            && ["requests", "answers"].contains(&kind.as_str())
        {
            let case = requests(words)?;
            return Ok(if kind == "answers" { Input::Answers(case) } else { Input::Requests(case) });
        }
        if text == "rfc9112" {
            let exchanges = statements.iter().map(|words| exchange(words)).collect::<Result<_>>()?;
            return Ok(Input::Http1(http1::Case { exchanges, is_changed: false }));
        }
        let mut steps = Vec::new();
        for words in &statements {
            let name = words[0].split('+').next().unwrap_or("");
            if name == "goaway" {
                let [_, code, rest @ ..] = &words[..] else { bail!("`goaway` has a code") };
                let last = rest.first().map_or(Ok(0), |last| last.parse())?;
                let data = rest.get(1).map_or(Ok(Vec::new()), |data| string(data))?;
                steps.push(http2::Step::Goaway(http2::Goaway { code: code.parse()?, last, data }));
                continue;
            }
            // `frame` refuses a type that is none.
            if kind_of(name).is_some() || name.starts_with("TYPE_") {
                steps.push(http2::Step::Frames(vec![frame(words)?]));
            } else {
                let [method, path] = &words[..] else { bail!("a request has a method and a path") };
                steps.push(http2::Step::Request(http2::Request {
                    method: method.clone(),
                    path: path.clone(),
                    fields: Vec::new(),
                    content: None,
                    trailers: Vec::new(),
                }));
            }
        }
        Ok(Input::Http2(http2::Case { settings: Vec::new(), steps, answers: Vec::new(), piece: 0 }))
    }
}

/// What Node gives, from its own client.
struct Nodes {
    http1: Side,
    messages: Side,
    http2: Side,
    tls: Side,
}

impl Nodes {
    fn new(directory: &Path) -> Result<Nodes> {
        Ok(Nodes {
            http1: http1::node(directory)?,
            messages: messages::node(directory)?,
            http2: http2::node(directory)?,
            tls: openssl::node(directory)?,
        })
    }

    fn lines(&mut self, input: &Input) -> Result<Vec<String>> {
        match input {
            Input::Http1(case) => http1::lines_there(&mut self.http1, case),
            Input::Requests(case) => messages::lines_there(&mut self.messages, case),
            Input::Answers(case) => messages::answers_there(&mut self.messages, case),
            Input::Http2(case) => http2::lines_there(&mut self.http2, case),
            Input::Tls(offer) => openssl::lines_there(&mut self.tls, offer),
            Input::Hello(own) => own.lines_there(&mut self.tls),
            Input::Ticket(own) => own.lines_there(&mut self.tls),
            Input::Back(_) | Input::Strange(_) => {
                bail!("the other end is the program here, which has to be asked too")
            }
        }
    }
}

#[derive(Default)]
pub struct Profiles {
    /// What is read once, by the names of the cases.
    inputs: Mutex<std::collections::BTreeMap<String, Input>>,
    /// Node's server of TLS, for the cases in which the client here has to meet it.
    server: Mutex<Option<Side>>,
}

impl Suite for Profiles {
    fn name(&self) -> &str {
        "profiles"
    }

    /// A case for each profile of each file. What Node gives is asked of Node when they are read, so that no file says anything else.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut nodes = Nodes::new(inputs.directory("node")?)?;
        *self.server.lock().unwrap_or_else(PoisonError::into_inner) =
            Some(openssl::node(inputs.directory("node")?)?);
        let mut known = self.inputs.lock().unwrap_or_else(PoisonError::into_inner);
        let mut cases = Vec::new();
        for text in TEXTS {
            let folder = inputs.own().join("../../../tests/profiles").join(text);
            for entry in
                std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))?
            {
                let path = entry?.path();
                let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
                ensure!(
                    path.extension().is_some_and(|ending| ending == GIVEN),
                    "{} is no case",
                    path.display()
                );
                let id = format!("{text}/{name}");
                let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| id.clone())?;
                let input = Input::read(text, &given.input).with_context(|| id.clone())?;
                for (profile, gives) in &given.gives {
                    let is_of_browser =
                        BROWSERS.contains(&profile.as_str()) && matches!(input, Input::Strange(_));
                    ensure!(
                        is_of_browser || [STANDARD, NODE].contains(&profile.as_str()),
                        "{id}: no profile `{profile}`"
                    );
                    // What Node makes of an end that does what none does by itself is asked in `converse`, where there is one.
                    if profile == NODE && !matches!(input, Input::Back(_) | Input::Strange(_)) {
                        let theirs = nodes.lines(&input).with_context(|| id.clone())?;
                        ensure!(
                            theirs == *gives,
                            "{id}: Node gives\n{}\nand not\n{}",
                            theirs.join("\n"),
                            gives.join("\n")
                        );
                        if ONLY_IN_NODE.contains(&id.as_str()) || matches!(input, Input::Hello(_)) {
                            continue;
                        }
                    }
                    let expected = json!({ "gives": gives, "notYet": given.not_yet.contains(profile) });
                    let request = json!({ "case": id, "profile": profile });
                    cases.push(Case { id: format!("{id}/{profile}"), request, expected });
                }
                known.insert(id, input);
            }
        }
        ensure!(!cases.is_empty(), "no case in tests/profiles");
        let is_gone = |own: &&&str| !known.contains_key(**own);
        ensure!(
            ONLY_IN_NODE.iter().find(is_gone).is_none(),
            "no case {:?}",
            ONLY_IN_NODE.iter().find(is_gone)
        );
        cases.sort_by(|one, other| one.id.cmp(&other.id));
        Ok(cases)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let known = self.inputs.lock().unwrap_or_else(PoisonError::into_inner);
        let name = |field: &str| case.request[field].as_str().unwrap_or_default();
        let input = known.get(name("case")).context("a case was read")?;
        // The program says it in its own words: `""` is the profile that has no departures.
        let profile = if name("profile") == NODE { NODE } else { "" };
        let mut ask = |request: &Value| program.ask(request);
        let ours = match input {
            Input::Http1(case) => http1::lines(&mut ask, case, profile)?,
            Input::Requests(case) => messages::lines(&mut ask, case, profile)?,
            Input::Answers(case) => messages::answers(&mut ask, case)?,
            Input::Http2(case) => http2::lines(&mut ask, case, profile)?,
            Input::Tls(offer) => {
                let mut server = self.server.lock().unwrap_or_else(PoisonError::into_inner);
                openssl::lines(&mut ask, server.as_mut().context("Node was started")?, offer)?
            }
            Input::Hello(own) => {
                let mut server = self.server.lock().unwrap_or_else(PoisonError::into_inner);
                own.lines(&mut ask, server.as_mut().context("Node was started")?)?
            }
            Input::Back(own) => {
                let mut server = self.server.lock().unwrap_or_else(PoisonError::into_inner);
                own.lines(&mut ask, server.as_mut().context("Node was started")?, profile == NODE)?
            }
            Input::Strange(own) => {
                let mut server = self.server.lock().unwrap_or_else(PoisonError::into_inner);
                let server = server.as_mut().context("Node was started")?;
                let whose = BROWSERS.iter().find(|own| **own == name("profile"));
                vec![own.made(&mut ask, server, whose.unwrap_or(&""), profile == NODE)?.shown()]
            }
            Input::Ticket(own) => {
                let mut server = self.server.lock().unwrap_or_else(PoisonError::into_inner);
                own.lines(&mut ask, server.as_mut().context("Node was started")?)?
            }
        };
        Ok(match (json!(ours) == case.expected["gives"], case.expected["notYet"] == true) {
            (true, false) | (false, true) => Verdict::pass(),
            (true, true) => Verdict::fail("does so by now, and the file says `not yet`"),
            (false, false) => Verdict::fail(format!("gives {}", ours.join(" / "))),
        })
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

/// The cases that say what a browser makes of a strange server, each with its name.
pub fn of_browser(name: &str) -> Result<Vec<(String, openssl::Strange, Vec<String>)>> {
    let mut all = Vec::new();
    for text in TEXTS {
        let folder = Path::new("tests/profiles").join(text);
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let path = entry?.path();
            let shown = path.display().to_string();
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| shown.clone())?;
            let Some(gives) = given.gives.get(name) else { continue };
            let Input::Strange(own) = Input::read(text, &given.input).with_context(|| shown.clone())? else {
                bail!("{shown}: no browser can be asked for that");
            };
            all.push((shown, own, gives.clone()));
        }
    }
    all.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(all)
}

/// What the program here gives for a line with a profile, or Node itself: for who writes a case, `net-tests given <whom> <text> <line>`, where whom is
/// `standard`, `node-here` or `node`.
pub fn given(options: &Options, whom: &str, text: &str, line: &str) -> Result<()> {
    let input = Input::read(text, line)?;
    let mut ours = Side::ours(&options.runner);
    let mut ask = |request: &Value| ours.ask::<Value>(request);
    let lines = match (whom, &input) {
        (_, Input::Back(own)) => own.lines(&mut ask, &mut openssl::node(&options.node)?, whom == NODE)?,
        (_, Input::Strange(own)) => {
            let profile = if whom == STANDARD { "" } else { whom };
            vec![own.made(&mut ask, &mut openssl::node(&options.node)?, profile, whom == NODE)?.shown()]
        }
        (NODE, _) => Nodes::new(&options.node)?.lines(&input)?,
        (_, Input::Http1(case)) => http1::lines(&mut ask, case, if whom == STANDARD { "" } else { NODE })?,
        (_, Input::Requests(case)) => {
            messages::lines(&mut ask, case, if whom == STANDARD { "" } else { NODE })?
        }
        (_, Input::Answers(case)) => messages::answers(&mut ask, case)?,
        (_, Input::Http2(case)) => http2::lines(&mut ask, case, if whom == STANDARD { "" } else { NODE })?,
        (_, Input::Tls(offer)) => openssl::lines(&mut ask, &mut openssl::node(&options.node)?, offer)?,
        (_, Input::Hello(own)) => own.lines(&mut ask, &mut openssl::node(&options.node)?)?,
        (_, Input::Ticket(own)) => own.lines(&mut ask, &mut openssl::node(&options.node)?)?,
    };
    lines.iter().for_each(|line| println!("{line}"));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR22, spec 004 FR20: a line of HTTP/1.1 is its requests with the bytes that come back.
    #[test]
    fn lines_of_http1() {
        let Input::Http1(own) =
            Input::read("rfc9112", r#"GET /a "A\r\n\x7f\"" *2 "b" end; CONNECT / {A: b, C: d} """#).unwrap()
        else {
            panic!()
        };
        assert_eq!(own.exchanges[0].pieces, [b"A\r\n\x7f\"A\r\n\x7f\"b"]);
        assert!(own.exchanges[0].is_ended && !own.exchanges[1].is_ended);
        assert_eq!(own.exchanges[1].fields, [("A".into(), "b".into()), ("C".into(), "d".into())]);
        let line = r#"POST / +"a;b" +"\"c" "D" then "E""#;
        let Input::Http1(own) = Input::read("rfc9112", line).unwrap() else { panic!() };
        assert_eq!(
            (&own.exchanges[0].parts[..], own.exchanges.len()),
            (&["a;b".to_string(), "\"c".to_string()][..], 1)
        );
        assert_eq!(own.exchanges[0].pieces, [b"D", b"E"]);
        for wrong in ["GET", "GET / \"a", "GET / a", r#"GET / "\q""#, "GET / +a", "GET / +\"a"] {
            assert!(Input::read("rfc9112", wrong).is_err(), "{wrong}");
        }
    }

    /// spec 069 FR22, spec 004 FR20: what a server reads is its bytes, in pieces, and how they end.
    #[test]
    fn lines_of_requests() {
        let Input::Requests(own) = Input::read("rfc9112", r#"requests "GET" *2 then " /" end"#).unwrap()
        else {
            panic!()
        };
        assert_eq!((own.pieces.concat(), own.pieces.len()), (b"GETGET /".to_vec(), 2));
        assert!(own.is_ended && own.is_server);
        assert!(matches!(Input::read("rfc9112", r#"answers "GET""#), Ok(Input::Answers(_))));
        assert!(Input::read("rfc9112", r#"requests {A: b} "GET""#).is_err());
    }

    /// spec 069 FR22, spec 004 FR20: and one of HTTP/2 its requests and frames.
    #[test]
    fn lines_of_http2() {
        let line = r#"SETTINGS; GET /; HEADERS+END_HEADERS+END_STREAM 1 {:status: 200}; DATA+PADDED 1 0x01 "ab" 0x00; GOAWAY 0 1 2"#;
        let Input::Http2(own) = Input::read("rfc9113", line).unwrap() else { panic!() };
        let frames: Vec<&http2::Frame> = own
            .steps
            .iter()
            .filter_map(|step| match step {
                http2::Step::Frames(all) => Some(&all[0]),
                _ => None,
            })
            .collect();
        assert_eq!((own.steps.len(), frames.len()), (5, 4));
        assert_eq!(
            (frames[1].flags, frames[1].stream, &frames[1].payload[..]),
            (5, 1, &b"\0\x07:status\x03200"[..])
        );
        assert_eq!((frames[2].flags, &frames[2].payload[..]), (8, &b"\x01ab\0"[..]));
        assert_eq!((frames[3].kind, &frames[3].payload[..]), (7, &[0, 0, 0, 1, 0, 0, 0, 2][..]));
        let frame = |line: &str| frame(&words(line).unwrap()).unwrap().payload;
        assert_eq!(frame(r#"DATA 1 0x01 "ab" *3 "c""#), b"\x01abababc");
        let Input::Http2(own) =
            Input::read("rfc8336", "ORIGIN+0x10 0; ALTSVC 1; TYPE_11+0x1+PADDED 0").unwrap()
        else {
            panic!()
        };
        let kinds = own.steps.iter().filter_map(|step| match step {
            http2::Step::Frames(all) => Some((all[0].kind, all[0].flags)),
            _ => None,
        });
        assert_eq!(kinds.collect::<Vec<_>>(), [(12, 16), (10, 0), (11, 9)]);
        let Input::Http2(own) = Input::read("rfc9113", r#"SETTINGS; goaway 2; goaway 0 4 "a""#).unwrap()
        else {
            panic!()
        };
        let goaway =
            |code, last, data: &[u8]| http2::Step::Goaway(http2::Goaway { code, last, data: data.to_vec() });
        assert_eq!(own.steps[1..], [goaway(2, 0, b""), goaway(0, 4, b"a")]);
        for wrong in ["TYPE_X 1", "DATA+MORE 1", "DATA+0x100 1", "DATA 1 x", "GET", "goaway", "goaway x"] {
            assert!(Input::read("rfc9113", wrong).is_err(), "{wrong}");
        }
    }
}
