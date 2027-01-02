//! The client here in the place of a browser: the same scripts, with the answers in the words of a page (spec 069 FR9). QUIC is left out: a stream is a number here, and what one end writes the other one has. Every byte of the server comes by itself, so that no answer depends on how
//! somebody cuts them.

use anyhow::{Context as _, Result};
use conformance::Over;
use serde_json::{Value, json};

use super::Script;
use super::qpack::Strings;
use super::script::{self, Closed, Does, Left, Seen, Step};
use crate::cookies::shortened;
use crate::sides::{Ask, show_hex, unhex};

/// What a page knows of one of its requests.
struct Asked {
    /// Its connection and its stream, while somebody may answer.
    at: Option<(usize, u64)>,
    step: String,
    status: Option<u64>,
    text: Vec<u8>,
    fields: Vec<String>,
    /// How it ended: whole, or broken off.
    end: Option<bool>,
    /// Where its answer leads, when it is a redirect.
    location: Option<String>,
}

/// A connection, as the server sees it.
#[derive(Default)]
struct Line {
    seen: Seen,
    /// The numbers of the client's next streams, and of the server's.
    next: u64,
    next_uni: u64,
    named: Vec<(String, u64)>,
    next_named: u64,
    is_leaving: bool,
}

struct Talk<'a> {
    ask: Ask<'a, Over>,
    requests: Vec<Asked>,
    lines: Vec<Line>,
    now: usize,
}

impl Talk<'_> {
    /// The connection that the steps are about now.
    fn line(&mut self) -> &mut Line {
        &mut self.lines[self.now]
    }

    fn left(&mut self, id: u64) -> &mut Left {
        let streams = &mut self.line().seen.streams;
        let at = streams.iter().position(|own| own.id == id).unwrap_or_else(|| {
            streams.push(Left { id, ..Left::default() });
            streams.len() - 1
        });
        &mut streams[at]
    }

    fn say(&mut self, mut question: Value) -> Result<Value, Over> {
        question["ask"] = json!("http3");
        question["connection"] = json!(self.now);
        let said = (self.ask)(&question)?;
        let mut opened = Vec::new();
        for act in said["acts"].as_array().into_iter().flatten() {
            let (bytes, code) = (act["bytes"].as_str().unwrap_or(""), act["code"].as_u64());
            if let Some(name) = act["open"].as_str() {
                let id = self.line().next_uni * 4 + 2;
                self.line().next_uni += 1;
                self.left(id).came.push_str(bytes);
                opened.push(json!({ "do": "opened", "use": name, "stream": id }));
            } else if let Some(id) = act["send"].as_u64() {
                let own = self.left(id);
                own.came.push_str(bytes);
                own.is_end |= act["isEnd"] == true;
            } else if let Some(id) = act["reset"].as_u64() {
                self.left(id).reset = code;
            } else if let Some(id) = act["stop"].as_u64() {
                self.left(id).stop = code;
            } else if let Some(code) = act["close"].as_u64() {
                self.line().seen.closed = Some(Closed { code, is_quics: false });
            }
        }
        for event in said["events"].as_array().into_iter().flatten() {
            self.hear(event)?;
        }
        for question in opened {
            self.say(question)?;
        }
        Ok(said)
    }

    fn hear(&mut self, event: &Value) -> Result<(), Over> {
        let here = (self.now, event["stream"].as_u64().unwrap_or(u64::MAX));
        let own = self.requests.iter_mut().find(|own| own.at == Some(here));
        match (event["is"].as_str().unwrap_or(""), own) {
            ("leaving", _) => self.line().is_leaving = true,
            ("final", Some(own)) => {
                own.status = event["status"].as_u64();
                own.fields = fields_of(&event["fields"]);
                own.location = location_of(own.status, &event["fields"]);
            }
            ("content", Some(own)) => own.text.extend(unhex(event["bytes"].as_str().unwrap_or(""))?),
            ("done", Some(own)) => match own.location.take() {
                // What follows a redirect is for Fetch; here it is a GET for another path.
                Some(path) => (own.at, own.status, own.step) = (None, None, format!("GET {path}")),
                None => own.end = Some(true),
            },
            // One that the server has not looked at is asked again, and everything else has failed.
            ("reset", Some(own)) if event["canRetry"] == true && own.status.is_none() => own.at = None,
            ("reset", Some(own)) => own.end = Some(false),
            _ => {}
        }
        Ok(())
    }

    /// A connection for the next request: this one, or a new one when nobody asks on this one any more.
    fn connect(&mut self) -> Result<(), Over> {
        let is_open = |own: &Line| own.seen.closed.is_none() && !own.is_leaving;
        if let Some(now) = self.lines.iter().position(is_open) {
            self.now = now;
            return Ok(());
        }
        self.now = self.lines.len();
        self.lines.push(Line::default());
        self.say(json!({ "do": "start" }))?;
        Ok(())
    }

    fn request(&mut self, number: usize) -> Result<(), Over> {
        self.connect()?;
        let step = self.requests[number].step.clone();
        let mut parts = step.split(" | ");
        let mut words = parts.next().unwrap_or("").splitn(3, ' ');
        let (method, path, content) = (words.next().unwrap_or(""), words.next().unwrap_or(""), words.next());
        // What a page's address is without its fragment, and with its dots taken out, is for the URL Standard.
        let path = path.split('#').next().unwrap_or("").replace("/a/../", "/");
        let path = if path.starts_with('/') { path } else { format!("/{path}") };
        let fields: Vec<Value> =
            parts.filter_map(|own| own.split_once(": ")).map(|(name, value)| json!([name, value])).collect();
        let has_accept =
            fields.iter().any(|own| own[0].as_str().is_some_and(|name| name.eq_ignore_ascii_case("accept")));
        let fields: Vec<Value> =
            if has_accept { fields } else { fields.into_iter().chain([json!(["accept", "*/*"])]).collect() };
        let stream = self.line().next * 4;
        self.line().next += 1;
        self.requests[number].at = Some((self.now, stream));
        self.left(stream);
        self.say(json!({ "do": "request", "stream": stream, "method": method, "uri": format!("https://localhost{path}"), "fields": fields, "hasContent": content.is_some() }))?;
        if let Some(content) = content {
            self.say(json!({ "do": "data", "stream": stream, "bytes": show_hex(content.as_bytes()), "isEnd": true }))?;
        }
        Ok(())
    }

    /// Requests that the server has not looked at go out again, on another connection.
    fn again(&mut self) -> Result<(), Over> {
        for number in 0..self.requests.len() {
            if self.requests[number].at.is_none() && self.requests[number].end.is_none() {
                self.request(number)?;
            }
        }
        Ok(())
    }

    fn server(&mut self, step: &Does) -> Result<(), Over> {
        // What the server does on a connection that is over nobody gets.
        if step.connection >= self.lines.len() {
            return Ok(());
        }
        self.now = step.connection;
        if self.line().seen.closed.is_some() {
            return Ok(());
        }
        if let Some(code) = step.close {
            let said = self.say(json!({ "do": "over", "code": code }))?;
            self.line().is_leaving = true;
            let _ = said;
            return Ok(());
        }
        let id = match step.name.parse::<u64>() {
            Ok(id) => id,
            Err(_) => {
                let line = self.line();
                let found = line.named.iter().find(|(name, _)| *name == step.name).map(|(_, id)| *id);
                found.unwrap_or_else(|| {
                    let kind = if step.name.starts_with("bidi") { 1 } else { 3 };
                    let id = if kind == 1 { 1 } else { line.next_named * 4 + kind };
                    line.next_named += u64::from(kind == 3);
                    line.named.push((step.name.clone(), id));
                    id
                })
            }
        };
        for (at, byte) in step.bytes.iter().enumerate() {
            let is_end = step.is_end && at + 1 == step.bytes.len();
            self.say(
                json!({ "do": "received", "stream": id, "bytes": show_hex(&[*byte]), "isEnd": is_end }),
            )?;
            if self.line().seen.closed.is_some() {
                return Ok(());
            }
        }
        if step.is_end && step.bytes.is_empty() {
            self.say(json!({ "do": "received", "stream": id, "bytes": "", "isEnd": true }))?;
        }
        if let Some(code) = step.reset {
            self.say(json!({ "do": "reset", "stream": id, "code": code }))?;
        }
        if let Some(code) = step.stop {
            self.say(json!({ "do": "stopped", "stream": id, "code": code }))?;
        }
        Ok(())
    }
}

fn location_of(status: Option<u64>, all: &Value) -> Option<String> {
    let fields = all.as_array()?;
    let own = fields.iter().find(|own| own[0] == "location").filter(|_| status == Some(302))?;
    own[1].as_str().map(str::to_string)
}

/// The fields that a page of the suite shows, several of one name in one line (Fetch, 2.2.2, "get"), when the server lets a page of another origin see them (Fetch, 3.3.4).
fn fields_of(all: &Value) -> Vec<String> {
    let mut out: Vec<(String, String)> = Vec::new();
    let is_exposed = |own: &Value| own[0] == "access-control-expose-headers";
    if !all.as_array().is_some_and(|all| all.iter().any(is_exposed)) {
        return vec![];
    }
    for pair in all.as_array().into_iter().flatten() {
        let (name, value) = (pair[0].as_str().unwrap_or("?").to_string(), text_of(&pair[1]));
        if !name.starts_with("x-") {
            continue;
        }
        match out.iter_mut().find(|(own, _)| *own == name) {
            Some((_, before)) => *before += &format!(", {value}"),
            None => out.push((name, value)),
        }
    }
    out.sort();
    out.into_iter().map(|(name, value)| format!("{name}: {value}")).collect()
}

/// A value as a page has it: each byte a character, and no blanks around it.
fn text_of(own: &Value) -> String {
    let text = match own {
        Value::Array(all) => all.iter().filter_map(|own| char::from_u32(own.as_u64()? as u32)).collect(),
        _ => own.as_str().unwrap_or("").to_string(),
    };
    text.trim_matches([' ', '\t']).to_string()
}

/// What the program here says to an example.
pub fn answer(ask: Ask<'_, Over>, request: &Value) -> Result<Value, Over> {
    let script: Script = serde_json::from_value(request.clone()).context("reading an example")?;
    let mut talk = Talk { ask, requests: Vec::new(), lines: Vec::new(), now: 0 };
    for step in script::steps(&script.http3)? {
        match step {
            Step::Wait(_) => {}
            Step::Server(own) => talk.server(&own)?,
            Step::Page(own) => match own.strip_prefix("abort ") {
                Some(number) => {
                    let number = number.parse::<usize>().context("a number")? - 1;
                    let asked = &mut talk.requests[number];
                    if let (None, Some((line, stream))) = (asked.end, asked.at) {
                        asked.end = Some(false);
                        talk.now = line;
                        talk.say(json!({ "do": "cancel", "stream": stream }))?;
                    }
                }
                None => {
                    talk.requests.push(Asked {
                        at: None,
                        step: own,
                        status: None,
                        text: vec![],
                        fields: vec![],
                        end: None,
                        location: None,
                    });
                    talk.request(talk.requests.len() - 1)?;
                }
            },
        }
        talk.again()?;
    }
    let page = talk.requests.iter().map(|own| {
        let Some(status) = own.status else { return json!("none") };
        // A page sees no answer that its own methods don't bring, as of `HEAD`.
        match own.end {
            None => json!(format!("{status} waits")),
            Some(false) => json!(format!("{status} fail")),
            Some(true) => {
                let fields: String = own.fields.iter().map(|own| format!(" | {own}")).collect();
                shortened(&json!(format!("{status} {}{fields}", String::from_utf8_lossy(&own.text))))
            }
        }
    });
    let page: Value = page.collect();
    let all: Vec<Seen> = talk.lines.into_iter().map(|own| own.seen).collect();
    let mut out = json!({ "page": page, "server": script::server(&all) });
    let strings = Strings::new()?;
    let more = script::shown(&all, &script.show, &mut |block| strings.section(block))?;
    out.as_object_mut().context("an answer")?.extend(more.as_object().cloned().unwrap_or_default());
    Ok(out)
}
