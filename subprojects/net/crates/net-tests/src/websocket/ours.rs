//! The client here in the place of a browser: the same scripts, with the answers in the words of a page. Every byte of the server comes by itself, so that no answer hangs on where a network cuts them.

use anyhow::{Context as _, Result};
use conformance::examples::{self, is_same};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde_json::{Value, json};

use super::server::{self, Does, bytes_of};
use super::{Script, told};
use crate::sides::{Ask, show_hex, unhex};

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let ours = answer(&mut |request| program.ask(request), &case.request)?;
        Ok(match is_same(&case.expected, &ours) {
            true => Verdict::pass(),
            false => Verdict::fail(format!("{ours} instead of {}", case.expected)),
        })
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        unreachable!("a case is judged where it is asked")
    }
}

/// Where a page comes from that asks, in the address of a server that listens nowhere.
const PORT: &str = "127.0.0.1:1";

/// The nonce of every connection. Each key for a frame is four of these bytes too: what is masked says the same with any.
const NONCE: &str = "000102030405060708090a0b0c0d0e0f";

/// The client, as far as it is, with what its page and its server have seen.
struct Talk<'a> {
    ask: Ask<'a, Over>,
    page: Vec<String>,
    sent: Vec<u8>,
    frames: Vec<String>,
    /// Whoever ended the connection first.
    has_ended: Option<&'static str>,
}

/// Many of the same are `a*126`, by their first `size` characters.
fn many(text: &str, size: usize) -> String {
    match text.get(..size) {
        Some(one) if text.len() > 64 && one.repeat(text.len() / size) == text => {
            format!("{one}*{}", text.len() / size)
        }
        _ => text.to_string(),
    }
}

impl Talk<'_> {
    fn said(&mut self, mut question: Value) -> Result<Value, Over> {
        question["ask"] = json!("websocket");
        question["keys"] = json!(["01020304", "05060708", "090a0b0c", "0d0e0f10", "11121314", "15161718"]);
        let said = (self.ask)(&question)?;
        self.sent.extend(unhex(said["out"].as_str().unwrap_or(""))?);
        for event in said["events"].as_array().into_iter().flatten() {
            let text = |name: &str| event[name].as_str().unwrap_or("").to_string();
            let with = |name: &str| match text(name) {
                own if own.is_empty() => String::new(),
                own => format!(" {name}={own}"),
            };
            match event["is"].as_str().unwrap_or("") {
                "open" => self.page.push(format!("open{}{}", with("protocol"), with("extensions"))),
                "text" => self.page.push(format!("text {}", many(&text("data"), 1))),
                "binary" => self.page.push(format!("binary {}", many(&text("data"), 2))),
                "fail" | "refused" => self.page.push("fail".to_string()),
                "close" => {
                    let clean = if event["isClean"] == true { "clean" } else { "unclean" };
                    let reason = text("reason");
                    let reason = if reason.is_empty() { reason } else { format!(" {reason}") };
                    self.page.push(format!("close {} {clean}{reason}", event["code"]));
                }
                _ => {}
            }
        }
        if said["ends"] == true && self.has_ended.is_none() {
            self.has_ended = Some("client");
        }
        Ok(said)
    }

    /// The frames that the client has sent.
    fn read(&mut self) {
        while let Some((word, size)) = server::frame(&self.sent) {
            self.frames.push(word);
            self.sent.drain(..size);
        }
    }
}

/// The request of a client, from its question.
fn start(script: &Script, uri: &str) -> Value {
    let mut out = json!({ "do": "start", "uri": uri, "nonce": NONCE, "protocols": script.protocols });
    if let Some(origin) = &script.origin {
        out["origin"] = json!(origin);
    }
    if let Some(extensions) = &script.extensions {
        out["extensions"] = json!(extensions);
    }
    out
}

fn head_of(bytes: &[u8]) -> Vec<String> {
    String::from_utf8_lossy(bytes).lines().filter(|line| !line.is_empty()).map(str::to_string).collect()
}

/// What the program here says to an example.
pub fn answer(ask: Ask<'_, Over>, request: &Value) -> Result<Value, Over> {
    let mut talk = Talk { ask, page: Vec::new(), sent: Vec::new(), frames: Vec::new(), has_ended: None };
    if let Some(uri) = request.get("address") {
        let said = talk.said(json!({ "do": "address", "uri": uri }))?;
        let Some(own) = said.as_object() else { return Ok(json!({ "error": "no address" })) };
        return Ok(
            json!({ "host": own["host"], "port": own["port"], "resource": own["resource"], "secure": own["secure"] }),
        );
    }
    if let Some(key) = request.get("key") {
        // The line with the key of a request that has this nonce.
        let asked = json!({ "do": "start", "uri": "ws://a/", "nonce": key });
        talk.said(asked)?;
        let head = head_of(&talk.sent);
        let value = head.iter().find_map(|line| line.strip_prefix("Sec-WebSocket-Key: "));
        return Ok(value.map_or(json!({ "error": "no request" }), |own| json!({ "value": own })));
    }
    if let Some(key) = request.get("mask") {
        let said = talk.said(json!({ "do": "mask", "key": key, "data": request["data"] }))?;
        return Ok(json!({ "data": said["data"] }));
    }
    let script: Script = serde_json::from_value(request.clone()).context("reading an example")?;
    let uri = match &script.handshake {
        Some(uri) => uri.clone(),
        None => format!("ws://{PORT}{}", script.path),
    };
    let origin =
        script.origin.clone().or_else(|| script.handshake.is_none().then(|| format!("http://{PORT}")));
    let script = Script { origin, ..script };
    let begun = talk.said(start(&script, &uri))?;
    if begun.get("refused").is_some() {
        return Ok(json!({ "error": "it does not ask so" }));
    }
    let head = head_of(&std::mem::take(&mut talk.sent));
    if script.handshake.is_some() {
        return Ok(json!({ "head": told(&head, &script.show) }));
    }
    for step in &script.websocket {
        if let Some(step) = step.strip_prefix("< ") {
            match server::does(&head, step)? {
                Does::Ends => {
                    talk.has_ended.get_or_insert("server");
                    talk.said(json!({ "do": "end" }))?;
                }
                Does::Sends(bytes) => {
                    for byte in bytes {
                        talk.said(json!({ "do": "receive", "bytes": show_hex(&[byte]) }))?;
                    }
                }
            }
        } else {
            let step = step.strip_prefix("> ").unwrap_or(step);
            let (what, rest) = step.split_once(' ').unwrap_or((step, ""));
            let said = match what {
                "text" => {
                    let times =
                        rest.split_once('*').and_then(|(one, count)| Some((one, count.parse().ok()?)));
                    let text = times.map_or_else(|| rest.to_string(), |(one, count)| one.repeat(count));
                    talk.said(json!({ "do": "send", "text": text }))?
                }
                "binary" => talk.said(json!({ "do": "send", "binary": show_hex(&bytes_of(rest)?) }))?,
                _ if rest.is_empty() => talk.said(json!({ "do": "close" }))?,
                _ => {
                    let (code, reason) = rest.split_once(' ').unwrap_or((rest, ""));
                    let code: u64 = code.parse().context("a code")?;
                    talk.said(json!({ "do": "close", "code": code, "reason": reason }))?
                }
            };
            // A page is told only when it is too early (WebSockets, §3.1, send()).
            if said["refused"] == "connecting" {
                talk.page.push("refused".to_string());
            }
        }
        talk.read();
    }
    if talk.has_ended == Some("client") {
        talk.frames.push("end".to_string());
    }
    let mut out =
        json!({ "page": talk.page, "server": server::without_own_reasons(talk.frames, &script.websocket)? });
    if !script.show.is_empty() {
        out["head"] = json!(told(&head, &script.show));
    }
    Ok(out)
}
