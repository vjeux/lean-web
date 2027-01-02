//! WebSocket (RFC 6455): connections that somebody has written down step by step, for the client here and for a browser.
//!
//! An example is `{"websocket": [<step>, …]}`: `< …` is what the server does and `> …` what the script of the client does.
//!
//! - `< accept` is a right answer to the client's handshake; behind it stand lines, with ` | ` between them, that come to it or stand in the place of its own. `< head …` has all lines of an answer. `{accept}` is what the key
//!   asks for.
//! - `< end` ends the connection, and anything else are bytes of the server.
//! - `> text …`, or `> text a*126` for so many of one character, `> binary …` with its bytes, `> close`, `> close 1000 bye`.
//!
//! `protocols` is the list that the script gives, and `path` what stands behind the host. The answer has what the page sees, `page`: `open`, `text …`, `binary …`, `fail`, `close <code> clean|unclean <reason>`, and `refused` where a call throws; and
//! what the server gets, `server`, frame by frame: `text …`, `binary …`, `more …` for a continuation, with `+` at one that is not the last, `ping …`, `pong …`, `close <code> <reason>`, and `end` when the client ends the connection
//! first. `show` has names of fields, and `GET` for the first line: these lines of the client's handshake are in `head` then, with `{key}` in the place of a key that has sixteen bytes.
//!
//! What a client says to itself as a reason is left out: only the reasons that stand in the script are compared.
//!
//! Only the program here is asked for four others: `{"handshake": <address>}` for the lines of a request, with its `origin`, `protocols` and `extensions`; `{"address": …}` for what an address means;
//! `{"key": <bytes>}` for the value of `Sec-WebSocket-Key`, and `{"mask": <key>, "data": <bytes>}` for masked data.

pub mod ours;
mod server;

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use browsers::{Browser, Kind, Site};
use conformance::examples::Asks;
use conformance::{Limits, Outcome};
use serde::Deserialize;
use serde_json::{Value, json};

use server::Server;

const PAGE: &str = include_str!("page.js");
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(10), memory: 8_192 };

/// How long a page waits behind each step, in milliseconds: nothing in a script takes longer on one machine.
const PAUSE: u64 = 40;

/// What is asked for.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Script {
    #[serde(default)]
    websocket: Vec<String>,
    /// Instead of a script an address, for whose handshake alone is asked.
    handshake: Option<String>,
    origin: Option<String>,
    /// What is offered of `permessage-deflate`, each with its parameters.
    extensions: Option<Vec<Value>>,
    #[serde(default)]
    protocols: Vec<String>,
    #[serde(default = "root")]
    path: String,
    #[serde(default)]
    show: Vec<String>,
}

fn root() -> String {
    "/".to_string()
}

/// What a page says of a script, and what the server has seen.
#[derive(Debug, Deserialize)]
struct Talked {
    #[serde(default)]
    error: Option<String>,
    #[serde(default)]
    page: Vec<String>,
    #[serde(default)]
    server: Vec<String>,
}

/// Chromium, Firefox or WebKit with its page.
pub struct Page {
    name: &'static str,
    browser: Browser,
    version: String,
}

impl Page {
    pub fn of(input: &Path) -> Result<Page> {
        let words: Vec<&str> = input.iter().filter_map(|own| own.to_str()).collect();
        let [.., name, version] = words[..] else { bail!("{} is no input", input.display()) };
        let name =
            ["chromium", "firefox", "webkit"].into_iter().find(|own| *own == name).context("a browser")?;
        let browser = Browser::new(Kind::named(name)?, input, Site::new(PAGE), LIMITS);
        Ok(Page { name, browser, version: version.to_string() })
    }
}

/// The lines of a handshake that somebody wants to see: fields by their names, and the first line as `GET`. A port is another one each time, and so is a key.
fn told(head: &[String], show: &[String]) -> Vec<String> {
    const HOST: &str = "127.0.0.1:";
    let one = |line: &String| {
        let (name, value) = line.split_once(": ").unwrap_or((line, ""));
        if name.eq_ignore_ascii_case("Sec-WebSocket-Key") && value.len() == 24 && value.ends_with("==") {
            return format!("{name}: {{key}}");
        }
        match line.split_once(HOST) {
            Some((before, port)) => {
                format!("{before}{HOST}{{port}}{}", port.trim_start_matches(|own: char| own.is_ascii_digit()))
            }
            None => line.clone(),
        }
    };
    let is_of = |line: &&String, name: &String| {
        line.split([':', ' ']).next().is_some_and(|own| own.eq_ignore_ascii_case(name))
    };
    show.iter().flat_map(|name| head.iter().filter(move |line| is_of(line, name)).map(one)).collect()
}

impl Asks for Page {
    fn name(&self) -> &str {
        self.name
    }

    fn version(&mut self) -> Result<String> {
        Ok(self.version.clone())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        if request.get("websocket").is_none() {
            return Ok(None);
        }
        let script: Script =
            serde_json::from_value(request.clone()).with_context(|| format!("reading {request}"))?;
        let server = Server::start(script.websocket.clone())?;
        let question = json!({ "port": server.port, "path": script.path, "protocols": script.protocols, "steps": script.websocket, "pause": PAUSE });
        let said: Talked = match self.browser.ask(&question)? {
            Outcome::Answer(own) => own,
            // What keeps a browser from answering is something that it does.
            Outcome::OutOfTime => return Ok(Some(json!({ "error": "no answer" }))),
            other => bail!("{} gives no answer to {request}: {other:?}", self.name),
        };
        if let Some(why) = said.error {
            return Ok(Some(json!({ "error": why })));
        }
        let mut out = json!({ "page": said.page, "server": server::without_own_reasons(said.server, &script.websocket)? });
        if !script.show.is_empty() {
            out["head"] = json!(told(&server.head(), &script.show));
        }
        Ok(Some(out))
    }
}
