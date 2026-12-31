//! HTTP/1.1 between the client here and a server, beside Node's client and its parser, llhttp.
//!
//! A case is a few requests on one connection, each with the bytes that a server answers: a message that somebody could have written, some with a few bytes changed. Both clients
//! have to read the same responses in them, and to go on or to stop alike. What the client here sends goes to Node's server, which has to read the request that was asked for.

pub mod case;

use std::path::Path;

use anyhow::{Result, bail};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::compare::{Comparison, Options};
use crate::random::Random;
use crate::sides::{Ask, END, Side, Stop, hex, show_hex, unhex};
use case::ABOUT;
pub use case::{Case, Exchange};

/// A field with the bytes of its name and of its value.
pub type Field = (Vec<u8>, Vec<u8>);

/// What a client gets to know.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// `100 Continue` and its like.
    Interim(Head),
    Response {
        head: Head,
        content: Vec<u8>,
        trailers: Vec<Field>,
        is_whole: bool,
    },
    /// The connection is another one from here on: `connect` or `upgrade`, with the bytes behind the response.
    Other {
        head: Head,
        bytes: Vec<u8>,
    },
    /// What came is no HTTP, or the connection ended before the response.
    Failed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Head {
    status: u64,
    reason: Vec<u8>,
    version: String,
    fields: Vec<Field>,
}

pub fn text(own: &[u8]) -> String {
    if own.len() > 6_000 {
        return format!("{} bytes", own.len());
    }
    String::from_utf8_lossy(own).escape_debug().to_string()
}

pub fn show_fields(own: &[Field]) -> String {
    if own.len() > 100 {
        return format!("{} fields", own.len());
    }
    own.iter().map(|(name, value)| format!("{}: {}", text(name), text(value))).collect::<Vec<_>>().join("; ")
}

impl Head {
    fn shown(&self) -> String {
        format!("{} {} \"{}\" [{}]", self.version, self.status, text(&self.reason), show_fields(&self.fields))
    }
}

impl Event {
    fn shown(&self) -> String {
        match self {
            Event::Interim(head) => format!("interim {}", head.shown()),
            Event::Response { head, content, trailers, is_whole } => format!(
                "response {} with \"{}\"{}{}",
                head.shown(),
                text(content),
                if trailers.is_empty() { String::new() } else { format!(" [{}]", show_fields(trailers)) },
                if *is_whole { "" } else { ", cut off" }
            ),
            Event::Other { head, bytes } => {
                format!("another protocol {} with \"{}\"", head.shown(), text(bytes))
            }
            Event::Failed => "failed".to_string(),
        }
    }
}

/// How one client has gone on with a case.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seen {
    pub events: Vec<Event>,
    /// Whether the connection can have another request.
    pub is_kept: bool,
    /// Whether bytes came behind a whole response that belong to no request.
    pub has_more: bool,
}

/// A request as Node's server has read it.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
struct Read {
    is: String,
    method: String,
    #[serde(with = "hex")]
    target: Vec<u8>,
    fields: Vec<(String, String)>,
    #[serde(with = "hex")]
    content: Vec<u8>,
    trailers: Vec<(String, String)>,
    is_whole: bool,
    why: String,
}

pub struct Http1 {
    ours: Side,
    theirs: Side,
}

/// Both clients behind each exchange, and what Node's server has said of what ours has sent.
pub struct Ran {
    case: Case,
    ours: Vec<Seen>,
    theirs: Vec<Seen>,
    sent: Vec<Option<String>>,
    /// The program died.
    crash: Option<String>,
}

pub fn bytes_of(own: &Value) -> Result<Vec<u8>> {
    Ok(match own {
        Value::String(text) => text.clone().into_bytes(),
        Value::Array(all) => {
            all.iter().filter_map(Value::as_u64).filter_map(|n| u8::try_from(n).ok()).collect()
        }
        _ => Vec::new(),
    })
}

pub fn fields_of(own: &Value) -> Result<Vec<Field>> {
    own.as_array().into_iter().flatten().map(|pair| Ok((bytes_of(&pair[0])?, bytes_of(&pair[1])?))).collect()
}

/// A head as our program says it.
fn head_of(own: &Value) -> Result<Head> {
    let version = bytes_of(&own["version"])?;
    Ok(Head {
        status: own["status"].as_u64().unwrap_or(0),
        reason: bytes_of(&own["reason"])?,
        version: String::from_utf8_lossy(&version).trim_start_matches("HTTP/").to_string(),
        fields: fields_of(&own["fields"])?,
    })
}

/// A head as Node says it.
fn head_there(own: &Value) -> Result<Head> {
    let bytes = |own: &Value| unhex(own.as_str().unwrap_or(""));
    let mut fields = Vec::new();
    for pair in own["fields"].as_array().into_iter().flatten() {
        fields.push((bytes(&pair[0])?, bytes(&pair[1])?));
    }
    Ok(Head {
        status: own["status"].as_u64().unwrap_or(0),
        reason: bytes(&own["reason"])?,
        version: own["version"].as_str().unwrap_or("").to_string(),
        fields,
    })
}

/// The events of our program. `Final` and the pieces of a content are in the response that ends them, or in one that never ends.
#[derive(Default)]
struct Ours {
    events: Vec<Event>,
    begun: Option<(Head, Vec<u8>)>,
}

impl Ours {
    fn add(&mut self, all: &Value) -> Result<()> {
        for own in all["events"].as_array().into_iter().flatten() {
            match own["is"].as_str().unwrap_or("") {
                "interim" => self.events.push(Event::Interim(head_of(own)?)),
                "final" => self.begun = Some((head_of(own)?, Vec::new())),
                "content" => {
                    let bytes = unhex(own["bytes"].as_str().unwrap_or(""))?;
                    if let Some((_, content)) = &mut self.begun {
                        content.extend(bytes);
                    }
                }
                "response" => {
                    let said = &own["response"];
                    let (head, content) =
                        self.begun.take().unwrap_or((head_of(said)?, bytes_of(&said["content"])?));
                    self.events.push(Event::Response {
                        head,
                        content,
                        trailers: fields_of(&said["trailers"])?,
                        is_whole: said["isComplete"] == true,
                    });
                }
                "tunnel" | "switched" => self.events.push(Event::Other {
                    head: head_of(own)?,
                    bytes: unhex(own["bytes"].as_str().unwrap_or(""))?,
                }),
                "failed" => {
                    if let Some((head, content)) = self.begun.take() {
                        self.events.push(Event::Response {
                            head,
                            content,
                            trailers: Vec::new(),
                            is_whole: false,
                        });
                    }
                    self.events.push(Event::Failed);
                }
                // Whoever waits for these is told so in `sent`, by the request that has no answer or was not sent.
                "unanswered" | "noTarget" | "isRefused" | "notNow" => {}
                other => bail!("no event `{other}`"),
            }
        }
        Ok(())
    }
}

fn theirs(said: &Value) -> Result<Seen> {
    let mut events = Vec::new();
    for own in said["events"].as_array().into_iter().flatten() {
        let bytes = |name: &str| unhex(own[name].as_str().unwrap_or(""));
        events.push(match own["is"].as_str().unwrap_or("") {
            "interim" => Event::Interim(head_there(own)?),
            "response" => Event::Response {
                head: head_there(own)?,
                content: bytes("content")?,
                trailers: head_there(&json!({ "fields": own["trailers"] }))?.fields,
                is_whole: own["isWhole"] == true,
            },
            "connect" | "upgrade" => Event::Other { head: head_there(own)?, bytes: bytes("content")? },
            _ => Event::Failed,
        });
    }
    Ok(Seen { events, is_kept: said["isKept"] == true, has_more: false })
}

impl Seen {
    fn shown(&self) -> String {
        let events = self.events.iter().map(Event::shown).collect::<Vec<_>>().join("; ");
        format!(
            "{}{}",
            if events.is_empty() { "nothing" } else { &events },
            if self.is_kept { " (kept)" } else { "" }
        )
    }

    /// The failure behind what was read, where no response is cut off, which says the same; and nothing kept that is another protocol from there on.
    fn ordered(mut self) -> Seen {
        let is_failed = self.is_failed();
        self.events.retain(|event| *event != Event::Failed);
        // Bytes behind a whole response are for nobody. Whether one hears of them is a matter of when they come, and the connection is over in any case.
        match self.events.last() {
            Some(Event::Response { is_whole, .. }) => self.has_more |= is_failed && *is_whole,
            _ if is_failed => self.events.push(Event::Failed),
            _ => {}
        }
        self.is_kept &= !is_failed;
        self.is_kept &= !self.events.iter().any(|event| matches!(event, Event::Other { .. }));
        self
    }

    /// Whether both have seen the same. Of a response that is cut off Node may drop what it had not handed on.
    fn is_alike(&self, other: &Seen) -> bool {
        self.events.len() == other.events.len()
            && self.events.iter().zip(&other.events).all(|own| match own {
                (
                    Event::Response { head: a, content: had, is_whole: false, .. },
                    Event::Response { head: b, content: has, is_whole: false, .. },
                ) => a == b && had.starts_with(has),
                (a, b) => a == b,
            })
    }

    fn is_failed(&self) -> bool {
        self.events.contains(&Event::Failed)
    }

    /// What the client here does by the text and Node does not, for which its profile has nothing: when the bytes behind a whole response are the beginning of another one, Node throws them away
    /// and keeps the connection (`rfc9112/the-beginning-of-another-response`).
    fn is_known(&self, theirs: &Seen) -> bool {
        self.has_more && !self.is_kept && theirs.is_kept
    }
}

/// What the client here has sent, and what it has seen then.
struct Sent {
    out: String,
    seen: Seen,
}

/// A connection of the client here, with the version that the server is known to have.
pub fn begin<E>(ask: Ask<'_, E>, profile: &str) -> Result<(), E> {
    ask(&json!({ "ask": "http1", "profile": profile, "server": [1, 1] }))?;
    Ok(())
}

/// One request of the client here with what comes back, or nothing when it does not send that.
fn sent<E: From<anyhow::Error>>(
    ask: Ask<'_, E>,
    exchange: &Exchange,
    habit: &Value,
) -> Result<Option<Sent>, E> {
    let mut asked = json!({
        "ask": "request", "method": exchange.method, "uri": format!("http://a.test{}", exchange.target), "fields": exchange.fields,
        "habit": habit,
    });
    if exchange.method == "CONNECT" {
        asked["uri"] = json!("http://a.test:80");
    }
    if exchange.method == "OPTIONS" && exchange.target == "*" {
        asked["uri"] = json!("http://a.test");
        asked["isServer"] = json!(true);
    }
    if exchange.is_in_chunks() {
        asked["parts"] = json!(exchange.parts);
        asked["trailers"] = json!(exchange.trailers);
        asked["mayTrail"] = json!(["X-Trailer"]);
    } else if let Some(content) = &exchange.content {
        asked["content"] = json!(content);
    }
    let said = ask(&asked)?;
    let out = said["out"].as_str().unwrap_or("").to_string();
    if out.is_empty() {
        return Ok(None);
    }

    let mut ours = Ours::default();
    let mut last = said;
    for piece in &exchange.pieces {
        // From there on the bytes are not HTTP's.
        if matches!(ours.events.last(), Some(Event::Other { .. })) {
            break;
        }
        last = ask(&json!({ "ask": "receive", "bytes": show_hex(piece) }))?;
        ours.add(&last)?;
    }
    if exchange.is_ended && last["isClosed"] != true {
        last = ask(&json!({ "ask": "end" }))?;
        ours.add(&last)?;
        // Whoever waits for a response has to be told that there is none.
        let unanswered = last["events"].as_array().into_iter().flatten();
        if unanswered.filter(|own| own["is"] == "unanswered").count() > 0 {
            ours.events.push(Event::Failed);
        }
    }
    if let Some((head, content)) = ours.begun.take() {
        ours.events.push(Event::Response { head, content, trailers: Vec::new(), is_whole: false });
    }
    // Behind a whole response there can be another request, and until then the connection has to be there.
    let is_whole = matches!(ours.events.last(), Some(Event::Response { is_whole: true, .. }));
    let is_kept = if is_whole { last["canSend"] == true } else { last["isClosed"] != true };
    Ok(Some(Sent { out, seen: Seen { events: ours.events, is_kept, has_more: false } }))
}

/// The same request with Node's client.
fn there(theirs: &mut Side, exchange: &Exchange) -> Result<Seen> {
    let mut fields: Vec<(String, String)> = vec![("Host".to_string(), "a.test".to_string())];
    fields.extend(exchange.fields.iter().cloned());
    let said: Value = theirs.ask(&json!({
        "ask": "exchange", "method": exchange.method, "target": exchange.target_there(), "fields": fields, "isLenient": false,
        "content": exchange.content.as_ref().map(|own| show_hex(own.as_bytes())), "parts": exchange.parts,
        "pieces": exchange.pieces.iter().map(|piece| show_hex(piece)).collect::<Vec<_>>(), "isEnded": exchange.is_ended,
    }))?;
    self::theirs(&said)
}

/// Whether there is a next request.
fn goes_on(own: &Seen) -> bool {
    own.is_kept && matches!(own.events.last(), Some(Event::Response { is_whole: true, .. }))
}

/// What a client sees of a whole case, a line for each exchange: that here with a profile.
pub fn lines<E: From<anyhow::Error>>(ask: Ask<'_, E>, case: &Case, profile: &str) -> Result<Vec<String>, E> {
    begin(ask, profile)?;
    let habit = if profile == "node" { json!(profile) } else { json!({}) };
    let mut out = Vec::new();
    for exchange in &case.exchanges {
        let Some(own) = sent(ask, exchange, &habit)? else {
            out.push("does not send it".to_string());
            break;
        };
        let seen = own.seen.ordered();
        out.push(seen.shown());
        if !goes_on(&seen) {
            break;
        }
    }
    Ok(out)
}

/// And that of Node.
pub fn lines_there(theirs: &mut Side, case: &Case) -> Result<Vec<String>> {
    theirs.ask::<Value>(&json!({ "ask": "begin" }))?;
    let mut out = Vec::new();
    for exchange in &case.exchanges {
        let seen = there(theirs, exchange)?.ordered();
        out.push(seen.shown());
        if !goes_on(&seen) {
            break;
        }
    }
    Ok(out)
}

pub fn node(directory: &Path) -> Result<Side> {
    Side::node(directory, &format!("{END}{}", include_str!("node.js")))
}

impl Http1 {
    /// One client may see at the first wrong byte what the other sees at the end of a line, so the one that has not failed gets two ends of lines more.
    fn finish(&mut self, ran: &mut Ran, is_ended: bool) -> Result<()> {
        const ENDS: &str = "0d0a0d0a";
        let (Some(ours), Some(theirs)) = (ran.ours.last_mut(), ran.theirs.last_mut()) else { return Ok(()) };
        if !is_ended && theirs.is_failed() && !ours.is_failed() && ours.is_kept {
            let said: Value = self.ours.ask(&json!({ "ask": "receive", "bytes": ENDS }))?;
            let mut more = Ours::default();
            more.add(&said)?;
            ours.events.extend(more.events);
            ours.is_kept = said["isClosed"] != true;
        } else if !is_ended && ours.is_failed() && !theirs.is_failed() && theirs.is_kept {
            let said: Value = self.theirs.ask(&json!({ "ask": "more", "bytes": ENDS }))?;
            let more = self::theirs(&said)?;
            theirs.events.extend(more.events);
            theirs.is_kept = more.is_kept;
        }
        *ours = std::mem::take(ours).ordered();
        *theirs = std::mem::take(theirs).ordered();
        Ok(())
    }

    /// What Node's server has read of the bytes that our client has sent, and what is wrong with that: it has to be the request that was asked for, whatever the client says of it.
    fn sent(&mut self, out: &str, exchange: &Exchange) -> Result<Option<String>> {
        let read: Vec<Read> =
            self.theirs.ask(&json!({ "ask": "serve", "bytes": out, "isLenient": false }))?;
        let [own] = &read[..] else {
            return Ok(Some(format!("Node's server has read {} requests", read.len())));
        };
        if own.is != "request" {
            return Ok(Some(format!("Node's server says {}", own.why)));
        }
        let text = |bytes: &str| -> Result<String> {
            Ok(unhex(bytes)?.iter().map(|byte| char::from(*byte)).collect())
        };
        let had = |all: &[(String, String)]| -> Result<Vec<(String, String)>> {
            all.iter().map(|(name, value)| Ok((text(name)?, text(value)?))).collect()
        };
        // Its own fields in their order, and beside them those that say where it goes, how long it is and what becomes of the connection.
        let (about, fields): (Vec<_>, Vec<_>) = had(&own.fields)?
            .into_iter()
            .partition(|(name, _)| ABOUT.iter().any(|about| about.eq_ignore_ascii_case(name)));
        let is_right = own.is_whole
            && own.method == exchange.method
            && own.target == exchange.target_there().as_bytes()
            && fields == exchange.own_fields()
            && about == exchange.fields_about()
            && own.content == exchange.whole_content().as_bytes()
            && had(&own.trailers)? == exchange.trailers;
        Ok((!is_right)
            .then(|| format!("Node's server has read another request: {own:?}, and not {exchange:?}")))
    }
}

impl Comparison for Http1 {
    type Case = Case;
    type Ran = Ran;

    fn new(options: &Options) -> Result<Http1> {
        Ok(Http1 { ours: Side::ours(&options.runner), theirs: node(&options.node)? })
    }

    fn versions(&mut self) -> Result<String> {
        let versions: Value = self.theirs.ask(&json!({ "ask": "versions" }))?;
        Ok(format!("Node {} and its llhttp {}", versions["node"], versions["llhttp"]))
    }

    fn random(random: &mut Random) -> Case {
        Case::random(random)
    }

    fn smaller(case: &Case) -> Vec<Case> {
        case.smaller()
    }

    fn run(&mut self, case: &Case) -> Result<Option<Ran>> {
        let mut ran =
            Ran { case: case.clone(), ours: Vec::new(), theirs: Vec::new(), sent: Vec::new(), crash: None };
        begin(&mut |request| self.ours.ask::<Value>(request), "node")?;
        self.theirs.ask::<Value>(&json!({ "ask": "begin" }))?;
        for exchange in &case.exchanges {
            let own = match sent(&mut |request| self.ours.answer(request), exchange, &json!("node")) {
                Ok(Some(own)) => own,
                Ok(None) => {
                    ran.crash = Some("the client did not send".to_string());
                    break;
                }
                Err(Stop::Ended(why)) => {
                    ran.crash = Some(why);
                    break;
                }
                Err(Stop::Other(why)) => return Err(why),
            };
            ran.sent.push(self.sent(&own.out, exchange)?);
            ran.ours.push(own.seen);
            ran.theirs.push(there(&mut self.theirs, exchange)?);
            self.finish(&mut ran, exchange.is_ended)?;
            if !ran.ours.last().is_some_and(goes_on) || !ran.theirs.last().is_some_and(goes_on) {
                break;
            }
        }
        Ok(Some(ran))
    }
}

/// The last thing that a client has seen.
fn ended(own: &Seen) -> &'static str {
    match own.events.last() {
        None => "nothing",
        Some(Event::Interim(_)) => "only an interim response",
        Some(Event::Response { is_whole: true, .. }) => "whole",
        Some(Event::Response { .. }) => "cut off",
        Some(Event::Other { .. }) => "another protocol",
        Some(Event::Failed) => "failed",
    }
}

impl crate::compare::Ran for Ran {
    fn wrong(&self) -> Option<String> {
        if let Some(why) = &self.crash {
            return Some(format!("the program of the client ended: {why}"));
        }
        if let Some(why) = self.sent.iter().flatten().next() {
            return Some(why.split(':').next().unwrap_or("").to_string());
        }
        self.ours.iter().zip(&self.theirs).find_map(|(ours, theirs)| {
            if !ours.is_alike(theirs) {
                let (here, there) = (ended(ours), ended(theirs));
                return Some(format!("the clients have read different things: {here} here, {there} in Node"));
            }
            (ours.is_kept != theirs.is_kept && !ours.is_known(theirs)).then(|| {
                format!(
                    "{} keeps the connection",
                    if ours.is_kept { "only the client here" } else { "only Node" }
                )
            })
        })
    }

    fn ended(&self) -> String {
        let Some(own) = self.theirs.last() else { return "nothing".to_string() };
        let changed = if self.case.is_changed { "changed, " } else { "" };
        let is_known = self.ours.last().is_some_and(|ours| ours.is_known(own));
        let what = match (own.is_kept, is_known) {
            (true, true) => "kept in Node, which throws away what comes behind it",
            (true, false) => "kept",
            (false, _) => "closed",
        };
        format!("{changed}{}, {what}", ended(own))
    }

    fn shown(&self) -> String {
        let mut out = String::new();
        for (i, (ours, theirs)) in self.ours.iter().zip(&self.theirs).enumerate() {
            let own = &self.case.exchanges[i];
            let bytes: Vec<u8> = own.pieces.concat();
            out += &format!(
                "  {}. {} {} \"{}\"{}\n     here   {}\n     Node   {}\n",
                i + 1,
                own.method,
                own.target,
                text(&bytes),
                if own.is_ended { " and the end" } else { "" },
                ours.shown(),
                theirs.shown()
            );
        }
        for why in self.sent.iter().flatten().chain(&self.crash) {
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
    fn unknown_events_of_http1_are_refused() {
        let said = |is: &str| json!({ "events": [{ "is": is }] });
        assert!(Ours::default().add(&said("unanswered")).is_ok());
        assert!(Ours::default().add(&said("odd")).is_err());
    }

    /// spec 069 FR21: only what comes behind a whole response is the difference that is known, and only when Node goes on.
    #[test]
    fn known_differences_are_only_these() {
        let head = Head { status: 204, reason: Vec::new(), version: "1.1".to_string(), fields: Vec::new() };
        let response = |is_whole| Event::Response {
            head: head.clone(),
            content: Vec::new(),
            trailers: Vec::new(),
            is_whole,
        };
        let seen = |events: Vec<Event>, is_kept| Seen { events, is_kept, has_more: false }.ordered();
        let ours = seen(vec![response(true), Event::Failed], false);
        assert!(
            ours.is_known(&seen(vec![response(true)], true))
                && !ours.is_known(&seen(vec![response(true)], false))
        );
        for events in [vec![response(true)], vec![response(false), Event::Failed], vec![Event::Failed]] {
            assert!(!seen(events, false).is_known(&seen(vec![response(true)], true)));
        }
    }

    /// spec 069 FR21: what a request has to have is said by the case, and not by the program that sends it.
    #[test]
    fn requests_are_held_to_what_was_asked() {
        let fields = |all: &[(&str, &str)]| -> Vec<(String, String)> {
            all.iter().map(|(name, value)| (name.to_string(), value.to_string())).collect()
        };
        let mut own = Exchange {
            method: "GET".to_string(),
            target: "/".to_string(),
            fields: fields(&[("Accept", "*/*"), ("Connection", "close")]),
            content: None,
            parts: Vec::new(),
            trailers: Vec::new(),
            pieces: Vec::new(),
            is_ended: false,
        };
        assert_eq!(own.own_fields(), fields(&[("Accept", "*/*")]));
        assert_eq!(own.fields_about(), fields(&[("Host", "a.test"), ("Connection", "close")]));
        own.fields.pop();
        own.method = "CONNECT".to_string();
        assert_eq!(own.fields_about(), fields(&[("Host", "a.test:80"), ("Connection", "keep-alive")]));
        own.method = "POST".to_string();
        let about = |last: &[(&str, &str)]| {
            fields(&[&[("Host", "a.test"), ("Connection", "keep-alive")], last].concat())
        };
        assert_eq!(own.fields_about(), about(&[("Content-Length", "0")]));
        own.content = Some("abc".to_string());
        assert_eq!(own.fields_about(), about(&[("Content-Length", "3")]));
        (own.content, own.parts) = (None, vec!["ab".to_string(), "c".to_string()]);
        assert_eq!(
            (own.fields_about(), own.whole_content()),
            (about(&[("Transfer-Encoding", "chunked")]), "abc".to_string())
        );
        own.trailers = fields(&[("X-Trailer", "a")]);
        assert_eq!(own.fields_about(), about(&[("Trailer", "X-Trailer"), ("Transfer-Encoding", "chunked")]));
    }
}
