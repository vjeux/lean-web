//! Messages of HTTP/1.1 one after the other, as `Net.Http1.Parser` and Node's own parser read them: requests for a server, and responses for whoever keeps the books of its requests itself.
//!
//! Both get the same bytes, cut at the same places, and the same answer behind each head. They have to tell the same: when a message begins, its head and what it says of the connection, its
//! content, its trailers, its end, where another protocol begins, and that something is no HTTP. Where a fault is and what it is called, each says in its own way: the reader here by the line that is
//! wrong, Node's by the byte. The counts have both names, `HPE_…` and one of `Net.Http1.Error`, side by side.

mod case;

use std::path::Path;

use anyhow::{Result, bail};
use serde_json::{Value, json};

use crate::compare::{Comparison, Options};
use crate::http1::{Field, bytes_of, fields_of, show_fields, text};
use crate::random::Random;
use crate::sides::{Ask, END, Side, Stop, show_hex, unhex};
pub use case::Case;

/// What one of the two has told.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Event {
    Begins,
    Head {
        start: String,
        version: String,
        fields: Vec<Field>,
        persists: bool,
        switches: bool,
    },
    Content(Vec<u8>),
    Trailers(Vec<Field>),
    Ends,
    /// Another protocol, so many bytes before the end of a piece.
    Stops(u64),
    /// By a name of its own, and here with the status code of a server's answer.
    Failed(String, Option<u64>),
}

impl Event {
    fn shown(&self) -> String {
        match self {
            Event::Begins => "begins".to_string(),
            Event::Head { start, version, fields, persists, switches } => format!(
                "{start} {version} [{}]{}{}",
                show_fields(fields),
                if *persists { "" } else { " last" },
                if *switches { " switches" } else { "" }
            ),
            Event::Content(bytes) => format!("\"{}\"", text(bytes)),
            Event::Trailers(fields) => format!("trailers [{}]", show_fields(fields)),
            Event::Ends => "ends".to_string(),
            Event::Stops(left) => format!("stops with {left} left"),
            Event::Failed(why, _) => format!("failed {why}"),
        }
    }

    /// Whether both say the same, a fault by whatever name.
    fn is_alike(&self, other: &Event) -> bool {
        matches!((self, other), (Event::Failed(..), Event::Failed(..))) || self == other
    }
}

fn shown(all: &[Event]) -> String {
    if all.is_empty() {
        "nothing".to_string()
    } else {
        all.iter().map(Event::shown).collect::<Vec<_>>().join("; ")
    }
}

/// One more event, with the pieces of a content put together.
fn add(all: &mut Vec<Event>, one: Event) {
    match (all.last_mut(), one) {
        (Some(Event::Content(before)), Event::Content(more)) => before.extend(more),
        (_, one) => all.push(one),
    }
}

/// An event of the program here, and how many bytes are left behind it. What only it tells, the chunks, is left out.
fn ours(own: &Value) -> Result<(Option<Event>, u64)> {
    let word = |name: &str| -> Result<String> { Ok(text(&bytes_of(&own[name])?)) };
    let event = match own["is"].as_str().unwrap_or("") {
        "begins" => Event::Begins,
        "head" => Event::Head {
            start: match own["status"].as_u64() {
                Some(status) => format!("{status} {}", word("reason")?),
                None => format!("{} {}", word("method")?, word("target")?),
            },
            version: word("version")?.trim_start_matches("HTTP/").to_string(),
            fields: fields_of(&own["fields"])?,
            persists: own["persists"] == true,
            switches: own["switches"] == true,
        },
        "content" => Event::Content(unhex(own["bytes"].as_str().unwrap_or(""))?),
        "trailers" => Event::Trailers(fields_of(&own["fields"])?),
        "ends" => Event::Ends,
        "failed" => Event::Failed(own["why"].as_str().unwrap_or("").to_string(), own["status"].as_u64()),
        "chunk" | "chunkEnds" => return Ok((None, own["left"].as_u64().unwrap_or(0))),
        other => bail!("no event `{other}`"),
    };
    Ok((Some(event), own["left"].as_u64().unwrap_or(0)))
}

/// An event of Node's.
fn theirs(own: &Value) -> Result<Event> {
    let bytes = |own: &Value| unhex(own.as_str().unwrap_or(""));
    let fields = || -> Result<Vec<Field>> {
        own["fields"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|pair| Ok((bytes(&pair[0])?, bytes(&pair[1])?)))
            .collect()
    };
    Ok(match own["is"].as_str().unwrap_or("") {
        "begins" => Event::Begins,
        "head" => Event::Head {
            start: match own["status"].as_u64() {
                Some(status) => format!("{status} {}", text(&bytes(&own["reason"])?)),
                None => {
                    format!("{} {}", own["method"].as_str().unwrap_or("?"), text(&bytes(&own["target"])?))
                }
            },
            version: own["version"].as_str().unwrap_or("").to_string(),
            fields: fields()?,
            persists: own["persists"] == true,
            switches: own["switches"] == true,
        },
        "content" => Event::Content(bytes(&own["bytes"])?),
        "trailers" => Event::Trailers(fields()?),
        "ends" => Event::Ends,
        "stops" => Event::Stops(own["left"].as_u64().unwrap_or(0)),
        "failed" => Event::Failed(own["why"].as_str().unwrap_or("").to_string(), None),
        other => bail!("no event `{other}` of Node"),
    })
}

/// All that the reader here tells of a case, with `more` behind its pieces. `served` has its `profile`, or what a server does.
fn read<E: From<anyhow::Error>>(
    ask: Ask<'_, E>,
    case: &Case,
    served: Value,
    more: &[u8],
) -> Result<Vec<Event>, E> {
    let mut asked = served;
    asked["ask"] = json!("messages");
    asked["isServer"] = json!(case.is_server);
    ask(&asked)?;
    let mut all = Vec::new();
    let mut heads = 0;
    let given = case.pieces.iter().map(Vec::as_slice).chain(Some(more)).filter(|piece| !piece.is_empty());
    for piece in given {
        let mut left = piece;
        loop {
            let said = ask(&json!({ "ask": "feed", "bytes": show_hex(left) }))?;
            let mut status = None;
            for own in said["events"].as_array().into_iter().flatten() {
                let (event, behind) = ours(own)?;
                left = &left[left.len().saturating_sub(usize::try_from(behind).unwrap_or(0))..];
                status = own["status"].as_u64();
                event.into_iter().for_each(|event| add(&mut all, event));
            }
            // As `node.js` has it.
            let has_content = matches!(all.last(), Some(Event::Head { fields, .. })
                if fields.iter().any(|(name, _)| [&b"content-length"[..], b"transfer-encoding"].iter().any(|own| name.eq_ignore_ascii_case(own))));
            match said["at"].as_str().unwrap_or("") {
                "failed" => return Ok(all),
                "answer" => {
                    let is_interim =
                        !case.is_server && status.is_some_and(|own| own / 100 == 1 && own != 101);
                    let answer = match case.answers[heads % case.answers.len()] {
                        _ if is_interim => 1,
                        2 if case.is_server && !has_content => 2,
                        _ if case.is_server => 0,
                        own => own,
                    };
                    heads += 1;
                    ask(&json!({ "ask": "answer", "content": answer == 0, "another": answer == 2 }))?;
                }
                // Whoever has the connection now gets what is left of the piece.
                "another" => {
                    all.push(Event::Stops(left.len() as u64));
                    return Ok(all);
                }
                _ => break,
            }
        }
    }
    if case.is_ended {
        let said = ask(&json!({ "ask": "finish" }))?;
        for own in said["events"].as_array().into_iter().flatten() {
            ours(own)?.0.into_iter().for_each(|event| add(&mut all, event));
        }
    }
    Ok(all)
}

/// And all that Node's parser tells.
fn read_there(side: &mut Side, case: &Case, more: &[u8]) -> Result<Vec<Event>> {
    let said: Vec<Value> = side.ask(&json!({
        "ask": "messages", "isServer": case.is_server, "answers": case.answers, "isEnded": case.is_ended, "more": show_hex(more),
        "pieces": case.pieces.iter().map(|piece| show_hex(piece)).collect::<Vec<_>>(),
    }))?;
    let mut all = Vec::new();
    for own in &said {
        add(&mut all, theirs(own)?);
    }
    Ok(all)
}

/// What was told of each message, a line for each. A fault has the status code that a server answers with, or nothing where nobody asks for it.
fn by_message(all: &[Event], has_status: bool) -> Vec<String> {
    let mut out: Vec<Vec<String>> = Vec::new();
    for event in all {
        match event {
            Event::Begins => out.push(Vec::new()),
            own => {
                let shown = match own {
                    Event::Failed(_, Some(status)) if has_status => format!("refused with {status}"),
                    Event::Failed(..) => "refused".to_string(),
                    own => own.shown(),
                };
                match out.last_mut() {
                    Some(last) => last.push(shown),
                    None => out.push(vec![shown]),
                }
            }
        }
    }
    if out.is_empty() { vec!["nothing".to_string()] } else { out.iter().map(|own| own.join("; ")).collect() }
}

/// What a server or a client is told of a whole case, a line for each message: that here with a profile.
pub fn lines<E: From<anyhow::Error>>(ask: Ask<'_, E>, case: &Case, profile: &str) -> Result<Vec<String>, E> {
    Ok(by_message(&read(ask, case, json!({ "profile": profile }), b"")?, profile.is_empty()))
}

/// And that of Node's parser.
pub fn lines_there(theirs: &mut Side, case: &Case) -> Result<Vec<String>> {
    Ok(by_message(&read_there(theirs, case, b"")?, false))
}

/// What a server that has the methods of RFC 9110 says to requests, by the status codes of its answers. It has nothing to say to one that is right.
pub fn answers<E: From<anyhow::Error>>(ask: Ask<'_, E>, case: &Case) -> Result<Vec<String>, E> {
    let methods = ["GET", "HEAD", "POST", "PUT", "DELETE", "CONNECT", "OPTIONS", "TRACE"];
    let all = read(ask, case, json!({ "serving": { "methods": methods } }), b"")?;
    let status = |event: &Event| match event {
        Event::Failed(_, Some(status)) => Some(status.to_string()),
        Event::Ends => Some("200".to_string()),
        _ => None,
    };
    Ok(all.iter().filter_map(status).collect())
}

/// And what Node's own server says.
pub fn answers_there(theirs: &mut Side, case: &Case) -> Result<Vec<String>> {
    theirs.ask(&json!({ "ask": "answers", "pieces": case.pieces.iter().map(|piece| show_hex(piece)).collect::<Vec<_>>() }))
}

pub fn node(directory: &Path) -> Result<Side> {
    Side::node(directory, &format!("{END}{}", include_str!("node.js")))
}

pub struct Messages {
    ours: Side,
    theirs: Side,
}

/// What both have told of a case.
pub struct Ran {
    case: Case,
    ours: Vec<Event>,
    theirs: Vec<Event>,
    /// The program died.
    crash: Option<String>,
}

fn failure(all: &[Event]) -> Option<&str> {
    match all.last() {
        Some(Event::Failed(why, _)) => Some(why),
        _ => None,
    }
}

/// Whether the last message asks for another protocol. Node's C++ tells of no fault in its content (`parser_.upgrade` in `Parser::Execute`): it says where it has stopped, or nothing at the end.
fn is_quiet(all: &[Event]) -> bool {
    all.iter().rev().find_map(|event| match event {
        Event::Head { switches, .. } => Some(*switches),
        _ => None,
    }) == Some(true)
}

/// Whether Node's parser has seen a fault for which the reader here still needs the end of a line. In the content of a message that asks for another protocol it does not tell of one, and only
/// stops.
fn is_behind(ours: &[Event], theirs: &[Event]) -> bool {
    let is_waiting =
        failure(ours).is_none_or(|why| why == "cut") && !matches!(ours.last(), Some(Event::Stops(_)));
    let has_seen = match theirs.last() {
        Some(Event::Failed(why, _)) => why != "HPE_INVALID_EOF_STATE",
        Some(Event::Stops(_)) => is_quiet(ours),
        _ => false,
    };
    is_waiting && has_seen
}

/// Whether these are what both tell, but for a fault that only one tells of, or where it stops.
fn are_alike(ours: &[Event], theirs: &[Event]) -> bool {
    ours.len() == theirs.len() && ours.iter().zip(theirs).all(|(a, b)| a.is_alike(b))
}

impl Ran {
    /// A fault in the content of a message that asks for another protocol, which Node does not tell.
    fn is_untold(&self) -> bool {
        let theirs = match self.theirs.split_last() {
            Some((Event::Stops(_), before)) => before,
            _ => &self.theirs[..],
        };
        failure(&self.ours).is_some()
            && is_quiet(&self.ours)
            && are_alike(&self.ours[..self.ours.len() - 1], theirs)
    }

    /// A response in chunks with a `Transfer-Encoding` in its trailers that does not end with `chunked`: Node's parser takes it for one that goes on to the end of the connection when it asks whether
    /// another message can come. Its client has a new parser for each response, so no program can see that.
    fn is_behind_trailers(&self) -> bool {
        let Some((Event::Failed(why, _), before)) = self.theirs.split_last() else { return false };
        let has_coding = matches!(before, [.., Event::Trailers(fields), Event::Ends]
            if fields.iter().any(|(name, _)| name.eq_ignore_ascii_case(b"Transfer-Encoding")));
        !self.case.is_server
            && why == "HPE_CLOSED_CONNECTION"
            && has_coding
            && self.ours.get(..before.len()) == Some(before)
    }
}

impl Comparison for Messages {
    type Case = Case;
    type Ran = Ran;

    fn new(options: &Options) -> Result<Messages> {
        Ok(Messages { ours: Side::ours(&options.runner), theirs: node(&options.node)? })
    }

    fn versions(&mut self) -> Result<String> {
        let versions: Value = self.theirs.ask(&json!({ "ask": "versions" }))?;
        Ok(format!("the parser of Node {}, llhttp {}", versions["node"], versions["llhttp"]))
    }

    fn random(random: &mut Random) -> Case {
        Case::random(random)
    }

    fn smaller(case: &Case) -> Vec<Case> {
        case.smaller()
    }

    fn run(&mut self, case: &Case) -> Result<Option<Ran>> {
        // One may see at the first wrong byte what the other sees at the end of a line, so the one that has not failed gets the ends of some lines more.
        const ENDS: &[u8] = b"\r\n\r\n";
        let mut ran = Ran {
            case: case.clone(),
            ours: Vec::new(),
            theirs: read_there(&mut self.theirs, case, b"")?,
            crash: None,
        };
        let mut here = |more: &[u8]| {
            read(&mut |request| self.ours.answer(request), case, json!({ "profile": "node" }), more)
        };
        let mut own = here(b"");
        if own.as_ref().is_ok_and(|own| is_behind(own, &ran.theirs)) {
            own = here(ENDS);
        }
        ran.ours = match own {
            Ok(own) => own,
            Err(Stop::Ended(why)) => {
                ran.crash = Some(why);
                return Ok(Some(ran));
            }
            Err(Stop::Other(why)) => return Err(why),
        };
        if failure(&ran.ours).is_some() && failure(&ran.theirs).is_none() && !is_quiet(&ran.ours) {
            ran.theirs = read_there(&mut self.theirs, case, ENDS)?;
        }
        Ok(Some(ran))
    }
}

impl crate::compare::Ran for Ran {
    fn wrong(&self) -> Option<String> {
        if let Some(why) = &self.crash {
            return Some(format!("the program ended: {why}"));
        }
        if !are_alike(&self.ours, &self.theirs) && !self.is_untold() && !self.is_behind_trailers() {
            let last = |all: &[Event]| match all.last() {
                None => "nothing".to_string(),
                Some(Event::Failed(why, _)) => format!("failed {why}"),
                Some(Event::Head { .. }) => "a head".to_string(),
                Some(Event::Stops(_)) => "stops".to_string(),
                Some(Event::Content(_)) => "content".to_string(),
                Some(own) => own.shown(),
            };
            let who = if self.case.is_server { "a server" } else { "a client" };
            return Some(format!(
                "{who} is told other things: {} here, {} in Node",
                last(&self.ours),
                last(&self.theirs)
            ));
        }
        None
    }

    fn ended(&self) -> String {
        let changed = if self.case.is_changed { "changed, " } else { "" };
        let who = if self.case.is_server { "requests" } else { "responses" };
        let what = match self.theirs.last() {
            _ if self.is_untold() => "a fault that Node does not tell".to_string(),
            _ if self.is_behind_trailers() => "over for Node's parser by a trailer".to_string(),
            None => "nothing".to_string(),
            Some(Event::Failed(why, _)) => {
                format!("{why} for `{}`", failure(&self.ours).unwrap_or("nothing"))
            }
            Some(Event::Stops(_)) => "another protocol".to_string(),
            Some(Event::Ends) => "whole".to_string(),
            Some(_) => "not whole yet".to_string(),
        };
        format!("{changed}{who}, {what}")
    }

    fn shown(&self) -> String {
        format!(
            "  {} \"{}\"{}, answers {:?}\n     here   {}\n     Node   {}\n{}",
            if self.case.is_server { "requests" } else { "responses" },
            text(&self.case.pieces.concat()),
            if self.case.is_ended { " and the end" } else { "" },
            self.case.answers,
            shown(&self.ours),
            shown(&self.theirs),
            self.crash.as_ref().map_or(String::new(), |why| format!("     {why}\n"))
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn head(switches: bool) -> Event {
        Event::Head {
            start: "GET /".into(),
            version: "1.1".into(),
            fields: Vec::new(),
            persists: true,
            switches,
        }
    }

    fn ran(is_server: bool, ours: Vec<Event>, theirs: Vec<Event>) -> Ran {
        let case =
            Case { is_server, answers: vec![0], pieces: Vec::new(), is_ended: false, is_changed: false };
        Ran { case, ours, theirs, crash: None }
    }

    /// spec 069 FR21: an event by a name that nobody knows ends the comparison, so that nothing that either says is passed over.
    #[test]
    fn unknown_events_of_messages_are_refused() {
        let said = |is: &str| json!({ "is": is, "left": 0 });
        assert!(ours(&said("begins")).is_ok() && theirs(&said("begins")).is_ok());
        assert!(
            ours(&said("odd")).is_err() && theirs(&said("odd")).is_err() && theirs(&said("chunk")).is_err()
        );
    }

    /// spec 069 FR21: two things that Node's parser does are no differences for a program, and only these: it is silent about a fault in the content of a request that asks for another protocol, and
    /// it takes a response for the last one by a `Transfer-Encoding` in its trailers.
    #[test]
    fn known_differences_of_messages_are_only_these() {
        use crate::compare::Ran as _;
        let failed = |why: &str| Event::Failed(why.into(), None);
        let content = || Event::Content(b"a".to_vec());
        let quiet = |switches, last: Vec<Event>| {
            ran(
                true,
                vec![Event::Begins, head(switches), content(), failed("chunk")],
                [vec![Event::Begins, head(switches), content()], last].concat(),
            )
        };
        assert!(
            quiet(true, vec![Event::Stops(3)]).wrong().is_none() && quiet(true, vec![]).wrong().is_none()
        );
        assert!(
            quiet(false, vec![Event::Stops(3)]).wrong().is_some()
                && quiet(true, vec![Event::Ends]).wrong().is_some()
        );
        let trailers = |name: &str| Event::Trailers(vec![(name.into(), b"x".to_vec())]);
        let behind = |is_server, name: &str| {
            let before = vec![Event::Begins, head(false), trailers(name), Event::Ends];
            ran(
                is_server,
                [before.clone(), vec![Event::Begins]].concat(),
                [before, vec![failed("HPE_CLOSED_CONNECTION")]].concat(),
            )
        };
        assert!(behind(false, "transfer-encoding").wrong().is_none());
        assert!(behind(true, "transfer-encoding").wrong().is_some() && behind(false, "x").wrong().is_some());
    }

    /// spec 069 FR21: Node's parser sees a wrong byte at once, and the reader here at the end of its line, so that it gets one more, also when Node's only stops.
    #[test]
    fn a_line_that_is_not_whole_gets_its_end() {
        let begun = |switches, last: Vec<Event>| [vec![Event::Begins, head(switches)], last].concat();
        let failed = |why: &str| vec![Event::Failed(why.into(), None)];
        let stops = || vec![Event::Stops(1)];
        assert!(is_behind(&begun(true, vec![]), &begun(true, stops())));
        assert!(is_behind(&begun(true, failed("cut")), &begun(true, stops())));
        assert!(is_behind(&begun(false, vec![]), &begun(false, failed("HPE_INVALID_CHUNK_SIZE"))));
        for (ours, theirs) in [
            (begun(false, vec![]), begun(false, stops())),
            (begun(true, stops()), begun(true, stops())),
            (begun(true, failed("chunk")), begun(true, stops())),
            (begun(false, failed("cut")), begun(false, failed("HPE_INVALID_EOF_STATE"))),
            (begun(true, vec![]), begun(true, vec![])),
        ] {
            assert!(!is_behind(&ours, &theirs), "{} and {}", shown(&ours), shown(&theirs));
        }
    }

    /// spec 069 FR22, spec 004 FR20: a case has a line for each message, and a fault says there with what a server answers it.
    #[test]
    fn lines_of_messages() {
        let all = [
            Event::Begins,
            head(false),
            Event::Ends,
            Event::Begins,
            Event::Failed("method".into(), Some(501)),
        ];
        assert_eq!(by_message(&all, true), ["GET / 1.1 []; ends", "refused with 501"]);
        assert_eq!(by_message(&all, false)[1], "refused");
        assert_eq!(
            (by_message(&[], true), by_message(&[Event::Stops(1)], true)),
            (vec!["nothing".into()], vec!["stops with 1 left".into()])
        );
    }
}
