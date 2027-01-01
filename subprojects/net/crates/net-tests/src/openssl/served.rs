//! The other way round: a server here, and Node's own client. It has to come to the same with this server as with Node's own one that has the same settings, and
//! both ends to the same as each other. Bytes that are changed here are the client's.

use anyhow::{Result, ensure};
use serde_json::{Value, json};

use super::case::{Case, Change, GROUPS, NEW, SCHEMES, SUITES, Served, Step};
use super::sides::{Connection, Event, LABEL, Ran, Reference, References, Said, Serves, Sides};
use crate::random::Random;
use crate::sides::show_hex;

/// The random value of a HelloRetryRequest (RFC 9846, 4.2.3), behind the head of its record and its message.
const RETRY: [u8; 8] = [0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11];
const RETRY_AT: usize = 11;

/// The numbers of a list of OpenSSL's names.
fn numbers(list: &str, of: &[(u16, &str)]) -> Vec<u16> {
    list.split(':')
        .filter_map(|name| of.iter().find(|(_, own)| *own == name))
        .map(|(number, _)| *number)
        .collect()
}

/// What the server here is told.
fn told(case: &Case, served: &Served, keys: &[Value], own: Option<&Value>, seed: &[u8]) -> Value {
    let server = &case.server;
    let keys = keys.iter().cloned().map(|mut key| {
        if !server.status.is_empty() {
            key["status"] = json!(server.status);
        }
        key
    });
    let authority = keys.clone().next().map_or(json!(null), |key: Value| key["issuer"].clone());
    let schemes: Vec<u16> = SCHEMES.iter().map(|(number, _)| *number).collect();
    let wish =
        json!({ "schemes": schemes, "authorities": [authority], "isNeeded": server.certificate == "needed" });
    let mut told = json!({
        "ask": "serve", "seed": show_hex(seed), "now": 0, "versions": [NEW],
        "suites": numbers(&server.ciphers, &SUITES).into_iter().filter(|own| own >> 8 == 0x13).collect::<Vec<_>>(),
        "groups": numbers(&server.groups, &GROUPS),
        "protocols": server.protocols, "keys": keys.collect::<Vec<_>>(), "known": own.into_iter().collect::<Vec<_>>(),
        "service": {
            "prefersOwn": server.prefers, "savesRoundTrip": served.saves_round_trip, "tellsGroups": served.tells_groups,
            "isStateless": served.forgets, "tickets": if server.has_tickets { served.tickets } else { 0 },
        },
        "records": { "padding": served.padding, "coalesces": served.coalesces },
        // OpenSSL's server takes a ticket as often as it comes.
        "tickets": { "isAhead": served.is_ahead, "once": false },
        "cookies": served.cookies, "provesAddress": served.proves_address,
        "exports": { "label": LABEL, "size": 32 },
    });
    if server.certificate != "none" {
        told["wish"] = wish;
    }
    told
}

impl Sides {
    /// Run a case with the server here. `None` for a server that OpenSSL does not make.
    pub fn serve(&mut self, case: &Case, served: &Served) -> Result<Option<Ran>> {
        let Serves { keys, own, why } =
            self.theirs.ask(&json!({ "ask": "serve", "server": case.server, "own": case.client.own }))?;
        if why.is_some() {
            return Ok(None);
        }
        let mut random = Random(case.seed);
        let Said { events, .. } =
            self.ours.ask(&told(case, served, &keys, own.as_ref(), &random.bytes(32)))?;
        ensure!(events == [Event::Serves], "our server: {events:?}");
        let mut client = json!(case.client);
        client["exports"] = json!({ "label": LABEL, "size": 32 });
        client["ciphers"] = json!(case.client.suite_names());
        client["groupNames"] = json!(case.client.group_names());
        client["schemeNames"] = json!(case.client.scheme_names());
        let mut connections = Vec::new();
        for i in 0..case.connections {
            let connection = Talk::new(self, case, served, i).run(&client)?;
            let is_over = connection.crash.is_some();
            connections.push(connection);
            if is_over {
                break;
            }
        }
        let references = if case.change.is_some() {
            Vec::new()
        } else {
            let own: References = self
                .theirs
                .ask(&json!({ "ask": "both", "client": client, "connections": case.connections }))?;
            ensure!(own.why.is_none(), "Node's own client: {:?}, for {client}", own.why);
            own.outcomes
        };
        let certificates =
            keys.iter().filter_map(|key| key["certificate"].as_str()).map(str::to_string).collect();
        Ok(Some(Ran { connections, references, certificates }))
    }
}

/// A connection that goes on. `ours` of it is the server.
struct Talk<'a> {
    sides: &'a mut Sides,
    case: &'a Case,
    served: &'a Served,
    number: usize,
    random: Random,
    to_client: Vec<u8>,
    to_server: Vec<u8>,
    /// How many bytes the server has got.
    read: usize,
    /// The server has asked for new keys, and the client has sent nothing since.
    is_waiting: bool,
    own: Connection,
}

impl<'a> Talk<'a> {
    fn new(sides: &'a mut Sides, case: &'a Case, served: &'a Served, number: usize) -> Talk<'a> {
        let random = Random(case.seed.wrapping_add(1_000 + number as u64));
        let own = Connection { handshakes: 1, ..Connection::default() };
        let (to_client, to_server) = (Vec::new(), Vec::new());
        Talk { sides, case, served, number, random, to_client, to_server, read: 0, is_waiting: false, own }
    }

    fn server(&mut self, mut request: Value) -> Result<()> {
        if self.own.crash.is_some() {
            return Ok(());
        }
        request["now"] = json!(1_000 * (1 + self.number));
        match self.sides.ours.try_ask(&request)? {
            Ok(Said { out, data, events }) => {
                // A server that keeps nothing of the first ClientHello is another one behind its HelloRetryRequest.
                let is_retry = out.get(RETRY_AT..RETRY_AT + RETRY.len()) == Some(&RETRY);
                self.to_client.extend(out);
                self.own.from_client.1.extend(data);
                self.own.ours.extend(events);
                if is_retry && self.served.forgets { self.welcome() } else { Ok(()) }
            }
            Err(why) => {
                self.own.crash = Some(why);
                Ok(())
            }
        }
    }

    fn welcome(&mut self) -> Result<()> {
        self.server(json!({ "ask": "welcome", "address": "7f000001" }))
    }

    fn client(&mut self, request: &Value) -> Result<()> {
        let Said { out, data, events } = self.sides.theirs.ask(request)?;
        self.own.raw.extend(&out);
        self.to_server.extend(out);
        self.own.from_server.1.extend(data);
        self.own.theirs.extend(events);
        Ok(())
    }

    /// Carry the bytes until none is left.
    fn settle(&mut self) -> Result<()> {
        loop {
            if !self.to_client.is_empty() {
                let bytes = std::mem::take(&mut self.to_client);
                self.client(&json!({ "ask": "receive", "bytes": show_hex(&bytes) }))?;
            } else if !self.to_server.is_empty() && self.own.crash.is_none() {
                let all = self.to_server.len();
                let most = self.random.pick(&[5, 200, 20_000, all]).min(all);
                let size = if self.read < 500 || most > 5 { 1 + self.random.below(most) } else { all };
                let mut bytes: Vec<u8> = self.to_server.drain(..size).collect();
                if let Some(Change { byte, bit }) = self.case.change
                    && let Some(own) = byte.checked_sub(self.read).and_then(|at| bytes.get_mut(at))
                {
                    *own ^= 1 << bit;
                }
                self.read += size;
                self.server(json!({ "ask": "receive", "bytes": show_hex(&bytes) }))?;
            } else {
                return Ok(());
            }
        }
    }

    fn is_over(&self) -> bool {
        let is_over = |events: &[Event]| events.iter().any(Event::is_failed);
        self.own.crash.is_some() || is_over(&self.own.ours) || is_over(&self.own.theirs)
    }

    fn step(&mut self, step: Step) -> Result<()> {
        match step {
            Step::Send(size) => {
                self.is_waiting = false;
                let bytes = self.random.bytes(size);
                self.own.from_client.0.extend(&bytes);
                self.client(&json!({ "ask": "send", "bytes": show_hex(&bytes) }))?;
            }
            Step::Answer(size) => {
                let bytes = self.random.bytes(size);
                self.server(json!({ "ask": "send", "bytes": show_hex(&bytes) }))?;
                self.own.from_server.0.extend(bytes);
            }
            // The client answers with new keys of its own when it sends the next time, and until then nobody may ask again.
            Step::Update => {
                let asks = !self.is_waiting;
                self.is_waiting = true;
                self.server(json!({ "ask": "update", "asks": asks }))?;
            }
            // Another ticket.
            Step::Renew if self.case.server.has_tickets => self.server(json!({ "ask": "ticket" }))?,
            Step::Renew | Step::Asked => {}
        }
        self.settle()
    }

    fn run(mut self, client: &Value) -> Result<Connection> {
        self.welcome()?;
        self.client(&json!({ "ask": "connect", "client": client, "again": self.number > 0 }))?;
        self.settle()?;
        self.own.first = (self.own.ours.len(), self.own.theirs.len());
        if self.own.ours.iter().any(Event::is_complete) {
            for step in &self.case.steps {
                if !self.is_over() {
                    self.step(*step)?;
                }
            }
            if !self.is_over() {
                self.server(json!({ "ask": "close" }))?;
                self.settle()?;
                self.server(json!({ "ask": "end" }))?;
            }
        }
        Ok(self.own)
    }
}

/// What is not as it has to be.
pub fn wrong(case: &Case, served: &Served, ran: &Ran, i: usize, own: &Connection) -> Option<&'static str> {
    if own.crash.is_some() {
        return Some("the program of the server ended");
    }
    let can_wait = case.change.is_some();
    let is_strange = |event: &Event| match event {
        Event::NoService | Event::Endless | Event::Older => true,
        // A client without a way to use keys gets no tickets, which none of OpenSSL's is.
        Event::CannotSend | Event::NoTicket => !can_wait,
        _ => false,
    };
    if own.ours.iter().any(is_strange) {
        return Some("the server did not do what it was asked for");
    }
    if !own.from_server.0.starts_with(&own.from_server.1)
        || !own.from_client.0.starts_with(&own.from_client.1)
    {
        return Some("other bytes came than were sent");
    }
    if let Some(change) = case.change {
        let is_right = own.is_well() && own.is_seen(change.byte);
        return is_right.then_some("a changed byte was taken as right");
    }
    let completes = |events: &[Event]| -> Vec<Event> {
        events.iter().filter(|event| event.is_complete()).cloned().collect()
    };
    let exported = |event: &Event| match event {
        Event::Complete { exported, .. } => exported.clone(),
        _ => None,
    };
    let is_one = |(ours, theirs): (&Event, &Event)| {
        ours.plain() == theirs.plain() && exported(ours).is_some() && exported(ours) == exported(theirs)
    };
    if !completes(&own.ours).iter().zip(&completes(&own.theirs)).all(is_one) {
        return Some("the two ends agreed on different things");
    }
    let Some(reference) = ran.references.get(i) else { return Some("Node's server has no such connection") };
    // It has nothing to offer, and says so itself.
    let is_silent =
        |event: &Event| matches!(event, Event::Failed { why, .. } if why == "ERR_SSL_NO_CIPHERS_AVAILABLE");
    if reference.ours.iter().any(is_silent) {
        return None;
    }
    let plain = |events: &[Event]| {
        let is_seen = |event: &&Event| event.is_complete() || event.is_failed();
        events.iter().filter(is_seen).map(Event::plain).collect::<Vec<_>>()
    };
    let (came, expected) = (plain(&own.theirs[..own.first.1]), plain(&reference.ours));
    if came != expected {
        let is_signed = |events: &[Event]| {
            events.iter().any(|event| matches!(event, Event::Failed { is_ours: true, .. }))
        };
        return Some(match is_signed(&came) && !is_signed(&expected) {
            true => "the client refuses what the server says",
            false => "the client comes to something else than with Node's server",
        });
    }
    let here: Vec<_> = completes(&own.ours[..own.first.0]).iter().map(Event::plain).collect();
    if here != completes(&reference.theirs).iter().map(Event::plain).collect::<Vec<_>>() {
        return Some("the server comes to something else than Node's server");
    }
    if let Some(what) = wrong_alert(own) {
        return Some(what);
    }
    if !own.ours.iter().any(Event::is_complete) || own.ours[..own.first.0].iter().any(Event::is_failed) {
        return None;
    }
    if let Some(what) = wrong_certificate(served, ran, reference, own) {
        return Some(what);
    }
    (!own.is_well()).then_some("the connection did not go on to its end")
}

/// The alert that the server says is the one that the client got.
fn wrong_alert(own: &Connection) -> Option<&'static str> {
    let alert = |events: &[Event], ours: bool| {
        events.iter().find_map(|event| match event {
            Event::Failed { is_ours, alert, .. } if *is_ours == ours => *alert,
            _ => None,
        })
    };
    let said = alert(&own.ours[..own.first.0], true)?;
    let came = alert(&own.theirs[..own.first.1], false);
    (came != Some(said)).then_some("the server says another alert than the client got")
}

/// The client got a certificate of this server, and the status that it has asked for.
fn wrong_certificate(
    served: &Served,
    ran: &Ran,
    reference: &Reference,
    own: &Connection,
) -> Option<&'static str> {
    let came = own.theirs.iter().find_map(|event| match event {
        Event::Certificate { chain, .. } => chain.first(),
        _ => None,
    });
    let status = |events: &[Event]| {
        events.iter().find_map(|event| match event {
            Event::Status { status } => Some(status.clone()),
            _ => None,
        })
    };
    let is_resumed = own.ours.iter().any(|event| matches!(event, Event::Complete { is_resumed: true, .. }));
    // Node gives its server the status at the first ClientHello, and behind a HelloRetryRequest there is none any more.
    let is_plain =
        !is_resumed && own.ours.iter().filter(|event| matches!(event, Event::Greeted { .. })).count() == 1;
    match came {
        None if is_resumed => None,
        None => Some("no certificate came"),
        Some(own) if !ran.certificates.contains(own) => Some("the certificate is none of the server's"),
        Some(_) if is_plain && served.saves_round_trip && status(&own.theirs) != status(&reference.ours) => {
            Some("another status came than of Node's server")
        }
        Some(_) => None,
    }
}
