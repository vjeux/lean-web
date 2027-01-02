//! Connections that nobody wrote (`case`), between the client of TLS here and a server of OpenSSL. Both ends have to come to the same: the version, the suite, the
//! protocol, whether a session goes on, the value of an exporter, and all bytes that were sent. The server has to see the same of this client as of Node's own one
//! with the same settings, also the alert when it fails. And where a bit of what the server sends is changed on its way, nothing wrong may be taken as right. Half of the cases have
//! the two the other way round (`served`): the server here, and Node's client.

mod back;
mod case;
mod hello;
mod offer;
mod pair;
mod served;
mod sides;
mod strange;
mod ticket;

use anyhow::Result;

use crate::compare::{Comparison, Options};
use crate::random::Random;

pub use back::Back;
use case::{Case, NEW, OLD};
pub use case::{GROUPS, SCHEMES};
pub use hello::Greeting;
pub use offer::{Offer, lines, lines_there, name_of};
pub use pair::{Suite, choices_of, events};
pub use sides::theirs as node;
use sides::{Connection, Event, Ran, Reference, Sides, show};
pub use strange::{Made, Strange};
pub use ticket::Ticket;

pub struct OpenSsl(Sides);

/// A case, and how it went.
pub struct Judged {
    case: Case,
    ran: Ran,
}

impl Comparison for OpenSsl {
    type Case = Case;
    type Ran = Judged;

    fn new(options: &Options) -> Result<OpenSsl> {
        Ok(OpenSsl(Sides::new(&options.runner, &options.node)?))
    }

    fn versions(&mut self) -> Result<String> {
        let versions = self.0.versions()?;
        Ok(format!("Node {} and its OpenSSL {}", versions["node"], versions["openssl"]))
    }

    fn random(random: &mut Random) -> Case {
        Case::random(random)
    }

    fn smaller(case: &Case) -> Vec<Case> {
        case.smaller()
    }

    fn run(&mut self, case: &Case) -> Result<Option<Judged>> {
        let ran = match &case.served {
            Some(served) => self.0.serve(case, served)?,
            None => self.0.run(case)?,
        };
        Ok(ran.map(|ran| Judged { case: case.clone(), ran }))
    }
}

impl crate::compare::Ran for Judged {
    fn wrong(&self) -> Option<String> {
        let one = |(i, own)| match &self.case.served {
            Some(served) => served::wrong(&self.case, served, &self.ran, i, own),
            None => wrong(&self.case, &self.ran, i, own),
        };
        self.ran.connections.iter().enumerate().find_map(one).map(str::to_string)
    }

    fn ended(&self) -> String {
        self.ran.ended(&self.case)
    }

    fn shown(&self) -> String {
        self.ran.shown()
    }
}

/// What is not as it has to be.
fn wrong(case: &Case, ran: &Ran, i: usize, own: &Connection) -> Option<&'static str> {
    if own.crash.is_some() {
        return Some("the program of the client ended");
    }
    // With another length in a record the client waits for the rest of it, and can do nothing else meanwhile.
    let can_wait = case.change.is_some();
    let is_strange = |event: &Event| match event {
        Event::NoOffer | Event::Endless => true,
        Event::CannotSend | Event::NoRenewal => !can_wait,
        _ => false,
    };
    if own.ours.iter().any(is_strange) {
        return Some("the client did not do what it was asked for");
    }
    // What comes has to be what was sent, up to where it stops.
    if !own.from_server.0.starts_with(&own.from_server.1)
        || !own.from_client.0.starts_with(&own.from_client.1)
    {
        return Some("other bytes came than were sent");
    }
    if let Some(change) = case.change {
        let is_right = own.is_well() && own.is_seen(change.byte);
        return is_right.then_some("a changed byte was taken as right");
    }
    // Both ends of each handshake say the same of it.
    let completes =
        |events: &[Event]| events.iter().filter(|event| event.is_complete()).cloned().collect::<Vec<_>>();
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
    // The server sees the same of this client as of Node's own, if that one has something to say: it takes suites out that nothing else in its offer goes with, and
    // can have none left.
    let Some(reference) = ran.references.get(i) else { return Some("Node's client has no such connection") };
    let is_silent =
        |event: &Event| matches!(event, Event::Failed { why, .. } if why == "ERR_SSL_NO_CIPHERS_AVAILABLE");
    if reference.ours.iter().any(is_silent) {
        return None;
    }
    let plain = |events: &[Event]| {
        let is_seen = |event: &&Event| event.is_complete() || event.is_failed();
        events.iter().filter(is_seen).map(Event::plain).collect::<Vec<_>>()
    };
    if plain(&own.theirs[..own.first.1]) != plain(&reference.theirs) {
        return Some("the server sees something else than of Node's client");
    }
    if completes(&own.ours[..own.first.0]).iter().map(Event::plain).collect::<Vec<_>>()
        != completes(&reference.ours).iter().map(Event::plain).collect::<Vec<_>>()
    {
        return Some("the client comes to something else than Node's client");
    }
    if let Some(what) = wrong_alert(reference, own) {
        return Some(what);
    }
    if is_early(case, own) == Some(false) {
        return Some("the client may send at another time than RFC 7918 says");
    }
    if !own.ours.iter().any(Event::is_complete) || own.ours[..own.first.0].iter().any(Event::is_failed) {
        return None;
    }
    if let Some(what) = wrong_certificate(case, ran, reference, own) {
        return Some(what);
    }
    // A client that does no other handshake says so, and OpenSSL ends the connection then.
    if own.is_refused {
        let is_so = own.theirs.iter().any(Event::is_failed) && own.ours.iter().any(Event::is_failed);
        return (!is_so).then_some("a refused handshake did not end the connection");
    }
    (!own.is_well()).then_some("the connection did not go on to its end")
}

/// What the client says of an alert is what the other end knows of it: one of its own is what the server got, and one of the server what Node's client got too.
fn wrong_alert(reference: &Reference, own: &Connection) -> Option<&'static str> {
    let alert = |events: &[Event], ours: bool| {
        events.iter().find_map(|event| match event {
            Event::Failed { is_ours, alert, .. } if *is_ours == ours => *alert,
            _ => None,
        })
    };
    let first = &own.ours[..own.first.0];
    if let (Some(said), Some(came)) = (alert(first, true), alert(&own.theirs[..own.first.1], false))
        && said != came
    {
        return Some("the client says another alert than it has sent");
    }
    let (said, came) = (alert(first, false), alert(&reference.ours, false));
    (said.is_some() && said != came).then_some("the client says another alert than Node's client")
}

/// Whether the client could send before the server's Finished where RFC 7918 lets it, and nowhere else; nothing where no first handshake of TLS 1.2 has ended.
fn is_early(case: &Case, own: &Connection) -> Option<bool> {
    let first = &own.ours[..own.first.0];
    let (name, is_resumed) = first.iter().find_map(|event| match (event, event.plain()) {
        (Event::Complete { version: OLD, .. }, Event::Complete { name, is_resumed, .. }) => {
            Some((name, is_resumed))
        }
        _ => None,
    })?;
    // "only symmetric ciphers with an effective key length of 128 bits or more" (5.1), and none of RFC 5246, so an AEAD.
    let is_strong = name.contains("GCM") || name.contains("POLY1305");
    // The primes of OpenSSL are those of RFC 3526, which no client here knows as good ones (5.3).
    let is_listed = name.starts_with("ECDHE") || case.client.starts_always && !name.starts_with("DHE");
    let has_signed = case.client.own.is_some() && first.contains(&Event::Wanted);
    let may = case.client.starts_early
        && !is_resumed
        && is_strong
        && is_listed
        && (!has_signed || case.client.starts_always);
    Some(first.contains(&Event::Early) == may)
}

/// The certificate is one of the server's, and the status that comes with it is the one that Node's client got too. Without a certificate, a session goes on.
fn wrong_certificate(
    case: &Case,
    ran: &Ran,
    reference: &Reference,
    own: &Connection,
) -> Option<&'static str> {
    let is_resumed = own.ours.iter().any(|event| matches!(event, Event::Complete { is_resumed: true, .. }));
    let first = own.ours[..own.first.0].iter().find_map(|event| match event {
        Event::Certificate { chain, status } => Some((chain, status)),
        _ => None,
    });
    // Node gives its server the status at the first ClientHello, and behind a HelloRetryRequest there is none any more. OpenSSL's client sends a share always.
    let is_retried = own.ours.iter().any(|event| matches!(event, Event::Complete { version: NEW, .. }))
        && case.client.shares.is_empty();
    let expected = reference.ours.iter().filter(|_| !is_retried).find_map(|event| match event {
        Event::Status { status } => status.as_ref(),
        _ => None,
    });
    match first {
        None if is_resumed => None,
        None => Some("no certificate came"),
        Some((chain, _)) if !chain.first().is_some_and(|own| ran.certificates.contains(own)) => {
            Some("the certificate is none of the server's")
        }
        Some((_, status)) if !is_resumed && status.as_ref() != expected => {
            Some("another status came than for Node's client")
        }
        Some(_) => None,
    }
}

impl Ran {
    /// What each connection came to, for a reader.
    fn shown(&self) -> String {
        let one = |(i, own): (usize, &Connection)| {
            let mut out =
                format!("  {}. here   {}\n     there  {}", i + 1, show(&own.ours), show(&own.theirs));
            let (ours, theirs) = (&own.from_client, &own.from_server);
            let sizes = [ours.0.len(), ours.1.len(), theirs.0.len(), theirs.1.len()];
            out += &format!(
                "\n     bytes: {} of {} came there, {} of {} here",
                sizes[1], sizes[0], sizes[3], sizes[2]
            );
            if let Some(why) = &own.crash {
                out += &format!("\n     {why}");
            }
            if let Some(own) = self.references.get(i) {
                out += &format!(
                    "\n     Node's client: {}\n     its server: {}",
                    show(&own.ours),
                    show(&own.theirs)
                );
            }
            out
        };
        self.connections.iter().enumerate().map(one).collect::<Vec<_>>().join("\n")
    }

    /// How it ended, in a few words: a comparison is worth what it reaches.
    fn ended(&self, case: &Case) -> String {
        let Some(own) = self.connections.last() else { return "nothing".to_string() };
        let complete = own.ours.iter().find(|event| event.is_complete());
        let version = match complete {
            Some(Event::Complete { version, is_resumed, .. }) => {
                let version = if *version == NEW { "TLS 1.3" } else { "TLS 1.2" };
                format!("{version}{}", if *is_resumed { ", resumed" } else { "" })
            }
            _ => "no handshake".to_string(),
        };
        let failed = own.ours.iter().find_map(|event| match event {
            Event::Failed { is_ours, alert, .. } => Some(format!(
                "alert {} {}",
                alert.unwrap_or(0),
                if *is_ours == case.served.is_none() { "of the client" } else { "of the server" }
            )),
            _ => None,
        });
        let what = if case.change.is_some() { "a changed byte, " } else { "" };
        let whose = if case.served.is_some() { "served here, " } else { "" };
        format!(
            "{whose}{what}{version}, {}",
            failed.unwrap_or_else(|| if own.is_well() { "whole" } else { "it waits" }.to_string())
        )
    }
}
