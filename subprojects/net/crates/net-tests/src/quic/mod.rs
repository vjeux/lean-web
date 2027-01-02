//! Connections that nobody wrote (`case`), between an end of QUIC here and one of OpenSSL, as Node has it (spec 069 FR21). Datagrams go through this program, which loses some of them, holds
//! some back, doubles them, and changes bits in them, and the time is a number, so that each case goes the same way each time.
//!
//! Both ends have to come to the same: the suite and the protocol that both lists have first, whether a ticket was taken, every byte of every stream, and how it ended, with the same
//! code. Nothing that the network does may end a connection, and one without a suite, a group or a protocol that both have ends with the alert for that.
//!
//! With `QUIC_SHOWS=1` in the environment our end says on standard error what is in each datagram that comes and goes, for whoever looks at a `--case`.

mod case;
mod ends;
pub mod library;

use std::cell::RefCell;
use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail};
use serde_json::{Value, json};

use crate::compare::{Comparison, Options};
use crate::openssl::SCHEMES;
use crate::random::Random;
use crate::sides::{Side, show_hex};
use case::{Act, Case, Fate, Told, group_names, suite_names};
use ends::{Agreed, Closed, Crash, End, Got, Made, Ours, Theirs};
use library::Library;

/// When a connection begins, and how long nothing may move before it counts as stuck, in microseconds.
const START: u64 = 1_798_761_600_000_000;
const PATIENCE: u64 = 180_000_000;
/// How long all is quiet before somebody closes, and how long both have then.
const QUIET: u64 = 5_000_000;
const ENDING: u64 = 60_000_000;
/// As many times as anything happens in a connection at most, and at one time.
const ROUNDS: usize = 20_000;
const STILL: usize = 1_000;

/// The errors of a handshake (RFC 9001, 4.8): `handshake_failure` and `no_application_protocol`.
const NO_SUITE: u64 = 0x128;
const NO_PROTOCOL: u64 = 0x178;

/// KEY_UPDATE_ERROR (RFC 9000, 20.1).
const KEY_UPDATE: u64 = 0x0e;

/// A number of variable length (RFC 9000, 16).
fn number(own: u64) -> Vec<u8> {
    match own {
        0..=63 => vec![own as u8],
        64..=0x3fff => (own as u16 | 0x4000).to_be_bytes().to_vec(),
        0x4000..=0x3fff_ffff => (own as u32 | 0x8000_0000).to_be_bytes().to_vec(),
        _ => (own | 0xc000_0000_0000_0000).to_be_bytes().to_vec(),
    }
}

/// What our end says of itself (RFC 9000, 18.2; RFC 9221, 3; RFC 9287, 3).
fn parameters(own: &case::Ours) -> String {
    let numbers = [
        (0x01, 30_000),
        (0x03, own.most_payload),
        (0x04, own.most_data),
        (0x05, own.most_of_a_stream),
        (0x06, own.most_of_a_stream),
        (0x07, own.most_of_a_stream),
        (0x08, own.most_streams),
        (0x09, own.most_streams),
        (0x0a, own.exponent),
        (0x0b, own.most_delay),
        (0x0e, own.most_ids),
        (0x20, if own.takes_datagrams { 65_535 } else { 0 }),
    ];
    let one = |(id, value): (u64, Vec<u8>)| [number(id), number(value.len() as u64), value].concat();
    let mut all: Vec<u8> = numbers.into_iter().flat_map(|(id, value)| one((id, number(value)))).collect();
    if own.takes_any_bit {
        all.extend(one((0x2ab2, Vec::new())));
    }
    show_hex(&all)
}

/// Whether our end says what is in each datagram.
fn shows() -> bool {
    std::env::var_os("QUIC_SHOWS").is_some()
}

/// A stream in one direction, for whoever writes it.
#[derive(Clone, Debug, Default)]
struct Writing {
    bytes: Vec<u8>,
    taken: usize,
    /// Whether its end is still to be written when its bytes are.
    is_kept: bool,
    is_told: bool,
    /// The writer gave up, or the reader did, with a code.
    aborted: Option<u64>,
    stopped: bool,
}

impl Writing {
    fn is_done(&self) -> bool {
        self.is_told || self.aborted.is_some() || self.stopped
    }
}

/// What the application of an end wants.
#[derive(Default)]
struct Application {
    /// Streams that are not open yet: whether they have one direction, and what goes there.
    wanted: Vec<(bool, Writing)>,
    writes: BTreeMap<u64, Writing>,
    /// Its own streams, the newest one last.
    opened: Vec<u64>,
    answered: Vec<u64>,
}

/// What a stream came to.
#[derive(Clone, Debug)]
struct Stream {
    id: u64,
    by_client: bool,
    sent: Vec<u8>,
    got: Got,
    aborted: Option<u64>,
    is_stopped: bool,
}

/// How a connection went.
#[derive(Clone, Debug, Default)]
struct Outcome {
    /// The program here ended, or went round and round.
    crash: Option<String>,
    /// What both agreed on, the client first.
    agreed: [Option<Agreed>; 2],
    streams: Vec<Stream>,
    /// How many streams never opened.
    waiting: usize,
    closed: [Option<Closed>; 2],
    /// Whether the network did something to a datagram behind the end.
    is_rough_end: bool,
    /// Whether the end that closed it had a handshake that was not confirmed yet.
    is_unconfirmed: bool,
    /// Whether our client has found no version that both speak, in a packet that the network has changed.
    is_misled: bool,
    datagrams: [usize; 2],
    time: u64,
}

/// Both ends with what is between them.
struct World<'a> {
    case: &'a Case,
    ends: [Box<dyn End + 'a>; 2],
    applications: [Application; 2],
    /// Datagrams on their way: when they come, a number for those of one time, and to which end.
    flying: BTreeMap<(u64, usize), (usize, ends::Datagram)>,
    count: usize,
    sent: [usize; 2],
    now: u64,
    /// Whether the client comes from another port now.
    is_rebound: bool,
    /// Whether an end was given something since it had its turn.
    is_due: [bool; 2],
    rounds: usize,
    /// How many of these were at one time.
    still: usize,
    fates: usize,
    /// Whether the network has changed a Version Negotiation packet, which nothing protects.
    is_misled: bool,
    random: Random,
}

impl World<'_> {
    /// An end sends, and the network does what it does.
    fn send(&mut self, by: usize, datagrams: Vec<ends::Datagram>) {
        for (path, mut bytes) in datagrams {
            let number = self.sent[by];
            self.sent[by] += 1;
            // What goes to the old port gets lost.
            if by == 1 && self.is_rebound && path == 0 {
                continue;
            }
            let path = if by == 0 { u64::from(self.is_rebound) } else { 0 };
            let mut times = vec![0];
            for own in
                self.case.network.iter().filter(|own| own.of_client == (by == 0) && own.number == number)
            {
                self.fates += 1;
                match own.fate {
                    Fate::Lost => times.clear(),
                    Fate::Late(later) => times.iter_mut().for_each(|own| *own += later),
                    Fate::Twice(later) => times.push(later),
                    Fate::Changed(bit) => {
                        self.is_misled |= bytes.get(1..5) == Some(&[0; 4]) && bytes[0] >= 0x80;
                        let at = bit / 8 % bytes.len().max(1);
                        if let Some(own) = bytes.get_mut(at) {
                            *own ^= 1 << (bit % 8);
                        }
                    }
                }
            }
            for later in times {
                self.count += 1;
                self.flying.insert(
                    (self.now + self.case.delay + later, self.count),
                    (1 - by, (path, bytes.clone())),
                );
            }
        }
    }

    /// What the application of an end has to do now: open streams, write, and answer.
    fn act(&mut self, at: usize) -> Result<bool> {
        let (end, own) = (&mut self.ends[at], &mut self.applications[at]);
        end.time(self.now)?;
        if !end.is_connected() {
            return Ok(false);
        }
        let mut has_acted = false;
        for (is_uni, writing) in std::mem::take(&mut own.wanted) {
            match end.open(is_uni)? {
                Some(id) => {
                    own.writes.insert(id, writing);
                    own.opened.push(id);
                    has_acted = true;
                }
                None => own.wanted.push((is_uni, writing)),
            }
        }
        // A question is answered with as many other bytes, and one that was given up with none.
        for (id, size) in questions(end.got(), at, &own.answered) {
            own.answered.push(id);
            let bytes = self.random.bytes(size);
            own.writes.entry(id).or_insert(Writing { bytes, ..Writing::default() });
        }
        let stopped: Vec<u64> =
            end.got().iter().filter(|(_, got)| got.stopped.is_some()).map(|(id, _)| *id).collect();
        for (id, writing) in &mut own.writes {
            writing.stopped |= stopped.contains(id);
            if writing.is_done() {
                continue;
            }
            let left = &writing.bytes[writing.taken..];
            if left.is_empty() && writing.is_kept {
                continue;
            }
            let took = end.write(*id, left, !writing.is_kept)?;
            writing.taken += took;
            writing.is_told = !writing.is_kept && writing.taken == writing.bytes.len();
            has_acted |= took > 0 || writing.is_told;
        }
        Ok(has_acted)
    }

    /// Both do what they have to do at this time, until neither has anything.
    fn settle(&mut self) -> Result<()> {
        for at in [0, 1, 0, 1] {
            let is_late = self.ends[at].deadline()?.is_some_and(|own| own <= self.now);
            if self.act(at)? || is_late || self.is_due[at] {
                self.is_due[at] = false;
                let datagrams = self.ends[at].turn()?;
                self.send(at, datagrams);
                // What was read can be worth an answer.
                if self.act(at)? {
                    let datagrams = self.ends[at].turn()?;
                    self.send(at, datagrams);
                }
            }
        }
        Ok(())
    }

    /// The next thing that happens, until a time. `false` when nothing does before that.
    fn round(&mut self, until: u64) -> Result<bool> {
        self.rounds += 1;
        if self.rounds > ROUNDS {
            bail!("{ROUNDS} things have happened at {}, and it goes on, in {}", self.now, json!(self.case));
        }
        self.settle()?;

        let mut times: Vec<u64> = self.flying.keys().next().map(|(time, _)| *time).into_iter().collect();
        for end in &mut self.ends {
            times.extend(end.deadline()?);
        }
        let Some(next) = times.into_iter().min().filter(|own| *own <= until) else {
            self.now = self.now.max(until);
            return Ok(false);
        };
        self.still = if next > self.now { 0 } else { self.still + 1 };
        if self.still > STILL {
            let deadlines = [self.ends[0].deadline()?, self.ends[1].deadline()?];
            bail!(
                "time stands still at {}, and the ends want to be asked at {deadlines:?}, in {}",
                self.now,
                json!(self.case)
            );
        }
        self.now = self.now.max(next);
        while let Some(first) = self.flying.first_entry().filter(|own| own.key().0 <= self.now) {
            let (to, datagram) = first.remove();
            self.ends[to].time(self.now)?;
            self.ends[to].give(&datagram)?;
            self.is_due[to] = true;
        }
        Ok(true)
    }

    fn run_until(&mut self, until: u64) -> Result<()> {
        while self.round(until)? {}
        Ok(())
    }

    /// Whether both are connected, and everything that was written has come that can come.
    fn is_settled(&self) -> bool {
        let is_read = |at: usize| {
            let is_shut = at != self.case.at() && self.case.is_shut();
            let own = &self.applications[at];
            questions(self.ends[at].got(), at, &own.answered).is_empty()
                && own.writes.iter().all(|(id, own)| {
                    own.stopped
                        || is_shut && !own.bytes.is_empty() && own.aborted.is_none()
                        || (own.is_told || own.aborted.is_some())
                            && self.ends[1 - at]
                                .got()
                                .get(id)
                                .is_some_and(|got| got.is_ended || got.reset.is_some())
                })
        };
        self.ends.iter().all(|own| own.is_connected())
            && (self.applications[1 - self.case.at()].wanted.is_empty() || !self.case.opens())
            && self.applications[self.case.at()].wanted.is_empty()
            && is_read(0)
            && is_read(1)
    }

    fn is_closed(&mut self) -> Result<bool> {
        Ok(self.ends[0].closed()?.is_some() && self.ends[1].closed()?.is_some())
    }

    fn step(&mut self, step: &case::Step) -> Result<()> {
        let at = usize::from(!step.by_client);
        let start = self.now;
        self.run_until(start + step.after)?;
        while !self.ends[at].is_connected()
            && self.ends[at].closed()?.is_none()
            && self.round(start + PATIENCE)?
        {}
        if !self.ends[at].is_connected() {
            return Ok(());
        }
        match step.act {
            Act::Update => return self.update(at),
            Act::Ping => return self.ping(at),
            _ => {}
        }
        let end = &mut self.ends[at];
        end.time(self.now)?;
        match step.act {
            Act::Ask(size) | Act::Tell(size) | Act::Begin(size) => {
                let (bytes, is_kept) = (self.random.bytes(size), matches!(step.act, Act::Begin(_)));
                let writing = Writing { bytes, is_kept, ..Writing::default() };
                self.applications[at].wanted.push((matches!(step.act, Act::Tell(_)), writing));
            }
            Act::Abort(code) => {
                let own = &mut self.applications[at];
                if let Some(id) = own.opened.last()
                    && end.reset(*id, code)?
                    && let Some(own) = own.writes.get_mut(id)
                {
                    own.aborted = own.aborted.or(Some(code));
                }
            }
            Act::Stop(code) => {
                let is_theirs = |id: &u64| usize::try_from(id & 1).is_ok_and(|own| own != at);
                if let Some(id) = end.got().keys().rfind(|id| is_theirs(id)).copied() {
                    end.stop(id, code)?;
                    for own in &mut self.applications {
                        own.answered.push(id);
                        // OpenSSL gives up both directions then.
                        own.writes.entry(id).or_default().stopped = true;
                    }
                }
            }
            Act::Update | Act::Ping => {}
        }
        self.is_due[at] = true;
        Ok(())
    }

    /// New keys, once both have confirmed the handshake and nobody is changing any. Asked before that, OpenSSL changes its keys again before the other end knows the first ones, where the text
    /// has that it "MUST NOT initiate a subsequent key update unless it has received an acknowledgment for a packet that was sent protected with keys from the current key phase" (RFC 9001, 6.1);
    /// and its client takes new keys of a server for an error as long as the HANDSHAKE_DONE frame hasn't come. The first PING is for that acknowledgment.
    fn update(&mut self, at: usize) -> Result<()> {
        let until = self.now + PATIENCE;
        self.ping(at)?;
        loop {
            self.run_until(self.now + QUIET)?;
            if self.now > until || self.is_closed()? {
                return Ok(());
            }
            if self.ends[0].is_even()? && self.ends[1].is_even()? {
                break;
            }
        }
        self.ends[at].time(self.now)?;
        self.ends[at].update()?;
        self.ping(at)
    }

    fn ping(&mut self, at: usize) -> Result<()> {
        self.ends[at].time(self.now)?;
        self.ends[at].ping()?;
        self.is_due[at] = true;
        Ok(())
    }

    /// The whole connection: all steps, then quiet, then the end.
    fn run(&mut self) -> Result<Outcome> {
        let mut out = Outcome::default();
        let case = self.case;
        let goes = (|| -> Result<()> {
            self.is_due = [true, true];
            for (i, step) in case.steps.iter().enumerate() {
                if case.rebinds.is_some_and(|own| own % case.steps.len() == i) {
                    let until = self.now + PATIENCE;
                    while !self.ends.iter().all(|own| own.is_connected())
                        && !self.is_closed()?
                        && self.round(until)?
                    {}
                    self.run_until(self.now + QUIET)?;
                    // Nobody knows of the other port before something comes from there.
                    self.is_rebound = true;
                    self.ping(0)?;
                    self.run_until(self.now + QUIET)?;
                }
                self.step(step)?;
            }
            for own in &mut self.applications {
                own.wanted
                    .iter_mut()
                    .map(|(_, own)| own)
                    .chain(own.writes.values_mut())
                    .for_each(|own| own.is_kept = false);
            }
            let until = self.now + PATIENCE;
            // A stream can open late.
            loop {
                while !self.is_settled() && !self.is_closed()? && self.round(until)? {}
                self.run_until(self.now + QUIET)?;
                if self.is_settled() || self.is_closed()? || self.now > until {
                    break;
                }
            }
            out.agreed = [self.ends[0].agreed()?, self.ends[1].agreed()?];
            if shows() {
                eprintln!("{:>10} about: {}", self.now, self.ends[case.at()].about()?);
            }
            let before = self.fates;
            if let Some((by_client, code)) = case.closes
                && self.ends.iter().all(|own| own.is_connected())
            {
                let at = usize::from(!by_client);
                self.ends[at].time(self.now)?;
                out.is_unconfirmed = !self.ends[at].is_confirmed()?;
                self.ends[at].close(code, "that is all")?;
                self.is_due[at] = true;
            }
            let until = self.now + ENDING;
            while !self.is_closed()? && self.round(until)? {}
            out.is_rough_end = self.fates != before;
            out.closed = [self.ends[0].closed()?, self.ends[1].closed()?];
            out.is_misled = self.is_misled && matches!(out.closed[0], Some(Closed::NoVersion));
            Ok(())
        })();
        if let Err(why) = goes {
            out.crash = Some(why.downcast::<Crash>()?.0);
        }
        for at in [0, 1] {
            let other = self.ends[1 - at].got();
            out.waiting += self.applications[at].wanted.len();
            out.streams.extend(self.applications[at].writes.iter().map(|(id, own)| Stream {
                id: *id,
                by_client: at == 0,
                sent: own.bytes.clone(),
                got: other.get(id).cloned().unwrap_or_default(),
                aborted: own.aborted,
                is_stopped: own.stopped,
            }));
        }
        (out.datagrams, out.time) = (self.sent, self.now - START);
        Ok(out)
    }
}

/// The streams of both directions at whose end the end `at` owes an answer, with the size of that: a question is answered with as many other bytes, and one that was given up with none.
fn questions(got: &BTreeMap<u64, Got>, at: usize, answered: &[u64]) -> Vec<(u64, usize)> {
    let is_question = |id: &u64| id & 2 == 0 && usize::try_from(id & 1).is_ok_and(|own| own != at);
    let over = got.iter().filter(|(id, got)| is_question(id) && (got.is_ended || got.reset.is_some()));
    over.map(|(id, got)| (*id, if got.is_ended { got.bytes.len() } else { 0 }))
        .filter(|(id, _)| !answered.contains(id))
        .collect()
}

/// What both ends have to come to: the suite and the protocol, or an error. Where two things are missing no text says which one is to be told.
fn expected(case: &Case) -> Result<(u16, String), Vec<u64>> {
    let (client, server) = (&case.client, &case.server);
    let suite = client.suites.iter().find(|own| server.suites.contains(own));
    let has_group = client.groups.iter().any(|own| server.groups.contains(own));
    let protocol = server.protocols.iter().find(|own| client.protocols.contains(own));
    match (suite, protocol) {
        (Some(suite), Some(protocol)) if has_group => Ok((*suite, protocol.clone())),
        _ => {
            let missing = [(suite.is_none() || !has_group, NO_SUITE), (protocol.is_none(), NO_PROTOCOL)];
            Err(missing.into_iter().filter(|(is, _)| *is).map(|(_, code)| code).collect())
        }
    }
}

/// What is not as it has to be in the connection with this number.
fn wrong(case: &Case, own: &Outcome, number: usize) -> Option<&'static str> {
    if own.crash.is_some() {
        return Some("the program here ended");
    }
    if own.is_misled {
        return None;
    }
    let (suite, protocol) = match expected(case) {
        Ok(both) => both,
        Err(codes) => {
            let is_right = |at: usize| matches!(&own.closed[at], Some(Closed::Said { code, is_of_application: false, is_ours, .. }) if codes.contains(code) && *is_ours == (at == 1));
            // OpenSSL's server acknowledges the first packet and says nothing of its refusal, where errors "MUST be signaled using a CONNECTION_CLOSE frame" (see RFC 9000, 11.1). And what is said can get lost.
            let is_silent = !case.is_served || !case.network.is_empty();
            let hears = is_right(0) || is_silent && own.closed[0] == Some(Closed::Idle);
            return (!hears || !is_right(1)).then_some("a handshake without a choice ends in another way");
        }
    };
    if gives_up(case, own) {
        return None;
    }
    // A ticket can get lost, and then both begin anew.
    let has_ticket = case.network.is_empty() || own.agreed[0].as_ref().is_some_and(|own| own.is_resumed);
    let agreed = Agreed { protocol, suite, is_resumed: number > 0 && has_ticket };
    if own.agreed.iter().any(|own| own.as_ref() != Some(&agreed)) {
        return Some("the two ends agreed on something else");
    }
    for stream in &own.streams {
        if !stream.sent.starts_with(&stream.got.bytes) {
            return Some("other bytes came than were sent");
        }
        let is_whole = stream.got.is_ended && stream.got.bytes == stream.sent;
        match stream.aborted {
            _ if is_whole || stream.is_stopped => {}
            Some(code) if stream.got.reset == Some(code) => {}
            Some(_) if is_forgotten(case, stream) => {}
            Some(_) => return Some("a stream was given up, and the other end knows nothing of that"),
            // Our limits can be so low that nothing may ever come, or nothing behind a stream whose bytes count as long as nobody tells us of its end.
            None if stream.by_client == case.is_served
                && !stream.sent.is_empty()
                && (case.is_shut() || own.streams.iter().any(|own| is_forgotten(case, own))) => {}
            None => return Some("not everything came that was sent"),
        }
    }
    if own.waiting > 0 && case.opens() && !own.streams.iter().any(|own| is_forgotten(case, own)) {
        return Some("a stream never opened");
    }
    let Some((by_client, code)) = case.closes else {
        return own.closed.iter().any(Option::is_some).then_some("the connection ended by itself");
    };
    let closed = |is_ours| {
        Some(Closed::Said { code, is_of_application: true, is_ours, reason: "that is all".to_string() })
    };
    let hears = own.closed[usize::from(by_client)].clone();
    if own.closed[usize::from(!by_client)] != closed(true) {
        return Some("the end that closed it says something else of that");
    }
    // A server that got no answer from a new port goes back to the old one, and nobody is there.
    let is_rough = own.is_rough_end || case.rebinds.is_some() && !case.network.is_empty();
    // Before HANDSHAKE_DONE has come, OpenSSL's client says its end in a Handshake packet alone, for which our server has no keys any more, where "an endpoint SHOULD send a CONNECTION_CLOSE frame in both Handshake and 1-RTT packets" (see RFC 9000, 10.2.3).
    let is_early = own.is_unconfirmed && case.is_served && by_client;
    (hears != closed(false) && !((is_rough || is_early) && matches!(hears, None | Some(Closed::Idle))))
        .then_some("the other end hears something else of the end")
}

/// OpenSSL ends a connection with KEY_UPDATE_ERROR when keys change for the second time and it has not yet sent an acknowledgment for the packet that began the first change, also when the second change is its own
/// and we only follow. And its ACK frames have three ranges at most, whatever came before the last two gaps, so that it may never send that acknowledgment: each number that we leave out and each packet that
/// is lost makes a gap.
fn gives_up(case: &Case, own: &Outcome) -> bool {
    let theirs = &own.closed[1 - case.at()];
    let is_that = matches!(
        theirs,
        Some(Closed::Said { code: KEY_UPDATE, is_of_application: false, is_ours: true, .. })
    );
    let has_gaps = (1..256).contains(&case.ours.skips_one_in) || !case.network.is_empty();
    let changes = case.steps.iter().filter(|own| matches!(own.act, Act::Update)).count();
    is_that && has_gaps && changes > 1
}

/// A RESET_STREAM frame that was lost, and that OpenSSL never sends again, where it "is sent until acknowledged or until all stream data is acknowledged by the peer" (see RFC 9000, 13.3).
fn is_forgotten(case: &Case, stream: &Stream) -> bool {
    let has_reset = stream.aborted.is_some() || stream.is_stopped;
    stream.by_client == case.is_served
        && !case.network.is_empty()
        && has_reset
        && !stream.got.is_ended
        && stream.got.reset.is_none()
}

pub struct Quic {
    ours: RefCell<Side>,
    library: RefCell<Library>,
    identities: BTreeMap<String, Value>,
}

/// A case, and how its connections went.
pub struct Judged {
    case: Case,
    outcomes: Vec<Outcome>,
}

impl Quic {
    /// What our end is told of both roles.
    fn told(case: &Case, own: &Told, identity: &Value, random: &mut Random, number: usize) -> Value {
        let ours = &case.ours;
        json!({
            "seed": show_hex(&random.bytes(32)), "versions": [0x0304], "suites": own.suites, "groups": own.groups, "protocols": own.protocols, "keys": [identity[2]],
            "parameters": parameters(ours), "speaks": ours.versions, "again": number > 0, "shows": shows(),
            "choices": {
                "every": ours.every, "skipsOneIn": ours.skips_one_in, "mostDatagram": ours.most_datagram, "spins": ours.spins, "hurries": ours.hurries, "most": ours.most_ids,
            },
        })
    }

    fn client<'a>(
        &'a self,
        case: &Case,
        identity: &Value,
        random: &mut Random,
        number: usize,
    ) -> Result<Ours<'a>> {
        let mut told = Self::told(case, &case.client, identity, random, number);
        let schemes: Vec<u16> = SCHEMES.iter().map(|(number, _)| *number).collect();
        let source = random.pick(&[8, 8, 4, 20, 0]);
        for (name, value) in [
            ("do", json!("client")),
            ("shares", json!([case.client.groups[0]])),
            ("schemes", json!(schemes)),
            ("name", json!("localhost")),
            ("exports", json!({ "label": "", "size": 0 })),
            ("destination", json!(show_hex(&random.bytes(8)))),
            ("source", json!(show_hex(&random.bytes(source)))),
            ("version", json!(case.ours.versions[0])),
            ("address", json!(show_hex(&ends::SERVER.to_be_bytes()))),
            ("early", json!(number > 0)),
        ] {
            told[name] = value;
        }
        Ours::new(&self.ours, told, START)
    }

    fn server<'a>(
        &'a self,
        case: &Case,
        identity: &Value,
        random: &mut Random,
        number: usize,
    ) -> Result<Ours<'a>> {
        let mut told = Self::told(case, &case.server, identity, random, number);
        told["do"] = json!("server");
        let source = random.pick(&[8, 8, 4, 20]);
        told["source"] = json!(show_hex(&random.bytes(source)));
        told["retries"] = json!(case.retries);
        // As OpenSSL's server, which takes the order of its client.
        told["service"] = json!({ "prefersOwn": false });
        Ours::new(&self.ours, told, START)
    }

    /// All connections of a case.
    fn outcomes(&mut self, case: &Case) -> Result<Vec<Outcome>> {
        if !self.identities.contains_key(&case.kind) {
            let own = self.library.borrow_mut().call("certificate", &[json!(case.kind)])?;
            self.identities.insert(case.kind.clone(), own);
        }
        let identity = &self.identities[&case.kind];
        let mut random = Random(case.seed);
        let mut outcomes = Vec::new();
        // OpenSSL's end of the connection before has the tickets for the next one.
        let mut before: Option<(Value, [Box<dyn End + '_>; 2])> = None;
        for number in 0..case.connections {
            self.library.borrow_mut().call("start", &[json!(random.next() >> 12), json!(START)])?;
            let told = if case.is_served { &case.client } else { &case.server };
            let made = Made {
                is_server: !case.is_served,
                protocols: &told.protocols,
                suites: &suite_names(&told.suites),
                groups: &group_names(&told.groups),
                identity: (!case.is_served).then_some(identity),
                validates: case.retries,
                before: before.as_ref().map(|(own, _)| own),
            };
            let theirs = Theirs::new(&self.library, &made)?;
            let handle = theirs.own.clone();
            free(before.take())?;
            let ours = if case.is_served {
                self.server(case, identity, &mut random, number)?
            } else {
                self.client(case, identity, &mut random, number)?
            };

            let ends: [Box<dyn End + '_>; 2] = if case.is_served {
                [Box::new(theirs), Box::new(ours)]
            } else {
                [Box::new(ours), Box::new(theirs)]
            };
            let mut world = World {
                case,
                ends,
                applications: Default::default(),
                flying: BTreeMap::new(),
                count: 0,
                sent: [0, 0],
                now: START,
                is_rebound: false,
                is_due: [false, false],
                rounds: 0,
                still: 0,
                is_misled: false,
                fates: 0,
                random: Random(random.next()),
            };
            let outcome = world.run()?;
            before = Some((handle, world.ends));
            let is_over = outcome.crash.is_some() || outcome.is_misled || expected(case).is_err();
            outcomes.push(outcome);
            if is_over {
                break;
            }
        }
        free(before)?;
        Ok(outcomes)
    }
}

/// Give back what OpenSSL has for an end.
fn free(own: Option<(Value, [Box<dyn End + '_>; 2])>) -> Result<()> {
    own.into_iter().flat_map(|(_, ends)| ends).try_for_each(|mut end| end.free())
}

impl Comparison for Quic {
    type Case = Case;
    type Ran = Judged;

    fn new(options: &Options) -> Result<Quic> {
        let source = options.source.as_deref().context("no --input node-source=<directory>")?;
        Ok(Quic {
            ours: RefCell::new(Side::ours(&options.runner)),
            library: RefCell::new(Library::new(&options.node, source)?),
            identities: BTreeMap::new(),
        })
    }

    fn versions(&mut self) -> Result<String> {
        let own = self.library.borrow_mut().call("versions", &[])?;
        Ok(format!("Node {} and the QUIC of its OpenSSL {}", own["node"], own["openssl"]))
    }

    fn random(random: &mut Random) -> Case {
        Case::random(random)
    }

    fn smaller(case: &Case) -> Vec<Case> {
        case.smaller()
    }

    fn run(&mut self, case: &Case) -> Result<Option<Judged>> {
        Ok(Some(Judged { case: case.clone(), outcomes: self.outcomes(case)? }))
    }
}

impl crate::compare::Ran for Judged {
    fn wrong(&self) -> Option<String> {
        self.outcomes.iter().enumerate().find_map(|(i, own)| wrong(&self.case, own, i)).map(str::to_string)
    }

    fn ended(&self) -> String {
        let whose = if self.case.is_served { "served here" } else { "our client" };
        let network = if self.case.network.is_empty() { "" } else { ", over a rough network" };
        let how = match expected(&self.case) {
            Err(codes) => {
                let codes: Vec<String> = codes.iter().map(|code| format!("{code:#x}")).collect();
                format!("refused with {}", codes.join(" or "))
            }
            Ok(_) if self.outcomes.iter().any(|own| gives_up(&self.case, own)) => {
                "ended by OpenSSL for new keys".to_string()
            }
            Ok(_) => format!("{} whole", self.outcomes.len()),
        };
        format!("{whose}{network}, {how}")
    }

    fn shown(&self) -> String {
        let one = |own: &Outcome| {
            let streams: Vec<String> = own
                .streams
                .iter()
                .map(|own| {
                    let end = match (own.got.is_ended, own.got.reset) {
                        (true, _) => " and its end".to_string(),
                        (_, Some(code)) => format!(" and a reset with {code}"),
                        _ => String::new(),
                    };
                    let whose = if own.by_client { "client" } else { "server" };
                    format!(
                        "stream {} of the {whose}: {} of {} bytes{end}",
                        own.id,
                        own.got.bytes.len(),
                        own.sent.len()
                    )
                })
                .collect();
            format!(
                "  agreed: {:?}\n  {}, {} streams that never opened\n  closed: {:?}\n  {:?} datagrams in {} ms{}",
                own.agreed,
                if streams.is_empty() { "no streams".to_string() } else { streams.join("; ") },
                own.waiting,
                own.closed,
                own.datagrams,
                own.time / 1000,
                own.crash.as_ref().map_or(String::new(), |why| format!("\n  {why}"))
            )
        };
        self.outcomes.iter().map(one).collect::<Vec<_>>().join("\n")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case() -> Case {
        let mut random = Random(1);
        let mut own = Case::random(&mut random);
        let told = Told { suites: vec![0x1301], groups: vec![29], protocols: vec!["h3".to_string()] };
        (own.client, own.server, own.closes) = (told.clone(), told, Some((true, 7)));
        (own.ours.most_data, own.ours.most_of_a_stream, own.ours.most_streams) = (100, 100, 1);
        (own.is_served, own.network) = (false, Vec::new());
        own
    }

    fn outcome() -> Outcome {
        let agreed = Some(Agreed { protocol: "h3".to_string(), suite: 0x1301, is_resumed: false });
        let closed = |is_ours| {
            Some(Closed::Said {
                code: 7,
                is_of_application: true,
                is_ours,
                reason: "that is all".to_string(),
            })
        };
        Outcome {
            agreed: [agreed.clone(), agreed],
            streams: vec![Stream {
                id: 0,
                by_client: true,
                sent: vec![1, 2],
                got: Got { bytes: vec![1, 2], is_ended: true, ..Got::default() },
                aborted: None,
                is_stopped: false,
            }],
            closed: [closed(true), closed(false)],
            ..Outcome::default()
        }
    }

    /// spec 069 FR21, spec 004 FR6: a connection in which something is not as it has to be is found, whichever part of it that is.
    #[test]
    fn wrong_connections_of_quic_are_refused() {
        let (case, right) = (case(), outcome());
        assert_eq!(wrong(&case, &right, 0), None);
        let with = |change: &dyn Fn(&mut Outcome)| {
            let mut own = right.clone();
            change(&mut own);
            wrong(&case, &own, 0)
        };
        assert!(with(&|own| own.crash = Some(String::new())).is_some());
        assert!(with(&|own| own.agreed[1] = None).is_some());
        assert!(with(&|own| own.agreed[0].as_mut().unwrap().suite = 0x1302).is_some());
        assert!(with(&|own| own.agreed[0].as_mut().unwrap().is_resumed = true).is_some());
        assert!(wrong(&case, &right, 1).is_some());
        let keys = |is_ours| {
            Some(Closed::Said { code: KEY_UPDATE, is_of_application: false, is_ours, reason: String::new() })
        };
        assert!(with(&|own| own.closed = [keys(false), keys(true)]).is_some());
        let update = case::Step { by_client: true, after: 0, act: Act::Update };
        let mut gaps = Case { steps: vec![update, update], ..case.clone() };
        gaps.ours.skips_one_in = 3;
        assert!(wrong(&gaps, &Outcome { closed: [keys(false), keys(true)], ..right.clone() }, 0).is_none());
        assert!(wrong(&gaps, &Outcome { closed: [keys(true), keys(false)], ..right.clone() }, 0).is_some());
        assert!(with(&|own| own.streams[0].got.bytes = vec![1, 3]).is_some());
        assert!(with(&|own| own.streams[0].got.bytes = vec![1]).is_some());
        assert!(with(&|own| own.streams[0].got.is_ended = false).is_some());
        assert!(with(&|own| own.streams[0].got = Got { reset: Some(8), ..Got::default() }).is_some());
        assert!(
            with(&|own| {
                own.streams[0].aborted = Some(8);
                own.streams[0].got = Got { reset: Some(8), ..Got::default() };
            })
            .is_none()
        );
        // A stream of OpenSSL's that was given up, of which we hear nothing, and the next one, which may not send then.
        let (mut given_up, mut next) = (right.streams[0].clone(), right.streams[0].clone());
        (given_up.by_client, given_up.aborted, given_up.got) = (false, Some(8), Got::default());
        (next.by_client, next.got) = (false, Got::default());
        let both = Outcome { streams: vec![given_up, next.clone()], ..right.clone() };
        let rough = vec![case::Happens { of_client: false, number: 1, fate: Fate::Lost }];
        let rough = Case { network: rough, ..case.clone() };
        assert!(wrong(&case, &both, 0).is_some() && wrong(&rough, &both, 0).is_none());
        assert!(wrong(&rough, &Outcome { streams: vec![next], ..right.clone() }, 0).is_some());
        assert!(with(&|own| own.waiting = 1).is_some());
        assert!(with(&|own| own.closed[1] = Some(Closed::Idle)).is_some());
        assert!(with(&|own| (own.closed[1], own.is_rough_end) = (Some(Closed::Idle), true)).is_none());
        // Only OpenSSL's client may be heard by nobody, and only before its handshake is confirmed.
        let early = Outcome {
            closed: [right.closed[0].clone(), Some(Closed::Idle)],
            is_unconfirmed: true,
            ..right.clone()
        };
        let served = Case { is_served: true, ..case.clone() };
        assert!(wrong(&served, &early, 0).is_none() && wrong(&case, &early, 0).is_some());
        assert!(wrong(&served, &Outcome { is_unconfirmed: false, ..early }, 0).is_some());
        assert!(with(&|own| own.closed[0] = None).is_some());
        let quiet = Case { closes: None, ..case.clone() };
        assert!(wrong(&quiet, &right, 0).is_some());
        assert!(wrong(&quiet, &Outcome { closed: [None, None], ..right.clone() }, 0).is_none());
        let mut other = case.clone();
        other.server.protocols = vec!["other".to_string()];
        assert!(wrong(&other, &right, 0).is_some());
        let said = |is_ours| {
            Some(Closed::Said { code: 0x178, is_of_application: false, is_ours, reason: String::new() })
        };
        assert!(wrong(&other, &Outcome { closed: [said(false), said(true)], ..right.clone() }, 0).is_none());
        assert!(wrong(&other, &Outcome { closed: [said(true), said(true)], ..right.clone() }, 0).is_some());
        // Only OpenSSL's server may keep silent, or a network may.
        let silent = Outcome { closed: [Some(Closed::Idle), said(true)], ..right };
        assert!(wrong(&other, &silent, 0).is_none());
        let served = Case { is_served: true, ..other };
        assert!(wrong(&served, &silent, 0).is_some());
        let lost = vec![case::Happens { of_client: false, number: 1, fate: Fate::Lost }];
        assert!(wrong(&Case { network: lost, ..served }, &silent, 0).is_none());
    }

    /// spec 069 FR21: at most three things happen to the first datagrams that make a handshake last twice as long, one that is late among them, for behind 30 seconds both ends are idle.
    #[test]
    fn networks_through_which_a_handshake_comes() {
        let mut random = Random(7);
        for _ in 0..10_000 {
            let case = Case::random(&mut random);
            let is_slow = |fate| matches!(fate, Fate::Lost | Fate::Changed(_) | Fate::Late(1_500_000));
            let slow = case.network.iter().filter(|own| own.number < 10 && is_slow(own.fate)).count();
            assert!(slow <= 3, "{:?}", case.network);
        }
    }

    /// spec 069 FR21: numbers of variable length as RFC 9000, A.1 has them.
    #[test]
    fn numbers_of_variable_length() {
        let all = [37, 15_293, 494_878_333, 151_288_809_941_952_652].map(|own| show_hex(&number(own)));
        assert_eq!(all, ["25", "7bbd", "9d7f3e7d", "c2197c5eff14e88c"]);
    }
}
