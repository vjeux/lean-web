//! An end of a connection of QUIC, ours or OpenSSL's: datagrams go in and out as bytes, the time is a number of microseconds, and its application is this program.

use std::cell::RefCell;
use std::collections::BTreeMap;

use anyhow::{Context as _, Result, anyhow};
use serde_json::{Value, json};

use super::library::{Library, hex, to_bytes};
use crate::sides::{Side, show_hex, unhex};

/// The ports of the client, by its paths, and of the server.
const CLIENT: u16 = 5000;
pub const SERVER: u16 = 443;

/// How many bytes OpenSSL is given at once.
const MOST: usize = 20_000;

/// The program here died, or does nothing but ask for the time.
#[derive(Debug)]
pub struct Crash(pub String);

impl std::fmt::Display for Crash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the program here: {}", self.0)
    }
}

impl std::error::Error for Crash {}

/// What the application of an end has got from a stream.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Got {
    pub bytes: Vec<u8>,
    /// The other end has said that nothing more comes.
    pub is_ended: bool,
    /// Or it has given up, with this code.
    pub reset: Option<u64>,
    /// It wants nothing more of what goes there, with this code.
    pub stopped: Option<u64>,
}

/// How a connection ended for an end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Closed {
    /// By an error of QUIC, or by an application; and whether this end has said so, and not the other one.
    Said { code: u64, is_of_application: bool, is_ours: bool, reason: String },
    /// Nothing came for too long.
    Idle,
    /// There is no version that both speak.
    NoVersion,
    /// Some other end, which ours says by its name.
    Other(String),
}

/// What both ends have to say alike: the protocol, the suite, and whether it goes on from a session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Agreed {
    pub protocol: String,
    pub suite: u16,
    pub is_resumed: bool,
}

/// A datagram with the path that it takes, by its number.
pub type Datagram = (u64, Vec<u8>);

pub trait End {
    /// It is this time from now on, in microseconds.
    fn time(&mut self, now: u64) -> Result<()>;
    /// A datagram comes.
    fn give(&mut self, datagram: &Datagram) -> Result<()>;
    /// Let it do what it has to do now, and take its datagrams.
    fn turn(&mut self) -> Result<Vec<Datagram>>;
    /// When it wants to be asked again.
    fn deadline(&mut self) -> Result<Option<u64>>;
    fn is_connected(&self) -> bool;
    /// A new stream, or none while the other end allows no more.
    fn open(&mut self, is_uni: bool) -> Result<Option<u64>>;
    /// How many of these bytes it takes.
    fn write(&mut self, id: u64, bytes: &[u8], is_end: bool) -> Result<usize>;
    /// Give up sending on a stream, whether it does that, or the whole stream of the other end.
    fn reset(&mut self, id: u64, code: u64) -> Result<bool>;
    fn stop(&mut self, id: u64, code: u64) -> Result<()>;
    fn is_confirmed(&mut self) -> Result<bool>;
    /// Whether the handshake is confirmed, and both directions have keys of the same age.
    fn is_even(&mut self) -> Result<bool>;
    /// New keys, and a packet that asks for an answer.
    fn update(&mut self) -> Result<()>;
    fn ping(&mut self) -> Result<()>;
    fn close(&mut self, code: u64, why: &str) -> Result<()>;
    /// What the application has got so far of all streams.
    fn got(&self) -> &BTreeMap<u64, Got>;
    fn closed(&mut self) -> Result<Option<Closed>>;
    fn agreed(&mut self) -> Result<Option<Agreed>>;
    /// What it says of itself, for whoever looks at a case.
    fn about(&mut self) -> Result<Value>;
    /// Nobody needs it any more.
    fn free(&mut self) -> Result<()>;
}

// ---- ours

/// An end of the program here, `quic-connection`.
pub struct Ours<'a> {
    side: &'a RefCell<Side>,
    /// How it began, and the version with which it has to begin again.
    begins: Value,
    again: Option<u64>,
    now: u64,
    out: Vec<Datagram>,
    deadline: Option<u64>,
    is_connected: bool,
    got: BTreeMap<u64, Got>,
    closed: Option<Closed>,
}

impl<'a> Ours<'a> {
    /// An end that begins with this request.
    pub fn new(side: &'a RefCell<Side>, begins: Value, now: u64) -> Result<Ours<'a>> {
        let mut own = Ours {
            side,
            begins: begins.clone(),
            again: None,
            now,
            out: Vec::new(),
            deadline: None,
            is_connected: false,
            got: BTreeMap::new(),
            closed: None,
        };
        let said = own.ask(begins)?;
        match said["error"].as_str() {
            Some(why) => Err(anyhow!("our client does not begin: {why}")),
            None => Ok(own),
        }
    }

    /// Ask for something, and take what it gives: datagrams, events and the next time.
    fn ask(&mut self, mut request: Value) -> Result<Value> {
        request["ask"] = json!("quic-connection");
        request["now"] = json!(self.now);
        let said: Value = self.side.borrow_mut().try_ask(&request)?.map_err(Crash)?;
        if said.get("out").is_none() {
            return Ok(said);
        }
        for own in said["out"].as_array().into_iter().flatten() {
            let bytes = unhex(own["bytes"].as_str().context("a datagram has bytes")?)?;
            self.out.push((own["path"].as_u64().context("and a path")?, bytes));
        }
        for own in said["shown"].as_array().into_iter().flatten() {
            let words: Vec<&str> = own.as_array().into_iter().flatten().filter_map(Value::as_str).collect();
            eprintln!(
                "{:>10} {:<4}{}",
                self.now,
                words.first().unwrap_or(&""),
                words.get(1..).unwrap_or(&[]).join(" + ")
            );
        }
        self.deadline = said["deadline"].as_u64();
        for own in said["events"].as_array().into_iter().flatten() {
            self.take(own)?;
        }
        if let Some(version) = self.again.take() {
            let mut begins = std::mem::take(&mut self.begins);
            begins["version"] = json!(version);
            begins["isAfterNegotiation"] = json!(true);
            // Another connection, with other IDs.
            for name in ["destination", "source"] {
                let id = unhex(begins[name].as_str().context("an ID has bytes")?)?;
                begins[name] = json!(show_hex(&id.iter().map(|byte| !byte).collect::<Vec<_>>()));
            }
            return self.ask(begins);
        }
        Ok(said)
    }

    fn take(&mut self, event: &Value) -> Result<()> {
        if let [Value::String(name), rest @ ..] = event.as_array().map_or(&[][..], Vec::as_slice) {
            let number = |at: usize| rest.get(at).and_then(Value::as_u64).context("a number");
            match name.as_str() {
                "readable" => self.read(number(0)?)?,
                "reset" => self.got.entry(number(0)?).or_default().reset = Some(number(1)?),
                "stopped" => self.got.entry(number(0)?).or_default().stopped = Some(number(1)?),
                _ => {}
            }
            return Ok(());
        }
        match event["is"].as_str().context("an event has a name")? {
            "complete" => self.is_connected = true,
            "ended" if event["version"].is_u64() => self.again = event["version"].as_u64(),
            "ended" => {
                self.is_connected = false;
                self.closed = Some(match (event["code"].as_u64(), event["why"].as_str()) {
                    (Some(code), _) => Closed::Said {
                        code,
                        is_of_application: event["isApplications"] == true,
                        is_ours: event["isOurs"] == true,
                        reason: event["reason"].as_str().unwrap_or("").to_string(),
                    },
                    (None, Some("idle")) => Closed::Idle,
                    (None, Some("noVersion")) => Closed::NoVersion,
                    _ => Closed::Other(event.to_string()),
                });
            }
            _ => {}
        }
        Ok(())
    }

    fn read(&mut self, id: u64) -> Result<()> {
        let said = self.ask(json!({ "do": "read", "id": id, "most": 1 << 30 }))?;
        let bytes = unhex(said["bytes"].as_str().context("what is read are bytes")?)?;
        let own = self.got.entry(id).or_default();
        own.bytes.extend(bytes);
        own.is_ended |= said["isEnd"] == true;
        Ok(())
    }

    fn tell(&mut self, request: Value) -> Result<()> {
        self.ask(request).map(|_| ())
    }
}

impl End for Ours<'_> {
    fn time(&mut self, now: u64) -> Result<()> {
        self.now = now;
        Ok(())
    }

    fn give(&mut self, (path, bytes): &Datagram) -> Result<()> {
        // Where it comes from, which a client without an ID of its own goes by.
        let port = if self.begins["do"] == "server" { CLIENT + u16::try_from(*path)? } else { SERVER };
        let address = show_hex(&port.to_be_bytes());
        self.tell(json!({ "do": "receive", "path": path, "address": address, "bytes": show_hex(bytes) }))
    }

    fn turn(&mut self) -> Result<Vec<Datagram>> {
        let mut times = 0;
        while self.deadline.is_some_and(|own| own <= self.now) {
            self.tell(json!({ "do": "expire" }))?;
            times += 1;
            if times == 100 {
                return Err(Crash(format!("it wants to be asked again and again at {}", self.now)).into());
            }
        }
        Ok(std::mem::take(&mut self.out))
    }

    fn deadline(&mut self) -> Result<Option<u64>> {
        Ok(self.deadline)
    }

    fn is_connected(&self) -> bool {
        self.is_connected
    }

    fn open(&mut self, is_uni: bool) -> Result<Option<u64>> {
        Ok(self.ask(json!({ "do": "open", "isOneWay": is_uni }))?["id"].as_u64())
    }

    /// It takes all of them, and keeps what may not go out yet.
    fn write(&mut self, id: u64, bytes: &[u8], is_end: bool) -> Result<usize> {
        self.tell(json!({ "do": "write", "id": id, "bytes": show_hex(bytes), "isEnd": is_end }))?;
        Ok(bytes.len())
    }

    fn reset(&mut self, id: u64, code: u64) -> Result<bool> {
        self.tell(json!({ "do": "abort", "id": id, "code": code }))?;
        Ok(true)
    }

    /// Both directions, as OpenSSL does it.
    fn stop(&mut self, id: u64, code: u64) -> Result<()> {
        self.tell(json!({ "do": "abort", "id": id, "code": code }))?;
        self.tell(json!({ "do": "stop", "id": id, "code": code }))
    }

    fn is_confirmed(&mut self) -> Result<bool> {
        Ok(self.ask(json!({ "do": "about" }))?["isConfirmed"] == true)
    }

    fn is_even(&mut self) -> Result<bool> {
        let own = self.ask(json!({ "do": "about" }))?;
        Ok(own["isConfirmed"] == true && own["phases"][0] == own["phases"][1])
    }

    fn update(&mut self) -> Result<()> {
        self.tell(json!({ "do": "renew" }))
    }

    fn ping(&mut self) -> Result<()> {
        self.tell(json!({ "do": "ping" }))
    }

    fn close(&mut self, code: u64, why: &str) -> Result<()> {
        self.tell(json!({ "do": "close", "code": code, "isApplications": true, "reason": why }))
    }

    fn got(&self) -> &BTreeMap<u64, Got> {
        &self.got
    }

    fn closed(&mut self) -> Result<Option<Closed>> {
        Ok(self.closed.clone())
    }

    fn agreed(&mut self) -> Result<Option<Agreed>> {
        if !self.is_connected {
            return Ok(None);
        }
        let own = self.ask(json!({ "do": "about" }))?;
        Ok(Some(Agreed {
            protocol: own["protocol"].as_str().unwrap_or("").to_string(),
            suite: u16::try_from(own["suite"].as_u64().context("a suite has a number")?)?,
            is_resumed: own["isResumed"] == true,
        }))
    }

    fn about(&mut self) -> Result<Value> {
        self.ask(json!({ "do": "about" }))
    }

    fn free(&mut self) -> Result<()> {
        Ok(())
    }
}

// ---- theirs

/// An end of OpenSSL.
pub struct Theirs<'a> {
    library: &'a RefCell<Library>,
    pub own: Value,
    is_server: bool,
    is_connected: bool,
    /// The streams as the library knows them.
    streams: BTreeMap<u64, Value>,
    got: BTreeMap<u64, Got>,
    now: u64,
    /// When it wants its next turn, as it said at the last one, and how long it has to wait for that when it wants it at once.
    next: Option<u64>,
    wait: u64,
}

/// What an end of OpenSSL is made with. `before` is another one, whose tickets it has.
pub struct Made<'a> {
    pub is_server: bool,
    pub protocols: &'a [String],
    pub suites: &'a str,
    pub groups: &'a str,
    pub identity: Option<&'a Value>,
    pub validates: bool,
    pub before: Option<&'a Value>,
}

impl<'a> Theirs<'a> {
    pub fn new(library: &'a RefCell<Library>, made: &Made<'_>) -> Result<Theirs<'a>> {
        let named = |own: &String| [&[u8::try_from(own.len()).unwrap_or(0)], own.as_bytes()].concat();
        let protocols: Vec<u8> = made.protocols.iter().flat_map(named).collect();
        let none = || hex(&[]);
        let (certificate, key) =
            made.identity.map_or_else(|| (none(), none()), |own| (own[0].clone(), own[1].clone()));
        let with = [
            json!(i32::from(made.is_server)),
            hex(&protocols),
            json!(made.suites),
            json!(made.groups),
            certificate,
            key,
            json!(i32::from(made.validates)),
            made.before.cloned().unwrap_or(Value::Null),
        ];
        let own = library.borrow_mut().call("make", &with)?;
        Ok(Theirs {
            library,
            own,
            is_server: made.is_server,
            is_connected: false,
            streams: BTreeMap::new(),
            got: BTreeMap::new(),
            now: 0,
            next: None,
            wait: 1,
        })
    }

    fn call(&mut self, name: &str, more: &[Value]) -> Result<Value> {
        let with: Vec<Value> = [self.own.clone()].into_iter().chain(more.iter().cloned()).collect();
        self.library.borrow_mut().call(name, &with)
    }

    fn of_stream(&mut self, name: &str, id: u64, more: &[Value]) -> Result<Value> {
        let own = self.streams.get(&id).with_context(|| format!("no stream {id}"))?;
        let with: Vec<Value> = [own.clone()].into_iter().chain(more.iter().cloned()).collect();
        self.library.borrow_mut().call(name, &with)
    }

    /// Take what has come for the application on a stream.
    fn take(&mut self, id: u64, given: &Value) -> Result<()> {
        let own = self.got.entry(id).or_default();
        own.bytes.extend(to_bytes(&given[0])?);
        let states = &given[1];
        // 3 is an end that was read, and 5 a reset by the other end. Once both directions are over it knows nothing of the stream any more.
        own.is_ended |= states[0] == 3;
        own.reset = if states[0] == 5 { states[1].as_u64() } else { own.reset };
        own.stopped = if states[2] == 5 { states[3].as_u64() } else { own.stopped };
        Ok(())
    }
}

impl End for Theirs<'_> {
    fn time(&mut self, now: u64) -> Result<()> {
        if now != self.now {
            self.now = now;
            self.library.borrow_mut().call("time", &[json!(now)])?;
        }
        Ok(())
    }

    fn give(&mut self, (path, bytes): &Datagram) -> Result<()> {
        let port = if self.is_server { CLIENT + u16::try_from(*path)? } else { SERVER };
        self.call("put", &[hex(bytes), json!(port)]).map(|_| ())
    }

    fn turn(&mut self) -> Result<Vec<Datagram>> {
        let (mut ids, handles): (Vec<u64>, Vec<Value>) = self.streams.clone().into_iter().unzip();
        let said = self.call("turn", &[json!(handles)])?;
        self.is_connected = said[0] == true;
        for one in said[1].as_array().into_iter().flatten() {
            let id = one[1].as_u64().context("a stream has a number")?;
            self.streams.insert(id, one[0].clone());
            ids.push(id);
        }
        for (id, given) in ids.into_iter().zip(said[2].as_array().into_iter().flatten()) {
            self.take(id, given)?;
        }
        // It counts in nanoseconds, so that what is left can be less than one of these here. And at times it wants to be asked again at once and does nothing then: so each time it waits for twice as long.
        let next = said[4].as_u64();
        self.wait = if next.is_some_and(|own| own <= self.now) { 2 * self.wait } else { 1 };
        self.next = next.map(|own| own.max(self.now + self.wait / 2));
        said[3].as_array().into_iter().flatten().map(|own| Ok((0, to_bytes(own)?))).collect()
    }

    fn deadline(&mut self) -> Result<Option<u64>> {
        Ok(self.next)
    }

    fn is_connected(&self) -> bool {
        self.is_connected
    }

    fn open(&mut self, is_uni: bool) -> Result<Option<u64>> {
        let one = self.call("open", &[json!(i32::from(is_uni))])?;
        let Some(id) = one[1].as_u64() else { return Ok(None) };
        self.streams.insert(id, one[0].clone());
        Ok(Some(id))
    }

    fn write(&mut self, id: u64, bytes: &[u8], is_end: bool) -> Result<usize> {
        if !self.streams.contains_key(&id) {
            return Ok(bytes.len());
        }
        // It takes no more than it has room for.
        let some = &bytes[..bytes.len().min(MOST)];
        let took =
            self.of_stream("write", id, &[hex(some), json!(i32::from(is_end && some.len() == bytes.len()))])?;
        Ok(usize::try_from(took.as_u64().unwrap_or(0))?)
    }

    /// Not once the end of the stream was written: it says `SSL_R_STREAM_FINISHED` then.
    fn reset(&mut self, id: u64, code: u64) -> Result<bool> {
        Ok(self.streams.contains_key(&id) && self.of_stream("reset", id, &[json!(code)])? == 1)
    }

    /// It has no code for that: it says 0 when nobody has the stream any more.
    fn stop(&mut self, id: u64, _: u64) -> Result<()> {
        if let Some(own) = self.streams.remove(&id) {
            self.library.borrow_mut().call("drop", &[own])?;
        }
        Ok(())
    }

    fn is_confirmed(&mut self) -> Result<bool> {
        Ok(self.call("epochs", &[])?[0] == 1)
    }

    fn is_even(&mut self) -> Result<bool> {
        let own = self.call("epochs", &[])?;
        Ok(own[0] == 1 && own[1] == own[2])
    }

    fn update(&mut self) -> Result<()> {
        self.call("update", &[]).map(|_| ())
    }

    fn ping(&mut self) -> Result<()> {
        self.call("ping", &[]).map(|_| ())
    }

    fn close(&mut self, code: u64, why: &str) -> Result<()> {
        self.call("close", &[json!(code), json!(why)]).map(|_| ())
    }

    fn got(&self) -> &BTreeMap<u64, Got> {
        &self.got
    }

    fn closed(&mut self) -> Result<Option<Closed>> {
        let own = self.call("closed", &[])?;
        let Some(code) = own[0].as_i64() else { return Ok(None) };
        // All ones are its own number for that.
        if code == -1 {
            return Ok(Some(Closed::Idle));
        }
        Ok(Some(Closed::Said {
            code: u64::try_from(code)?,
            is_ours: own[2] == 1,
            is_of_application: own[3] == 0,
            reason: own[4].as_str().unwrap_or("").to_string(),
        }))
    }

    fn agreed(&mut self) -> Result<Option<Agreed>> {
        if !self.is_connected {
            return Ok(None);
        }
        let own = self.call("said", &[])?;
        let name = own[1].as_str().context("a suite has a name")?;
        Ok(Some(Agreed {
            protocol: own[0].as_str().unwrap_or("").to_string(),
            suite: super::case::SUITES.iter().find(|(_, own)| *own == name).map_or(0, |(number, _)| *number),
            is_resumed: own[3] == 1,
        }))
    }

    fn about(&mut self) -> Result<Value> {
        self.call("said", &[])
    }

    fn free(&mut self) -> Result<()> {
        for own in std::mem::take(&mut self.streams).into_values() {
            self.library.borrow_mut().call("drop", &[own])?;
        }
        self.call("free", &[]).map(|_| ())
    }
}
