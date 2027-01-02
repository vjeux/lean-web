//! A client and a server of TLS with one suite, of which at least one is the program here: for cases in which one end does what no stack does by itself, and the other end, here or in Node, is what a case is
//! about (`back`, `strange`).

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::case::{NEW, OLD};
use super::sides::LABEL;
use super::strange::Strange;
use crate::sides::{Ask, Side};

const X25519: u16 = 0x001d;
/// The schemes of the server's key, and that of the certificates here, by their numbers and by their names in OpenSSL.
const SCHEMES: [u16; 3] = [0x0804, 0x0401, 0x0403];
const NAMES: &str = "rsa_pss_rsae_sha256:rsa_pkcs1_sha256:ecdsa_secp256r1_sha256";

/// The suite, by its number and by its name in OpenSSL.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Suite {
    pub number: u16,
    pub name: String,
}

/// Who is asked: the end that a case is about, or the one that does something strange, which is always the program here.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum End {
    Strange,
    Asked,
}

/// Both ends, with what each request goes through.
pub struct Pair<'a, 'b, E> {
    suite: &'a Suite,
    ask: Ask<'b, E>,
    theirs: &'a mut Side,
    /// Whether the end that is asked is the client, and whether it is Node's.
    is_client: bool,
    is_there: bool,
    /// The profile of a client here.
    profile: &'a str,
    /// Whether the strange end has seen the end of a handshake.
    pub is_complete: bool,
    keys: Value,
}

pub fn events(said: &Value, name: &str) -> Vec<Value> {
    said["events"].as_array().into_iter().flatten().filter(|event| event["is"] == name).cloned().collect()
}

impl Suite {
    /// `002f AES128-SHA`
    pub fn read(number: &str, name: &str) -> Result<Suite> {
        let number = u16::from_str_radix(number, 16).with_context(|| format!("no digits: `{number}`"))?;
        Ok(Suite { number, name: name.to_string() })
    }

    /// Whether it is one of TLS 1.3 (RFC 9846, B.4).
    pub fn is_new(&self) -> bool {
        self.number >> 8 == 0x13
    }

    /// The versions that a client offers with it: the older one alone, or both.
    fn versions(&self) -> Vec<u16> {
        if self.is_new() { vec![NEW, OLD] } else { vec![OLD] }
    }

    /// What both ends have, here and there. Each takes the older way of the MAC in CBC mode too, where nobody asks for a profile, so that nothing but what was before stands against it.
    fn client(&self, keys: &Value, profile: Option<&str>) -> Value {
        let shares: &[u16] = if self.is_new() { &[X25519] } else { &[] };
        json!({
            "ask": "connect", "seed": "00", "versions": self.versions(), "suites": [self.number], "groups": [X25519], "shares": shares, "schemes": SCHEMES, "protocols": [],
            "name": "localhost", "takesTickets": true, "renegotiates": profile.is_none(), "keys": keys, "exports": { "label": LABEL, "size": 32 },
            "profile": profile.unwrap_or(""), "choices": if profile.is_none() { json!({ "takesMacFirst": true }) } else { json!({}) },
        })
    }

    pub fn client_there(&self) -> Value {
        json!({ "ask": "connect", "again": false, "client": {
            "versions": self.versions(), "ciphers": self.name, "groupNames": "X25519", "schemeNames": NAMES, "protocols": [], "name": "localhost",
            "takesTickets": true, "takesStatus": false, "exports": { "label": LABEL, "size": 32 },
        } })
    }

    /// What a server here has with it, and `choices` of TLS 1.2. Nobody gets a ticket.
    pub fn server(&self, keys: &Value, protocols: &[&str], choices: &Value) -> Value {
        json!({
            "ask": "serve", "seed": "01", "now": 0, "versions": [if self.is_new() { NEW } else { OLD }], "suites": [self.number], "groups": [X25519], "protocols": protocols,
            "keys": keys, "known": [], "service": { "tickets": 0 }, "choices": choices, "exports": { "label": LABEL, "size": 32 },
        })
    }

    /// A server of Node with it, which also makes the keys for one here.
    pub fn served(&self, theirs: &mut Side) -> Result<Value> {
        theirs.ask(&json!({ "ask": "serve", "own": null, "server": {
            "versions": [if self.is_new() { NEW } else { OLD }], "kinds": ["rsa"], "ciphers": self.name, "groups": "X25519", "protocols": [], "prefers": false, "hasTickets": true,
            "status": "", "fragment": 0, "certificate": "none",
        } }))
    }
}

/// What a strange server chooses of TLS 1.2.
pub fn choices_of(strange: &Strange) -> Value {
    json!({ "renegotiates": true, "takesMacFirst": true, "encryptsFirst": !strange.is_mac_first })
}

impl<'a, 'b, E: From<anyhow::Error>> Pair<'a, 'b, E> {
    /// Both ends behind their first handshake.
    pub fn new(
        suite: &'a Suite,
        ask: Ask<'b, E>,
        theirs: &'a mut Side,
        (is_client, is_there): (bool, bool),
    ) -> Result<Pair<'a, 'b, E>, E> {
        let keys = suite.served(theirs)?["keys"].clone();
        let mut own = Pair { suite, ask, theirs, is_client, is_there, profile: "", is_complete: false, keys };
        let (client, server) =
            if is_client { (End::Asked, End::Strange) } else { (End::Strange, End::Asked) };
        if server == End::Asked && is_there {
            own.say(server, json!({ "ask": "accept", "exports": { "label": LABEL, "size": 32 } }))?;
        } else {
            own.welcome(server, &json!({ "renegotiates": true, "takesMacFirst": true }))?;
        }
        let hello = if client == End::Asked && is_there {
            suite.client_there()
        } else {
            suite.client(&own.keys, None)
        };
        let first = own.say(client, hello)?;
        let seen = own.carry(server, first["out"].clone())?;
        if seen.iter().all(|said| events(said, "complete").is_empty()) {
            return Err(anyhow::anyhow!("no first handshake: {seen:?}").into());
        }
        Ok(own)
    }

    /// A strange server, and a client with a profile, or Node's, that says nothing yet.
    pub fn with(
        strange: &'a Strange,
        ask: Ask<'b, E>,
        theirs: &'a mut Side,
        profile: &'a str,
        is_there: bool,
    ) -> Result<Pair<'a, 'b, E>, E> {
        let suite = &strange.suite;
        let keys = suite.served(theirs)?["keys"].clone();
        let mut own =
            Pair { suite, ask, theirs, is_client: true, is_there, profile, is_complete: false, keys };
        own.welcome(End::Strange, &choices_of(strange))?;
        Ok(own)
    }

    /// The client's first bytes go to the server, and `first` goes in front of what comes back. What the strange end says until nothing comes any more.
    pub fn begin(&mut self, first: &str) -> Result<Vec<Value>, E> {
        let hello = if self.is_there {
            self.suite.client_there()
        } else {
            self.suite.client(&self.keys, Some(self.profile))
        };
        let hello = self.say(End::Asked, hello)?;
        let answer = self.say(End::Strange, json!({ "ask": "receive", "bytes": hello["out"] }))?;
        let mut bytes = first.to_string();
        bytes += answer["out"].as_str().unwrap_or("");
        let back = self.say(End::Asked, json!({ "ask": "receive", "bytes": bytes }))?;
        let mut seen = vec![answer];
        seen.extend(self.carry(End::Strange, back["out"].clone())?);
        Ok(seen)
    }

    fn welcome(&mut self, server: End, choices: &Value) -> Result<(), E> {
        let request = self.suite.server(&self.keys, &[], choices);
        self.say(server, request)?;
        self.say(server, json!({ "ask": "welcome", "address": "7f000001" }))?;
        Ok(())
    }

    /// What an end says to a request.
    pub fn say(&mut self, end: End, mut request: Value) -> Result<Value, E> {
        if end == End::Asked && self.is_there {
            return Ok(self.theirs.ask(&request)?);
        }
        let is_client = self.is_client == (end == End::Asked);
        request["over"] = json!(if is_client { "tls" } else { "served" });
        request["now"] = json!(1_000);
        let said = (self.ask)(&request)?;
        self.is_complete |= end == End::Strange && !events(&said, "complete").is_empty();
        Ok(said)
    }

    /// Carry bytes to an end and what it answers to the other one, until nothing comes any more, and give all that the strange end has said on the way.
    pub fn carry(&mut self, mut to: End, mut bytes: Value) -> Result<Vec<Value>, E> {
        let mut seen = Vec::new();
        while bytes != "" {
            let back = self.say(to, json!({ "ask": "receive", "bytes": bytes }))?;
            bytes = back["out"].clone();
            if to == End::Strange {
                seen.push(back);
                to = End::Asked;
            } else {
                to = End::Strange;
            }
        }
        Ok(seen)
    }
}
