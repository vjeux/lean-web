//! A second handshake on a connection of TLS 1.2, in which one end goes back to the older way of the MAC in CBC mode (RFC 7366, 3.1). No stack does that by itself, so the end that goes back is always
//! the program here, which is told to, and the other end is what a case is about: a client and a server, here or in Node.

use anyhow::{Context as _, Result, bail};
use serde_json::{Value, json};

use super::case::OLD;
use super::sides::LABEL;
use crate::sides::{Ask, Side};

/// `back 002f AES128-SHA`: the suite, by its number and by its name in OpenSSL.
pub struct Back {
    suite: u16,
    name: String,
}

const X25519: u16 = 0x001d;
/// The schemes of the server's key, and that of the certificates here, by their numbers and by their names in OpenSSL.
const SCHEMES: [u16; 3] = [0x0804, 0x0401, 0x0403];
const NAMES: &str = "rsa_pss_rsae_sha256:rsa_pkcs1_sha256:ecdsa_secp256r1_sha256";

/// Who is asked: the end that goes back, or the other one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    Near,
    Far,
}

/// Which end a program is, by the word of `over` in `lean-web-net`.
fn word(is_client: bool) -> &'static str {
    if is_client { "tls" } else { "served" }
}

fn events(said: &Value, name: &str) -> Vec<Value> {
    said["events"].as_array().into_iter().flatten().filter(|event| event["is"] == name).cloned().collect()
}

impl Back {
    pub fn read(words: &[String]) -> Result<Back> {
        let [_, suite, name] = words else { bail!("`back` has the number of a suite and its name") };
        let suite = u16::from_str_radix(suite, 16).with_context(|| format!("no digits: `{suite}`"))?;
        Ok(Back { suite, name: name.clone() })
    }

    /// What both ends have, here and there. Each takes the older way too, so that nothing but what was before stands against it.
    fn client(&self, keys: &Value) -> Value {
        json!({
            "ask": "connect", "seed": "00", "versions": [OLD], "suites": [self.suite], "groups": [X25519], "shares": [], "schemes": SCHEMES, "protocols": [],
            "name": "localhost", "takesTickets": true, "renegotiates": true, "choices": { "takesMacFirst": true }, "keys": keys, "exports": { "label": LABEL, "size": 32 },
        })
    }

    fn client_there(&self) -> Value {
        json!({ "ask": "connect", "again": false, "client": {
            "versions": [OLD], "ciphers": self.name, "groupNames": "X25519", "schemeNames": NAMES, "protocols": [], "name": "localhost",
            "takesTickets": true, "takesStatus": false, "exports": { "label": LABEL, "size": 32 },
        } })
    }

    fn server(&self, keys: &Value) -> Value {
        json!({
            "ask": "serve", "seed": "01", "now": 0, "versions": [OLD], "suites": [self.suite], "groups": [X25519], "protocols": [], "keys": keys, "known": [],
            "choices": { "renegotiates": true, "takesMacFirst": true }, "exports": { "label": LABEL, "size": 32 },
        })
    }

    /// What a server and a client make of it: those here, or Node's.
    pub fn lines<E: From<anyhow::Error>>(
        &self,
        ask: Ask<'_, E>,
        theirs: &mut Side,
        is_there: bool,
    ) -> Result<Vec<String>, E> {
        let served: Value = theirs.ask(&json!({ "ask": "serve", "own": null, "server": {
            "versions": [OLD], "kinds": ["rsa"], "ciphers": self.name, "groups": "X25519", "protocols": [], "prefers": false, "hasTickets": true, "status": "",
            "fragment": 0, "certificate": "none",
        } }))?;
        let keys = served["keys"].clone();
        let mut lines = Vec::new();
        for (role, is_client) in [("server", false), ("client", true)] {
            let mut say = |end: End, mut request: Value| -> Result<Value, E> {
                if end == End::Far && is_there {
                    return Ok(theirs.ask(&request)?);
                }
                request["over"] = json!(word(is_client == (end == End::Far)));
                request["now"] = json!(1_000);
                ask(&request)
            };
            // The client speaks first.
            let (near, far) = if is_client { (End::Far, End::Near) } else { (End::Near, End::Far) };
            if far == End::Far && is_there {
                say(far, json!({ "ask": "accept", "exports": { "label": LABEL, "size": 32 } }))?;
            } else {
                say(far, self.server(&keys))?;
                say(far, json!({ "ask": "welcome", "address": "7f000001" }))?;
            }
            let hello = if near == End::Far && is_there { self.client_there() } else { self.client(&keys) };
            let first = say(near, hello)?;
            let seen = carry(&mut say, far, first["out"].clone())?;
            if seen.iter().all(|event| event["is"] != "complete") {
                return Err(anyhow::anyhow!("no first handshake: {seen:?}").into());
            }
            say(End::Near, json!({ "ask": "turn" }))?;
            let again = say(End::Near, json!({ "ask": "renew" }))?;
            let seen = carry(&mut say, End::Far, again["out"].clone())?;
            lines.push(format!("a {role} {}", said(&seen)?));
        }
        Ok(lines)
    }
}

/// Carry bytes to an end and what it answers to the other one, until nothing comes any more, and say what the end that goes back has seen.
fn carry<E>(
    say: &mut dyn FnMut(End, Value) -> Result<Value, E>,
    mut to: End,
    mut bytes: Value,
) -> Result<Vec<Value>, E> {
    let mut seen = Vec::new();
    while bytes != "" {
        let back = say(to, json!({ "ask": "receive", "bytes": bytes }))?;
        if to == End::Near {
            seen.extend(events(&back, "complete").into_iter().chain(events(&back, "failed")));
        }
        bytes = back["out"].clone();
        to = if to == End::Near { End::Far } else { End::Near };
    }
    Ok(seen)
}

/// The other end goes along, or ends the connection.
fn said(seen: &[Value]) -> Result<String> {
    match seen {
        [event] if event["is"] == "complete" => Ok("goes along".to_string()),
        [event] if event["is"] == "failed" && event["isOurs"] == false => {
            Ok(format!("ends the connection with the alert {}", event["alert"]))
        }
        _ => bail!("neither an end nor an alert: {seen:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR22, spec 004 FR20: a connection that goes back is written by its suite, and the other end goes along or says an alert.
    #[test]
    fn connections_that_go_back() {
        let words = |line: &str| line.split(' ').map(str::to_string).collect::<Vec<_>>();
        let own = Back::read(&words("back 002f AES128-SHA")).unwrap();
        assert_eq!((own.suite, own.name.as_str()), (0x002f, "AES128-SHA"));
        for wrong in ["back 002f", "back 2g AES128-SHA", "back 002f AES128-SHA more"] {
            assert!(Back::read(&words(wrong)).is_err(), "{wrong}");
        }
        assert_eq!(said(&[json!({ "is": "complete" })]).unwrap(), "goes along");
        let failed = |is_ours: bool| json!({ "is": "failed", "isOurs": is_ours, "alert": 71 });
        assert_eq!(said(&[failed(false)]).unwrap(), "ends the connection with the alert 71");
        assert!(said(&[failed(true)]).is_err() && said(&[]).is_err());
    }
}
