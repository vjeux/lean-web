//! A second handshake on a connection of TLS 1.2, in which one end goes back to the older way of the MAC in CBC mode (RFC 7366, 3.1). No stack does that by itself, so the end that goes back is always
//! the program here, which is told to, and the other end is what a case is about: a client and a server, here or in Node.

use anyhow::{Result, bail};
use serde_json::{Value, json};

use super::pair::{End, Pair, Suite, events};
use crate::sides::{Ask, Side};

/// `back 002f AES128-SHA`: the suite, by its number and by its name in OpenSSL.
pub struct Back(Suite);

impl Back {
    pub fn read(words: &[String]) -> Result<Back> {
        let [_, number, name] = words else { bail!("`back` has the number of a suite and its name") };
        Ok(Back(Suite::read(number, name)?))
    }

    /// What a server and a client make of it: those here, or Node's.
    pub fn lines<E: From<anyhow::Error>>(
        &self,
        ask: Ask<'_, E>,
        theirs: &mut Side,
        is_there: bool,
    ) -> Result<Vec<String>, E> {
        let mut lines = Vec::new();
        for (role, is_client) in [("server", false), ("client", true)] {
            let mut pair = Pair::new(&self.0, &mut *ask, &mut *theirs, (is_client, is_there))?;
            pair.say(End::Strange, json!({ "ask": "turn" }))?;
            let again = pair.say(End::Strange, json!({ "ask": "renew" }))?;
            let seen = pair.carry(End::Asked, again["out"].clone())?;
            let all: Vec<Value> = seen
                .iter()
                .flat_map(|said| events(said, "complete").into_iter().chain(events(said, "failed")))
                .collect();
            lines.push(format!("a {role} {}", said(&all)?));
        }
        Ok(lines)
    }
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
        assert_eq!((own.0.number, own.0.name.as_str()), (0x002f, "AES128-SHA"));
        for wrong in ["back 002f", "back 2g AES128-SHA", "back 002f AES128-SHA more"] {
            assert!(Back::read(&words(wrong)).is_err(), "{wrong}");
        }
        assert_eq!(said(&[json!({ "is": "complete" })]).unwrap(), "goes along");
        let failed = |is_ours: bool| json!({ "is": "failed", "isOurs": is_ours, "alert": 71 });
        assert_eq!(said(&[failed(false)]).unwrap(), "ends the connection with the alert 71");
        assert!(said(&[failed(true)]).is_err() && said(&[]).is_err());
    }
}
