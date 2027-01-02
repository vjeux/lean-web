//! What the ticket of a server of TLS 1.2 is sealed with (RFC 5077, 4): Node opens it with the keys of the server that gave it, its own one or the one here.

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

use super::pair::Suite;
use crate::sides::{Ask, Side};

/// `ticket c030 ECDHE-RSA-AES256-GCM-SHA384`: the suite, by its number and by its name in OpenSSL.
pub struct Ticket(Suite);

/// The type of the handshake message that brings a ticket (RFC 5077, 3.3).
const NEW_SESSION_TICKET: &str = "04";

impl Ticket {
    pub fn read(words: &[String]) -> Result<Ticket> {
        let [_, number, name] = words else { bail!("`ticket` has the number of a suite and its name") };
        let suite = Suite::read(number, name)?;
        ensure!(!suite.is_new(), "a ticket of TLS 1.3 is none of RFC 5077");
        Ok(Ticket(suite))
    }

    fn client(&self) -> Value {
        json!({ "ask": "connect", "again": false, "client": self.0.client_there()["client"] })
    }

    /// The ticket of a handshake of Node's client with the server here.
    pub fn lines<E: From<anyhow::Error>>(
        &self,
        ask: Ask<'_, E>,
        theirs: &mut Side,
    ) -> Result<Vec<String>, E> {
        let keys = self.0.served(theirs)?["keys"].clone();
        let mut served = self.0.server(&keys, &[], &json!({ "renegotiates": true, "takesMacFirst": true }));
        served["tickets"] = json!({ "isOlder": true });
        let mut ours = |mut request: Value| -> Result<Value, E> {
            request["over"] = json!("served");
            request["now"] = json!(1_000);
            ask(&request)
        };
        ours(served)?;
        ours(json!({ "ask": "welcome", "address": "7f000001" }))?;
        let mut bytes = theirs.ask::<Value>(&self.client())?["out"].clone();
        let mut last = String::new();
        while bytes != "" {
            let said = ours(json!({ "ask": "receive", "bytes": bytes }))?;
            last += said["out"].as_str().unwrap_or("");
            bytes = theirs.ask::<Value>(&json!({ "ask": "receive", "bytes": said["out"] }))?["out"].clone();
        }
        let keys = ours(json!({ "ask": "ticketKeys" }))?;
        Ok(vec![said(theirs, &last, &keys, true)?])
    }

    /// The same with Node's own server.
    pub fn lines_there(&self, theirs: &mut Side) -> Result<Vec<String>> {
        self.0.served(theirs)?;
        let keys: Value = theirs.ask(&json!({ "ask": "ticketKeys" }))?;
        let both: Value =
            theirs.ask(&json!({ "ask": "ticket", "client": self.0.client_there()["client"] }))?;
        let ticket = both["ticket"].as_str().context("Node's client has a ticket")?;
        Ok(vec![opened(theirs, ticket, &keys, false)?])
    }
}

/// The ticket in the records of a server that are not protected.
fn said(theirs: &mut Side, records: &str, keys: &Value, has_length: bool) -> Result<String> {
    let name = keys["name"].as_str().context("keys have a name")?;
    let at = records.find(name).context("no ticket of these keys went out")?;
    // In front of it the message has its type and length, the lifetime, and the length of the ticket.
    let size = usize::from_str_radix(&records[at - 4..at], 16)?;
    ensure!(at >= 20 && records[at - 20..].starts_with(NEW_SESSION_TICKET), "no message with a ticket");
    opened(theirs, records.get(at..at + 2 * size).context("a ticket is cut")?, keys, has_length)
}

/// What Node finds in a ticket with these keys.
fn opened(theirs: &mut Side, ticket: &str, keys: &Value, has_length: bool) -> Result<String> {
    let cipher = keys["cipher"].as_str().context("keys have one for the cipher")?;
    let request = json!({ "ask": "open", "ticket": ticket, "mac": keys["mac"], "cipher": cipher, "hasLength": has_length });
    let own: Value = theirs.ask(&request)?;
    ensure!(own["name"] == keys["name"], "a ticket of other keys");
    ensure!(own["size"].as_u64().is_some_and(|size| size > 48), "nothing is in it: {own}");
    Ok(format!("its ticket is under AES-{} in CBC mode and HMAC-SHA-256", 4 * cipher.len()))
}
