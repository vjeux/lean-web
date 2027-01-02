//! A server of TLS that does what no stack does by itself, and what a client makes of it: the one here with a profile, Node's, or a browser (`pages`). The server is the program here, which is told to: it says records of
//! alerts before its ServerHello, in the clear, and behind the handshake, and then it sends something; and it can know nothing of `encrypt_then_mac` (RFC 7366).

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::case::{NEW, OLD};
use super::pair::{End, Pair, Suite, events};
use crate::sides::{Ask, Side, show_hex, unhex};

/// The type of a record of alerts (RFC 5246, 6.2.1).
const ALERT: u8 = 21;

/// `client c02f ECDHE-RSA-AES128-GCM-SHA256 before 0170 behind 01 70`: the suite, by its number and by its name in OpenSSL, and what each record of alerts has; with `mac-first` behind the name of the suite the server does not
/// answer `encrypt_then_mac`. `data` stands for a piece of what the client is to get, and behind all of it comes the rest. A client offers TLS 1.3 and TLS 1.2, and the suite says which one it gets.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Strange {
    pub suite: Suite,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_mac_first: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub before: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub behind: Vec<String>,
}

/// What a client makes of that.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Made {
    /// It gets what comes behind all of it.
    GoesOn,
    /// It ends the connection with an alert.
    Says(u8),
    /// It answers a `close_notify` with its own, as it has to in TLS 1.2 (RFC 5246, 7.2.1).
    Answers,
    /// It ends the connection. Whether it says `close_notify` then is for the application, or is asked by no text, and nobody looks at it.
    Ends,
    /// It sends another ClientHello.
    Again,
}

impl Made {
    /// By what came back from it: an alert that is an error, or the other one. `is_asked`: whether the server asks for an answer behind the handshake (`Strange::asks`), if it comes to that.
    pub fn of(has_data: bool, is_asked: bool, seen: &[Value]) -> Made {
        if seen.iter().any(|said| said["isAgain"] == true) {
            return Made::Again;
        }
        let has = |name: &str| seen.iter().any(|said| !events(said, name).is_empty());
        let alert = seen
            .iter()
            .flat_map(|said| events(said, "failed"))
            .find(|event| event["isOurs"] == false)
            .and_then(|event| event["alert"].as_u64());
        match alert.and_then(|alert| u8::try_from(alert).ok()) {
            Some(alert) => Made::Says(alert),
            None if has_data => Made::GoesOn,
            None if is_asked && has("complete") && has("ended") => Made::Answers,
            None => Made::Ends,
        }
    }

    pub fn shown(self) -> String {
        match self {
            Made::GoesOn => "the client goes on".to_string(),
            Made::Says(alert) => format!("the client ends the connection with the alert {alert}"),
            Made::Answers => "the client ends the connection and answers".to_string(),
            Made::Ends => "the client ends the connection".to_string(),
            Made::Again => "the client sends another ClientHello".to_string(),
        }
    }
}

impl Strange {
    pub const DATA: &str = "data";

    pub fn read(words: &[String]) -> Result<Strange> {
        let [_, number, name, rest @ ..] = words else {
            anyhow::bail!("`client` has the number of a suite and its name")
        };
        let is_mac_first = rest.first().is_some_and(|word| word == "mac-first");
        let mut own = Strange {
            suite: Suite::read(number, name)?,
            is_mac_first,
            before: Vec::new(),
            behind: Vec::new(),
        };
        let mut place: Option<&mut Vec<String>> = None;
        for word in &rest[usize::from(is_mac_first)..] {
            match word.as_str() {
                "before" => place = Some(&mut own.before),
                "behind" => place = Some(&mut own.behind),
                Strange::DATA => {
                    own.behind.push(Strange::DATA.to_string());
                    place = Some(&mut own.behind);
                }
                // `-` is a record without a byte.
                digits => {
                    let digits = if digits == "-" { "" } else { digits };
                    unhex(digits)?;
                    place
                        .as_deref_mut()
                        .context("alerts come `before` or `behind`")?
                        .push(digits.to_string());
                }
            }
        }
        ensure!(
            is_mac_first || !own.before.is_empty() || !own.behind.is_empty(),
            "a server that does nothing strange"
        );
        ensure!(
            own.behind.iter().all(|own| !own.is_empty()),
            "our server sends no empty record under its keys"
        );
        Ok(own)
    }

    pub fn version(&self) -> u16 {
        if self.suite.is_new() { NEW } else { OLD }
    }

    /// Whether what ends the connection is a `close_notify` of TLS 1.2 behind the handshake, which has to be answered. It has a record for itself, and before it there are only warnings with a record each: what stacks make
    /// of other records is not the same, and then nobody knows whether this one was heard.
    pub fn asks(&self) -> bool {
        let is_harmless = |own: &&String| {
            *own == Strange::DATA || own.len() == 4 && own.starts_with("01") && *own != "0100"
        };
        let end = self.behind.iter().find(|own| !is_harmless(own));
        !self.suite.is_new() && end.is_some_and(|own| own == "0100" || own == "0200")
    }

    /// What goes out in front of the first bytes of the server.
    pub fn first(&self) -> Result<String> {
        let record = |own: &String| -> Result<String> {
            let size = u16::try_from(own.len() / 2).context("a record is too long")?.to_be_bytes();
            Ok([&show_hex(&[&[ALERT, 3, 3][..], &size].concat()), own.as_str()].concat())
        };
        self.before.iter().map(record).collect()
    }

    /// How many pieces of data stand between the alerts.
    pub fn pieces(&self) -> usize {
        self.behind.iter().filter(|own| *own == Strange::DATA).count()
    }

    /// And behind the handshake, with one more piece than there are between the alerts. `say` asks the server.
    pub fn last<E>(
        &self,
        pieces: &[String],
        mut say: impl FnMut(Value) -> Result<Value, E>,
    ) -> Result<String, E> {
        let mut pieces = pieces.iter().map(|own| json!({ "ask": "send", "bytes": show_hex(own.as_bytes()) }));
        let mut out = String::new();
        for own in &self.behind {
            let alert = || json!({ "ask": "say", "type": ALERT, "bytes": own });
            let request = if own == Strange::DATA { pieces.next() } else { Some(alert()) };
            out += say(request.unwrap_or_else(alert))?["out"].as_str().unwrap_or("");
        }
        for request in pieces {
            out += say(request)?["out"].as_str().unwrap_or("");
        }
        Ok(out)
    }

    /// The same with less of something.
    pub fn smaller(&self) -> Vec<Strange> {
        let mut all = Vec::new();
        for i in 0..self.before.len() {
            let mut own = self.clone();
            own.before.remove(i);
            all.push(own);
        }
        for i in 0..self.behind.len() {
            let mut own = self.clone();
            own.behind.remove(i);
            all.push(own);
        }
        if self.is_mac_first {
            all.push(Strange { is_mac_first: false, ..self.clone() });
        }
        all
    }

    /// What the client here makes of it with a profile, or Node's.
    pub fn made<E: From<anyhow::Error>>(
        &self,
        ask: Ask<'_, E>,
        theirs: &mut Side,
        profile: &str,
        is_there: bool,
    ) -> Result<Made, E> {
        let mut pair = Pair::with(self, ask, theirs, profile, is_there)?;
        let mut seen = pair.begin(&self.first()?)?;
        // A connection that is over hears nothing more.
        let mut has_data = false;
        if pair.is_complete {
            let pieces: Vec<String> = (0..=self.pieces()).map(|i| format!("{i}")).collect();
            let out = self.last(&pieces, |request| pair.say(End::Strange, request))?;
            let back = pair.say(End::Asked, json!({ "ask": "receive", "bytes": out }))?;
            has_data = back["data"] == show_hex(pieces.concat().as_bytes());
            seen.extend(pair.carry(End::Strange, back["out"].clone())?);
        }
        Ok(Made::of(has_data, self.asks(), &seen))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR22, spec 004 FR20: a strange server is written by its suite and by what each record of alerts has, and a client goes on behind them or ends the connection with a word or without one.
    #[test]
    fn servers_that_are_strange() {
        let words = |line: &str| line.split(' ').map(str::to_string).collect::<Vec<_>>();
        let own = Strange::read(&words("client 002f AES128-SHA mac-first before 0170 - behind 01 data 70"))
            .unwrap();
        assert_eq!((own.version(), own.is_mac_first, own.pieces()), (OLD, true, 1));
        assert_eq!((own.first().unwrap().as_str(), own.behind.len()), ("150303000201701503030000", 3));
        let mut asked = Vec::new();
        let out = own.last(&["a".to_string(), "b".to_string()], |request| {
            asked.push(format!("{} {}", request["ask"], request["bytes"]).replace('"', ""));
            Ok::<_, anyhow::Error>(json!({ "out": "00" }))
        });
        assert_eq!(out.unwrap(), "00000000");
        assert_eq!(asked, ["say 01", "send 61", "say 70", "send 62"]);
        assert_eq!(own.smaller().len(), 6);
        assert_eq!(
            Strange::read(&words("client 1301 TLS_AES_128_GCM_SHA256 before 0170")).unwrap().version(),
            NEW
        );
        for wrong in [
            "client 002f AES128-SHA",
            "client 002f",
            "client 002f AES128-SHA 0170",
            "client 002f AES128-SHA behind 017",
            "client 002f AES128-SHA behind -",
            "client x y behind 0170",
        ] {
            assert!(Strange::read(&words(wrong)).is_err(), "{wrong}");
        }
        let failed =
            |is_ours: bool| json!({ "events": [{ "is": "failed", "isOurs": is_ours, "alert": 10 }] });
        let ended = json!({ "events": [{ "is": "ended" }] });
        assert_eq!(Made::of(true, true, &[]), Made::GoesOn);
        assert_eq!(Made::of(true, true, std::slice::from_ref(&ended)), Made::GoesOn);
        assert_eq!(Made::of(false, true, &[ended, failed(false)]), Made::Says(10));
        assert_eq!(
            Made::of(false, true, &[json!({ "events": [{ "is": "complete" }, { "is": "ended" }] })]),
            Made::Answers
        );
        assert_eq!(
            Made::of(false, false, &[json!({ "events": [{ "is": "complete" }, { "is": "ended" }] })]),
            Made::Ends
        );
        assert_eq!(Made::of(false, true, &[json!({ "events": [] })]), Made::Ends);
        assert_eq!(Made::of(false, true, &[failed(true)]), Made::Ends);
        assert_eq!(Made::of(false, true, &[json!({ "isAgain": true }), failed(true)]), Made::Again);
        // Nobody was asked who ended the connection before its handshake was done.
        assert_eq!(Made::of(false, true, &[json!({ "events": [{ "is": "ended" }] })]), Made::Ends);
        let asks = |line: &str| Strange::read(&words(line)).unwrap().asks();
        assert!(
            asks("client 002f AES128-SHA behind 0170 data 0100")
                && asks("client 002f AES128-SHA behind 0200 0228")
        );
        assert!(
            !asks("client 002f AES128-SHA behind 01700100")
                && !asks("client 002f AES128-SHA before 0100 behind 01")
        );
        assert!(!asks("client 1301 TLS_AES_128_GCM_SHA256 behind 0100"));
        assert_eq!(Made::Says(10).shown(), "the client ends the connection with the alert 10");
    }
}
