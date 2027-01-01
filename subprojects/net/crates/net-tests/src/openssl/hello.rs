//! One ClientHello at a server of TLS: what the server here answers to it, and what Node's does. For a client that nobody here has, and for what a client says wrong.

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

use super::case::{GROUPS, SUITES};
use super::offer::name_of;
use super::served::numbers;
use crate::sides::{Ask, Side, show_hex, unhex};

/// The names of extensions whose value is a list, with the number of bytes that its length has (RFC 9846, 4.3).
const LISTS: [(&str, u16, usize); 3] =
    [("supported_groups", 10, 2), ("signature_algorithms", 13, 2), ("supported_versions", 43, 1)];
const KEY_SHARE: u16 = 51;
const VERSIONS: u16 = 43;
const X25519: u16 = 0x001d;
/// The first bytes of the random value of a HelloRetryRequest (RFC 9846, 4.2.3).
const RETRY: [u8; 8] = [0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11];
/// What stands behind the 64 ones of a prime of RFC 7919.
const LISTED: [u8; 4] = [0xad, 0xf8, 0x54, 0x58];

/// `server 1.2 p521,rsa ECDHE-RSA-AES128-SHA:AES128-SHA X25519:secp521r1; hello 1.2 c013,002f; supported_groups 0019; signature_algorithms 0403`: what the server has, its versions, its
/// kinds of keys, and its suites and groups by their names in OpenSSL; the version in the old field of the ClientHello and its suites; and its extensions, in their order. Each of
/// them is a list, a `key_share` with a share of X25519, or any other, as `extension 23 0x`.
pub struct Greeting {
    versions: Vec<u16>,
    kinds: Vec<String>,
    ciphers: String,
    groups: String,
    hello: Vec<u8>,
}

/// Bytes with their length in front.
fn counted(size: usize, bytes: &[u8]) -> Vec<u8> {
    [&bytes.len().to_be_bytes()[size_of::<usize>() - size..], bytes].concat()
}

/// `0403,0401`: numbers of two bytes each.
fn list(word: &str) -> Result<Vec<u8>> {
    ensure!(word.split(',').all(|own| own.len() == 4), "`{word}` has a number that is not of four digits");
    unhex(&word.replace(',', ""))
}

fn version(word: &str) -> Result<u16> {
    let minor =
        word.strip_prefix("1.").and_then(|minor| minor.parse::<u16>().ok()).filter(|minor| *minor < 4);
    Ok(0x0301 + minor.with_context(|| format!("no version of TLS: `{word}`"))?)
}

fn extension(words: &[String]) -> Result<Vec<u8>> {
    let words: Vec<&str> = words.iter().map(String::as_str).collect();
    let (number, data) = match words[..] {
        ["extension", number, data] => {
            (number.parse()?, unhex(data.strip_prefix("0x").context("an extension has digits behind `0x`")?)?)
        }
        ["key_share", "001d"] => {
            let share = [&X25519.to_be_bytes()[..], &counted(2, &[9; 32])].concat();
            (KEY_SHARE, counted(2, &share))
        }
        [name, all] => {
            let (_, number, size) = LISTS
                .iter()
                .find(|(own, ..)| *own == name)
                .with_context(|| format!("no extension `{name}`"))?;
            (*number, counted(*size, &list(all)?))
        }
        _ => bail!("no extension: {words:?}"),
    };
    Ok([&u16::to_be_bytes(number)[..], &counted(2, &data)].concat())
}

impl Greeting {
    pub fn read(statements: &[Vec<String>]) -> Result<Greeting> {
        let [server, hello, extensions @ ..] = statements else { bail!("a server, and a ClientHello") };
        let [_, versions, kinds, ciphers, groups] = &server[..] else {
            bail!("a server has versions, kinds of keys, suites and groups")
        };
        let [is_hello, old, suites] = &hello[..] else { bail!("a ClientHello has a version and suites") };
        ensure!(
            server[0] == "server" && is_hello == "hello",
            "a server stands first, and then a ClientHello"
        );
        let extensions = extensions.iter().map(|own| extension(own)).collect::<Result<Vec<_>>>()?.concat();
        let body = [
            &version(old)?.to_be_bytes()[..],
            &[5; 32],
            &[0],
            &counted(2, &list(suites)?),
            &[1, 0],
            // One without extensions ends here (RFC 5246, 7.4.1.2).
            &if extensions.is_empty() { Vec::new() } else { counted(2, &extensions) },
        ]
        .concat();
        let message = [&[1][..], &counted(3, &body)].concat();
        Ok(Greeting {
            versions: versions.split(',').map(version).collect::<Result<_>>()?,
            kinds: kinds.split(',').map(str::to_string).collect(),
            ciphers: ciphers.clone(),
            groups: groups.clone(),
            hello: [&[22, 3, 1][..], &counted(2, &message)].concat(),
        })
    }

    /// Node's server, as a program makes it, and the keys that it has.
    fn serve(&self, theirs: &mut Side) -> Result<Value> {
        let served: Value = theirs.ask(&json!({ "ask": "serve", "own": null, "server": {
            "versions": self.versions, "kinds": self.kinds, "ciphers": self.ciphers, "groups": self.groups, "protocols": [], "prefers": false, "hasTickets": true, "status": "",
            "fragment": 0, "certificate": "none",
        } }))?;
        ensure!(served["why"].is_null(), "Node makes no such server: {}", served["why"]);
        Ok(served["keys"].clone())
    }

    fn receive(&self) -> Value {
        json!({ "ask": "receive", "now": 1_000, "bytes": show_hex(&self.hello) })
    }

    /// What the server here answers, with the keys of Node's.
    pub fn lines<E: From<anyhow::Error>>(
        &self,
        ask: Ask<'_, E>,
        theirs: &mut Side,
    ) -> Result<Vec<String>, E> {
        let keys = self.serve(theirs)?;
        ask(&json!({
            "ask": "serve", "seed": "00", "now": 0, "versions": self.versions, "suites": numbers(&self.ciphers, &SUITES), "groups": numbers(&self.groups, &GROUPS), "protocols": [],
            "keys": keys, "known": [],
        }))?;
        ask(&json!({ "ask": "welcome", "now": 1_000, "address": "7f000001" }))?;
        Ok(vec![said(&ask(&self.receive())?)?])
    }

    /// What Node's does.
    pub fn lines_there(&self, theirs: &mut Side) -> Result<Vec<String>> {
        self.serve(theirs)?;
        theirs.ask::<Value>(
            &json!({ "ask": "accept", "exports": { "label": "EXPORTER-net-tests", "size": 32 } }),
        )?;
        Ok(vec![said(&theirs.ask(&self.receive())?)?])
    }
}

/// The bytes behind a length of `size` bytes, and what is left.
fn part(size: usize, bytes: &[u8]) -> Result<(&[u8], &[u8])> {
    let (length, rest) = bytes.split_at_checked(size).context("a length is cut")?;
    let length = length.iter().fold(0, |all, byte| all << 8 | usize::from(*byte));
    rest.split_at_checked(length).context("a part is cut")
}

fn said(own: &Value) -> Result<String> {
    answer(&unhex(own["out"].as_str().context("an answer has bytes")?)?)
}

/// What a server's first flight says: an alert, a HelloRetryRequest with its group, or what was chosen.
fn answer(mut bytes: &[u8]) -> Result<String> {
    if bytes.first() == Some(&21) {
        return Ok(format!("alert {}", bytes.get(6).context("an alert is cut")?));
    }
    let mut messages = Vec::new();
    while bytes.first() == Some(&22) {
        let (body, rest) = part(2, bytes.get(3..).context("a record is cut")?)?;
        messages.extend_from_slice(body);
        bytes = rest;
    }
    if messages.is_empty() {
        return Ok("nothing".to_string());
    }
    ensure!(messages[0] == 2, "a server begins with its ServerHello, and not with {}", messages[0]);
    let (hello, mut left) = part(3, &messages[1..])?;
    let (old, random) = (u16::from_be_bytes([hello[0], hello[1]]), &hello[2..34]);
    let (_, rest) = part(1, &hello[34..])?;
    let suite = u16::from_be_bytes([rest[0], rest[1]]);
    let mut extensions = if rest.len() > 3 { part(2, &rest[3..])?.0 } else { &[] };
    let (mut version, mut group) = (old, None);
    while let [a, b, rest @ ..] = extensions {
        let (data, rest) = part(2, rest)?;
        let first = || data.first_chunk().map(|own| u16::from_be_bytes(*own)).context("an extension is cut");
        match u16::from_be_bytes([*a, *b]) {
            VERSIONS => version = first()?,
            KEY_SHARE => group = Some(format!("the group {:04x}", first()?)),
            _ => {}
        }
        extensions = rest;
    }
    if random.starts_with(&RETRY) {
        return Ok(format!("asks for a share of {}", group.context("it asks for a group")?));
    }
    // The ServerKeyExchange of TLS 1.2 (RFC 5246, 7.4.3; RFC 8422, 5.4).
    while let [kind, rest @ ..] = left {
        let (body, rest) = part(3, rest)?;
        if *kind == 12 {
            group = Some(match body {
                [3, a, b, ..] => format!("the group {a:02x}{b:02x}"),
                _ => {
                    let prime = part(2, body)?.0;
                    let bits = 8 * prime.len();
                    let is_listed = prime.get(8..12) == Some(&LISTED);
                    format!("a prime of {bits} bits{}", if is_listed { " of RFC 7919" } else { "" })
                }
            });
        }
        left = rest;
    }
    let group = group.map_or(String::new(), |own| format!(" and {own}"));
    Ok(format!("{} with {suite:04x}{group}", name_of(u64::from(version))))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(line: &str) -> Vec<Vec<String>> {
        line.split("; ").map(|own| own.split(' ').map(str::to_string).collect()).collect()
    }

    /// spec 069 FR22, spec 004 FR20: a ClientHello for a server is written by its suites and its extensions.
    #[test]
    fn hellos_by_their_words() {
        let line = "server 1.2,1.3 p256,rsa TLS_AES_128_GCM_SHA256 X25519; hello 1.2 1301,c02b; supported_versions 0304,0303; key_share 001d; extension 23 0x";
        let own = Greeting::read(&words(line)).unwrap();
        assert_eq!((&own.versions[..], own.kinds.len()), (&[0x0303, 0x0304][..], 2));
        // The record and the message, the version and the random value, no session, two suites, the null compression, and 55 bytes of extensions.
        let parts = [
            "1603010068 01000064 0303",
            &"05".repeat(32),
            "00 0004 1301c02b 0100 0037",
            "002b 0005 04 03040303",
            "0033 0026 0024 001d 0020",
            &"09".repeat(32),
            "0017 0000",
        ];
        assert_eq!(show_hex(&own.hello), parts.concat().replace(' ', ""));
        let bare = Greeting::read(&words("server 1.2 rsa AES128-SHA X25519; hello 1.2 002f")).unwrap();
        assert!(show_hex(&bare.hello).ends_with("0505000002002f0100"));
        for wrong in [
            "server 1.2 rsa AES128-SHA X25519",
            "server 1.2 rsa AES128-SHA; hello 1.2 002f",
            "server 1.2 rsa AES128-SHA X25519; hello 1.2 2f",
            "server 1.2 rsa AES128-SHA X25519; hello 1.5 002f",
            "server 1.2 rsa AES128-SHA X25519; hello 1.2 002f; key_share 0017",
            "server 1.2 rsa AES128-SHA X25519; hello 1.2 002f; what 0017",
            "hello 1.2 002f; server 1.2 rsa AES128-SHA X25519",
        ] {
            assert!(Greeting::read(&words(wrong)).is_err(), "{wrong}");
        }
    }

    /// spec 069 FR22, spec 004 FR20: the answer of a server to a ClientHello in a few words.
    #[test]
    fn answers_of_servers() {
        let hello = |random: &str, suite: &str, extensions: &str| {
            let data = unhex(&extensions.replace(' ', "")).unwrap();
            let body = [
                &[3, 3][..],
                &unhex(&random.repeat(32 / (random.len() / 2))).unwrap(),
                &[0],
                &unhex(suite).unwrap(),
                &[0],
                &counted(2, &data),
            ]
            .concat();
            [&[2][..], &counted(3, &body)].concat()
        };
        let record = |messages: &[Vec<u8>]| [&[22, 3, 3][..], &counted(2, &messages.concat())].concat();
        let said = |bytes: Vec<u8>| answer(&bytes).unwrap();
        assert_eq!(said(vec![21, 3, 3, 0, 2, 2, 40]), "alert 40");
        assert_eq!(said(Vec::new()), "nothing");
        assert_eq!(said(record(&[hello("06", "002f", "ff01000100")])), "TLS 1.2 with 002f");
        let share = |digits: &str| [&[12][..], &counted(3, &unhex(digits).unwrap())].concat();
        let all = [hello("06", "c02f", ""), share("03001d01"), vec![14, 0, 0, 0]];
        assert_eq!(said(record(&all)), "TLS 1.2 with c02f and the group 001d");
        // In two records, as a server may cut them.
        let cut = [record(&all[..1]), record(&all[1..])].concat();
        assert_eq!(said(cut), "TLS 1.2 with c02f and the group 001d");
        let listed = format!("0010ffffffffffffffffadf85458{}", "00".repeat(4));
        assert_eq!(
            said(record(&[hello("06", "009e", ""), share(&listed)])),
            "TLS 1.2 with 009e and a prime of 128 bits of RFC 7919"
        );
        assert_eq!(
            said(record(&[hello("06", "009e", ""), share("0002ffff")])),
            "TLS 1.2 with 009e and a prime of 16 bits"
        );
        let new = "002b00020304 00330005001d000109";
        assert_eq!(said(record(&[hello("06", "1301", new)])), "TLS 1.3 with 1301 and the group 001d");
        let retry = "002b00020304 003300020017";
        assert_eq!(
            said(record(&[hello("cf21ad74e59a6111", "1301", retry)])),
            "asks for a share of the group 0017"
        );
        assert!(answer(&[22, 3, 3, 0, 9, 2]).is_err());
    }
}
