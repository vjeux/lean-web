//! One offer of TLS, with a version and a suite: what the client here says to it, and what Node's own client and server come to with it. For what Node does and no text here lets one do.

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

use crate::sides::{Ask, Side};

/// `1.0 c013 ECDHE-RSA-AES128-SHA`: the version, the number of the suite, and its name in OpenSSL. With `1024` behind that, the server's group for Diffie-Hellman has a prime of so many bits.
pub struct Offer {
    version: u16,
    suite: u16,
    name: String,
    has_small_field: bool,
}

/// The number of TLS 1.0. The next version has the next one, and so on.
const FIRST: u16 = 0x0301;

pub fn name_of(version: u64) -> String {
    format!("TLS 1.{}", version.wrapping_sub(u64::from(FIRST)))
}

impl Offer {
    pub fn read(line: &str) -> Result<Offer> {
        let (line, has_small_field) = line.strip_suffix(" 1024").map_or((line, false), |line| (line, true));
        let words: Vec<&str> = line.split(' ').collect();
        let [version, suite, name] = words[..] else { bail!("an offer has a version, a number and a name") };
        let minor =
            version.strip_prefix("1.").and_then(|minor| minor.parse::<u16>().ok()).filter(|minor| *minor < 4);
        let version = FIRST + minor.with_context(|| format!("no version of TLS: `{version}`"))?;
        ensure!(suite.len() == 4, "`{suite}` is no number of a suite");
        let suite = u16::from_str_radix(suite, 16).with_context(|| format!("no digits: `{suite}`"))?;
        Ok(Offer { version, suite, name: name.to_string(), has_small_field })
    }

    /// What Node's server has, below the level that OpenSSL has by itself, as a program asks for it.
    fn server(&self) -> Value {
        // OpenSSL's names of suites that are signed with DSA say DSS.
        let kind = if self.name.contains("-DSS-") { "dsa" } else { "rsa" };
        json!({
            "versions": [self.version], "kinds": [kind], "ciphers": self.ciphers(0), "groups": "X25519:P-256", "protocols": [], "prefers": false, "hasTickets": true, "status": "",
            "fragment": 0, "certificate": "none", "hasSmallField": self.has_small_field,
        })
    }

    fn ciphers(&self, level: u8) -> String {
        format!("{}:@SECLEVEL={level}", self.name)
    }
}

/// The groups and the schemes that both have, and what each connection exports.
fn common() -> Value {
    json!({
        "groups": [0x001d, 0x0017], "schemes": [0x0804, 0x0401, 0x0201], "protocols": [], "name": "localhost", "takesTickets": true,
        "exports": { "label": "EXPORTER-net-tests", "size": 32 },
    })
}

/// The connection of the client here with Node's server, to its end or until nothing comes any more.
fn meet<E: From<anyhow::Error>>(
    ask: Ask<'_, E>,
    theirs: &mut Side,
    offer: &Offer,
    mut hello: Value,
) -> Result<String, E> {
    let served: Value = theirs.ask(&json!({ "ask": "serve", "server": offer.server(), "own": null }))?;
    if !served["why"].is_null() {
        return Err(anyhow::anyhow!("Node makes no such server: {}", served["why"]).into());
    }
    theirs.ask::<Value>(&json!({ "ask": "accept", "exports": common()["exports"] }))?;
    hello["keys"] = served["keys"].clone();
    hello["now"] = json!(1_000);
    let mut said = ask(&hello)?;
    loop {
        for event in said["events"].as_array().into_iter().flatten() {
            match event["is"].as_str().unwrap_or("") {
                // `insufficient_security` (RFC 5246, 7.2).
                "failed" if event["isOurs"] == true && event["alert"] == 71 => {
                    return Ok("the client says that this is not safe enough".to_string());
                }
                "failed" => return Ok(format!("the client fails: {event}")),
                "complete" => return Ok("the client takes it".to_string()),
                _ => {}
            }
        }
        let back: Value = theirs.ask(&json!({ "ask": "receive", "bytes": said["out"] }))?;
        if back["out"] == "" {
            return Ok(format!("nothing comes any more: {}", back["events"]));
        }
        said = ask(&json!({ "ask": "receive", "bytes": back["out"], "now": 1_000 }))?;
    }
}

/// What the client here says to it.
pub fn lines<E: From<anyhow::Error>>(
    ask: Ask<'_, E>,
    theirs: &mut Side,
    offer: &Offer,
) -> Result<Vec<String>, E> {
    let mut asked = common();
    asked["ask"] = json!("connect");
    asked["seed"] = json!("00");
    asked["versions"] = json!([offer.version]);
    asked["suites"] = json!([offer.suite]);
    asked["shares"] = json!([]);
    asked["keys"] = json!([]);
    if offer.has_small_field {
        return Ok(vec![meet(ask, theirs, offer, asked)?]);
    }
    let said = ask(&asked)?;
    let is_none = said["events"].as_array().into_iter().flatten().find(|event| event["is"] == "noOffer");
    Ok(vec![match is_none {
        Some(own) => format!("offers nothing: {}", own["why"].as_str().unwrap_or("it says nothing more")),
        None => "offers it".to_string(),
    }])
}

/// What Node's client and its server come to.
pub fn lines_there(theirs: &mut Side, offer: &Offer) -> Result<Vec<String>> {
    // A prime of 1,024 bits is good enough one level higher.
    let ciphers = offer.ciphers(u8::from(offer.has_small_field));
    let served: Value = theirs.ask(&json!({ "ask": "serve", "server": offer.server(), "own": null }))?;
    ensure!(served["why"].is_null(), "Node makes no such server: {}", served["why"]);
    let mut client = common();
    client["versions"] = json!([offer.version]);
    client["ciphers"] = json!(ciphers);
    client["groupNames"] = json!("X25519:P-256");
    client["schemeNames"] = json!("rsa_pss_rsae_sha256:rsa_pkcs1_sha256:rsa_pkcs1_sha1:DSA+SHA256");
    let said: Value = theirs.ask(&json!({ "ask": "both", "client": client, "connections": 1 }))?;
    ensure!(said["why"].is_null(), "Node makes no such client: {}", said["why"]);
    let events = |side: &str| said["outcomes"][0][side].as_array().cloned().unwrap_or_default();
    let complete = |side: &str| events(side).into_iter().find(|event| event["is"] == "complete");
    Ok(vec![match (complete("ours"), complete("theirs")) {
        (Some(ours), Some(theirs)) if ours["name"] == theirs["name"] => {
            format!(
                "both ends speak {} with {}",
                name_of(ours["version"].as_u64().unwrap_or(0)),
                ours["name"].as_str().unwrap_or("?")
            )
        }
        _ => format!("no handshake: {:?}, {:?}", events("ours"), events("theirs")),
    }])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR22, spec 004 FR20: a line of TLS is a version, a suite by its number and its name in OpenSSL.
    #[test]
    fn lines_of_tls() {
        let own = Offer::read("1.0 c013 ECDHE-RSA-AES128-SHA").unwrap();
        assert_eq!((own.version, own.suite, own.name.as_str()), (0x0301, 0xc013, "ECDHE-RSA-AES128-SHA"));
        assert!(
            !own.has_small_field
                && Offer::read("1.2 009e DHE-RSA-AES128-GCM-SHA256 1024").unwrap().has_small_field
        );
        assert_eq!(name_of(0x0302), "TLS 1.1");
        for wrong in ["1.0 c013", "SSL c013 x", "1.0 13 x", "1.0 c01x x", "1.0 c013 x y"] {
            assert!(Offer::read(wrong).is_err(), "{wrong}");
        }
    }
}
