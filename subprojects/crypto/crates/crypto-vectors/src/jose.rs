//! The examples that the texts of JOSE, COSE and CBOR print (spec 063 FR9, FR13): keys, signatures, tokens, thumbprints and data items, read where they stand, so that nobody has copied one. What a text prints in two ways is held against
//! itself first. An example that is not where it is looked for stops the suite (spec 063 FR6).

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs};
use serde_json::{Value, json};

use crate::ascii_der;
use crate::diagnostic::{self, hex, octets};
use crate::judge::no_result;

/// The texts, in the order of their numbers.
pub const TEXTS: [&str; 8] =
    ["rfc7515", "rfc7517", "rfc7519", "rfc7638", "rfc8037", "rfc8949", "rfc9052", "rfc9964"];

/// A text without what its pages end and begin with.
struct Text {
    name: &'static str,
    lines: Vec<String>,
}

/// The number of a heading, which stands at the start of a line with a point and two spaces behind it.
fn heading(line: &str) -> Option<&str> {
    let (number, _) = line.trim_start_matches("Appendix ").split_once(".  ")?;
    let is_number = number
        .split('.')
        .all(|part| !part.is_empty() && part.len() <= 2 && part.chars().all(|c| c.is_ascii_alphanumeric()));
    is_number.then_some(number)
}

impl Text {
    fn read(inputs: &Inputs, name: &'static str) -> Result<Text> {
        let path = inputs.directory(name)?.join(format!("{name}.txt"));
        let own = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let is_of_page = |line: &str| {
            line.contains("[Page ")
                || line.starts_with("RFC ") && line.ends_with(|c: char| c.is_ascii_digit())
        };
        let lines = own.lines().map(|line| line.trim_end().trim_start_matches('\u{c}').to_string());
        Ok(Text { name, lines: lines.filter(|line| !is_of_page(line)).collect() })
    }

    /// The lines of a section, without those of the sections in it.
    fn section(&self, number: &str) -> Result<&[String]> {
        let is_it = |line: &String| heading(line) == Some(number);
        let start = self.lines.iter().rposition(is_it);
        let start = start.with_context(|| format!("{}: no section {number}", self.name))? + 1;
        let rest = &self.lines[start..];
        let end = rest.iter().position(|line| heading(line).is_some() || line == "Acknowledgments");
        Ok(&rest[..end.unwrap_or(rest.len())])
    }

    /// What a section prints deeper than its words, each block in one line: "with line breaks for display purposes only".
    fn blocks(&self, number: &str) -> Result<Vec<String>> {
        let mut blocks: Vec<String> = Vec::new();
        let mut is_open = false;
        for line in self.section(number)?.iter().filter(|line| !line.is_empty()) {
            let is_deep = line.starts_with("     ");
            match blocks.last_mut().filter(|_| is_open && is_deep) {
                Some(block) => block.push_str(line.trim()),
                None if is_deep => blocks.push(line.trim().to_string()),
                None => {}
            }
            is_open = is_deep;
        }
        Ok(blocks)
    }

    /// The paragraphs of a section, each in one line without a space where a line ended.
    fn paragraphs(&self, number: &str) -> Result<Vec<String>> {
        let all = self.section(number)?.split(|line| line.is_empty());
        Ok(all
            .map(|one| one.iter().map(|line| line.trim()).collect())
            .filter(|one: &String| !one.is_empty())
            .collect())
    }

    /// The lists of octets of a section in the notation of JSON, `[123, 34, 116]`, also in the cells of a table.
    fn lists(&self, number: &str) -> Result<Vec<Vec<u8>>> {
        let whole = self.section(number)?.join(" ").replace('|', " ");
        let mut lists = Vec::new();
        for part in whole.split('[').skip(1) {
            let inside = part.split(']').next().unwrap_or_default();
            if inside.contains(',')
                && inside.chars().all(|c| c.is_ascii_digit() || c == ',' || c.is_whitespace())
            {
                let all = inside.split(',').map(|one| one.trim().parse::<u8>());
                lists.push(
                    all.collect::<Result<Vec<_>, _>>().with_context(|| format!("{}, {number}", self.name))?,
                );
            }
        }
        Ok(lists)
    }
}

fn text_of(octets: &[u8]) -> Result<&str> {
    std::str::from_utf8(octets).context("octets that are no text")
}

/// Cases with the names `<text>/<section>/<what>`.
struct Cases {
    all: Vec<Case>,
    place: String,
}

impl Cases {
    fn at(&mut self, text: &Text, section: &str) {
        self.place = format!("{}/{section}", text.name);
    }

    fn add(&mut self, what: &str, request: Value, expected: Value) {
        self.all.push(Case { id: format!("{}/{what}", self.place), request, expected });
    }

    /// Octets and how the text writes them in base64url.
    fn base(&mut self, what: &str, octets: &[u8], written: &str) {
        let (base, text) = ("base64url", json!({ "text": written }));
        self.add(
            what,
            json!({ "op": "base", "base": base, "without pads": true, "octets": hex(octets) }),
            text,
        );
        let back = json!({ "op": "base", "base": base, "without pads": true, "text": written });
        self.add(&format!("{what}/back"), back, json!({ "octets": hex(octets) }));
    }
}

/// A key of an example, with what the library writes of it: the members that say what the key is.
fn key(text: &str) -> Result<Value> {
    let own: Value = serde_json::from_str(text).with_context(|| format!("the key `{text}`"))?;
    ensure!(own.get("kty").is_some(), "`{text}` is no key");
    Ok(own)
}

/// A compact signature with another last character of its second part, which is then the signature of nothing.
fn changed(own: &str) -> Result<String> {
    let parts: Vec<&str> = own.split('.').collect();
    let [header, payload, signature] = parts[..] else { bail!("`{own}` has {} parts", parts.len()) };
    let first = if payload.starts_with('A') { 'B' } else { 'A' };
    Ok(format!("{header}.{first}{}.{signature}", payload.get(1..).unwrap_or_default()))
}

/// RFC 7515: the signatures of its appendix A, a chain of certificates (B), and one that nobody may take (E).
fn signatures(text: &Text, cases: &mut Cases) -> Result<()> {
    let first = text.lists("A.1.1")?;
    let claims = first.get(1).context("RFC 7515, A.1.1: no payload")?.clone();
    let mut keys = Vec::new();
    for (section, is_fixed) in [("A.1.1", true), ("A.2.1", true), ("A.3.1", false), ("A.4.1", false)] {
        cases.at(text, section);
        let (blocks, lists) = (text.blocks(section)?, text.lists(section)?);
        let of = blocks.iter().position(|block| block.contains("\"kty\"")).context("no key")?;
        let [input, own, signature, whole] = &blocks[of - 1..] else {
            bail!("RFC 7515, {section}: {} blocks", blocks.len())
        };
        // "[T]he actual octet sequence representing UTF8(JWS Protected Header) used in this example is also included below", and it has the line breaks.
        let header = lists.first().context("no octets")?;
        let at = lists.iter().position(|list| list.len() == input.len()).context("no signing input")?;
        ensure!(lists[at] == input.as_bytes(), "RFC 7515, {section}: the signing input is another one");
        let payload = if at == 2 && section == "A.4.1" { &lists[1] } else { &claims };
        cases.base("header", header, &blocks[1]);
        let (_, encoded) = input.split_once('.').context("no payload")?;
        cases.base("payload", payload, encoded);
        cases.base("signature", &lists[at + 1..].concat(), signature);
        ensure!(*whole == format!("{input}.{signature}"), "RFC 7515, {section}: the whole is another one");
        let own = key(own)?;
        cases.add("key", json!({ "op": "key formats", "key": { "jwk": own } }), json!({ "jwk": own }));
        let check = |jws: &str| json!({ "op": "jws check", "keys": [own], "jws": jws });
        cases.add("check", check(whole), json!({ "payload": hex(payload), "signatures": [true] }));
        cases.add("changed", check(&changed(whole)?), no_result());
        // The other two draw a number, which the text doesn't say.
        if is_fixed {
            let made = json!({ "op": "jws sign", "keys": [own], "protected text": text_of(header)?, "payload": hex(payload) });
            cases.add("sign", made, json!({ "jws": whole }));
        }
        keys.push(own);
    }
    let example = text.blocks("3.3")?;
    ensure!(example.last() == text.blocks("A.1.1")?.last(), "RFC 7515, 3.3 and A.1.1 have two signatures");

    cases.at(text, "A.5");
    let blocks = text.blocks("A.5")?;
    let [header, encoded, _, whole] = &blocks[..] else { bail!("RFC 7515, A.5: {} blocks", blocks.len()) };
    cases.base("header", header.as_bytes(), encoded);
    let check =
        |is_taken: bool| json!({ "op": "jws check", "keys": [], "jws": whole, "takes unsecured": is_taken });
    cases.add("check", check(true), json!({ "payload": hex(&claims), "signatures": [true] }));
    cases.add("refused", check(false), no_result());
    let made = json!({ "op": "jws sign", "keys": [], "protected text": header, "payload": hex(&claims) });
    cases.add("sign", made, json!({ "jws": whole }));

    for (section, right) in [("A.6.4", json!([true, true])), ("A.7", json!([true]))] {
        cases.at(text, section);
        let blocks = text.blocks(section)?;
        let [whole] = &blocks[..] else { bail!("RFC 7515, {section}: {} blocks", blocks.len()) };
        serde_json::from_str::<Value>(whole).with_context(|| format!("RFC 7515, {section}"))?;
        let check = |keys: &[Value]| json!({ "op": "jws check", "json": true, "keys": keys, "jws": whole });
        cases.add("check", check(&keys[1..3]), json!({ "payload": hex(&claims), "signatures": right }));
        cases.add("other-key", check(&keys[3..4]), no_result());
        if section == "A.6.4" {
            cases.add("one-key", check(&keys[2..3]), json!({ "signatures": [false, true] }));
        }
    }

    cases.at(text, "B");
    let chain: Vec<String> = serde_json::from_str(&text.blocks("B")?.concat()).context("RFC 7515, B")?;
    let ders =
        chain.iter().map(|one| crate::files::pem(&format!("-----BEGIN C-----\n{one}\n-----END C-----")));
    let ders = ders.collect::<Result<Vec<_>>>()?;
    let signature = |chain: &[String]| {
        json!({ "payload": "", "signature": "", "header": { "alg": "RS256", "x5c": chain } }).to_string()
    };
    // The last of them signs itself. Its key and the others' are valid in March 2011, and the last one's no more in 2020.
    let asked = |chain: &[String], now: u64| json!({ "op": "jws headers", "json": true, "jws": signature(chain), "anchors": [ders.last()], "now": now });
    let first = octets(ders.first().context("no certificate")?)?;
    let subject_key = ascii_der::at(&first, &[0, 0, 6]).context("no key in the certificate")?;
    let right =
        json!({ "headers": [{ "certificates": ders, "protected": false, "spki": hex(subject_key.whole) }] });
    cases.add("chain", asked(&chain, 1_300_000_000), right);
    cases.add("too-late", asked(&chain, 2_000_000_000), no_result());
    let turned: Vec<String> = chain.iter().rev().cloned().collect();
    cases.add("turned-chain", asked(&turned, 1_300_000_000), no_result());

    cases.at(text, "E");
    let blocks = text.blocks("E")?;
    let [_, whole] = &blocks[..] else { bail!("RFC 7515, E: {} blocks", blocks.len()) };
    let check = |known: &[&str]| json!({ "op": "jws check", "keys": [], "jws": whole, "takes unsecured": true, "understands": known });
    cases.add("refused", check(&[]), no_result());
    // The header that is printed in base64url has another name than the one above it: `example.com` stands there for `example.invalid`.
    cases.add(
        "understood",
        check(&["http://example.com/UNDEFINED"]),
        json!({ "payload": hex(b"FAIL"), "signatures": [true] }),
    );
    Ok(())
}

/// RFC 7517: keys and sets of them (3, A), and one with its certificate (B).
fn keys(text: &Text, cases: &mut Cases) -> Result<()> {
    for section in ["3", "B"] {
        cases.at(text, section);
        let blocks = text.blocks(section)?;
        let own = key(blocks.first().context("no key")?)?;
        let count = own.get("x5c").and_then(Value::as_array).map_or(0, Vec::len);
        cases.add(
            "key",
            json!({ "op": "key members", "jwk": own }),
            json!({ "jwk": own, "certificates": count }),
        );
        if count > 0 {
            let mut other = own.clone();
            other["e"] = json!("Aw");
            cases.add("another-key", json!({ "op": "key members", "jwk": other }), no_result());
        }
    }
    for section in ["A.1", "A.2", "A.3"] {
        cases.at(text, section);
        let whole = text.blocks(section)?.concat();
        let own: Value = serde_json::from_str(&whole).with_context(|| format!("RFC 7517, {section}"))?;
        cases.add("set", json!({ "op": "key set", "jwks": whole }), json!({ "jwks": own["keys"] }));
    }
    Ok(())
}

/// RFC 7519: a token with a code (3.1) and one that nothing secures (6.1). The first has the key of RFC 7515, A.1.
fn tokens(text: &Text, signatures: &Text, cases: &mut Cases) -> Result<()> {
    let own = signatures.blocks("A.1.1")?;
    let own = key(own.iter().find(|block| block.contains("\"kty\"")).context("RFC 7515, A.1.1: no key")?)?;
    cases.at(text, "3.1");
    let (blocks, lists) = (text.blocks("3.1")?, text.lists("3.1")?);
    let [header, claims] = &lists[..] else { bail!("RFC 7519, 3.1: {} lists", lists.len()) };
    let whole = blocks.last().context("RFC 7519, 3.1: no token")?;
    cases.base("header", header, &blocks[1]);
    cases.base("claims", claims, &blocks[3]);
    let written =
        json!({ "op": "jwt write", "keys": [own], "header": text_of(header)?, "claims": text_of(claims)? });
    cases.add("write", written, json!({ "jwt": whole }));
    // It says itself until when it is one: "exp" is 1300819380, and "on or after" that nobody may take it (4.1.4).
    let check = |jwt: &str, now: u64| json!({ "op": "jwt check", "keys": [own], "jwt": jwt, "now": now, "takes unsecured": false });
    // The same without white space, of which its strings have none.
    let bare: String = text_of(claims)?.split_whitespace().collect();
    let same = json!({ "claims": bare });
    cases.add("check", check(whole, 1_300_819_379), same.clone());
    cases.add("expired", check(whole, 1_300_819_380), no_result());

    cases.at(text, "6.1");
    let blocks = text.blocks("6.1")?;
    let [header, encoded, _, _, whole] = &blocks[..] else { bail!("RFC 7519, 6.1: {} blocks", blocks.len()) };
    cases.base("header", header.as_bytes(), encoded);
    let written = json!({ "op": "jwt write", "keys": [], "header": header, "claims": text_of(claims)? });
    cases.add("write", written, json!({ "jwt": whole }));
    cases.add("refused", check(whole, 0), no_result());
    let mut taken = check(whole, 0);
    taken["takes unsecured"] = json!(true);
    cases.add("check", taken, same);
    Ok(())
}

/// RFC 7638, 3.1: what a thumbprint is made of, and the thumbprint.
fn thumbprint(text: &Text, cases: &mut Cases) -> Result<()> {
    cases.at(text, "3.1");
    let (blocks, lists) = (text.blocks("3.1")?, text.lists("3.1")?);
    let ([own, input, written], [listed, digest]) = (&blocks[..], &lists[..]) else {
        bail!("RFC 7638, 3.1: {} blocks and {} lists", blocks.len(), lists.len())
    };
    ensure!(listed == input.as_bytes(), "RFC 7638, 3.1: the octets are those of another text");
    let made = json!({ "input": input, "thumbprint": written });
    cases.add("thumbprint", json!({ "op": "key thumbprint", "key": { "jwk": key(own)? } }), made);
    cases.base("digest", digest, written);
    Ok(())
}

/// RFC 8037, A.1 to A.5: a key of Ed25519, its thumbprint, and a signature.
fn octet_keys(text: &Text, cases: &mut Cases) -> Result<()> {
    let all = text.paragraphs("A.1")?;
    let [own, _, secret, _, public] = &all[..] else { bail!("RFC 8037, A.1: {} paragraphs", all.len()) };
    let (own, curve) = (key(own)?, "Ed25519");
    let half = key(text.paragraphs("A.2")?.last().context("no key")?)?;
    for (section, jwk, raw) in [
        ("A.1", &own, json!({ "d": hex(&octets(secret)?), "curve": curve })),
        ("A.2", &half, json!({ "raw": hex(&octets(public)?), "curve": curve })),
    ] {
        cases.at(text, section);
        cases.add("key", json!({ "op": "key formats", "key": { "jwk": jwk } }), json!({ "jwk": jwk }));
        cases.add("octets", json!({ "op": "key formats", "key": raw }), json!({ "jwk": jwk }));
    }

    cases.at(text, "A.3");
    let all = text.paragraphs("A.3")?;
    let [_, input, said] = &all[..] else { bail!("RFC 8037, A.3: {} paragraphs", all.len()) };
    let written = said.split('"').nth(1).context("no thumbprint")?;
    for (what, jwk) in [("private", &own), ("public", &half)] {
        let made = json!({ "input": input, "thumbprint": written });
        cases.add(what, json!({ "op": "key thumbprint", "key": { "jwk": jwk } }), made);
    }
    let words = text.section("A.3")?.join(" ");
    let digest = words.split(|c: char| !c.is_ascii_hexdigit()).find(|part| part.len() == 64);
    cases.base("digest", &octets(digest.context("no digest")?)?, written);

    cases.at(text, "A.4");
    let all = text.paragraphs("A.4")?;
    let [_, header, _, encoded, _, payload, _, body, _, input, _, dump, _, signature, _, whole] = &all[..]
    else {
        bail!("RFC 8037, A.4: {} paragraphs", all.len())
    };
    ensure!(*input == format!("{encoded}.{body}"), "RFC 8037, A.4: the signing input is another one");
    cases.base("header", header.as_bytes(), encoded);
    cases.base("payload", payload.as_bytes(), body);
    cases.base("signature", &octets(dump)?, signature);
    let made = json!({ "op": "jws sign", "keys": [own], "protected text": header, "payload": hex(payload.as_bytes()) });
    cases.add("sign", made, json!({ "jws": whole }));

    cases.at(text, "A.5");
    let given = text.paragraphs("A.5")?;
    ensure!(given.get(1) == Some(whole), "RFC 8037, A.5: another signature than that of A.4");
    let check = |jws: &str| json!({ "op": "jws check", "keys": [half], "jws": jws });
    cases.add("check", check(whole), json!({ "payload": hex(payload.as_bytes()), "signatures": [true] }));
    cases.add("changed", check(&changed(whole)?), no_result());
    Ok(())
}

/// RFC 9964, A: for each set of ML-DSA a key and a signature in JOSE and in COSE. The seed is 32 zeros.
fn lattice_keys(text: &Text, cases: &mut Cases) -> Result<()> {
    for section in ["A.1", "A.2"] {
        let mut objects = Vec::new();
        for line in text.section(section)? {
            match line.as_str() {
                "{" => objects.push(String::from("{")),
                _ if objects.last().is_some_and(|own| !own.ends_with("}}")) => {
                    let own = objects.last_mut().context("no object")?;
                    own.push_str(line.trim());
                    // The end stands alone at the start of a line.
                    own.push_str(if line == "}" { "}" } else { "" });
                }
                _ => {}
            }
        }
        ensure!(objects.len() == 3, "RFC 9964, {section}: {} objects", objects.len());
        for (own, set) in objects.iter().zip(["44", "65", "87"]) {
            let own = own.strip_suffix('}').context("an object without an end")?;
            let own: Value = serde_json::from_str(own).with_context(|| format!("RFC 9964, {section}"))?;
            let field = |name: &str| own[name].as_str().with_context(|| format!("no `{name}`"));
            let (message, signature, public) =
                (field("raw_to_be_signed")?, field("raw_signature")?, field("raw_public_key")?);
            cases.place = format!("{}/{section}/ML-DSA-{set}", text.name);
            if section == "A.1" {
                let (jwk, jws) = (&own["jwk"], field("jws")?);
                cases.add("key", json!({ "op": "key formats", "key": { "jwk": jwk } }), {
                    let mut members = jwk.clone();
                    members.as_object_mut().context("no key")?.remove("kid");
                    json!({ "jwk": members })
                });
                cases.add(
                    "thumbprint",
                    json!({ "op": "key thumbprint", "key": { "jwk": jwk } }),
                    json!({ "thumbprint": jwk["kid"] }),
                );
                let parts: Vec<&str> = jws.split('.').collect();
                let [_, payload, last] = parts[..] else { bail!("RFC 9964, A.1: {} parts", parts.len()) };
                ensure!(
                    hex(jws.rsplit_once('.').context("no signature")?.0.as_bytes()) == message,
                    "RFC 9964, A.1: another signing input"
                );
                cases.base("signature", &octets(signature)?, last);
                cases.base("public", &octets(public)?, jwk["pub"].as_str().context("no `pub`")?);
                let check = |jws: &str| json!({ "op": "jws check", "keys": [jwk], "jws": jws });
                cases.add("check", check(jws), json!({ "signatures": [true] }));
                cases.add("changed", check(&changed(jws)?), no_result());
                ensure!(!payload.is_empty(), "RFC 9964, A.1: no payload");
            } else {
                let cose = field("key")?;
                let read = diagnostic::read(field("key_diag")?).context("RFC 9964, A.2: `key_diag`")?;
                ensure!(
                    hex(&read.encode()?) == cose,
                    "RFC 9964, A.2: the key is another one in its notation"
                );
                let algorithm =
                    [-48, -49, -50][["44", "65", "87"].iter().position(|one| *one == set).unwrap_or(0)];
                cases.add(
                    "key",
                    json!({ "op": "cose key", "cose": cose }),
                    json!({ "type": "private", "algorithm": algorithm }),
                );
                let check = |message: &str| json!({ "op": "cose signature", "cose": cose, "algorithm": algorithm, "message": message, "signature": signature });
                cases.add("check", check(message), json!({ "valid": true }));
                cases.add("changed", check(&format!("{message}00")), json!({ "valid": false }));
                ensure!(cose.contains(public), "RFC 9964, A.2: another public key");
            }
        }
    }
    Ok(())
}

/// Octets in base64url without pads.
fn base64url(own: &[u8]) -> String {
    let digits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    own.chunks(3)
        .flat_map(|three| {
            let bits = three.iter().fold(0u32, |bits, octet| bits << 8 | u32::from(*octet))
                << (8 * (3 - three.len()));
            (0..=three.len()).map(move |at| char::from(digits[(bits >> (18 - 6 * at) & 63) as usize]))
        })
        .collect()
}

/// RFC 9052, C.7: two sets of keys, with how long the file of each is.
fn sets(text: &Text, cases: &mut Cases) -> Result<()> {
    for (section, length) in [("C.7.1", 481), ("C.7.2", 816)] {
        cases.at(text, section);
        let lines = text.section(section)?;
        let whole: String =
            lines.iter().skip_while(|line| line.trim() != "[").map(|line| line.trim()).collect();
        let said = lines.iter().any(|line| line.contains(&format!("is {length} bytes")));
        let set = diagnostic::read(&whole).with_context(|| format!("RFC 9052, {section}"))?;
        let own = set.encode()?;
        ensure!(said && own.len() == length, "RFC 9052, {section}: {} octets", own.len());
        let diagnostic::Item::Array(all) = set else { bail!("RFC 9052, {section}: no set") };
        let keys = all.iter().map(|one| {
            let diagnostic::Item::Map(pairs) = one else { bail!("RFC 9052, {section}: no key") };
            let at = |label: i128| {
                pairs.iter().find(|(key, _)| *key == diagnostic::Item::Integer(label)).map(|(_, value)| value)
            };
            let bytes = |label: i128| match at(label) {
                Some(diagnostic::Item::Bytes(own)) => Some(base64url(own)),
                _ => None,
            };
            let mut own = match (at(1), at(-1)) {
                (Some(diagnostic::Item::Integer(2)), Some(diagnostic::Item::Integer(curve))) => {
                    let curve = match curve {
                        1 => "P-256",
                        3 => "P-521",
                        other => bail!("the curve {other}"),
                    };
                    json!({ "kty": "EC", "crv": curve, "x": bytes(-2), "y": bytes(-3) })
                }
                (Some(diagnostic::Item::Integer(4)), _) => json!({ "kty": "oct", "k": bytes(-1) }),
                _ => bail!("RFC 9052, {section}: a key of another type"),
            };
            if let Some(d) = bytes(-4) {
                own["d"] = json!(d);
            }
            Ok(own)
        });
        let keys = keys.collect::<Result<Vec<_>>>()?;
        cases.add("set", json!({ "op": "key set", "cose": hex(&own) }), json!({ "jwks": keys }));
    }
    Ok(())
}

/// RFC 8949: the items of its appendix A with their octets, the octets of F.1 that are no items, and the two orders of keys (4.2.1, 4.2.3).
fn items(text: &Text, cases: &mut Cases) -> Result<()> {
    let mut rows: Vec<(String, String)> = Vec::new();
    let mut is_new = true;
    for line in text.section("A")?.iter().map(|line| line.trim()).filter(|line| line.starts_with(['|', '+']))
    {
        if line.starts_with('+') {
            is_new = true;
            continue;
        }
        // A cell may have a line over the next one's: no text in them has one itself.
        let cells: Vec<&str> = line.trim_matches('|').split('|').map(str::trim).collect();
        let [notation, octets] = cells[..] else { bail!("RFC 8949, A: `{line}`") };
        match rows.last_mut().filter(|_| !is_new) {
            Some((first, second)) => {
                first.push(' ');
                first.push_str(notation);
                second.push_str(octets);
            }
            None => rows.push((notation.to_string(), octets.to_string())),
        }
        is_new = false;
    }
    ensure!(rows.first().is_some_and(|(first, _)| first == "Diagnostic"), "RFC 8949, A: no table");
    ensure!(rows.len() == 82, "RFC 8949, A: {} rows", rows.len());
    cases.at(text, "A");
    let mut seen: Vec<(Value, String)> = Vec::new();
    for (at, (notation, written)) in rows.iter().enumerate().skip(1) {
        let own = written.strip_prefix("0x").with_context(|| format!("RFC 8949, A: `{written}`"))?;
        let item = diagnostic::read(notation.trim()).with_context(|| format!("RFC 8949, A: `{notation}`"))?;
        let value = item.value();
        // A value that stands there twice has its preferred form first, and one with an underscore in its notation has another than the one written.
        let before = seen.iter().find(|(other, _)| *other == value).map(|(_, octets)| octets.clone());
        let preferred = match before {
            Some(octets) => octets,
            None if notation.contains('_') => hex(&item.encode()?),
            None => own.to_string(),
        };
        let expected = json!({ "value": value, "as it is": preferred, "deterministic": preferred == own });
        cases.add(&format!("{at}"), json!({ "op": "cbor", "octets": own }), expected);
        seen.push((value, preferred));
        // "Too much data" and "[t]oo little data" (F).
        cases.add(
            &format!("{at}/longer"),
            json!({ "op": "cbor", "octets": format!("{own}00") }),
            no_result(),
        );
        cases.add(
            &format!("{at}/shorter"),
            json!({ "op": "cbor", "octets": &own[..own.len() - 2] }),
            no_result(),
        );
    }

    cases.at(text, "F.1");
    let mut count = 0;
    for paragraph in text.section("F.1")?.split(|line| line.is_empty()) {
        let whole = paragraph.iter().map(|line| line.trim()).collect::<Vec<_>>().join(" ");
        let Some((_, all)) = whole.rsplit_once(":  ") else { continue };
        for own in all.split(',').map(str::trim).filter(|own| !own.is_empty()) {
            count += 1;
            cases.add(
                &format!("{count}"),
                json!({ "op": "cbor", "octets": hex(&octets(own)?) }),
                no_result(),
            );
        }
    }
    ensure!(count == 94, "RFC 8949, F.1: {count} examples");

    for (section, order) in [("4.2.1", "bytewise"), ("4.2.3", "length first")] {
        cases.at(text, section);
        let keys = text.section(section)?.iter().filter_map(|line| line.split_once(", encoded as 0x"));
        let keys: Vec<(String, String)> = keys
            .filter(|(first, _)| first.trim().starts_with(|c: char| c.is_ascii_digit()))
            .map(|(first, second)| {
                let notation = first.split_once(".  ").map_or(first, |(_, own)| own);
                (notation.trim().to_string(), second.trim_end_matches('.').to_string())
            })
            .collect();
        ensure!(keys.len() == 8, "RFC 8949, {section}: {} keys", keys.len());
        for (notation, own) in &keys {
            let made = hex(&diagnostic::read(notation)?.encode()?);
            ensure!(made == *own, "RFC 8949, {section}: {notation} is {made} and not {own}");
        }
        let map = |keys: &mut dyn Iterator<Item = &(String, String)>| {
            keys.fold(String::from("a8"), |all, (_, key)| format!("{all}{key}00"))
        };
        let request = json!({ "op": "cbor", "octets": map(&mut keys.iter().rev()) });
        cases.add("order", request, json!({ order: map(&mut keys.iter()) }));
    }
    Ok(())
}

/// Web Authentication Level 3, 6.5.1.1: the key of a credential in the form of CTAP2, which is read, and written again as the same octets.
fn credentials(inputs: &Inputs, cases: &mut Cases) -> Result<()> {
    let path = inputs.directory("webauthn-3")?.join("spec.html");
    let own = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let (_, rest) = own
        .split_once("id=\"sctn-encoded-credPubKey-examples\"")
        .context("Web Authentication has no such section")?;
    let (section, _) = rest.split_once("<h4").context("the section has no end")?;
    // The others have names where a key has octets. This one is octets alone, behind the link to itself.
    let blocks = section
        .split("<pre class=\"example\"")
        .skip(1)
        .filter_map(|block| block.split_once("</a>")?.1.split_once("</pre>"));
    let blocks: Vec<&str> = blocks.map(|(block, _)| block).collect();
    let [block] = blocks[..] else { bail!("Web Authentication, 6.5.1.1: {} blocks", blocks.len()) };
    let own = hex(&octets(block)?);
    cases.place = "webauthn-3/6.5.1.1".into();
    let expected = json!({ "type": "public", "algorithm": -7, "for credentials": true, "written": own });
    cases.add("key", json!({ "op": "cose key", "cose": own }), expected);
    cases.add(
        "canonical",
        json!({ "op": "cbor", "octets": own }),
        json!({ "ctap": true, "major type first": own }),
    );
    Ok(())
}

/// The cases of all of these texts.
pub fn cases(inputs: &Inputs) -> Result<Vec<Case>> {
    let mut cases = Cases { all: Vec::new(), place: String::new() };
    let first = Text::read(inputs, "rfc7515")?;
    for name in TEXTS {
        let text = Text::read(inputs, name)?;
        let all = &mut cases;
        match name {
            "rfc7515" => signatures(&text, all),
            "rfc7517" => keys(&text, all),
            "rfc7519" => tokens(&text, &first, all),
            "rfc7638" => thumbprint(&text, all),
            "rfc8037" => octet_keys(&text, all),
            "rfc8949" => items(&text, all),
            "rfc9052" => sets(&text, all),
            "rfc9964" => lattice_keys(&text, all),
            other => bail!("nothing here reads {other}"),
        }
        .with_context(|| format!("the examples of {name}"))?;
    }
    credentials(inputs, &mut cases).context("the examples of webauthn-3")?;
    Ok(cases.all)
}
