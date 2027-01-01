//! Messages of CMS and the keys in them, as the texts print them (spec 063 FR20): RC2 (RFC 2268, 5), a key from a Diffie-Hellman secret (RFC 2631, 2.1.6 and 2.1.7; RFC 3565, 2.3.1), the wraps of RFC 3211, 3 and RFC 3217, 4.4, and RFC 4134 with its
//! messages, certificates, lists and keys. `corrected` has what errata print in place of two of them.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs};
use rfc_text::errata;
use serde_json::{Value, json};

use crate::judge::{another, no_result};
use crate::worked::{Asked, Parts, both_ways, digits, fields, is_hex, steps};
use crate::{ascii_der, files};

/// The eight vectors of RFC 2268, 5. The last one goes over a page, and so stands in two figures.
pub fn rc2(parts: &Parts) -> Result<Vec<Asked>> {
    let figures = parts.figures("5");
    let mut asked = Vec::new();
    for (i, (place, text)) in figures.iter().enumerate().filter(|(_, (_, text))| text.contains("Key =")) {
        let whole = match figures.get(i + 1) {
            Some((_, next)) if !text.contains("Plaintext") => format!("{text} {next}"),
            _ => text.to_string(),
        };
        let all = fields(
            &whole,
            &[
                "Key length (bytes) =",
                "Effective key length (bits) =",
                "Key =",
                "Plaintext =",
                "Ciphertext =",
            ],
        )?;
        let (size, bits): (usize, u32) = (all[0].parse()?, all[1].parse()?);
        let key = digits(all[2]);
        ensure!(key.len() == 2 * size, "{place}: a key of {} digits", key.len());
        asked.extend(both_ways(
            place,
            &json!({ "op": "rc2", "key": key, "bits": bits }),
            &digits(all[3]),
            &digits(all[4]),
        ));
    }
    ensure!(asked.len() == 16, "{} questions", asked.len());
    Ok(asked)
}

/// The octets of a figure: its words of two digits. Behind a `;` stand remarks, in which no word is one.
fn octets(text: &str) -> String {
    let own = text.replace('=', " ");
    own.split_whitespace().filter(|word| word.len() == 2 && is_hex(word)).collect::<String>().to_lowercase()
}

/// A key from a secret, with what is hashed for it (RFC 2631, 2.1.6 and 2.1.7; RFC 3565, 2.3.1.1 and 2.3.1.2). The key is the beginning of the digests that the text prints, as long as it says. What it prints as the key is that, too, but for the
/// second one of RFC 3565, which has 28 octets of the 32 (`docs/spec-issues/rfc3565-key-of-28-octets.md`).
pub fn key_material(parts: &Parts) -> Result<Vec<Asked>> {
    // The identifiers by the octets that the text has for them, with how long their keys are.
    let wraps = [
        ("060b2a864886f70d0109100306", "1.2.840.113549.1.9.16.3.6", 24),
        ("060b2a864886f70d0109100307", "1.2.840.113549.1.9.16.3.7", 16),
        ("060960864801650304 0105", "2.16.840.1.101.3.4.1.5", 16),
        ("060960864801650304 012d", "2.16.840.1.101.3.4.1.45", 32),
    ];
    let mut asked = Vec::new();
    for section in parts.sections() {
        let all: Vec<&str> = parts.of(&section).map(|(_, _, text)| text.as_str()).collect();
        let secret = octets(all[0].split_once("bytes").context("no secret")?.1);
        // The figure behind a sentence that announces it.
        let behind = |says: &'static str| {
            all.windows(2).filter(move |pair| pair[0].contains(says)).map(|pair| pair[1])
        };
        let party = behind("partyAInfo used is the").next().map(octets);
        let mut inputs: Vec<String> = Vec::new();
        for text in all.iter().filter(|text| text.contains(';')) {
            match inputs.last_mut().filter(|_| !text.contains("; ZZ")) {
                // What is hashed goes over a page.
                Some(last) => last.push_str(&octets(text)),
                None => inputs.push(octets(text)),
            }
        }
        let digests: String = behind("And the output is the").map(octets).collect();
        let (_, wrap, size) = wraps
            .iter()
            .find(|(id, ..)| inputs.iter().all(|own| own.contains(&id.replace(' ', ""))))
            .with_context(|| format!("{section}: no key wrap"))?;
        ensure!(digests.len() == 40 * inputs.len(), "{section}: {} digits of digests", digests.len());
        let key = &digests[..2 * size];
        let (place, _, printed) =
            parts.of(&section).filter(|(.., text)| text.contains('=')).last().context("no key")?;
        // `K1'=a0 96 … K2'=4d 90 …`
        let printed = octets(printed);
        let length = if section == "2.3.1.2" { 2 * 28 } else { key.len() };
        ensure!(printed == key[..length], "{section}: the text has another key");
        let mut request =
            json!({ "op": "cms key", "ask": "derive", "secret": secret, "wrap": wrap, "size": size });
        if let Some(party) = party {
            request["party"] = json!(party);
        }
        asked.push((place.clone(), request, json!({ "key": key, "inputs": inputs })));
    }
    ensure!(asked.len() == 2, "{} examples", asked.len());
    Ok(asked)
}

/// A password, the key of it, and a key under that one (RFC 3211, 3), with DES and with Triple DES.
pub fn wrapped_twice(parts: &Parts) -> Result<Vec<Asked>> {
    let figures = parts.figures("3");
    let mut asked = Vec::new();
    let mut key = String::new();
    let mut cek = (String::new(), String::new(), String::new());
    let (mut iv, mut once) = (String::new(), None);
    let mut given = (String::new(), String::new(), 0);
    for (place, text) in figures {
        let words: Vec<&str> = text.split_whitespace().collect();
        let word = |own: &str| own.len() == 2 && is_hex(own);
        if text.starts_with("input ") {
            // `input 70 61 … passphrase: "password" input salt: 12 34 … iterations: 5`; with the longer one the name stands between its octets.
            let (password, rest) = text.split_once("input salt:").context("no salt")?;
            let password = password.split('"').next().unwrap_or_default();
            let (salt, rounds) = rest.split_once("iterations:").context("no iterations")?;
            given = (octets(password), octets(salt), rounds.trim().parse()?);
        } else if text.starts_with("output ") {
            let (own, answer) = text.split_once("known answer:").unwrap_or((text, ""));
            key = octets(&own.replace("3DES", " "));
            let request = json!({ "op": "pbkdf2", "hash": "SHA-1", "password": given.0, "salt": given.1, "iterations": given.2, "size": key.len() / 2 });
            asked.push((place.into(), request, json!({ "key": key })));
            if !answer.is_empty() {
                // DES is Triple DES with one key three times.
                let request = json!({ "op": "block cipher", "cipher": "des-ede3", "mode": "ecb", "key": key.repeat(3), "text": "00".repeat(8) });
                asked.push((place.into(), request, json!({ "text": octets(answer) })));
            }
        } else if text.starts_with("length byte:") {
            let all = fields(text, &["length byte:", "key check:", "CEK:", "padding:"])?;
            cek = (octets(all[2]), octets(all[3]), octets(&all.join(" ")));
        } else if text.starts_with("complete ") {
            ensure!(octets(text) == cek.2, "{place}: another block than its parts make");
        } else if let Some(own) = text.strip_prefix("IV:") {
            iv = octets(own);
        } else if text.contains("encr. ") {
            // `first encr. …  second encr. …`, in one figure or in two.
            for own in text.split("encr. ").skip(1) {
                let own = octets(own);
                let Some(first) = once.take() else {
                    once = Some(own);
                    continue;
                };
                let request =
                    steps("wrap twice", json!({ "key": key, "iv": iv, "text": cek.0, "aad": cek.1 }));
                let expected = json!({ "0": cek.2, "1": first, "2": own });
                asked.push((place.into(), request, expected));
                // The identifier of the wrap with the cipher and its vector, as the element below says it: DES or Triple DES.
                let cipher = if key.len() == 16 { "06052b0e030207" } else { "06082a864886f70d0307" };
                let inside = element("30", &format!("{cipher}{}", element("04", &iv)));
                let wrap = element("30", &format!("060b2a864886f70d0109100309{inside}"));
                let request = |ask: &str, text: &str| json!({ "op": "cms key", "ask": ask, "wrap": wrap, "key": key, "text": text, "random": cek.1 });
                asked.push((place.into(), request("wrap", &cek.0), json!({ "wrapped": own })));
                asked.push((place.into(), request("unwrap", &own), json!({ "text": cek.0 })));
                // The first octet turned is the check value of another key.
                let turned = format!("{:02x}{}", u8::from_str_radix(&own[..2], 16)? ^ 1, &own[2..]);
                asked.push((place.into(), request("unwrap", &turned), no_result()));
            }
        } else {
            ensure!(words.iter().any(|own| word(own)) && text.contains("PWRI-KEK"), "{place} isn't read");
            ensure!(octets(text).contains(&iv), "{place} has another vector");
        }
    }
    ensure!(asked.len() == 12, "{} questions", asked.len());
    Ok(asked)
}

/// An element of DER around some octets, both as digits.
fn element(tag: &str, inside: &str) -> String {
    let size = inside.len() / 2;
    let length = match size {
        0..128 => format!("{size:02x}"),
        128..256 => format!("81{size:02x}"),
        _ => format!("82{size:04x}"),
    };
    format!("{tag}{length}{inside}")
}

/// A key wrapped by RC2, with all that comes before it: both ways.
fn rc2_wrapped(place: &str, bits: u32, all: &[String]) -> Result<Vec<Asked>> {
    let [cek, kek, lcek, pad, padded, icv, whole, iv, temps @ .., result] = all else {
        bail!("{place}: {} values", all.len())
    };
    let request = steps("rc2 wrap", json!({ "key": kek, "bits": bits, "iv": iv, "text": cek, "aad": pad }));
    let mut expected = json!({ "0": lcek, "1": padded, "2": icv, "3": whole, "7": result });
    for (i, temp) in temps.iter().enumerate().filter(|(_, own)| !own.is_empty()) {
        expected[(4 + i).to_string()] = json!(temp);
    }
    Ok(vec![(place.to_string(), request, expected)])
}

/// The wrapped key of RFC 3217, 4.4. Its key counts with 40 bits, as erratum 639 says, and TEMP1 and TEMP2 have `ffe8` where the erratum and TEMP3 have `ff8e`: those two are asked as the erratum has them.
pub fn rc2_wrap(parts: &Parts) -> Result<Vec<Asked>> {
    let [(place, text)] = parts.figures("4.4")[..] else { bail!("not one figure") };
    let names = [
        "CEK:",
        "KEK:",
        "LENGTH:",
        "LCEK:",
        "PAD:",
        "LCEKPAD:",
        "ICV:",
        "LCEKPADICV:",
        "IV:",
        "TEMP1:",
        "TEMP2:",
        "TEMP3:",
        "RESULT:",
    ];
    let mut all: Vec<String> = fields(text, &names)?.into_iter().map(digits).collect();
    ensure!(all[2] == "10", "{place}: another length");
    for temp in &mut all[9..=10] {
        ensure!(temp.contains("9effe89932"), "{place}: the text has other digits than it had");
        temp.clear();
    }
    all.remove(2);
    rc2_wrapped(place, 40, &all)
}

/// What is in a signed mail: the octets that are signed, with the ends of lines that mail has, and the signature (RFC 1847, 2.1).
pub fn signed_parts(mail: &str) -> Result<(String, String)> {
    let (_, rest) = mail.split_once("boundary=\"").context("no boundary")?;
    let border = format!("--{}", rest.split('"').next().unwrap_or_default());
    let parts: Vec<&str> = mail.split(&border).collect();
    let [_, content, signature, _] = parts[..] else { bail!("{} parts", parts.len()) };
    let content = content.strip_prefix('\n').and_then(|own| own.strip_suffix('\n')).context("no content")?;
    Ok((content.replace("\r\n", "\n").replace('\n', "\r\n"), body(signature)?))
}

/// The octets of a part in base64, behind its fields.
fn body(part: &str) -> Result<String> {
    let (_, own) = part.trim_start().split_once("\n\n").context("no body")?;
    files::base64(own)
}

/// Digits as octets.
fn of_digits(own: &str) -> Result<Vec<u8>> {
    (0..own.len() / 2).map(|i| Ok(u8::from_str_radix(&own[2 * i..2 * i + 2], 16)?)).collect()
}

fn to_digits(own: &[u8]) -> String {
    own.iter().map(|octet| format!("{octet:02x}")).collect()
}

/// An INTEGER in digits of base 10 (X.690, 8.3): a serial number can have 20 octets (RFC 5280, 4.1.2.2), and one of PKITS is negative.
fn number(own: &[u8]) -> String {
    if own.first().is_some_and(|first| *first >= 128) {
        // The octets of the other number: each bit turned, and one added from the last octet on.
        let mut other: Vec<u8> = own.iter().map(|octet| !octet).collect();
        for octet in other.iter_mut().rev() {
            *octet = octet.wrapping_add(1);
            if *octet != 0 {
                break;
            }
        }
        // With a 0 in front it is no negative one.
        other.insert(0, 0);
        return format!("-{}", number(&other));
    }
    // The digits from the last one on.
    let mut digits = vec![0u32];
    for octet in own {
        let mut carry = u32::from(*octet);
        for digit in &mut digits {
            carry += *digit * 256;
            *digit = carry % 10;
            carry /= 10;
        }
        while carry > 0 {
            digits.push(carry % 10);
            carry /= 10;
        }
    }
    digits.iter().rev().filter_map(|digit| char::from_digit(*digit, 10)).collect()
}

/// The serial number by which the only signer of a message names its certificate: in SignedData the last part is the signers, and a SignerInfo has the issuer and the number behind its version (RFC 5652, 5.1 and 5.3).
pub fn signer(message: &str) -> Result<String> {
    let message = of_digits(message)?;
    let signed = ascii_der::at(&message, &[0, 1, 0]).context("no SignedData")?;
    let last = (3..6)
        .rev()
        .find_map(|i| ascii_der::at(signed.inside, &[i, 0, 1, 1]))
        .context("nobody has signed")?;
    Ok(number(last.inside))
}

/// The files of RFC 4134, B, by their names, each with its place.
struct Files(BTreeMap<String, (String, String)>);

impl Files {
    fn read(parts: &Parts) -> Result<Files> {
        let mut all = BTreeMap::new();
        for (place, _, text) in parts.of("B") {
            // `|* Example 4.1.bin |>4.1.bin |MIID… |… |<4.1.bin`; between them stand only headings with asterisks.
            let Some((_, own)) = text.split_once("|>") else {
                ensure!(
                    ["From Section", "Rest of the sections", "***"].iter().any(|own| text.starts_with(own)),
                    "{place} isn't read"
                );
                continue;
            };
            let (own, end) = own.split_once("|<").with_context(|| format!("{place} has no end"))?;
            let (name, written) = own.split_once(' ').with_context(|| format!("{place} has no name"))?;
            // The heading of the next one can stand right behind it.
            let mut end = end.split_whitespace();
            ensure!(
                end.next() == Some(name) && end.all(|own| own.starts_with("***")),
                "{place} ends otherwise"
            );
            all.insert(name.to_string(), (place.clone(), files::base64(&written.replace('|', ""))?));
        }
        ensure!(all.len() == 40, "{} files", all.len());
        Ok(Files(all))
    }

    fn of(&self, name: &str) -> Result<&(String, String)> {
        self.0.get(name).with_context(|| format!("no file `{name}`"))
    }

    fn octets(&self, name: &str) -> Result<String> {
        Ok(self.of(name)?.1.clone())
    }

    /// A mail.
    fn text(&self, name: &str) -> Result<String> {
        Ok(String::from_utf8(of_digits(&self.of(name)?.1)?)?)
    }

    /// A part of a file by its place.
    fn part(&self, name: &str, path: &[usize]) -> Result<(String, Vec<u8>)> {
        let own = of_digits(&self.octets(name)?)?;
        let found = ascii_der::at(&own, path).with_context(|| format!("{name} has no part {path:?}"))?;
        Ok((to_digits(found.whole), found.inside.to_vec()))
    }

    /// How a signature names a certificate by its number.
    fn serial(&self, certificate: &str) -> Result<Value> {
        Ok(json!({ "serial": number(&self.part(certificate, &[0, 0, 1])?.1) }))
    }

    fn signer(&self, certificate: &str) -> Result<Value> {
        Ok(json!({ "signer": self.serial(certificate)?, "valid": true, "time": null }))
    }
}

const ALICE_DSS: &str = "AliceDSSSignByCarlNoInherit.cer";
const ALICE_RSA: &str = "AliceRSASignByCarl.cer";
const BOB: &str = "BobRSASignByCarl.cer";
const DIANE_DSS: &str = "DianeDSSSignByCarlInherit.cer";
const DIANE_RSA: &str = "DianeRSASignByCarl.cer";
const CARL_DSS: &str = "CarlDSSSelf.cer";
const CARL_RSA: &str = "CarlRSASelf.cer";

/// January 1, 2003, when every certificate of RFC 4134 holds.
const NOW: i64 = 1_041_379_200;

/// Noon less 21 minutes of May 14, 2003: 15:39 of the universal time, which 4.4 has as the time of its signature.
const SIGNED_AT: i64 = 1_052_926_740;

/// RFC 4134: every file of its appendix is asked for what the text says of it.
pub fn messages(parts: &Parts) -> Result<Vec<Asked>> {
    let all = Files::read(parts)?;
    let content = all.octets("ExContent.bin")?;
    ensure!(content == digits(parts.get("2.1/5")?), "the content is another one in 2.1");
    let mut asked = Vec::new();
    let mut ask = |name: &str, request: Value, expected: Value| -> Result<()> {
        asked.push((all.of(name)?.0.clone(), request, expected));
        Ok(())
    };
    for (hash, place) in [("MD5", "2.1/7"), ("SHA-1", "2.1/9")] {
        let request = json!({ "op": "digest", "hash": hash, "message": content });
        ask("ExContent.bin", request, json!({ "digest": digits(parts.get(place)?) }))?;
    }
    // A private key has the public one of its certificate. Diane's for DSS has Carl's parameters, as her certificate says by having none.
    let diane =
        element("30", &(all.part(CARL_DSS, &[0, 0, 6, 0])?.0 + &all.part(DIANE_DSS, &[0, 0, 6, 1])?.0));
    for (key, certificate) in [
        ("AlicePrivDSSSign.pri", ALICE_DSS),
        ("AlicePrivRSASign.pri", ALICE_RSA),
        ("BobPrivRSAEncrypt.pri", BOB),
        ("CarlPrivDSSSign.pri", CARL_DSS),
        ("CarlPrivRSASign.pri", CARL_RSA),
        ("DianePrivDSSSign.pri", DIANE_DSS),
        ("DianePrivRSASignEncrypt.pri", DIANE_RSA),
    ] {
        let public =
            if certificate == DIANE_DSS { diane.clone() } else { all.part(certificate, &[0, 0, 6])?.0 };
        let request = json!({ "op": "key formats", "basic": true, "key": { "pkcs8": all.octets(key)? } });
        ask(key, request, json!({ "spki": public }))?;
    }
    // Certificates below Carl's, and his lists: one has all others, one Carl's own alone, and one nothing.
    for (certificate, carl, kind) in [
        (ALICE_DSS, CARL_DSS, "DSS"),
        (DIANE_DSS, CARL_DSS, "DSS"),
        (ALICE_RSA, CARL_RSA, "RSA"),
        (BOB, CARL_RSA, "RSA"),
        (DIANE_RSA, CARL_RSA, "RSA"),
    ] {
        let path = json!({ "op": "certificate path", "certificate": all.octets(certificate)?, "anchors": [all.octets(carl)?], "now": NOW });
        let found = json!({ "path": [all.octets(certificate)?] });
        ask(certificate, path.clone(), found.clone())?;
        for (list, is_good) in [("ForAll", false), ("ForCarl", true), ("Empty", true)] {
            let list = format!("Carl{kind}CRL{list}.crl");
            let mut request = path.clone();
            request["lists"] = json!([all.octets(&list)?]);
            ask(&list, request, if is_good { found.clone() } else { no_result() })?;
        }
    }
    // His own two are signed by themselves.
    for carl in [CARL_DSS, CARL_RSA] {
        let request = json!({ "op": "certificate path", "certificate": all.octets(carl)?, "anchors": [all.octets(carl)?], "now": NOW });
        ask(carl, request, json!({ "path": [all.octets(carl)?] }))?;
    }
    // Plain data, in BER and in DER (3), and a message of it made here.
    for name in ["3.1.bin", "3.2.bin"] {
        let request = json!({ "op": "cms read", "message": all.octets(name)? });
        ask(name, request, json!({ "type": "data", "content": content, "same": name == "3.2.bin" }))?;
    }
    let made = json!({ "op": "cms make", "as": "data", "content": content });
    ask("3.2.bin", made, json!({ "message": all.octets("3.2.bin")? }))?;
    // Signed data (4).
    let verify = |name: &str, all: &Files| -> Result<Value> {
        let certificates = [ALICE_DSS, ALICE_RSA, DIANE_DSS, CARL_DSS].map(|own| all.octets(own));
        let certificates = certificates.into_iter().collect::<Result<Vec<_>>>()?;
        Ok(json!({ "op": "cms verify", "message": all.octets(name)?, "certificates": certificates }))
    };
    let by = |own: &[&str]| own.iter().map(|own| all.signer(own)).collect::<Result<Vec<Value>>>();
    let mut fancier = all.signer(ALICE_DSS)?;
    fancier["time"] = json!(SIGNED_AT);
    fancier["countersignatures"] = json!([{ "valid": true }]);
    let mut by_key = all.signer(ALICE_DSS)?;
    let certificate = all.octets(ALICE_DSS)?;
    // The extension `subjectKeyIdentifier` has its string in another one.
    let (_, key) = certificate.split_once("0603551d0e04160414").context("no identifier of a key")?;
    by_key["signer"] = json!({ "key": &key[..40] });
    for (name, signatures) in [
        ("4.1.bin", by(&[ALICE_DSS])?),
        ("4.2.bin", by(&[ALICE_RSA])?),
        ("4.3.bin", by(&[ALICE_DSS])?),
        ("4.4.bin", vec![fancier]),
        ("4.5.bin", by(&[ALICE_RSA])?),
        ("4.6.bin", by(&[ALICE_DSS, DIANE_DSS])?),
        ("4.7.bin", vec![by_key]),
        ("4.10.bin", by(&[ALICE_DSS])?),
        ("4.11.bin", vec![]),
    ] {
        let mut request = verify(name, &all)?;
        if name == "4.3.bin" {
            request["content"] = json!(content);
        }
        ask(name, request.clone(), json!({ "signatures": signatures, "degenerate": name == "4.11.bin" }))?;
        // With another content, or without any, no signature is right.
        let message = all.octets(name)?;
        let other = content.replace("616d", "616e");
        if name == "4.3.bin" {
            request["content"] = json!(other);
            ask(name, request.clone(), another(json!({ "signatures": signatures })))?;
            request["content"] = Value::Null;
            ask(name, verify(name, &all)?, no_result())?;
        } else if message.contains(&content) {
            request["message"] = json!(message.replace(&content, &other));
            ask(name, request, another(json!({ "signatures": signatures })))?;
        }
    }
    let sha1 = element("30", "06052b0e03021a0500");
    let rsa = element("30", "06092a864886f70d0101010500");
    let signer = json!({ "certificate": all.octets(ALICE_RSA)?, "key": all.octets("AlicePrivRSASign.pri")?, "digest": sha1, "algorithm": rsa, "bare": true });
    let made = json!({ "op": "cms sign", "content": content, "signers": [signer], "certificates": [all.octets(ALICE_RSA)?] });
    ask("4.2.bin", made, json!({ "message": all.octets("4.2.bin")? }))?;
    let (signed, message) = signed_parts(&all.text("4.8.eml")?)?;
    let mail = json!({ "op": "cms verify", "message": message, "content": to_digits(signed.as_bytes()) });
    ask("4.8.eml", mail, json!({ "signatures": by(&[ALICE_DSS])? }))?;
    let mail = json!({ "op": "cms verify", "message": body(&all.text("4.9.eml")?)? });
    ask("4.9.eml", mail, json!({ "signatures": by(&[ALICE_DSS])? }))?;
    // Envelopes for Bob, and not for Diane (5).
    for name in ["5.1.bin", "5.2.bin", "5.3.eml"] {
        let message = if name == "5.3.eml" { body(&all.text(name)?)? } else { all.octets(name)? };
        let open = |certificate: &str, key: &str| -> Result<Value> {
            Ok(
                json!({ "op": "cms open", "message": message, "keys": [{ "certificate": all.octets(certificate)?, "key": all.octets(key)? }] }),
            )
        };
        ask(name, open(BOB, "BobPrivRSAEncrypt.pri")?, json!({ "content": content }))?;
        ask(name, open(DIANE_RSA, "DianePrivRSASignEncrypt.pri")?, no_result())?;
    }
    // Digested data (6), and encrypted data with the key that the text has for the first one (7).
    let digested = all.octets("6.0.bin")?;
    ask("6.0.bin", json!({ "op": "cms open", "message": digested }), json!({ "content": content }))?;
    let wrong = digested.replace(&content, &content.replace("616d", "616e"));
    ask("6.0.bin", json!({ "op": "cms open", "message": wrong }), no_result())?;
    let digest = element("30", "06052b0e03021a");
    let made = json!({ "op": "cms make", "as": "digested", "content": content, "digest": digest });
    ask("6.0.bin", made, json!({ "message": digested }))?;
    let key = digits(parts.get("7.1/4")?);
    for name in ["7.1.bin", "7.2.bin"] {
        let request = json!({ "op": "cms open", "message": all.octets(name)?, "key": key });
        ask(name, request, json!({ "content": content }))?;
    }
    let unprotected = json!({ "op": "cms read", "message": all.octets("7.2.bin")? });
    let text = "This is a test General ASN Attribute, number 1.";
    let value = element("04", &to_digits(text.as_bytes()));
    let attribute = json!({ "type": "1.2.5555", "values": [value] });
    ask("7.2.bin", unprotected, json!({ "version": 2, "unprotected": [attribute] }))?;
    ensure!(
        all.0.values().all(|(place, _)| asked.iter().any(|(own, ..)| own == place)),
        "a file without a case"
    );
    Ok(asked)
}

/// What two errata have in place of an example: RC2's wrap with keys that count with 40 and with 128 bits (erratum 639 of RFC 3217), and the envelope of 5.2 as its section shows it (erratum 7125 of RFC 4134).
pub fn corrected(inputs: &Inputs) -> Result<Vec<Case>> {
    let errata = errata::published(inputs.directory(errata::INPUT)?, None, &["rfc3217", "rfc4134"])?;
    let words = |id: u32| {
        Ok::<_, anyhow::Error>(&errata.get(&id).with_context(|| format!("no erratum {id}"))?.becomes)
    };
    let mut asked = Vec::new();
    for own in words(639)?.split("RC2 Effective Key Bits:").skip(1) {
        let bits: u32 = own.split_whitespace().next().unwrap_or_default().parse()?;
        // `LCEK is (17 bytes):` and below it the octets.
        let value = |name: &str| -> Result<String> {
            let mut lines = own.lines().skip_while(|line| {
                line.split_once('(').is_none_or(|(own, _)| own.trim().trim_end_matches(" is") != name)
            });
            lines.next().with_context(|| format!("no {name}"))?;
            Ok(digits(&lines.take_while(|line| !line.trim().is_empty()).collect::<String>()))
        };
        let names = [
            "CEK",
            "KEK",
            "LCEK",
            "PAD",
            "LCEKPAD",
            "ICV",
            "LCEKPADICV",
            "IV",
            "TEMP1",
            "TEMP2",
            "TEMP3",
            "RESULT",
        ];
        let all = names.iter().map(|name| value(name)).collect::<Result<Vec<_>>>()?;
        asked.extend(rc2_wrapped("rfc3217/erratum_639", bits, &all)?);
    }
    let text = std::fs::read_to_string(inputs.directory("rfc4134")?.join("rfc4134.txt"))?;
    // A file of the text by its lines.
    let file = |text: &str, name: &str| -> Result<String> {
        let (_, own) = text.split_once(&format!("|>{name}\n")).with_context(|| format!("no {name}"))?;
        let (own, _) = own.split_once("|<").context("no end")?;
        files::base64(&own.lines().filter_map(|line| line.trim().strip_prefix('|')).collect::<String>())
    };
    let message = file(&words(7125)?.replace("\r\n", "\n"), "5.2.bin")?;
    let keys = json!([{ "certificate": file(&text, BOB)?, "key": file(&text, "BobPrivRSAEncrypt.pri")? }]);
    let request = json!({ "op": "cms open", "message": message, "keys": keys });
    let content = file(&text, "ExContent.bin")?;
    asked.push(("rfc4134/erratum_7125".into(), request, json!({ "content": content })));
    ensure!(asked.len() == 3, "{} examples of errata", asked.len());
    let mut cases: Vec<Case> = Vec::new();
    for (i, (id, request, expected)) in asked.into_iter().enumerate() {
        let id = if i == 1 { format!("{id}/2") } else { id };
        cases.push(Case { id, request, expected });
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR20: a serial number is asked by its digits, however long it is.
    #[test]
    fn numbers_of_any_length() {
        assert_eq!(number(&[]), "0");
        assert_eq!(number(&[0, 200]), "200");
        assert_eq!(number(&[1, 0]), "256");
        assert_eq!(number(&[1, 0, 0, 0, 0, 0, 0, 0, 0]), "18446744073709551616");
        assert_eq!(number(&[0xff]), "-1");
        assert_eq!(number(&[0x80, 0]), "-32768");
    }

    /// spec 063 FR20: what is signed in a mail has the ends of lines of mail, and not the last one before the border.
    #[test]
    fn the_parts_of_a_signed_mail() {
        let mail = "Content-Type: multipart/signed; boundary=\"b\"\n\nwords\n--b\nText: x\r\n\r\nHello.\r\n\n--b\nA: b\n\nAQI=\n\n--b--\n";
        assert_eq!(
            signed_parts(mail).unwrap(),
            ("Text: x\r\n\r\nHello.\r\n".to_string(), "0102".to_string())
        );
    }
}
