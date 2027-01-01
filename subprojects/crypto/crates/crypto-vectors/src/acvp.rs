//! NIST's newer vectors: the files of the server of its Automated Cryptographic Validation Protocol, each with the questions and
//! the answers of one algorithm.

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value, json};

use crate::cavp::{even, number as canonical};
use crate::files::{self, Sorted, Use};
use crate::json::{self, list, number, text};
use crate::judge::{another, judge, no_result};
use crate::landing;

pub struct Acvp;

/// What a test asks. A checkpoint of a chain is called by its number.
type Asked = json::Asked<String>;

/// What asks a test of a file with this algorithm.
type Reader = fn(algorithm: &str, group: &Value, test: &Value) -> Result<Asked>;

/// Who reads the file of an algorithm.
const READ: &[(&str, Reader)] = &[
    ("ACVP-AES-CTR-1.0", aes_ctr),
    ("ACVP-AES-GMAC-1.0", aes_gmac),
    ("ACVP-AES-KW-1.0", aes_wrap),
    ("ACVP-AES-ECB-1.0", chained),
    ("ACVP-AES-CBC-1.0", chained),
    ("ACVP-AES-CBC-CS1-1.0", chained),
    ("ACVP-AES-CBC-CS2-1.0", chained),
    ("ACVP-AES-CBC-CS3-1.0", chained),
    ("ACVP-AES-CFB1-1.0", chained),
    ("ACVP-AES-CFB8-1.0", chained),
    ("ACVP-AES-CFB128-1.0", chained),
    ("ACVP-AES-OFB-1.0", chained),
    ("ACVP-TDES-ECB-1.0", chained),
    ("ACVP-TDES-CBC-1.0", chained),
    ("ACVP-TDES-CFB1-1.0", chained),
    ("ACVP-TDES-CFB8-1.0", chained),
    ("ACVP-TDES-CFB64-1.0", chained),
    ("ACVP-TDES-OFB-1.0", chained),
    ("ACVP-AES-GCM-1.0", aes_gmac),
    ("ACVP-AES-GCM-SIV-1.0", sealed),
    ("ACVP-AES-CCM-1.0", sealed),
    ("ACVP-AES-KWP-1.0", aes_wrap_padded),
    ("ACVP-AES-XTS-1.0", aes_xts),
    ("ACVP-AES-XTS-2.0", aes_xts),
    ("CMAC-AES-1.0", cmac),
    ("CMAC-TDES-1.0", cmac),
    ("cSHAKE-128-1.0", cshake),
    ("cSHAKE-256-1.0", cshake),
    ("KMAC-128-1.0", kmac),
    ("KMAC-256-1.0", kmac),
    ("KDA-HKDF-Sp800-56Cr1", hkdf),
    ("KDA-HKDF-Sp800-56Cr2", hkdf),
    ("PBKDF-1.0", pbkdf2),
    ("ECDSA-KeyGen-1.0", ec_key_pair),
    ("ECDSA-KeyVer-1.0", ec_public_key),
    ("ECDSA-SigGen-1.0", ecdsa_sign),
    ("ECDSA-SigVer-1.0", ecdsa_verify),
    ("ECDSA-KeyGen-FIPS186-5", ec_key_pair),
    ("ECDSA-KeyVer-FIPS186-5", ec_public_key),
    ("ECDSA-SigGen-FIPS186-5", ecdsa_sign),
    ("ECDSA-SigVer-FIPS186-5", ecdsa_verify),
    ("DetECDSA-SigGen-FIPS186-5", ecdsa_sign_deterministic),
    ("KAS-ECC-CDH-Component-1.0", ecc_cdh),
    ("KAS-ECC-CDH-Component-Sp800-56Ar3", ecc_cdh),
    ("KAS-ECC-SSC-Sp800-56Ar3", ecc_scheme),
    ("KAS-FFC-SSC-Sp800-56Ar3", ffc_scheme),
    ("safePrimes-keyGen-1.0", safe_prime_key_pair),
    ("safePrimes-keyVer-1.0", safe_prime_check),
    ("DSA-PQGGen-1.0", dsa_parameters),
    ("DSA-PQGVer-1.0", dsa_parameters_checked),
    ("DSA-KeyGen-1.0", dsa_key_pair),
    ("DSA-SigGen-1.0", dsa_verify),
    ("DSA-SigVer-1.0", dsa_verify),
    ("XECDH-SSC-RFC7748", xecdh),
    ("XECDH-keyGen-RFC7748", xecdh_key_pair),
    ("XECDH-keyVer-RFC7748", xecdh_public_key),
    ("EDDSA-KeyGen-1.0", eddsa_key_pair),
    ("EDDSA-KeyVer-1.0", eddsa_public_key),
    ("EDDSA-SigGen-1.0", eddsa_sign),
    ("EDDSA-SigVer-1.0", eddsa_verify),
    ("RSA-KeyGen-FIPS186-4", rsa_key),
    ("RSA-KeyGen-FIPS186-5", rsa_key),
    ("RSA-SigGen-FIPS186-4", rsa_verify),
    ("RSA-SigVer-FIPS186-4", rsa_verify),
    ("RSA-SigVer-FIPS186-2", rsa_verify),
    ("RSA-signaturePrimitive-1.0", rsa_primitive),
    ("RSA-SignaturePrimitive-2.0", rsa_primitive),
    ("RSA-decryptionPrimitive-1.0", rsa_primitives_together),
    ("RSA-DecryptionPrimitive-Sp800-56Br2", rsa_primitive),
    ("KAS-IFC-SSC-Sp800-56Br2", rsa_secret_values),
    ("KTS-IFC-Sp800-56Br2", rsa_key_transport),
    ("RSA-SigGen-FIPS186-5", rsa_verify),
    ("RSA-SigVer-FIPS186-5", rsa_verify),
    ("ML-KEM-keyGen-FIPS203", ml_kem_key_pair),
    ("ML-KEM-encapDecap-FIPS203", ml_kem),
    ("ML-KEM-encapDecap-FIPS203-tr1", ml_kem),
    ("ML-DSA-keyGen-FIPS204", ml_dsa_key_pair),
    ("ML-DSA-sigGen-FIPS204", ml_dsa_sign),
    ("ML-DSA-sigGen-FIPS204-tr1", ml_dsa_sign),
    ("ML-DSA-sigVer-FIPS204", ml_dsa_verify),
    ("SLH-DSA-keyGen-FIPS205", slh_dsa_key_pair),
    ("SLH-DSA-sigGen-FIPS205", slh_dsa_sign),
    ("SLH-DSA-sigGen-FIPS205-tr1", slh_dsa_sign),
    ("SLH-DSA-sigVer-FIPS205", slh_dsa_verify),
    ("SLH-DSA-sigVer-FIPS205-tr1", slh_dsa_verify),
    ("X-WING-keyGen-1.0", x_wing_key_pair),
    ("X-WING-encapDecap-1.0", x_wing),
];

/// The algorithms that spec 063 has, and the library not yet, by the beginnings of their names.
const NOT_YET: &[(&str, &str)] = &[
    ("TLS-", "TLS's key derivation is not there yet"),
    ("kdf-components-srtp-", "SRTP's key derivation is not there yet"),
];

/// The algorithm that a file is of. Beside it are the same questions without answers, which nothing reads.
fn algorithm(name: &str) -> Option<&str> {
    name.strip_prefix("gen-val/json-files/")?.strip_suffix("/internalProjection.json")
}

fn what(name: &str) -> Option<Use<Reader>> {
    let Some(algorithm) = algorithm(name) else {
        return (name == "README.md")
            .then_some(Use::LeftOut("it says what the files are, and has the license", Some(NO_TEST)));
    };
    if let Some((_, reader)) = READ.iter().find(|(name, _)| *name == algorithm) {
        return Some(Use::Read(*reader));
    }
    NOT_YET.iter().find(|(start, _)| algorithm.starts_with(start)).map(|(_, why)| Use::LeftOut(why, None))
}

/// The files of the five inputs that there are of the server.
fn sorted(inputs: &Inputs) -> Result<Sorted<Reader>> {
    let mut all = files::sort(inputs.directory("acvp")?, what)?;
    for name in ["acvp-slh-dsa", "acvp-groups", "acvp-ciphers", "acvp-signatures"] {
        let more = files::sort(inputs.directory(name)?, what)?;
        all.read.extend(more.read);
        // All have the same README.
        all.left_out.extend(more.left_out.into_iter().filter(|(name, _)| name != "README.md"));
    }
    Ok(all)
}

impl Suite for Acvp {
    fn name(&self) -> &str {
        "acvp"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for found in sorted(inputs)?.read {
            let name = algorithm(&found.name).context("a file of no algorithm")?;
            let reader = found.reader;
            let mut own = json::cases(&found.path, name, |group, test| reader(name, group, test))?;
            // A signature of SLH-DSA takes from 0.2 to 8 seconds, by its parameter set: so a landing can run the quick ones.
            for case in own.iter_mut().filter(|_| name.starts_with("SLH-DSA-")) {
                let (_, number) = case.id.rsplit_once('/').context("a case without a number")?;
                case.id = format!("{name}/{}/{number}", text(&case.request, "set")?);
            }
            cases.extend(own);
        }
        Ok(cases)
    }

    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        landing::some(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        Ok(sorted(inputs)?.left_out)
    }
}

/// Bytes, which are written with capitals here.
fn hex(value: &Value, name: &str) -> Result<String> {
    Ok(text(value, name)?.to_ascii_lowercase())
}

/// How many bytes there are where a number of bits is given.
fn bytes(value: &Value, name: &str) -> Result<u64> {
    let bits = number(value, name)?;
    ensure!(bits.is_multiple_of(8), "{bits} bits are not whole bytes");
    Ok(bits / 8)
}

fn hash(value: &Value) -> Result<String> {
    let name = text(value, "hmacAlg")?;
    Ok(name.strip_prefix("SHA2-").map_or(name.to_string(), |size| format!("SHA-{size}")))
}

fn is_decryption(group: &Value) -> Result<bool> {
    match text(group, "direction")? {
        "encrypt" => Ok(false),
        "decrypt" => Ok(true),
        other => bail!("a direction `{other}`"),
    }
}

/// Whether a test says that what it gives is right. It says nothing where the answer is asked for.
fn is_right(test: &Value) -> Result<bool> {
    match test.get("testPassed") {
        None => Ok(true),
        Some(passed) => passed.as_bool().context("neither passed nor failed"),
    }
}

/// Counter mode on texts of any number of bits, with the counter blocks of IPsec, whose last 32 bits count (RFC 3686, 4).
fn aes_ctr(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    ensure!(group["rfcTestMode"] == true, "which bits of the counter block count?");
    let (from, to) = if is_decryption(group)? { ("ct", "pt") } else { ("pt", "ct") };
    let request = json!({ "op": "aes-ctr", "key": hex(test, "key")?, "counter": hex(test, "iv")?, "bits": 32,
                          "text": hex(test, from)?, "length": number(test, "payloadLen")? });
    Ok(vec![("".into(), request, json!({ "text": hex(test, to)? }))])
}

/// The cipher, the mode and how many bits a segment of CFB has, in the name of an algorithm.
fn mode_of(algorithm: &str) -> Result<(&'static str, &'static str, u64)> {
    let (cipher, rest) = match algorithm.strip_prefix("ACVP-").and_then(|rest| rest.split_once('-')) {
        Some(("AES", rest)) => ("aes", rest),
        Some(("TDES", rest)) => ("des-ede3", rest),
        _ => bail!("which cipher is `{algorithm}`?"),
    };
    let modes = [
        ("ECB-", "ecb", 0),
        ("CBC-CS1-", "cs1", 0),
        ("CBC-CS2-", "cs2", 0),
        ("CBC-CS3-", "cs3", 0),
        ("CBC-", "cbc", 0),
        ("OFB-", "ofb", 0),
        ("CFB1-", "cfb", 1),
        ("CFB8-", "cfb", 8),
        ("CFB64-", "cfb", 64),
        ("CFB128-", "cfb", 128),
    ];
    let found = modes.iter().find(|(start, ..)| rest.starts_with(start));
    found
        .map(|(_, mode, segment)| (cipher, *mode, *segment))
        .with_context(|| format!("which mode is `{rest}`?"))
}

/// A key, or the three of Triple DES one after the other.
fn key_of(test: &Value) -> Result<String> {
    if test["key1"].is_string() {
        return Ok(hex(test, "key1")? + &hex(test, "key2")? + &hex(test, "key3")?);
    }
    hex(test, "key")
}

/// A text in a mode that chains, and the checkpoints of the tests that chain 1,000 or 10,000 texts: each is a case of its own.
fn chained(algorithm: &str, group: &Value, test: &Value) -> Result<Asked> {
    let (cipher, mode, segment) = mode_of(algorithm)?;
    let decrypt = is_decryption(group)?;
    let (from, to) = if decrypt { ("ct", "pt") } else { ("pt", "ct") };
    let ask = |own: &Value| -> Result<Value> {
        let mut request = json!({ "op": "block cipher", "cipher": cipher, "mode": mode, "key": key_of(own)?, "text": hex(own, from)?,
                                  "decrypt": decrypt });
        if mode != "ecb" {
            request["iv"] = json!(hex(own, "iv")?);
        }
        if segment > 0 {
            request["segment"] = json!(segment);
        }
        if let Some(length) = test["payloadLen"].as_u64() {
            request["length"] = json!(length);
        }
        Ok(request)
    };
    let Some(checkpoints) = test["resultsArray"].as_array() else {
        return Ok(vec![(String::new(), ask(test)?, json!({ "text": hex(test, to)? }))]);
    };
    let of_checkpoint = |(i, own): (usize, &Value)| {
        let mut request = ask(own)?;
        request["op"] = json!("cipher chain");
        request["count"] = json!(if cipher == "aes" { 1_000 } else { 10_000 });
        request["takes the last"] = json!(cipher != "aes" && (decrypt || mode == "ofb"));
        Ok((format!("{i}"), request, json!({ "text": hex(own, to)? })))
    };
    checkpoints.iter().enumerate().map(of_checkpoint).collect()
}

/// GCM-SIV and CCM, whose ciphertexts have the tag behind them.
fn sealed(algorithm: &str, group: &Value, test: &Value) -> Result<Asked> {
    let decrypt = is_decryption(group)?;
    let size = if group["tagLen"].is_u64() { bytes(group, "tagLen")? } else { 16 };
    let whole = hex(test, "ct")?;
    let (text, tag) = whole.split_at(whole.len().checked_sub(2 * size as usize).context("no tag")?);
    let mut request = json!({ "op": "gcm-siv", "key": hex(test, "key")?, "iv": hex(test, "iv")?, "aad": hex(test, "aad")?,
                              "tag size": size, "decrypt": decrypt });
    if algorithm.contains("-CCM-") {
        request["op"] = json!("wide cipher");
        request["cipher"] = json!("aes");
        request["mode"] = json!("ccm");
    }
    let expected = if !decrypt {
        request["text"] = json!(hex(test, "pt")?);
        json!({ "text": text, "tag": tag })
    } else {
        request["text"] = json!(text);
        request["tag"] = json!(tag);
        if is_right(test)? { json!({ "text": hex(test, "pt")? }) } else { no_result() }
    };
    Ok(vec![(String::new(), request, expected)])
}

/// Key wrap with padding (SP 800-38F, 6.3).
fn aes_wrap_padded(algorithm: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut asked = aes_wrap(algorithm, group, test)?;
    for (_, request, _) in &mut asked {
        request["op"] = json!("wide cipher");
        request["cipher"] = json!("aes");
        request["mode"] = json!("wrap padded");
    }
    Ok(asked)
}

/// XTS on one data unit, or on several that are one after the other.
fn aes_xts(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let decrypt = is_decryption(group)?;
    let (from, to) = if decrypt { ("ct", "pt") } else { ("pt", "ct") };
    let length =
        if test["payloadLen"].is_u64() { number(test, "payloadLen")? } else { number(group, "payloadLen")? };
    let unit = test["dataUnitLen"].as_u64().unwrap_or(length);
    let request = json!({ "op": "xts", "cipher": "aes", "key": hex(test, "key")?, "iv": hex(test, "tweakValue")?,
                          "text": hex(test, from)?, "length": length, "unit": unit, "decrypt": decrypt });
    Ok(vec![(String::new(), request, json!({ "text": hex(test, to)? }))])
}

/// CMAC, made and checked.
fn cmac(algorithm: &str, group: &Value, test: &Value) -> Result<Asked> {
    let (cipher, key) =
        if algorithm.contains("TDES") { ("des-ede3", hex(test, "key")?) } else { ("aes", hex(test, "key")?) };
    let mut request = json!({ "op": "cmac", "cipher": cipher, "key": key, "message": hex(test, "message")?,
                              "length": number(group, "msgLen")?, "bits": number(group, "macLen")? });
    let mac = hex(test, "mac")?;
    let expected = match text(group, "direction")? {
        "gen" => json!({ "mac": mac }),
        "ver" => {
            request["op"] = json!("cmac verify");
            request["mac"] = json!(mac);
            json!({ "valid": is_right(test)? })
        }
        other => bail!("a direction `{other}`"),
    };
    Ok(vec![(String::new(), request, expected)])
}

/// A customization, which is a text or a string of bytes.
fn customization(group: &Value, test: &Value) -> Result<String> {
    if group["hexCustomization"] == true {
        return hex(test, "customizationHex");
    }
    Ok(octets(text(test, "customization")?))
}

/// The bytes of a text, in hexadecimal digits.
fn octets(text: &str) -> String {
    text.bytes().map(|byte| format!("{byte:02x}")).collect()
}

/// A string of bits as FIPS 202, B.1 has it in bytes: in the last byte the bits that there are stand lowest. The server's files have them highest in the strings of cSHAKE and KMAC.
fn low_bits(test: &Value, name: &str, length: u64) -> Result<String> {
    let whole = hex(test, name)?;
    let rest = length % 8;
    if rest == 0 {
        return Ok(whole);
    }
    let (start, last) = whole.split_at(whole.len().checked_sub(2).context("a string of no byte")?);
    let last = u8::from_str_radix(last, 16)?;
    ensure!(last.trailing_zeros() as u64 >= 8 - rest, "`{name}` has more than {length} bits");
    Ok(format!("{start}{:02x}", last >> (8 - rest)))
}

/// cSHAKE on messages and outputs of any number of bits, and what its chain of calls gives after each thousand.
fn cshake(algorithm: &str, group: &Value, test: &Value) -> Result<Asked> {
    let strength = if algorithm.contains("-128-") { 128 } else { 256 };
    if let Some(checkpoints) = test["resultsArray"].as_array() {
        let of_checkpoint = |(i, own): (usize, &Value)| {
            let request = json!({ "op": "cshake chain", "strength": strength, "message": hex(test, "msg")?, "rounds": i + 1,
                                  "least": number(group, "minOutLen")?, "most": number(group, "maxOutLen")?, "step": number(group, "outLenIncrement")? });
            Ok((format!("{i}"), request, json!({ "output": low_bits(own, "md", number(own, "outLen")?)? })))
        };
        return checkpoints.iter().enumerate().map(of_checkpoint).collect();
    }
    let (length, bits) = (number(test, "len")?, number(test, "outLen")?);
    let request = json!({ "op": "cshake", "strength": strength, "message": low_bits(test, "msg", length)?, "message length": length,
                          "bits": bits, "name": octets(text(test, "functionName")?),
                          "customization": customization(group, test)? });
    Ok(vec![(String::new(), request, json!({ "output": low_bits(test, "md", bits)? }))])
}

/// KMAC and KMACXOF on keys, messages and outputs of any number of bits.
fn kmac(algorithm: &str, group: &Value, test: &Value) -> Result<Asked> {
    let strength = if algorithm.contains("-128-") { 128 } else { 256 };
    let (key, message, bits) = (number(test, "keyLen")?, number(test, "msgLen")?, number(test, "macLen")?);
    let request = json!({ "op": "kmac", "strength": strength, "key": low_bits(test, "key", key)?, "key length": key,
                          "message": low_bits(test, "msg", message)?, "message length": message, "bits": bits,
                          "customization": customization(group, test)?, "any length": group["xof"] });
    let mac = json!({ "mac": low_bits(test, "mac", bits)? });
    let is_wrong = test["testPassed"] == false;
    Ok(vec![(String::new(), request, if is_wrong { another(mac) } else { mac })])
}

/// GCM, and GMAC, which is GCM without a plaintext (SP 800-38D, 5.2).
fn aes_gmac(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let decrypt = is_decryption(group)?;
    let request = json!({ "op": "aes-gcm", "key": hex(test, "key")?, "iv": hex(test, "iv")?, "aad": hex(test, "aad")?,
                          "text": hex(test, if decrypt { "ct" } else { "pt" })?, "tag": hex(test, "tag")?, "tag size": bytes(group, "tagLen")?,
                          "decrypt": decrypt });
    let expected = match (decrypt, is_right(test)?) {
        (false, true) => json!({ "text": hex(test, "ct")?, "tag": hex(test, "tag")? }),
        (true, true) => json!({ "text": hex(test, "pt")? }),
        (true, false) => no_result(),
        (false, false) => bail!("an encryption that is wrong"),
    };
    Ok(vec![("".into(), request, expected)])
}

/// Key wrap, with the cipher and with its inverse as the function that wraps (SP 800-38F, 5.1).
fn aes_wrap(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let decrypt = is_decryption(group)?;
    let inverse = match text(group, "kwCipher")? {
        "cipher" => false,
        "inverse" => true,
        other => bail!("a cipher `{other}`"),
    };
    let (from, to) = if decrypt { ("ct", "pt") } else { ("pt", "ct") };
    let request = json!({ "op": "aes-kw", "key": hex(test, "key")?, "text": hex(test, from)?, "decrypt": decrypt,
                          "inverse": inverse });
    let expected = if is_right(test)? { json!({ "text": hex(test, to)? }) } else { no_result() };
    Ok(vec![("".into(), request, expected)])
}

/// HKDF as a key agreement uses it (SP 800-56C, 5): on the shared secret, or on two, one after the other (2), and for one key or for
/// several. What a key is for says who the two parties are and how many bits it has.
fn hkdf(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let several = group["multiExpansion"] == true;
    let of = &test[if several { "kdfMultiExpansionParameter" } else { "kdfParameter" }];
    let mut secret = hex(of, "z")?;
    if group["usesHybridSharedSecret"] == true {
        secret += &hex(of, "t")?;
    } else {
        ensure!(of.get("t").is_none(), "a second secret that nobody asks for");
    }
    let mut uses = Vec::new();
    if several {
        for each in list(of, "iterationParameters")? {
            uses.push(json!({ "info": hex(each, "fixedInfo")?, "size": bytes(each, "l")? }));
        }
    } else {
        ensure!(text(of, "fixedInfoPattern")? == "uPartyInfo||vPartyInfo||l", "another pattern");
        ensure!(text(of, "fixedInputEncoding")? == "concatenation", "another encoding");
        let bits = u32::try_from(number(of, "l")?)?;
        let info =
            party(&test["fixedInfoPartyU"])? + &party(&test["fixedInfoPartyV"])? + &format!("{bits:08x}");
        uses.push(json!({ "info": info, "size": bytes(of, "l")? }));
    }
    let request = json!({ "op": "hkdf steps", "hash": hash(of)?, "ikm": secret, "salt": hex(of, "salt")?, "uses": uses });
    let keys = if several { list(test, "dkms")?.clone() } else { vec![test["dkm"].clone()] };
    let keys = keys.iter().map(|key| Ok(key.as_str().context("a key that is no text")?.to_ascii_lowercase()));
    let expected = json!({ "keys": keys.collect::<Result<Vec<String>>>()? });
    Ok(vec![("".into(), request, if is_right(test)? { expected } else { another(expected) })])
}

/// A party by its name and, where it has some, its public key or number of this one agreement.
fn party(party: &Value) -> Result<String> {
    let fields = party.as_object().context("no party")?;
    ensure!(
        fields.keys().all(|name| name == "partyId" || name == "ephemeralData"),
        "a party with more: {fields:?}"
    );
    let ephemeral =
        if fields.contains_key("ephemeralData") { hex(party, "ephemeralData")? } else { String::new() };
    Ok(hex(party, "partyId")? + &ephemeral)
}

fn pbkdf2(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let password: String = text(test, "password")?.bytes().map(|byte| format!("{byte:02x}")).collect();
    let request = json!({ "op": "pbkdf2", "hash": hash(group)?, "password": password, "salt": hex(test, "salt")?,
                          "iterations": number(test, "iterationCount")?, "size": bytes(test, "keyLen")? });
    Ok(vec![("".into(), request, json!({ "key": hex(test, "derivedKey")? }))])
}

/// A hash function of signatures, by NIST's name.
fn signature_hash(group: &Value) -> Result<String> {
    Ok(match text(group, "hashAlg")? {
        "SHAKE-128" => "SHAKE128".to_string(),
        "SHAKE-256" => "SHAKE256".to_string(),
        name => name.strip_prefix("SHA2-").map_or(name.to_string(), |size| format!("SHA-{size}")),
    })
}

/// A number of a test, in pairs of hexadecimal digits as the runner reads them.
fn even_number(value: &Value, name: &str) -> Result<String> {
    Ok(even(&hex(value, name)?))
}

fn ec_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request =
        json!({ "op": "ec public key", "curve": text(group, "curve")?, "d": even_number(test, "d")? });
    let expected = json!({ "x": canonical(&hex(test, "qx")?), "y": canonical(&hex(test, "qy")?) });
    Ok(vec![("".into(), request, expected)])
}

fn ec_public_key(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "ec check", "curve": text(group, "curve")?, "x": even_number(test, "qx")?,
                          "y": even_number(test, "qy")? });
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// The operation of a group of signatures: with SP 800-106's randomized hashing, which nothing in scope signs with (spec 063
/// DEC-3), it has a name of its own, which the runner answers as unsupported.
fn randomized(group: &Value, op: &str) -> Result<String> {
    match group.get("conformance") {
        None | Some(Value::Null) => Ok(op.to_string()),
        Some(Value::String(none)) if none.is_empty() => Ok(op.to_string()),
        Some(Value::String(name)) if name == "SP800-106" => {
            Ok(format!("{op} with SP 800-106's randomized hashing"))
        }
        Some(other) => bail!("a conformance {other}"),
    }
}

/// The operation of a group of signing with ECDSA.
fn signing(group: &Value, op: &str) -> Result<String> {
    ensure!(group["componentTest"] == false, "a component test");
    randomized(group, op)
}

/// Signing, with the number k that the file gives. A component test would give a digest instead of a message.
fn ecdsa_sign(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": signing(group, "ecdsa sign")?, "curve": text(group, "curve")?, "hash": signature_hash(group)?,
                          "d": even_number(group, "d")?, "k": even_number(test, "k")?, "message": hex(test, "message")? });
    let expected = json!({ "r": canonical(&hex(test, "r")?), "s": canonical(&hex(test, "s")?) });
    Ok(vec![("".into(), request, expected)])
}

/// Deterministic ECDSA: the number k that the private key and the message give, and the signature.
fn ecdsa_sign_deterministic(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": signing(group, "ecdsa sign deterministic")?, "curve": text(group, "curve")?, "hash": signature_hash(group)?,
                          "d": even_number(group, "d")?, "message": hex(test, "message")? });
    let expected = json!({ "k": canonical(&hex(test, "k")?), "r": canonical(&hex(test, "r")?),
                           "s": canonical(&hex(test, "s")?) });
    Ok(vec![("".into(), request, expected)])
}

fn ecdsa_verify(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": randomized(group, "ecdsa verify")?, "curve": text(group, "curve")?, "hash": signature_hash(group)?,
                          "x": even_number(test, "qx")?, "y": even_number(test, "qy")?, "message": hex(test, "message")?,
                          "r": even_number(test, "r")?, "s": even_number(test, "s")? });
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// The shared secret of ECDH's primitive (SP 800-56A, 5.7.1.2), with the public key of the server and the private key of the
/// side that is tested.
fn ecc_cdh(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let curve = text(group, "curve")?;
    let request = json!({ "op": "ecdh", "curve": curve, "d": even_number(test, "privateIut")?,
                          "x": even_number(test, "publicServerX")?, "y": even_number(test, "publicServerY")? });
    let expected = if is_right(test)? { json!({ "secret": hex(test, "z")? }) } else { no_result() };
    Ok(vec![("".into(), request, expected)])
}

/// A scheme that the runner answers as unsupported, by its name: MQV, which nothing in scope has (spec 063 DEC-3).
fn of_mqv(scheme: &str) -> Result<Asked> {
    ensure!(scheme.to_ascii_lowercase().contains("mqv"), "the scheme {scheme}");
    Ok(vec![("".into(), json!({ "op": format!("the scheme {scheme} of SP 800-56A") }), json!({}))])
}

/// What a test of a shared secret expects. One that is not passed has another secret than the two keys make.
fn shared(test: &Value) -> Result<Value> {
    let secret = json!({ "secret": hex(test, "z")? });
    Ok(if is_right(test)? { secret } else { another(secret) })
}

/// A scheme over elliptic curves (SP 800-56A, 6). Where a side has one pair of keys, new or not, the secret is that of the primitive alone.
fn ecc_scheme(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let scheme = text(group, "scheme")?;
    let (keys, op) = match scheme {
        "ephemeralUnified" => ("ephemeral", "ecdh ephemeral"),
        "staticUnified" => ("static", "ecdh"),
        _ => return of_mqv(scheme),
    };
    let request = json!({ "op": op, "curve": text(group, "domainParameterGenerationMode")?, "d": even_number(test, &format!("{keys}PrivateIut"))?,
                          "x": even_number(test, &format!("{keys}PublicServerX"))?, "y": even_number(test, &format!("{keys}PublicServerY"))? });
    Ok(vec![("".into(), request, shared(test)?)])
}

/// A scheme over finite fields, in the same way.
fn ffc_scheme(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let scheme = text(group, "scheme")?;
    let keys = match scheme {
        "dhEphem" => "ephemeral",
        "dhStatic" => "static",
        _ => return of_mqv(scheme),
    };
    let request = json!({ "op": "group agreement", "p": even_number(group, "p")?, "q": even_number(group, "q")?, "g": even_number(group, "g")?,
                          "x": even_number(test, &format!("{keys}PrivateIut"))?, "y": even_number(test, &format!("{keys}PublicServer"))? });
    Ok(vec![("".into(), request, shared(test)?)])
}

/// The name that the texts give a group: `MODP-2048` is group 14 of RFC 3526.
fn safe_prime_group(group: &Value) -> Result<&str> {
    Ok(match text(group, "safePrimeGroup")? {
        "MODP-2048" => "modp14",
        "MODP-3072" => "modp15",
        "MODP-4096" => "modp16",
        "MODP-6144" => "modp17",
        "MODP-8192" => "modp18",
        name if name.starts_with("ffdhe") => name,
        other => bail!("which group is `{other}`?"),
    })
}

fn safe_prime_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request =
        json!({ "op": "group public key", "group": safe_prime_group(group)?, "x": even_number(test, "x")? });
    Ok(vec![("".into(), request, json!({ "y": canonical(&hex(test, "y")?) }))])
}

/// Whether two keys are a pair, in a group whose numbers the file has too: they have to be those of its name.
fn safe_prime_check(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let name = safe_prime_group(group)?;
    let own = &group["domainParameters"];
    let numbers = json!({ "p": canonical(&hex(own, "p")?), "q": canonical(&hex(own, "q")?), "g": canonical(&hex(own, "g")?) });
    let request = json!({ "op": "group check", "group": name, "x": even_number(test, "x")?, "y": even_number(test, "y")? });
    Ok(vec![
        ("group".into(), json!({ "op": "group", "group": name }), numbers),
        ("".into(), request, json!({ "valid": is_right(test)? })),
    ])
}

/// A request about DSA with the parameters of a group.
fn dsa(group: &Value, op: &str) -> Result<Value> {
    Ok(
        json!({ "op": op, "p": even_number(group, "p")?, "q": even_number(group, "q")?, "g": even_number(group, "g")? }),
    )
}

fn dsa_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = dsa(group, "dsa public key")?;
    request["x"] = json!(even_number(test, "x")?);
    Ok(vec![("".into(), request, json!({ "y": canonical(&hex(test, "y")?) }))])
}

/// Whether a signature is right (FIPS 186-4, 4.7). The file of signing has signatures that are, without the numbers that they were made with.
fn dsa_verify(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = dsa(group, &randomized(group, "dsa verify")?)?;
    let y = if group.get("y").is_some() { group } else { test };
    request["y"] = json!(even_number(y, "y")?);
    request["hash"] = json!(signature_hash(group)?);
    request["message"] = json!(hex(test, "message")?);
    request["r"] = json!(even_number(test, "r")?);
    request["s"] = json!(even_number(test, "s")?);
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// The curve of a group of XECDH.
fn xecdh_op(group: &Value, op: &'static str) -> Result<String> {
    match text(group, "curve")? {
        "Curve25519" => Ok(op.to_string()),
        "Curve448" => Ok(op.replace("x25519", "x448")),
        other => bail!("which curve is `{other}`?"),
    }
}

/// The shared secret of X25519 or X448 with the private key of the side that is tested (RFC 7748, 6).
fn xecdh(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": xecdh_op(group, "x25519")?, "private": hex(test, "privateIut")?,
                          "public": hex(test, "publicServer")? });
    let expected = if is_right(test)? { json!({ "secret": hex(test, "z")? }) } else { no_result() };
    Ok(vec![("".into(), request, expected)])
}

/// The public key of a private key.
fn xecdh_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": xecdh_op(group, "x25519 public key")?, "private": hex(test, "privateKey")? });
    Ok(vec![("".into(), request, json!({ "public": hex(test, "publicKey")? }))])
}

/// Whether a public key is one: of the right length (RFC 7748, 5).
fn xecdh_public_key(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": xecdh_op(group, "x25519 check")?, "public": hex(test, "publicKey")? });
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// The operation for a group of EdDSA.
fn eddsa_op(group: &Value, op: &str) -> Result<String> {
    let curve = match text(group, "curve")? {
        "ED-25519" => "ed25519",
        "ED-448" => "ed448",
        other => bail!("which curve is `{other}`?"),
    };
    Ok(format!("{curve} {op}"))
}

fn eddsa_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": eddsa_op(group, "public key")?, "private": hex(test, "d")? });
    Ok(vec![("".into(), request, json!({ "public": hex(test, "q")? }))])
}

/// Whether a public key is one: a point that decodes (RFC 8032, 5.1.3).
fn eddsa_public_key(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": eddsa_op(group, "check")?, "public": hex(test, "q")? });
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// Whether the group is of the variants that sign a digest of the message, Ed25519ph and Ed448ph.
fn is_hashed(group: &Value) -> bool {
    group.get("preHash") == Some(&json!(true))
}

/// Signing, which is deterministic: the signature is the file's. A context goes with Ed25519ctx, Ed25519ph, Ed448 and Ed448ph.
fn eddsa_sign(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = json!({ "op": eddsa_op(group, "sign")?, "private": hex(group, "d")?, "message": hex(test, "message")? });
    if is_hashed(group) {
        request["hashed"] = json!(true);
    }
    let context = hex(test, "context")?;
    if !context.is_empty() {
        request["context"] = json!(context);
    }
    Ok(vec![("".into(), request, json!({ "signature": hex(test, "signature")? }))])
}

fn eddsa_verify(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = json!({ "op": eddsa_op(group, "verify")?, "public": hex(test, "q")?, "message": hex(test, "message")?,
                              "signature": hex(test, "signature")? });
    if is_hashed(group) {
        request["hashed"] = json!(true);
    }
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// A key of RSA from its primes and e, with what its second form has besides them (RFC 8017, 3.2). How the primes came from the
/// seed is FIPS 186-5's, A.1, which leaves an implementation the choice (spec 063 FR14).
/// Bases for a test of primality. The server's files say nothing of theirs, and for the numbers in them these tell a composite number as well as any.
pub const BASES: [&str; 8] = ["02", "03", "05", "07", "0b", "0d", "11", "13"];

/// How the primes of a key were made, by FIPS 186-5's names and by those of the sections of FIPS 186-4.
fn prime_method(group: &Value) -> Result<&'static str> {
    Ok(match text(group, "randPQ")? {
        "provable" | "B.3.2" => "provable",
        "probable" | "B.3.3" => "probable",
        "provableWithProvableAux" | "B.3.4" => "provable with provable divisors",
        "probableWithProvableAux" | "B.3.5" => "probable with provable divisors",
        "probableWithProbableAux" | "B.3.6" => "probable with probable divisors",
        other => bail!("no method `{other}`"),
    })
}

/// A key from its primes, and the primes from the seed and from the numbers of the generator (FIPS 186-5, A.1; FIPS 186-4, B.3). Where neither is there, the primes that somebody made are checked.
fn rsa_key(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let method = prime_method(group)?;
    let known = text(test, "p").is_ok_and(|p| !p.is_empty());
    let mut asked = Vec::new();
    // The tests of known answers have two numbers that came from a generator, and whether primes come of them.
    if group["testType"] == "KAT" {
        let request = json!({ "op": "rsa primes", "bits": number(group, "modulo")?, "e": even_number(test, "e")?, "method": method,
                              "bases": BASES, "trial division": 2_000, "draws": [even_number(test, "p")?, even_number(test, "q")?] });
        let right = is_right(test)?;
        let expected = if right {
            json!({ "p": canonical(&hex(test, "p")?), "q": canonical(&hex(test, "q")?) })
        } else {
            no_result()
        };
        return Ok(vec![("".into(), request, expected)]);
    }
    ensure!(known, "no primes");
    let request = json!({ "op": "rsa key", "p": even_number(test, "p")?, "q": even_number(test, "q")?, "e": even_number(test, "e")? });
    let d = text(test, "d").ok().filter(|d| !d.is_empty());
    let expected = if group["keyFormat"] == "crt" {
        json!({ "n": canonical(&hex(test, "n")?), "dp": canonical(&hex(test, "dmp1")?), "dq": canonical(&hex(test, "dmq1")?), "qi": canonical(&hex(test, "iqmp")?) })
    } else {
        json!({ "n": canonical(&hex(test, "n")?), "d": canonical(&d.context("no private exponent")?.to_ascii_lowercase()) })
    };
    asked.push(("".into(), request, expected));
    if method == "probable" {
        return Ok(asked);
    }
    let mut request = json!({ "op": "rsa primes", "bits": number(group, "modulo")?, "e": even_number(test, "e")?, "method": method, "bases": BASES, "trial division": 2_000 });
    if method.ends_with("divisors") {
        request["lengths"] = test["bitlens"].clone();
    }
    if method != "probable with probable divisors" {
        request["hash"] = json!(signature_hash(group)?);
        request["seed"] = json!(hex(test, "seed")?);
    }
    request["draws"] = match method {
        "probable with provable divisors" => json!([even_number(test, "xP")?, even_number(test, "xQ")?]),
        "probable with probable divisors" => {
            let names = ["xP1", "xP2", "xP", "xQ1", "xQ2", "xQ"];
            json!(names.iter().map(|name| even_number(test, name)).collect::<Result<Vec<_>>>()?)
        }
        _ => json!([]),
    };
    for (own, name) in [("pMod8", "p mod 8"), ("qMod8", "q mod 8")] {
        if let Some(n) = group.get(own).and_then(Value::as_u64).filter(|n| *n != 0) {
            request[name] = json!(n);
        }
    }
    let expected = json!({ "p": canonical(&hex(test, "p")?), "q": canonical(&hex(test, "q")?) });
    asked.push(("primes".into(), request, expected));
    Ok(asked)
}

/// A private key of a test, in the form that it has: the primes with their exponents, or n and d.
fn rsa_private(test: &Value, name: impl Fn(&str) -> String) -> Result<Value> {
    let has = |own: &str| text(test, &name(own)).is_ok_and(|text| !text.is_empty());
    let mut key = json!({ "n": even_number(test, &name("n"))? });
    let parts: &[(&str, &str)] = if has("dmp1") {
        &[("p", "p"), ("q", "q"), ("dp", "dmp1"), ("dq", "dmq1"), ("qi", "iqmp")]
    } else {
        &[("d", "d")]
    };
    for (field, own) in parts {
        key[*field] = json!(even_number(test, &name(own))?);
    }
    Ok(key)
}

/// The private operation on a number below the modulus (RFC 8017, 5.1.2 and 5.2.1; SP 800-56B, 7.1.2), and for a number that is not below it that there is no result.
fn rsa_primitive(_: &str, _: &Value, test: &Value) -> Result<Asked> {
    let [from, to] = if test.get("ct").is_some() { ["ct", "pt"] } else { ["message", "signature"] };
    let mut request = rsa_private(test, str::to_string)?;
    if from == "ct" {
        // SP 800-56B has a smaller range than RFC 8017.
        request["strict"] = json!(true);
    }
    request["op"] = json!("rsa raw");
    request["decrypt"] = json!(true);
    request["block"] = json!(hex(test, from)?);
    let expected = if is_right(test)? { json!({ "block": hex(test, to)? }) } else { no_result() };
    Ok(vec![("".into(), request, expected)])
}

/// The same the other way round: the file has no private key, so what it calls the plaintext is encrypted, and has to give the ciphertext. Those that fail have a ciphertext that is not below the modulus.
fn rsa_primitives_together(_: &str, _: &Value, test: &Value) -> Result<Asked> {
    let results = test["resultsArray"].as_array().context("no results")?;
    let mut asked = Vec::new();
    for (i, result) in results.iter().enumerate() {
        let right = is_right(result)?;
        let size = even_number(result, "n")?.len();
        // A number with a zero in front of it has more digits than the modulus.
        let block = |name: &str| -> Result<String> {
            Ok(format!("{:0>size$}", hex(result, name)?.trim_start_matches('0')))
        };
        let given = block(if right { "plainText" } else { "cipherText" })?;
        let request = json!({ "op": "rsa raw", "n": even_number(result, "n")?, "e": even_number(result, "e")?, "block": given });
        let expected = if right { json!({ "block": block("cipherText")? }) } else { no_result() };
        asked.push((i.to_string(), request, expected));
    }
    Ok(asked)
}

/// The secret values of RSASVE: each ciphertext gives its own by the private key of who gets it, and a new one is the public operation on a number of the generator (SP 800-56B, 7.2.1).
fn rsa_secret_values(_: &str, _: &Value, test: &Value) -> Result<Asked> {
    // In some tests the server has changed the secret values after it had made the ciphertexts, and wants to hear that they are others.
    let is_changed = match text(test, "testCaseDisposition")? {
        "failChangedZ" => true,
        "pass" | "passLeadingZeroNibble" => false,
        other => bail!("a test of the kind `{other}`"),
    };
    ensure!(is_changed != is_right(test)?, "a changed value that is right");
    let said = |values: Value| if is_changed { another(values) } else { values };
    let mut asked = Vec::new();
    for (by, to) in [("iut", "server"), ("server", "iut")] {
        let own = |name: &str| {
            text(test, &format!("{by}{name}"))
                .ok()
                .filter(|text| !text.is_empty())
                .map(str::to_ascii_lowercase)
        };
        let (Some(c), Some(z)) = (own("C"), own("Z")) else { continue };
        // The other side's key opens it: of KAS1 there is one key alone.
        let name = |part: &str| format!("{to}{}{}", part[..1].to_ascii_uppercase(), &part[1..]);
        let mut request = rsa_private(test, name)?;
        request["op"] = json!("rsa secret value");
        request["ciphertext"] = json!(c);
        asked.push((format!("{by}-recovers"), request, said(json!({ "secret": z }))));
        let request = json!({ "op": "rsa secret value", "n": even_number(test, &format!("{to}N"))?, "e": even_number(test, &format!("{to}E"))?, "draws": [z] });
        asked.push((format!("{by}-generates"), request, said(json!({ "secret": z, "ciphertext": c }))));
    }
    ensure!(!asked.is_empty(), "no secret value");
    Ok(asked)
}

/// RSAES-OAEP's part of the transport of a key (SP 800-56B, 9.2.3): the ciphertext that either side sent, with the private key that the file has.
fn rsa_key_transport(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let own = &group["ktsConfiguration"];
    let hash = signature_hash(own)?;
    let mut asked = Vec::new();
    for (by, to) in [("iut", "server"), ("server", "iut")] {
        let (c, k) = (
            text(test, &format!("{by}C")).unwrap_or_default(),
            text(test, &format!("{by}K")).unwrap_or_default(),
        );
        if c.is_empty() || k.is_empty() {
            continue;
        }
        let name = |part: &str| format!("{to}{}{}", part[..1].to_ascii_uppercase(), &part[1..]);
        let mut request = rsa_private(test, name)?;
        request["op"] = json!("rsa oaep decrypt");
        (request["hash"], request["mgf"], request["mgf hash"]) = (json!(hash), json!("MGF1"), json!(hash));
        // The label has the length of the key in bits, who sends it, who gets it, and what the test calls a label.
        let label = match text(own, "associatedDataPattern")? {
            "" => String::new(),
            "l||uPartyInfo||vPartyInfo||label" => {
                let id = |who: &str| hex(group, &format!("{who}Id"));
                format!(
                    "{:08x}{}{}{}",
                    number(group, "l")?,
                    id(by)?,
                    id(to)?,
                    hex(&test["ktsParameter"], "label")?
                )
            }
            other => bail!("associated data `{other}`"),
        };
        (request["ciphertext"], request["label"]) = (json!(c.to_ascii_lowercase()), json!(label));
        asked.push((by.to_string(), request, json!({ "message": k.to_ascii_lowercase() })));
    }
    ensure!(!asked.is_empty(), "no key that is transported");
    Ok(asked)
}

/// DSA's p and q from a seed, or g from them (FIPS 186-4, A.1 and A.2). A g that came from a number that the file doesn't have is checked in part.
fn dsa_parameters(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let (hash, p, q) = (signature_hash(group)?, even_number(test, "p")?, even_number(test, "q")?);
    let canon = |name: &str| -> Result<String> { Ok(canonical(&hex(test, name)?)) };
    Ok(match (text(group, "pqMode")?, text(group, "gMode")?) {
        (method @ ("probable" | "provable"), "none") => {
            let request = json!({ "op": "dsa primes", "hash": hash, "l": number(group, "l")?, "n": number(group, "n")?, "method": method,
                                  "seed": hex(test, "domainSeed")?, "bases": BASES, "trial division": 2_000 });
            let expected = if method == "probable" {
                json!({ "p": canon("p")?, "q": canon("q")?, "counter": number(test, "counter")? })
            } else {
                json!({ "p": canon("p")?, "q": canon("q")?, "p seed": canon("pSeed")?, "q seed": canon("qSeed")?,
                        "p counter": number(test, "pCounter")?, "q counter": number(test, "qCounter")? })
            };
            vec![("".into(), request, expected)]
        }
        ("none", "canonical") => {
            let request = json!({ "op": "dsa generator", "hash": hash, "p": p, "q": q, "seed": hex(test, "fullSeed")?, "index": index(test)? });
            vec![("".into(), request, json!({ "g": canon("g")? }))]
        }
        ("none", "unverifiable") => {
            vec![(
                "".into(),
                json!({ "op": "dsa generator", "p": p, "q": q, "g": even_number(test, "g")? }),
                json!({ "valid": true }),
            )]
        }
        (pq, g) => bail!("parameters by `{pq}` and `{g}`"),
    })
}

/// The index of a generator, one byte.
fn index(test: &Value) -> Result<u64> {
    Ok(u64::from_str_radix(text(test, "index")?, 16)?)
}

/// Whether p and q, or g, came from a seed (FIPS 186-4, A.1.1.3, A.1.2.2, A.2.2 and A.2.4).
fn dsa_parameters_checked(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let (hash, p, q) = (signature_hash(group)?, even_number(test, "p")?, even_number(test, "q")?);
    let expected = json!({ "valid": is_right(test)? });
    let request = match (text(group, "pqMode")?, text(group, "gMode")?) {
        ("probable", "none") => {
            json!({ "op": "dsa primes check", "method": "probable", "hash": hash, "p": p, "q": q, "seed": hex(test, "domainSeed")?,
                                        "counter": number(test, "counter")?, "bases": BASES, "trial division": 2_000 })
        }
        ("provable", "none") => {
            json!({ "op": "dsa primes check", "method": "provable", "hash": hash, "p": p, "q": q, "seed": hex(test, "domainSeed")?,
                                        "p seed": even_number(test, "pSeed")?, "q seed": even_number(test, "qSeed")?, "p counter": number(test, "pCounter")?,
                                        "q counter": number(test, "qCounter")? })
        }
        ("none", "canonical") => {
            json!({ "op": "dsa generator", "hash": hash, "p": p, "q": q, "g": even_number(test, "g")?, "seed": hex(test, "domainSeed")?,
                                         "index": index(test)? })
        }
        ("none", "unverifiable") => {
            json!({ "op": "dsa generator", "p": p, "q": q, "g": even_number(test, "g")? })
        }
        (pq, g) => bail!("parameters by `{pq}` and `{g}`"),
    };
    Ok(vec![("".into(), request, expected)])
}

/// Whether a signature is right, by RSASSA-PKCS1-v1_5 or RSASSA-PSS (FIPS 186-5, 5.4). The files of signing give no private key: what
/// they have is a signature that is right.
fn rsa_verify(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let hash = signature_hash(group)?;
    let mut request = json!({ "n": even_number(group, "n")?, "e": even_number(group, "e")?, "hash": hash,
                              "message": hex(test, "message")?, "signature": hex(test, "signature")? });
    if text(group, "sigType")? == "ansx9.31" {
        request["op"] = json!(randomized(group, "rsa x931 verify")?);
        return Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))]);
    }
    // The files of FIPS 186-4 and 186-2 have MGF1 only, and don't say so.
    let mask = group.get("maskFunction").and_then(Value::as_str).unwrap_or(if group["sigType"] == "pss" {
        "mgf1"
    } else {
        "none"
    });
    let mgf = match (text(group, "sigType")?, mask) {
        ("pkcs1v1.5", "none") => None,
        ("pss", "mgf1") => Some("MGF1"),
        ("pss", "shake-128") => Some("SHAKE128"),
        ("pss", "shake-256") => Some("SHAKE256"),
        (kind, mask) => bail!("a signature `{kind}` with the mask `{mask}`"),
    };
    request["op"] =
        json!(randomized(group, if mgf.is_some() { "rsa pss verify" } else { "rsa pkcs1 verify" })?);
    if let Some(mgf) = mgf {
        request["mgf"] = json!(mgf);
        request["mgf hash"] = json!(hash);
        request["salt length"] = json!(number(group, "saltLen")?);
    }
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// The keys of ML-KEM from the random d and z (FIPS 203, Algorithm 16).
fn ml_kem_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "ml-kem key pair", "set": text(group, "parameterSet")?, "d": hex(test, "d")?, "z": hex(test, "z")? });
    Ok(vec![("".into(), request, json!({ "ek": hex(test, "ek")?, "dk": hex(test, "dk")? }))])
}

/// Encapsulation with the m that the file gives, decapsulation with the key or with the d and z that make it, and the checks of keys
/// (FIPS 203, 7.2 and 7.3).
fn ml_kem(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let set = text(group, "parameterSet")?;
    Ok(match text(group, "function")? {
        "encapsulation" => {
            let request = json!({ "op": "ml-kem encapsulate", "set": set, "ek": hex(test, "ek")?, "m": hex(test, "m")? });
            vec![("".into(), request, json!({ "secret": hex(test, "k")?, "ciphertext": hex(test, "c")? }))]
        }
        "decapsulation" => {
            // What the test calls failed is an implicit rejection: `k` is the secret that it gives.
            let expected = json!({ "secret": hex(test, "k")? });
            let mut request = json!({ "op": "ml-kem decapsulate", "set": set, "ciphertext": hex(test, "c")?, "dk": hex(test, "dk")? });
            let mut asked = vec![("".into(), request.clone(), expected.clone())];
            if group.get("keyFormat") == Some(&json!("seed")) {
                request.as_object_mut().context("no request")?.remove("dk");
                request["d"] = json!(hex(test, "d")?);
                request["z"] = json!(hex(test, "z")?);
                asked.push(("seed".into(), request, expected));
            }
            asked
        }
        "encapsulationKeyCheck" => {
            let request = json!({ "op": "ml-kem check", "set": set, "ek": hex(test, "ek")? });
            vec![("".into(), request, json!({ "valid": is_right(test)? }))]
        }
        "decapsulationKeyCheck" => {
            let request = json!({ "op": "ml-kem check", "set": set, "dk": hex(test, "dk")? });
            vec![("".into(), request, json!({ "valid": is_right(test)? }))]
        }
        other => bail!("a function `{other}`"),
    })
}

/// X-Wing, which is called MLKEM768-X25519 now: the same key pair, secret and ciphertext come out of the seeds (draft-irtf-cfrg-concrete-hybrid-kems, 4.2).
fn x_wing_key_pair(_: &str, _: &Value, test: &Value) -> Result<Asked> {
    let request =
        json!({ "op": "encapsulation", "name": X_WING, "ask": "key pair", "seed": hex(test, "seed")? });
    Ok(vec![("".into(), request, json!({ "private": hex(test, "dk")?, "public": hex(test, "pk")? }))])
}

const X_WING: &str = "MLKEM768-X25519";

/// An encapsulation with the seed that the file gives, and its decapsulation. Of a ciphertext that was changed the file has the secret that it had before, so that is what comes out when the change is undone, and as it stands it has
/// another one (`tests/nist-x-wing.md`).
fn x_wing(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = |ask: &str| json!({ "op": "encapsulation", "name": X_WING, "ask": ask });
    let (ciphertext, secret) = (hex(test, "ct")?, json!({ "secret": hex(test, "ss")? }));
    let private = hex(test, "dk")?;
    let back = |ciphertext: &str| {
        let mut back = request("decapsulate");
        (back["private"], back["ciphertext"]) = (json!(private), json!(ciphertext));
        back
    };
    // The lowest bit of the octet with this number is turned.
    let turned = |at: usize| -> Result<String> {
        let low = ciphertext.get(2 * at + 1..2 * at + 2).and_then(|own| u8::from_str_radix(own, 16).ok());
        let low = low.context("a ciphertext that ends before its change")?;
        Ok(format!("{}{:x}{}", &ciphertext[..2 * at + 1], low ^ 1, &ciphertext[2 * at + 2..]))
    };
    Ok(match (text(group, "function")?, text(test, "reason")?) {
        ("encapsulation", "valid decapsulation") => {
            let mut there = request("encapsulate");
            (there["public"], there["random"]) = (json!(hex(test, "pk")?), json!(hex(test, "eseed")?));
            let expected = json!({ "secret": secret["secret"], "ciphertext": ciphertext });
            vec![("".into(), there, expected), ("back".into(), back(&ciphertext), secret)]
        }
        ("decapsulation", "valid decapsulation") => vec![("".into(), back(&ciphertext), secret)],
        ("decapsulation", reason @ ("modified ctM" | "modified ctX")) => {
            let before = turned(if reason == "modified ctM" { 0 } else { 1088 })?;
            vec![
                ("".into(), back(&ciphertext), another(secret.clone())),
                ("before".into(), back(&before), secret),
            ]
        }
        (function, reason) => bail!("a function `{function}` with the reason `{reason}`"),
    })
}

/// The keys of ML-DSA from the seed (FIPS 204, Algorithm 6).
fn ml_dsa_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request =
        json!({ "op": "ml-dsa key pair", "set": text(group, "parameterSet")?, "seed": hex(test, "seed")? });
    Ok(vec![("".into(), request, json!({ "pk": hex(test, "pk")?, "sk": hex(test, "sk")? }))])
}

/// What a test of ML-DSA signs or verifies, in the fields of a request: a message with its context through the external interface, and
/// through the internal one the formatted message or its representative μ. HashML-DSA, which nothing in scope signs with (spec 063
/// DEC-3), has a name of its own, which the runner answers as unsupported.
fn ml_dsa(group: &Value, test: &Value, what: &str) -> Result<Value> {
    let op = |name: &str| json!({ "op": format!("{name} {what}"), "set": group["parameterSet"] });
    let interface =
        (text(group, "signatureInterface")?, text(group, "preHash")?, group["externalMu"].as_bool());
    let (mut request, fields) = match interface {
        ("external", "pure", Some(false)) => {
            (op("ml-dsa"), &[("message", "message"), ("context", "context")][..])
        }
        ("external", "preHash", Some(false)) => (op("hash-ml-dsa"), &[][..]),
        ("internal", "none", Some(true)) => (op("ml-dsa"), &[("mu", "mu")][..]),
        ("internal", "none", Some(false)) => (op("ml-dsa"), &[("formatted message", "message")][..]),
        other => bail!("the interface {other:?}"),
    };
    for (field, from) in fields {
        request[*field] = json!(hex(test, from)?);
    }
    Ok(request)
}

/// Signatures with the random value of the file, or with zeros for the deterministic variant; by the private key, and by its seed where the
/// group says so.
fn ml_dsa_sign(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = ml_dsa(group, test, "sign")?;
    request["rnd"] = match group["deterministic"].as_bool() {
        Some(true) => json!("00".repeat(32)),
        Some(false) => json!(hex(test, "rnd")?),
        None => bail!("no `deterministic`"),
    };
    let expected = json!({ "signature": hex(test, "signature")? });
    let mut by_seed = request.clone();
    request["sk"] = json!(hex(test, "sk")?);
    let mut asked = vec![("".into(), request, expected.clone())];
    if group.get("keyFormat") == Some(&json!("seed")) {
        by_seed["seed"] = json!(hex(test, "seed")?);
        asked.push(("seed".into(), by_seed, expected));
    }
    Ok(asked)
}

fn ml_dsa_verify(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = ml_dsa(group, test, "verify")?;
    request["pk"] = json!(hex(test, "pk")?);
    request["signature"] = json!(hex(test, "signature")?);
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

/// The keys of SLH-DSA from its three random strings (FIPS 205, Algorithm 21).
fn slh_dsa_key_pair(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "slh-dsa key pair", "set": text(group, "parameterSet")?, "secret": hex(test, "skSeed")?,
                          "prf": hex(test, "skPrf")?, "seed": hex(test, "pkSeed")? });
    Ok(vec![("".into(), request, json!({ "pk": hex(test, "pk")?, "sk": hex(test, "sk")? }))])
}

/// What a test of SLH-DSA signs or verifies: a message with its context through the external interface, and through the internal one the formatted message. HashSLH-DSA, which
/// nothing in scope signs with (spec 063 DEC-3), has a name of its own, which the runner answers as unsupported, as it answers the parameter sets that FIPS 205 doesn't have.
fn slh_dsa(group: &Value, test: &Value, what: &str) -> Result<Value> {
    let op = |name: &str| json!({ "op": format!("{name} {what}"), "set": group["parameterSet"] });
    let (mut request, fields) = match (text(group, "signatureInterface")?, text(group, "preHash")?) {
        ("external", "pure") => (op("slh-dsa"), &[("message", "message"), ("context", "context")][..]),
        ("external", "preHash") => (op("hash-slh-dsa"), &[][..]),
        ("internal", "none") => (op("slh-dsa"), &[("formatted message", "message")][..]),
        other => bail!("the interface {other:?}"),
    };
    for (field, from) in fields {
        request[*field] = json!(hex(test, from)?);
    }
    Ok(request)
}

fn slh_dsa_sign(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = slh_dsa(group, test, "sign")?;
    match group["deterministic"].as_bool() {
        Some(true) => {}
        Some(false) => request["random"] = json!(hex(test, "additionalRandomness")?),
        None => bail!("no `deterministic`"),
    }
    request["sk"] = json!(hex(test, "sk")?);
    Ok(vec![("".into(), request, json!({ "signature": hex(test, "signature")? }))])
}

fn slh_dsa_verify(_: &str, group: &Value, test: &Value) -> Result<Asked> {
    let mut request = slh_dsa(group, test, "verify")?;
    request["pk"] = json!(hex(test, "pk")?);
    request["signature"] = json!(hex(test, "signature")?);
    Ok(vec![("".into(), request, json!({ "valid": is_right(test)? }))])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR7: a group of SLH-DSA's signatures is asked by its interface, with the random string of the file or without one for the deterministic variant.
    #[test]
    fn slh_dsa_is_asked_by_its_interface() {
        let test = json!({ "message": "AA", "context": "BB", "additionalRandomness": "DD", "sk": "EE", "signature": "11" });
        let asked = |interface: &str, pre: &str, deterministic: bool| {
            let group = json!({ "parameterSet": "SLH-DSA-SHA2-128s", "signatureInterface": interface, "preHash": pre, "deterministic": deterministic });
            slh_dsa_sign("", &group, &test).map(|own| own[0].1.clone())
        };
        let external = asked("external", "pure", false).unwrap();
        assert_eq!(
            (&external["op"], &external["message"], &external["context"], &external["random"]),
            (&json!("slh-dsa sign"), &json!("aa"), &json!("bb"), &json!("dd"))
        );
        assert_eq!(asked("external", "pure", true).unwrap().get("random"), None);
        let formatted = asked("internal", "none", true).unwrap();
        assert_eq!((&formatted["formatted message"], formatted.get("context")), (&json!("aa"), None));
        assert_eq!(asked("external", "preHash", false).unwrap()["op"], "hash-slh-dsa sign");
        assert!(asked("external", "none", false).is_err());
    }

    /// spec 063 FR6: a file of an algorithm that nobody knows is neither read nor left out, and the files whose names only begin
    /// like those of an algorithm that is read are not read as it.
    #[test]
    fn a_file_of_an_unknown_algorithm_stops_the_suite() {
        let of = |algorithm: &str| what(&format!("gen-val/json-files/{algorithm}/internalProjection.json"));
        assert!(matches!(of("ACVP-AES-CTR-1.0"), Some(Use::Read(_))));
        assert!(matches!(of("KMAC-128-1.0"), Some(Use::Read(_))));
        assert!(matches!(of("TLS-v1.2-KDF-RFC7627"), Some(Use::LeftOut(_, None))));
        assert!(of("ACVP-AES-CTR-2.0").is_none());
        assert!(what("gen-val/json-files/ACVP-AES-CTR-1.0/prompt.json").is_none());
    }

    /// spec 063 FR6: what a key is for has both parties, with what each of them made for this agreement, and the bits of the key
    /// as a number of 32 bits.
    #[test]
    fn hkdf_is_asked_with_the_parties_and_the_length() {
        let group = json!({ "usesHybridSharedSecret": true, "multiExpansion": false });
        let test = json!({
            "kdfParameter": { "salt": "00", "z": "AA", "t": "BB", "l": 1024, "hmacAlg": "SHA2-512/224",
                              "fixedInfoPattern": "uPartyInfo||vPartyInfo||l", "fixedInputEncoding": "concatenation" },
            "fixedInfoPartyU": { "partyId": "01", "ephemeralData": "02" }, "fixedInfoPartyV": { "partyId": "03" },
            "dkm": "CC", "testPassed": false });
        let [(_, request, expected)] = &hkdf("", &group, &test).unwrap()[..] else { panic!("one question") };
        assert_eq!(request["hash"], "SHA-512/224");
        assert_eq!(request["ikm"], "aabb");
        assert_eq!(request["uses"], json!([{ "info": "01020300000400", "size": 128 }]));
        assert_eq!(judge(expected, &json!({ "keys": ["dd"] })), Verdict::pass());
        assert_ne!(judge(expected, &json!({ "keys": ["cc"] })), Verdict::pass());
    }

    /// spec 063 FR7: a group of ML-DSA's signatures is asked by its interface: a message with its context, a formatted message, or
    /// the representative μ; HashML-DSA by a name of its own (DEC-3); zeros for the deterministic variant; and by the seed too, where
    /// the group gives the key both ways.
    #[test]
    fn ml_dsa_is_asked_by_its_interface() {
        let test = json!({ "message": "AA", "context": "BB", "mu": "CC", "rnd": "DD", "sk": "EE", "seed": "FF", "signature": "11" });
        let asked = |group: Value| ml_dsa_sign("", &group, &test).unwrap();
        let group = |interface: &str, pre: &str, mu: bool| {
            json!({ "parameterSet": "ML-DSA-65", "signatureInterface": interface, "preHash": pre, "externalMu": mu,
                    "deterministic": false })
        };
        let external = asked(group("external", "pure", false));
        assert_eq!(external[0].1["op"], "ml-dsa sign");
        assert_eq!(
            (&external[0].1["message"], &external[0].1["context"], &external[0].1["rnd"]),
            (&json!("aa"), &json!("bb"), &json!("dd"))
        );
        assert_eq!(asked(group("internal", "none", true))[0].1["mu"], "cc");
        let formatted = &asked(group("internal", "none", false))[0].1;
        assert_eq!((&formatted["formatted message"], formatted.get("context")), (&json!("aa"), None));
        assert_eq!(asked(group("external", "preHash", false))[0].1["op"], "hash-ml-dsa sign");
        let mut deterministic = group("external", "pure", false);
        deterministic["deterministic"] = json!(true);
        assert_eq!(asked(deterministic)[0].1["rnd"], "00".repeat(32));
        let mut seeded = group("external", "pure", false);
        seeded["keyFormat"] = json!("seed");
        let both = asked(seeded);
        assert_eq!((both.len(), &both[0].1["sk"], &both[1].1["seed"]), (2, &json!("ee"), &json!("ff")));
        assert!(ml_dsa_sign("", &group("external", "none", false), &test).is_err());
    }
}
