//! Project Wycheproof's vectors.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value, json};

use crate::acvp::BASES;
use crate::files::{self, Sorted, Use};
use crate::hpke;
use crate::json::{self, Asked, number, text};
use crate::judge::{another, judge, no_result};
use crate::landing;

pub struct Wycheproof;

type Reader = fn(&File, group: &Value, test: &Value) -> Result<Asked>;

struct File {
    hash: Option<&'static str>,
    /// The parameter set of ML-DSA.
    set: Option<&'static str>,
    /// The bytes of AES's key behind a password.
    key_size: Option<u64>,
    /// Its name, without `_test.json`.
    name: String,
}

/// Who reads the files whose names begin so. The first line that fits counts, here and below, before `NOT_YET` and `LEFT_OUT`.
const READ: &[(&str, Reader)] = &[
    ("hmac_sha", mac),
    ("hmac_sm3", mac),
    ("kmac", kmac),
    ("siphash_2_4", siphash),
    ("siphashx_2_4", siphash),
    ("aes_cmac", cmac),
    ("aria_cmac", cmac),
    ("camellia_cmac", cmac),
    ("hkdf_sha", hkdf),
    ("pbkdf2_hmacsha", pbkdf2),
    ("aes_cbc_pkcs5", aes_cbc),
    ("aes_gcm_test", aes_gcm),
    ("aes_gmac", aes_gmac),
    ("aes_wrap", aes_wrap),
    ("aes_kwp", wrap),
    ("aria_wrap", wrap),
    ("aria_kwp", wrap),
    ("camellia_wrap", wrap),
    ("aria_cbc_pkcs5", cbc),
    ("camellia_cbc_pkcs5", cbc),
    ("aria_gcm", wide_aead),
    ("sm4_gcm", wide_aead),
    ("aes_ccm", wide_aead),
    ("aria_ccm", wide_aead),
    ("camellia_ccm", wide_aead),
    ("sm4_ccm", wide_aead),
    ("aes_gcm_siv", gcm_siv),
    ("aes_xts", xts),
    ("aes_siv_cmac", siv),
    ("aead_aes_siv_cmac", siv_aead),
    ("chacha20_counter", chacha20),
    ("chacha20_poly1305", chacha20_poly1305),
    ("ec_prime_order_curves", curve_parameters),
    ("ecdsa_secp256k1_sha256_bitcoin", verify_bitcoin),
    ("dsa_", verify_with_key),
    ("ecdh_secp224r1_ecpoint", ecdh),
    ("ecdh_secp256r1_ecpoint", ecdh),
    ("ecdh_secp384r1_ecpoint", ecdh),
    ("ecdh_secp521r1_ecpoint", ecdh),
    ("x25519_test", x25519),
    ("x448_test", x25519),
    ("pbes2_", with_password),
    ("json_web_key", json_web_signature),
    ("json_web_signature", json_web_signature),
    ("json_web_crypto", json_web_signature),
    ("x25519_jwk", x25519_in_format),
    ("x448_jwk", x25519_in_format),
    ("x25519_asn", x25519_in_format),
    ("x25519_pem", x25519_in_format),
    ("x448_asn", x25519_in_format),
    ("x448_pem", x25519_in_format),
    ("ed25519_test", ed25519),
    ("ed448_test", ed448),
    ("primality", primality),
    ("rsa_oaep_", rsa_oaep),
    ("rsa_three_primes_oaep_", rsa_oaep),
    ("rsa_pkcs1_1024_sig_gen", rsa_pkcs1_sign),
    ("rsa_pkcs1_1536_sig_gen", rsa_pkcs1_sign),
    ("rsa_pkcs1_2048_sig_gen", rsa_pkcs1_sign),
    ("rsa_pkcs1_3072_sig_gen", rsa_pkcs1_sign),
    ("rsa_pkcs1_4096_sig_gen", rsa_pkcs1_sign),
    ("rsa_pkcs1_", rsa_pkcs1_decrypt),
    ("rsa_signature_", rsa_pkcs1_verify),
    ("hpke_", |_, group, test| hpke::wycheproof(group, test)),
    ("mlkem_512_", ml_kem),
    ("mlkem_768_", ml_kem),
    ("mlkem_1024_", ml_kem),
    ("mldsa_44_", ml_dsa),
    ("mldsa_65_", ml_dsa),
    ("mldsa_87_", ml_dsa),
];

/// The files whose algorithms spec 063 has, and the library not yet.
const NOT_YET: &[(&str, &str)] = &[];

/// The files whose algorithms nothing in scope reaches (spec 063 DEC-3).
const LEFT_OUT: &[&str] = &[
    "json_web_encryption",
    "ed25519_to_x25519",
    "a128cbc_hs256",
    "a192cbc_hs384",
    "a256cbc_hs512",
    "aegis",
    "aes_eax",
    "aes_ff1_",
    "ascon",
    "bls_",
    "c2sp_chunked_encryption_",
    "morus",
    "ristretto255_",
    "seed_",
    "siphash_1_3",
    "siphash_4_8",
    "siphashx_4_8",
    "vmac_",
    "xchacha20_",
];

fn what(name: &str) -> Option<Use<Reader>> {
    let Some(file) = name.strip_prefix("testvectors_v1/") else {
        return (name == "LICENSE").then_some(Use::LeftOut("it is the license", Some(NO_TEST)));
    };
    if let Some((_, reader)) = READ.iter().find(|(start, _)| file.starts_with(start)) {
        return Some(Use::Read(*reader));
    }
    if file.starts_with("ecdh_") {
        return Some(Use::Read(ecdh_in_format));
    }
    // Signatures of ECDSA as r and s one after the other, which IEEE 1363 writes.
    if file.starts_with("ecdsa_") && file.ends_with("_p1363_test.json") {
        return Some(Use::Read(ecdsa_p1363));
    }
    // The others have their signatures in DER, and RSASSA-PSS can have its parameters in the key's SubjectPublicKeyInfo.
    if file.starts_with("ecdsa_") {
        return Some(Use::Read(verify_with_key));
    }
    if file.starts_with("rsa_pss_") {
        return Some(Use::Read(if file.contains("_params") { verify_with_key } else { rsa_pss_verify }));
    }
    if let Some((_, why)) = NOT_YET.iter().find(|(start, _)| file.starts_with(start)) {
        return Some(Use::LeftOut(why, None));
    }
    let is_left_out = LEFT_OUT.iter().any(|start| file.starts_with(start));
    is_left_out.then_some(Use::LeftOut("nothing in scope reaches the algorithm", Some("spec 063 DEC-3")))
}

fn sorted(inputs: &Inputs) -> Result<Sorted<Reader>> {
    files::sort(inputs.directory("wycheproof")?, what)
}

impl Suite for Wycheproof {
    fn name(&self) -> &str {
        "wycheproof"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for found in sorted(inputs)?.read {
            let stem =
                found.path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
            let name = stem.strip_suffix("_test").unwrap_or(stem);
            let bits = name.rsplit_once("_aes_").and_then(|(_, bits)| bits.parse::<u64>().ok());
            let file = File {
                hash: hash(name),
                set: parameter_set(name),
                key_size: bits.map(|bits| bits / 8),
                name: name.to_string(),
            };
            cases.extend(json::cases(&found.path, name, |group, test| (found.reader)(&file, group, test))?);
            cases.extend(formats(&found.path, name)?);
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

/// The parameter set of ML-DSA that a file's name has: `mldsa_44_verify`.
fn parameter_set(name: &str) -> Option<&'static str> {
    let sets = [("mldsa_44_", "ML-DSA-44"), ("mldsa_65_", "ML-DSA-65"), ("mldsa_87_", "ML-DSA-87")];
    sets.iter().find(|(start, _)| name.starts_with(start)).map(|(_, set)| *set)
}

/// The keys of the groups in their formats, each read and written back to the same octets (spec 063 FR9): `<file>/keys/<group>/<field>`.
fn formats(path: &Path, name: &str) -> Result<Vec<Case>> {
    let whole: Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    let mut cases = Vec::new();
    for (i, group) in json::list(&whole, "testGroups")?.iter().enumerate() {
        for (field, own) in group.as_object().into_iter().flatten() {
            if field.ends_with("Jwk") && own.is_object() {
                cases.push(web_key(&format!("{name}/keys/{}/{field}", i + 1), own)?);
                continue;
            }
            let Some(own) = own.as_str().filter(|own| !own.is_empty()) else { continue };
            // A group of ML-DSA can have a key of a wrong length, with which nothing is valid.
            let is_short_or_long =
                json::list(group, "tests")?.iter().all(|test| has_flag(test, "IncorrectPublicKeyLength"));
            let (key, expected) = match field.as_str() {
                "publicKeyDer" | "keyDer" => (json!({ "spki": own }), json!({ "spki": own })),
                "publicKeyAsn" | "keyAsn" => (json!({ "pkcs1 public": own }), json!({ "pkcs1 public": own })),
                "privateKeyPkcs8" => (json!({ "pkcs8": own }), json!({ "pkcs8": own })),
                // What stands at the end of its last line is one more or less.
                "publicKeyPem" | "keyPem" | "privateKeyPem" => {
                    let written = format!("{}\n", own.trim_end());
                    let is_pkcs1 = own.starts_with("-----BEGIN RSA PRIVATE KEY");
                    let format = if is_pkcs1 { "own pem" } else { "pem" };
                    (json!({ "pem": own }), json!({ format: written }))
                }
                _ => continue,
            };
            cases.push(Case {
                id: format!("{name}/keys/{}/{field}", i + 1),
                request: json!({ "op": "key formats", "key": key }),
                expected: if is_short_or_long { no_result() } else { expected },
            });
        }
    }
    Ok(cases)
}

/// A JSON Web Key read and written back: the members that say what the key is, without those that say what it is for (RFC 7517, 4.2 to 4.5), which `key members` has.
fn web_key(id: &str, own: &Value) -> Result<Case> {
    let own = registered(own);
    let mut members = own.as_object().context("a key that is no object")?.clone();
    for name in ["use", "key_ops", "kid", "ext"] {
        members.remove(name);
    }
    // Only a key of the type AKP has its algorithm as a part of what it is (RFC 9964, 3).
    if members.get("kty") != Some(&json!("AKP")) {
        members.remove("alg");
    }
    Ok(Case {
        id: id.into(),
        request: json!({ "op": "key formats", "key": { "jwk": own } }),
        expected: json!({ "jwk": members }),
    })
}

/// The hash function in the name of a file.
fn hash(name: &str) -> Option<&'static str> {
    let names = [
        ("sha1", "SHA-1"),
        ("sha224", "SHA-224"),
        ("sha256", "SHA-256"),
        ("sha384", "SHA-384"),
        ("sha512_224", "SHA-512/224"),
        ("sha512_256", "SHA-512/256"),
        ("sha512", "SHA-512"),
        ("sha3_224", "SHA3-224"),
        ("sha3_256", "SHA3-256"),
        ("sha3_384", "SHA3-384"),
        ("sha3_512", "SHA3-512"),
        ("sm3", "SM3"),
    ];
    names.iter().find(|(part, _)| name.contains(part)).map(|(_, name)| *name)
}

/// Whether a test says that its inputs are valid.
fn is_valid(test: &Value) -> Result<bool> {
    match test["result"].as_str() {
        Some("valid") => Ok(true),
        Some("invalid") => Ok(false),
        other => bail!("a result {other:?}"),
    }
}

fn has_flag(test: &Value, flag: &str) -> bool {
    test["flags"].as_array().is_some_and(|flags| flags.iter().any(|f| f == flag))
}

/// What a test says of its answer: that it is `right`, or that there is none.
fn right_or_error(test: &Value, right: Value) -> Result<Value> {
    Ok(if is_valid(test)? { right } else { no_result() })
}

fn mac(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "hmac verify", "hash": file.hash, "key": test["key"], "text": test["msg"],
                          "mac": test["tag"], "bits": number(group, "tagSize")? });
    Ok(vec![("", request, json!({ "valid": is_valid(test)? }))])
}

fn hkdf(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "hkdf", "hash": file.hash, "ikm": test["ikm"], "salt": test["salt"],
                          "info": test["info"], "size": test["size"] });
    Ok(vec![("", request, right_or_error(test, json!({ "key": test["okm"] }))?)])
}

fn pbkdf2(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "pbkdf2", "hash": file.hash, "password": test["password"], "salt": test["salt"],
                          "iterations": test["iterationCount"], "size": test["dkLen"] });
    Ok(vec![("", request, right_or_error(test, json!({ "key": test["dk"] }))?)])
}

/// Decryption, and encryption where the ciphertext is right.
fn aes_cbc(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = |text: &Value, decrypt: bool| json!({ "op": "aes-cbc", "key": test["key"], "iv": test["iv"], "text": text, "decrypt": decrypt, "padded": true });
    let mut cases =
        vec![("decrypt", request(&test["ct"], true), right_or_error(test, json!({ "text": test["msg"] }))?)];
    if is_valid(test)? {
        cases.push(("encrypt", request(&test["msg"], false), json!({ "text": test["ct"] })));
    }
    Ok(cases)
}

/// Authenticated encryption, both ways. Encryption of an invalid test gives another tag, or is refused.
fn aead(op: &str, group: &Value, test: &Value, text: &str) -> Result<Asked> {
    let size = number(group, "tagSize")? / 8;
    let empty = json!("");
    let (message, ciphertext) = if text.is_empty() { (&empty, &empty) } else { (&test[text], &test["ct"]) };
    let aad = if text.is_empty() { &test["msg"] } else { &test["aad"] };
    let request = |text: &Value, decrypt: bool| {
        json!({ "op": op, "key": test["key"], "iv": test["iv"], "aad": aad, "text": text, "tag": test["tag"],
                "tag size": size, "decrypt": decrypt })
    };
    let mut cases =
        vec![("decrypt", request(ciphertext, true), right_or_error(test, json!({ "text": message }))?)];
    if is_valid(test)? {
        let expected = json!({ "text": ciphertext, "tag": test["tag"] });
        cases.push(("encrypt", request(message, false), expected));
    } else if has_flag(test, "ZeroLengthIv") || has_flag(test, "InvalidNonceSize") {
        cases.push(("encrypt", request(message, false), no_result()));
    }
    Ok(cases)
}

fn aes_gcm(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    aead("aes-gcm", group, test, "msg")
}

/// GMAC is GCM without a plaintext: the message is the additional data (SP 800-38D, 5.2).
fn aes_gmac(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    aead("aes-gcm", group, test, "")
}

fn chacha20_poly1305(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    aead("chacha20-poly1305", group, test, "msg")
}

fn aes_wrap(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = |text: &Value, decrypt: bool| json!({ "op": "aes-kw", "key": test["key"], "text": text, "decrypt": decrypt });
    let error = no_result();
    if test["result"] == "acceptable" {
        // "The only restriction the key wrap algorithm places on n is that n be at least two" (RFC 3394, 2).
        ensure!(has_flag(test, "ShortKey"), "why is it acceptable?");
        return Ok(vec![
            ("decrypt", request(&test["ct"], true), error.clone()),
            ("encrypt", request(&test["msg"], false), error),
        ]);
    }
    let mut cases =
        vec![("decrypt", request(&test["ct"], true), right_or_error(test, json!({ "text": test["msg"] }))?)];
    if is_valid(test)? {
        cases.push(("encrypt", request(&test["msg"], false), json!({ "text": test["ct"] })));
    } else if has_flag(test, "WrongDataSize") || has_flag(test, "EmptyKey") {
        cases.push(("encrypt", request(&test["msg"], false), error));
    }
    Ok(cases)
}

/// The block cipher in the name of a file.
fn cipher(file: &File) -> Result<&'static str> {
    let found =
        ["aes", "aria", "camellia", "sm4"].into_iter().find(|name| file.name.contains(&format!("{name}_")));
    found.with_context(|| format!("which cipher is `{}` of?", file.name))
}

/// A code made with a block cipher, checked (SP 800-38B, 6.3).
fn cmac(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "cmac verify", "cipher": cipher(file)?, "key": test["key"], "message": test["msg"],
                          "mac": test["tag"], "bits": number(group, "tagSize")? });
    // A key of a size that the cipher does not have gives no answer at all.
    let expected =
        if has_flag(test, "InvalidKeySize") { no_result() } else { json!({ "valid": is_valid(test)? }) };
    Ok(vec![("", request, expected)])
}

/// A code of KMAC (SP 800-185, 4). Of an invalid test the code is another one.
fn kmac(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let strength = if file.name.starts_with("kmac128") { 128 } else { 256 };
    let request = json!({ "op": "kmac", "strength": strength, "key": test["key"], "message": test["msg"],
                          "bits": number(group, "tagSize")? });
    let mac = json!({ "mac": test["tag"] });
    Ok(vec![("", request, if is_valid(test)? { mac } else { another(mac) })])
}

/// SipHash with an output of 8 bytes, and `siphashx` with one of 16.
fn siphash(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "siphash", "c": 2, "d": 4, "key": test["key"], "message": test["msg"],
                          "long": file.name.starts_with("siphashx") });
    let mac = json!({ "mac": test["tag"] });
    Ok(vec![("", request, if is_valid(test)? { mac } else { another(mac) })])
}

/// CBC with padding, as `aes_cbc` asks it, for the other ciphers.
fn cbc(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let cipher = cipher(file)?;
    let request = |text: &Value, decrypt: bool| {
        json!({ "op": "block cipher", "cipher": cipher, "mode": "cbc", "key": test["key"], "iv": test["iv"],
                "text": text, "decrypt": decrypt, "padded": true })
    };
    let mut cases =
        vec![("decrypt", request(&test["ct"], true), right_or_error(test, json!({ "text": test["msg"] }))?)];
    if is_valid(test)? {
        cases.push(("encrypt", request(&test["msg"], false), json!({ "text": test["ct"] })));
    }
    Ok(cases)
}

/// GCM and CCM with any cipher.
fn wide_aead(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let mode = if file.name.contains("_ccm") { "ccm" } else { "gcm" };
    let cipher = cipher(file)?;
    let mut cases = aead("wide cipher", group, test, "msg")?;
    for (_, request, _) in &mut cases {
        request["cipher"] = json!(cipher);
        request["mode"] = json!(mode);
    }
    // A length that CCM does not have is none for encryption either (SP 800-38C, A.1).
    if has_flag(test, "InvalidTagSize") || mode == "ccm" && has_flag(test, "InvalidNonceSize") {
        cases.retain(|(name, ..)| *name != "encrypt");
        let mut request = cases[0].1.clone();
        request["decrypt"] = json!(false);
        request["text"] = test["msg"].clone();
        cases.push(("encrypt", request, no_result()));
    }
    Ok(cases)
}

fn gcm_siv(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    aead("gcm-siv", group, test, "msg")
}

/// A data unit of XTS. The tweak value is a number of 64 bits with its lowest byte first, which zeros fill.
fn xts(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    let iv = format!("{:0<32}", text(test, "iv")?);
    let request = |text: &Value, decrypt: bool| json!({ "op": "xts", "cipher": "aes", "key": test["key"], "iv": iv, "text": text, "decrypt": decrypt });
    let mut cases =
        vec![("decrypt", request(&test["ct"], true), right_or_error(test, json!({ "text": test["msg"] }))?)];
    if is_valid(test)? {
        cases.push(("encrypt", request(&test["msg"], false), json!({ "text": test["ct"] })));
    }
    Ok(cases)
}

/// SIV with one string of associated data: the synthetic vector stands before the ciphertext (RFC 5297, 2.6).
fn siv(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    siv_with(test, &json!([test["aad"]]), text(test, "ct")?)
}

/// SIV with a nonce, which is the last string before the plaintext (RFC 5297, 3). Here the synthetic vector is the tag.
fn siv_aead(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    siv_with(test, &json!([test["aad"], test["iv"]]), &format!("{}{}", text(test, "tag")?, text(test, "ct")?))
}

fn siv_with(test: &Value, strings: &Value, sealed: &str) -> Result<Asked> {
    let request = |text: &Value, decrypt: bool| json!({ "op": "siv", "cipher": "aes", "key": test["key"], "strings": strings, "text": text, "decrypt": decrypt });
    let sealed = json!(sealed);
    let mut cases =
        vec![("decrypt", request(&sealed, true), right_or_error(test, json!({ "text": test["msg"] }))?)];
    if is_valid(test)? {
        cases.push(("encrypt", request(&test["msg"], false), json!({ "text": sealed })));
    }
    Ok(cases)
}

/// Key wrap with any cipher, and with padding (RFC 5649).
fn wrap(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let padded = file.name.contains("_kwp");
    let mut cases = if padded { wrap_padded(test)? } else { aes_wrap(file, group, test)? };
    for (_, request, _) in &mut cases {
        request["op"] = json!("wide cipher");
        request["cipher"] = json!(cipher(file)?);
        request["mode"] = json!(if padded { "wrap padded" } else { "wrap" });
    }
    Ok(cases)
}

fn wrap_padded(test: &Value) -> Result<Asked> {
    let request =
        |text: &Value, decrypt: bool| json!({ "key": test["key"], "text": text, "decrypt": decrypt });
    // A key that is shorter than what it wraps, and a wrapped key of fewer than 16 bytes, are right by the standard, which asks nothing of them.
    let is_right = test["result"] != "invalid";
    let plaintext = if is_right { json!({ "text": test["msg"] }) } else { no_result() };
    let mut cases = vec![("decrypt", request(&test["ct"], true), plaintext)];
    if is_right {
        cases.push(("encrypt", request(&test["msg"], false), json!({ "text": test["ct"] })));
    } else if has_flag(test, "EmptyKey") {
        cases.push(("encrypt", request(&test["msg"], false), no_result()));
    }
    Ok(cases)
}

/// ChaCha20 by itself, from any block counter. The counters of XChaCha20 have 64 bits.
fn chacha20(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let counter = test["initialCounter"].as_str().context("no counter")?;
    let bytes = (0..counter.len()).step_by(2).map(|i| u8::from_str_radix(&counter[i..i + 2], 16));
    let bytes = bytes.collect::<Result<Vec<u8>, _>>()?;
    let counter = bytes.iter().rev().fold(0u64, |n, byte| n << 8 | u64::from(*byte));
    let algorithm = group["algorithm"].as_str().context("no algorithm")?;
    let op = if algorithm == "XChaCha20" { "xchacha20" } else { "chacha20" };
    let request =
        json!({ "op": op, "key": test["key"], "iv": test["iv"], "counter": counter, "text": test["msg"] });
    Ok(vec![("", request, right_or_error(test, json!({ "text": test["ct"] }))?)])
}

/// The curve of a group, by its name in SEC 2 or RFC 5639; the three with proofs have NIST's names.
fn curve(name: &str) -> &str {
    match name {
        "secp256r1" => "P-256",
        "secp384r1" => "P-384",
        "secp521r1" => "P-521",
        other => other,
    }
}

/// ECDH with a public key as the bytes of a point (SEC 1, 2.3.4) and the private key as a number.
fn ecdh(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let curve = curve(group["curve"].as_str().context("no curve")?);
    let request = json!({ "op": "ecdh", "curve": curve, "public": test["public"], "d": test["private"] });
    let expected = match test["result"].as_str() {
        Some("valid") => json!({ "secret": test["shared"] }),
        Some("invalid") => no_result(),
        // SEC 1, 2.3.4 reads compressed points as well, so the shared secret is the one that the test gives.
        Some("acceptable") if has_flag(test, "CompressedPublic") => json!({ "secret": test["shared"] }),
        other => bail!("a result {other:?} with the flags {}", test["flags"]),
    };
    Ok(vec![("", request, expected)])
}

/// The hash function of a group of ECDSA, by Wycheproof's name.
fn signature_hash(group: &Value) -> Result<&'static str> {
    match group["sha"].as_str() {
        Some("SHA-224") => Ok("SHA-224"),
        Some("SHA-256") => Ok("SHA-256"),
        Some("SHA-384") => Ok("SHA-384"),
        Some("SHA-512") => Ok("SHA-512"),
        Some("SHA3-224") => Ok("SHA3-224"),
        Some("SHA3-256") => Ok("SHA3-256"),
        Some("SHA3-384") => Ok("SHA3-384"),
        Some("SHA3-512") => Ok("SHA3-512"),
        Some("SHAKE128") => Ok("SHAKE128"),
        Some("SHAKE256") => Ok("SHAKE256"),
        other => bail!("which hash function is {other:?}?"),
    }
}

/// A JSON Web Key with the registered name of its curve: `P-256K` was one of a draft, and RFC 8812, 3.1 has `secp256k1`.
fn registered(key: &Value) -> Value {
    let mut own = key.clone();
    if own["crv"] == "P-256K" {
        own["crv"] = json!("secp256k1");
    }
    own
}

/// ECDH with keys in a format: SubjectPublicKeyInfo with a private number (`ecdh_<curve>`), PEM, or JSON Web Keys. What Wycheproof calls acceptable, a text decides:
/// - compressed points are read by SEC 1, 2.3.4;
/// - an encoding that is no DER is refused, for a key in a certificate is in DER (RFC 5280, 4.1; `InvalidAsn`, and `InvalidPem` for the same in PEM);
/// - a point of low order is no valid public key, by the full check of SEC 1, 3.2.2.1 (`LowOrderPublic`);
/// - the parameters of a curve that is written out are compared whole with those of the private key, for both are "associated with" the same (SEC 1, 3.3.1), so that another generator, order, cofactor or coefficient is another
///   curve (`UnusedParam`). One without its cofactor, which stands there twice, as invalid and as acceptable, has none: "the cofactor MUST be included in ECDH public key parameters" (RFC 3279, 2.3.5).
fn ecdh_in_format(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let (public, private) = match group["type"].as_str() {
        Some("EcdhTest") => {
            (json!({ "spki": test["public"] }), json!({ "d": test["private"], "curve": group["curve"] }))
        }
        Some("EcdhWebcryptoTest") => {
            (json!({ "jwk": registered(&test["public"]) }), json!({ "jwk": registered(&test["private"]) }))
        }
        Some("EcdhPemTest") => (json!({ "pem": test["public"] }), json!({ "pem": test["private"] })),
        other => bail!("a group of the type {other:?}"),
    };
    let request = json!({ "op": "key agreement", "public": public, "private": private });
    let is_refused = |flag: &&str| has_flag(test, flag);
    let expected = match test["result"].as_str() {
        Some("valid") => json!({ "secret": test["shared"] }),
        Some("invalid") => no_result(),
        Some("acceptable") if has_flag(test, "CompressedPoint") => json!({ "secret": test["shared"] }),
        Some("acceptable")
            if ["InvalidAsn", "InvalidPem", "LowOrderPublic", "UnusedParam"].iter().any(is_refused) =>
        {
            no_result()
        }
        other => bail!("a result {other:?} with the flags {}", test["flags"]),
    };
    Ok(vec![("", request, expected)])
}

/// X25519 and X448 with keys in SubjectPublicKeyInfo and PKCS #8 (RFC 8410), as DER, as PEM or as JSON Web Keys (RFC 8037, 2). A secret of zeros is the secret that RFC 7748, 5 defines, asked for with `takes zeros`, and none without that (6.1).
fn x25519_in_format(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let (public, private) = match group["type"].as_str() {
        Some("XdhAsnComp") => (json!({ "spki": test["public"] }), json!({ "pkcs8": test["private"] })),
        Some("XdhJwkComp") => (json!({ "jwk": test["public"] }), json!({ "jwk": test["private"] })),
        Some("XdhPemComp") => (json!({ "pem": test["public"] }), json!({ "pem": test["private"] })),
        other => bail!("a group of the type {other:?}"),
    };
    let request = |zeros: bool| json!({ "op": "key agreement", "public": public, "private": private, "takes zeros": zeros });
    let shared = json!({ "secret": test["shared"] });
    let zero = has_flag(test, "ZeroSharedSecret");
    match test["result"].as_str() {
        Some("valid" | "acceptable") => Ok(vec![
            ("", request(true), shared.clone()),
            ("checked", request(false), if zero { no_result() } else { shared }),
        ]),
        Some("invalid") => Ok(vec![("", request(true), no_result())]),
        other => bail!("a result {other:?}"),
    }
}

/// JSON Web Signature (RFC 7515) in the compact serialization, with a key or a set of keys. What the file has as invalid by a rule of its own is right here:
/// - "best practice" for a set with keys of several kinds, or with two of one name (`MixedKeySet`, `DuplicateKid`; the file calls them ambiguous, and `json_web_crypto` only names the group
///   `jws_mixedSymmetryKeyset`);
/// - a key that others can factor, which nothing in it shows (`rejectsKeyWithRocaVulnerability`): no text asks to look for that;
/// - a signature in the JSON serialization (`JsonSerialization`): it is no compact one, and is right as what it is (RFC 7515, 7.2.1).
///
/// And where the file itself is mistaken, the text decides:
/// - `invalidBase64Padding` and `invalidBase64PaddingInPayload` lost their pads, and are letter by letter the signature that `ValidMac` has as valid;
/// - `InvalidCharacterInsertedInHeader` and `…InPayload` have a `?` and are called valid, but "no line breaks, whitespace, or other additional characters" may be there (RFC 7515, 5.2, step 2);
/// - the keys of RFC 7520 (3.3 and 3.4 there) got an "alg" that they do not have in that text: PS256 for a signature by PS384, and ES521, which is no algorithm. They are refused with it, for there has to be
///   "a key for use with that algorithm" (RFC 7515, 4.1.1), and are right without it.
///
/// The third file has encrypted messages as well, which are out of scope (spec 063 DEC-3): they are no case.
fn json_web_signature(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let Some(jws) = test.get("jws") else {
        ensure!(test.get("jwe").is_some(), "neither a signature nor an encrypted message");
        return Ok(Vec::new());
    };
    let own = group.get("public").filter(|own| !own.is_null()).unwrap_or(&group["private"]);
    let keys = own.get("keys").cloned().unwrap_or_else(|| json!([own]));
    let request = |keys: &Value, text: &str, is_json: bool| json!({ "op": "jws check", "keys": keys, "jws": text, "json": is_json });
    let right = json!({ "signatures": [true] });
    let comment = test["comment"].as_str().context("no comment")?;
    let Some(text) = jws.as_str() else {
        ensure!(
            has_flag(test, "JsonSerialization") && test["result"] == "invalid",
            "a signature that is no text"
        );
        let text = jws.to_string();
        return Ok(vec![
            ("", request(&keys, &text, false), no_result()),
            ("json", request(&keys, &text, true), right),
        ]);
    };
    let is_right = match comment {
        "rejectsKeyWithRocaVulnerability" | "invalidBase64Padding" | "invalidBase64PaddingInPayload" => true,
        "InvalidCharacterInsertedInHeader" | "InvalidCharacterInsertedInPayload" => false,
        _ => has_flag(test, "Ambiguous") || group["comment"] == "jws_mixedSymmetryKeyset" || is_valid(test)?,
    };
    if is_right && ["Figure20", "Figure27"].contains(&comment) {
        let mut own = keys.clone();
        for key in own.as_array_mut().context("no list of keys")? {
            key.as_object_mut().context("a key that is no object")?.remove("alg");
        }
        return Ok(vec![
            ("", request(&keys, text, false), no_result()),
            ("without-alg", request(&own, text, false), right),
        ]);
    }
    Ok(vec![("", request(&keys, text, false), if is_right { right } else { no_result() })])
}

/// Octets under a password by PBES2 (RFC 8018, 6.2), both ways. The key is as long as the name of the algorithm says, `PbeWithHmacSha256AndAes_128`.
fn with_password(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let size = file.key_size.context("no length of the key")?;
    let request = |decrypt: bool, text: &Value| {
        json!({ "op": "password encryption", "hash": file.hash, "key length": size, "password": test["password"],
                "salt": test["salt"], "iterations": test["iterationCount"], "iv": test["iv"], "text": text,
                "decrypt": decrypt })
    };
    Ok(vec![
        ("encrypt", request(false, &test["msg"]), right_or_error(test, json!({ "text": test["ct"] }))?),
        ("decrypt", request(true, &test["ct"]), right_or_error(test, json!({ "text": test["msg"] }))?),
    ])
}

/// Verification with the public key of the group in SubjectPublicKeyInfo: ECDSA and DSA with signatures in DER (RFC 3279, 2.2.2 and 2.2.3) or, in the files of P1363, as two numbers of one length each, and RSASSA-PSS whose key
/// has the parameters (RFC 4055, 3.1). A signature that is no DER is none: "MissingZero" is a negative number.
fn verify_with_key(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let kind = group["type"].as_str().context("a group without a type")?;
    let mut request = json!({ "op": "key verify", "spki": group["publicKeyDer"], "message": test["msg"], "signature": test["sig"],
                              "fixed": kind.contains("P1363") });
    // The key of RSASSA-PSS says its hash functions itself.
    if kind != "RsassaPssWithParametersVerify" {
        request["hash"] = json!(signature_hash(group)?);
    }
    let valid = match test["result"].as_str() {
        Some("valid") => true,
        Some("invalid") => false,
        Some("acceptable") if has_flag(test, "MissingZero") => false,
        other => bail!("a result {other:?} with the flags {}", test["flags"]),
    };
    Ok(vec![("", request, json!({ "valid": valid }))])
}

/// Bitcoin's rule for signatures by secp256k1 takes only an s of at most half the order. ECDSA itself takes both (SEC 1, 4.1.4), so what is refused for that alone is right here: what has the flag, and one that only its comment
/// tells, whose s is one more than the half.
fn verify_bitcoin(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let is_edge = test["comment"] == "edge case for signature malleability" && test["result"] == "invalid";
    if !has_flag(test, "SignatureMalleabilityBitcoin") && !is_edge {
        return verify_with_key(file, group, test);
    }
    ensure!(test["result"] == "invalid", "a result {}", test["result"]);
    let mut own = test.clone();
    own["result"] = json!("valid");
    verify_with_key(file, group, &own)
}

/// Verification of ECDSA with signatures as r and s one after the other (IEEE 1363), and the public key as an uncompressed
/// point.
fn ecdsa_p1363(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let key = &group["publicKey"];
    let curve = curve(key["curve"].as_str().context("no curve")?);
    let request = json!({ "op": "ecdsa verify", "curve": curve, "hash": signature_hash(group)?,
                          "public": key["uncompressed"], "message": test["msg"], "signature": test["sig"] });
    Ok(vec![("", request, json!({ "valid": is_valid(test)? }))])
}

/// X25519 and X448 (RFC 7748, 5). Of what Wycheproof calls acceptable, the RFC defines the result too: points of the twist, of small
/// order and with a u-coordinate that is not canonical all give the shared secret that the test has (5); whether it is all zeros
/// is a check of its own (6.1), which `zero` answers.
fn x25519(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let op = match group["curve"].as_str() {
        Some("curve25519") => "x25519",
        Some("curve448") => "x448",
        other => bail!("which curve is {other:?}?"),
    };
    let request = json!({ "op": op, "private": test["private"], "public": test["public"] });
    // A key of another length gives none, and its secret is empty.
    let shared = test["shared"].as_str().context("no shared secret")?;
    let zero = !shared.is_empty() && shared.chars().all(|digit| digit == '0');
    let expected = match test["result"].as_str() {
        Some("valid" | "acceptable") => json!({ "secret": test["shared"], "zero": zero }),
        Some("invalid") => no_result(),
        other => bail!("a result {other:?}"),
    };
    ensure!(!zero || has_flag(test, "ZeroSharedSecret"), "a secret of zeros without the flag");
    Ok(vec![("", request, expected)])
}

/// Verification of Ed25519 (RFC 8032, 5.1.7), by its own rule: the equation with the cofactor, and k the whole number. What
/// Wycheproof calls acceptable, keys of mixed or small order, verifies by that rule, since the cofactor takes the points of
/// small order away (step 3); without the cofactor the answer depends on whether k is taken modulo L (spec 063 FR16).
fn ed25519(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let key = &group["publicKey"];
    ensure!(key["curve"] == "edwards25519", "which curve is {}?", key["curve"]);
    let request = json!({ "op": "ed25519 verify", "public": key["pk"], "message": test["msg"], "signature": test["sig"] });
    let valid = match test["result"].as_str() {
        Some("valid") => true,
        Some("invalid") => false,
        Some("acceptable")
            if has_flag(test, "MixedOrderPublicKey") || has_flag(test, "SmallOrderPublicKey") =>
        {
            true
        }
        other => bail!("a result {other:?} with the flags {}", test["flags"]),
    };
    Ok(vec![("", request, json!({ "valid": valid }))])
}

/// Verification of Ed448 (RFC 8032, 5.2.7), where nothing is left to the reader: no test is acceptable.
fn ed448(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let key = &group["publicKey"];
    ensure!(key["curve"] == "edwards448", "which curve is {}?", key["curve"]);
    let request = json!({ "op": "ed448 verify", "public": key["pk"], "message": test["msg"], "signature": test["sig"] });
    Ok(vec![("", request, json!({ "valid": is_valid(test)? }))])
}

/// The parameters of a curve by its object identifier. The coefficients and coordinates have as many bytes as the field.
fn curve_parameters(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    let number = |name: &str| -> Result<&str> {
        Ok(test[name].as_str().with_context(|| format!("no `{name}`"))?.trim_start_matches('0'))
    };
    let size = number("p")?.len().div_ceil(2) * 2;
    let element = |name: &str| Ok::<_, anyhow::Error>(format!("{:0>size$}", number(name)?));
    let cofactor = test["h"].as_u64().context("no cofactor")?;
    let expected = json!({ "field": number("p")?, "a": element("a")?, "b": element("b")?, "gx": element("gx")?,
                           "gy": element("gy")?, "n": number("n")?, "h": format!("{cofactor:x}") });
    Ok(vec![("", json!({ "op": "ec domain", "curve": test["oid"] }), expected)])
}

/// Whether a number is prime. The file has its numbers in two's complement, and takes either answer for one that is less than 0 and whose absolute value is a prime: here such a number is none. Lucas' test follows the bases, for some numbers
/// of the file pass these.
fn primality(_: &File, _: &Value, test: &Value) -> Result<Asked> {
    let is_prime = match test["result"].as_str() {
        Some("acceptable") => {
            ensure!(has_flag(test, "NegativeOfPrime"), "either answer, and it says not why");
            false
        }
        _ => is_valid(test)?,
    };
    let request =
        json!({ "op": "prime check", "value": test["value"], "signed": true, "bases": BASES, "lucas": true });
    Ok(vec![("", request, json!({ "prime": is_prime }))])
}

/// The fields of a private key of RSA, in the second form (RFC 8017, 3.2): the primes, their exponents and coefficients, and
/// the triplets of the primes after the second.
fn rsa_crt(key: &Value) -> Result<Value> {
    let others = match key.get("otherPrimeInfos") {
        None => Vec::new(),
        Some(infos) => {
            let infos = infos.as_array().context("no list of other primes")?;
            let triplet = |info: &Value| -> Result<Value> {
                let info = info.as_array().filter(|info| info.len() == 3).context("no triplet")?;
                Ok(json!({ "r": info[0], "d": info[1], "t": info[2] }))
            };
            infos.iter().map(triplet).collect::<Result<_>>()?
        }
    };
    Ok(json!({ "p": key["prime1"], "q": key["prime2"], "dp": key["exponent1"], "dq": key["exponent2"],
               "qi": key["coefficient"], "others": others }))
}

/// A request of RSA with a private key, once in each of its forms: so that both ways of RSADP are checked (RFC 8017, 5.1.2).
fn rsa_with_both_forms(key: &Value, request: Value, expected: Value) -> Result<Asked> {
    let mut exponent = request.clone();
    exponent["n"] = key["modulus"].clone();
    exponent["d"] = key["privateExponent"].clone();
    let mut crt = request;
    for (name, value) in rsa_crt(key)?.as_object().context("no key")? {
        crt[name] = value.clone();
    }
    Ok(vec![("exponent", exponent, expected.clone()), ("crt", crt, expected)])
}

/// The mask generation function of a group: MGF1 with its hash function, or SHAKE128 or SHAKE256 itself (FIPS 186-5, 5.4).
fn rsa_mgf(group: &Value) -> Result<(String, String)> {
    let mgf = group["mgf"].as_str().context("no mask generation function")?;
    let hash = group["mgfSha"].as_str().unwrap_or_default();
    match mgf {
        "MGF1" => Ok(("MGF1".to_string(), hash.to_string())),
        "SHAKE128" | "SHAKE256" => Ok((mgf.to_string(), String::new())),
        other => bail!("which mask generation function is `{other}`?"),
    }
}

/// RSAES-OAEP-DECRYPT (RFC 8017, 7.1.2). What Wycheproof calls acceptable, ciphertexts that are small numbers, decrypts as the RFC
/// says all the same.
fn rsa_oaep(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let (mgf, mgf_hash) = rsa_mgf(group)?;
    let request = json!({ "op": "rsa oaep decrypt", "hash": group["sha"], "mgf": mgf, "mgf hash": mgf_hash,
                          "ciphertext": test["ct"], "label": test["label"] });
    let expected = match test["result"].as_str() {
        Some("valid") => json!({ "message": test["msg"] }),
        Some("acceptable") if has_flag(test, "SmallIntegerCiphertext") => json!({ "message": test["msg"] }),
        Some("invalid") => no_result(),
        other => bail!("a result {other:?} with the flags {}", test["flags"]),
    };
    rsa_with_both_forms(&group["privateKey"], request, expected)
}

/// RSAES-PKCS1-V1_5-DECRYPT (RFC 8017, 7.2.2).
fn rsa_pkcs1_decrypt(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "rsa pkcs1 decrypt", "ciphertext": test["ct"] });
    rsa_with_both_forms(
        &group["privateKey"],
        request,
        right_or_error(test, json!({ "message": test["msg"] }))?,
    )
}

/// RSASSA-PKCS1-V1_5-SIGN (RFC 8017, 8.2.1), which is deterministic. What Wycheproof calls acceptable, a weak hash function, a small
/// modulus and a small public exponent, signs as the RFC says all the same: it sets no limits on these.
fn rsa_pkcs1_sign(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let key = &group["privateKey"];
    let request = json!({ "op": "rsa pkcs1 sign", "n": key["modulus"], "d": key["privateExponent"], "hash": group["sha"],
                          "message": test["msg"] });
    let weak = ["WeakHash", "SmallModulus", "SmallPublicKey"].iter().any(|flag| has_flag(test, flag));
    ensure!(
        test["result"] == "valid" || (test["result"] == "acceptable" && weak),
        "a result {} with the flags {}",
        test["result"],
        test["flags"]
    );
    Ok(vec![("", request, json!({ "signature": test["sig"] }))])
}

/// RSASSA-PKCS1-V1_5-VERIFY (RFC 8017, 8.2.2). What Wycheproof calls acceptable is a DigestInfo without the NULL of its parameters. The steps compare the
/// whole encoding, which has that NULL, so such a signature is invalid by them; by the rule of RFC 5246, 4.7 it is valid. Every test is asked by both rules,
/// for nothing else may become valid by the second one.
fn rsa_pkcs1_verify(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let key = &group["publicKey"];
    let request = |takes_absent: bool| {
        json!({ "op": "rsa pkcs1 verify", "n": key["modulus"], "e": key["publicExponent"], "hash": group["sha"],
                "message": test["msg"], "signature": test["sig"], "takes absent parameters": takes_absent })
    };
    let missing_null = test["result"] == "acceptable" && has_flag(test, "MissingNull");
    Ok(vec![
        ("", request(false), json!({ "valid": !missing_null && is_valid(test)? })),
        ("rfc5246", request(true), json!({ "valid": missing_null || is_valid(test)? })),
    ])
}

/// RSASSA-PSS-VERIFY (RFC 8017, 8.1.2), with the salt's length of the group.
fn rsa_pss_verify(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let key = &group["publicKey"];
    let (mgf, mgf_hash) = rsa_mgf(group)?;
    let request = json!({ "op": "rsa pss verify", "n": key["modulus"], "e": key["publicExponent"], "hash": group["sha"],
                          "mgf": mgf, "mgf hash": mgf_hash, "salt length": group["sLen"], "message": test["msg"],
                          "signature": test["sig"] });
    Ok(vec![("", request, json!({ "valid": is_valid(test)? }))])
}

/// ML-KEM (FIPS 203): keys from a seed, which is d and then z; encapsulation with the m of the file; and decapsulation with a key or with a
/// seed. A ciphertext that was changed gives the secret of the implicit rejection, which the file has as valid.
fn ml_kem(_: &File, group: &Value, test: &Value) -> Result<Asked> {
    let set = &group["parameterSet"];
    let halves = || -> Result<(&str, &str)> {
        let seed = test["seed"].as_str().context("no seed")?;
        ensure!(seed.is_char_boundary(seed.len().min(64)), "a seed that is not hexadecimal");
        Ok(seed.split_at(seed.len().min(64)))
    };
    let (request, expected) = match group["type"].as_str() {
        Some("MLKEMKeyGen") => {
            let (d, z) = halves()?;
            (
                json!({ "op": "ml-kem key pair", "set": set, "d": d, "z": z }),
                json!({ "ek": test["ek"], "dk": test["dk"] }),
            )
        }
        Some("MLKEMEncapsTest") => (
            json!({ "op": "ml-kem encapsulate", "set": set, "ek": test["ek"], "m": test["m"] }),
            json!({ "secret": test["K"], "ciphertext": test["c"] }),
        ),
        Some("MLKEMTest") => {
            let (d, z) = halves()?;
            let request =
                json!({ "op": "ml-kem decapsulate", "set": set, "d": d, "z": z, "ciphertext": test["c"] });
            let expected = right_or_error(test, json!({ "secret": test["K"] }))?;
            let keys = json!({ "op": "ml-kem key pair", "set": set, "d": d, "z": z });
            let mut asked = vec![("", request, expected)];
            if let Some(ek) = test.get("ek").filter(|ek| *ek != "") {
                asked.push(("key", keys, json!({ "ek": ek })));
            }
            return Ok(asked);
        }
        Some("MLKEMDecapsValidationTest") => (
            json!({ "op": "ml-kem decapsulate", "set": set, "dk": test["dk"], "ciphertext": test["c"] }),
            json!({ "secret": test["K"] }),
        ),
        other => bail!("a group of the type {other:?}"),
    };
    Ok(vec![("", request, right_or_error(test, expected)?)])
}

/// ML-DSA (FIPS 204): signatures by a private key or by a seed, deterministic ones but for those with an `rnd`, and verification. A test has a
/// message with its context, and mostly its representative μ too, or that alone for the internal functions.
fn ml_dsa(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let set = file.set.context("no parameter set in the file's name")?;
    let mut message = json!({ "set": set });
    if let Some(text) = test.get("msg") {
        message["message"] = text.clone();
        message["context"] = test.get("ctx").cloned().unwrap_or(json!(""));
    } else {
        message["mu"] = test["mu"].clone();
    }
    match group["type"].as_str() {
        Some("MlDsaVerify") => {
            message["op"] = json!("ml-dsa verify");
            message["pk"] = group["publicKey"].clone();
            message["signature"] = test["sig"].clone();
            Ok(vec![("", message, json!({ "valid": test["result"] == "valid" }))])
        }
        Some("MlDsaSign") => {
            let mut representative = message.clone();
            message["op"] = json!("ml-dsa sign");
            message["rnd"] = test.get("rnd").cloned().unwrap_or(json!("00".repeat(32)));
            match (group.get("privateKey"), group.get("privateSeed")) {
                (Some(key), None) => message["sk"] = key.clone(),
                (None, Some(seed)) => message["seed"] = seed.clone(),
                other => bail!("the private key {other:?}"),
            }
            let mut asked = vec![("", message, right_or_error(test, json!({ "signature": test["sig"] }))?)];
            if let (Some(_), Some(mu), true) =
                (test.get("msg"), test.get("mu"), group["publicKey"].is_string())
            {
                representative["op"] = json!("ml-dsa representative");
                representative["pk"] = group["publicKey"].clone();
                asked.push(("mu", representative, json!({ "mu": mu })));
            }
            Ok(asked)
        }
        other => bail!("a group of the type {other:?}"),
    }
}
