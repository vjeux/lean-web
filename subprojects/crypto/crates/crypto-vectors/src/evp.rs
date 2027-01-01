//! What OpenSSL tests its algorithms with, of the version that the pinned Node has, what the authors of BLAKE2 and SipHash give with their code (spec 063 FR19), and BoringSSL's vectors of HPKE (spec 063 FR13).
//!
//! A file of OpenSSL's has groups of lines `name = value` with empty lines between them, and a case is a group by its number in the file, `evpciph_aria/12`. Of a cipher it is asked to encrypt and to decrypt.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value, json};

use crate::files::{self, Sorted, Use};
use crate::hpke;
use crate::judge::{judge, no_result};
use crate::landing;

pub struct Evp;

/// A group of lines. A name can come more than once, as `AAD` and `Ctrl` do.
struct Group(Vec<(String, String)>);

/// What a group asks.
enum Asked {
    /// Each request by what it is called, with what is expected.
    Of(Vec<(&'static str, Value, Value)>),
    /// Nothing that the library is to answer, and why.
    Nothing(&'static str),
}

use Asked::{Nothing, Of};

type Reader = fn(&Group) -> Result<Asked>;

const READ: &[(&str, Reader)] = &[
    ("evpciph_aes_ccm_cavs", cipher),
    ("evpciph_aes_common", cipher),
    ("evpciph_aes_cts", cipher),
    ("evpciph_aes_gcm_siv", cipher),
    ("evpciph_aes_ocb", cipher),
    ("evpciph_aes_siv", cipher),
    ("evpciph_aes_wrap", cipher),
    ("evpciph_aria", cipher),
    ("evpciph_camellia", cipher),
    ("evpciph_camellia_cts", cipher),
    ("evpciph_chacha", cipher),
    ("evpciph_des3_common", cipher),
    ("evpciph_sm4", cipher),
    ("evpkdf_argon2", derivation),
    ("evpkdf_hkdf", derivation),
    ("evpkdf_pbkdf2", derivation),
    ("evpkdf_scrypt", derivation),
    ("evpmac_blake", code),
    ("evpmac_cmac_des", code),
    ("evpmac_common", code),
    ("evpmac_poly1305", code),
    ("evpmac_siphash", code),
    ("evpmac_sm3", code),
    ("evpmd_blake", digest),
    ("evpmd_md", digest),
    ("evpmd_ripemd", digest),
    ("evpmd_sha", digest),
    ("evpmd_sm3", digest),
    ("evppbe_pbkdf2", password),
    ("evppbe_pkcs12", password),
    ("evppbe_scrypt", password),
];

const LEFT_OUT: &[(&str, &str, Option<&str>)] = &[
    ("evpencod", "the formats of base 64 are tested with RFC 4648's examples", None),
    (
        "evpciph_aes_stitched",
        "a cipher with a code in one, which only TLS 1.2 in OpenSSL has",
        Some("spec 063 DEC-3"),
    ),
    ("evpciph_rc4", "RC4 is there for PDF, with the vectors of RFC 6229", Some("spec 063 DEC-3")),
    ("evpciph_", "nothing in scope reaches the cipher", Some("spec 063 DEC-3")),
    ("evpkdf_", "nothing in scope reaches the derivation, or NIST's files test it", Some("spec 063 DEC-3")),
    ("evpmd_", "nothing in scope reaches the function", Some("spec 063 DEC-3")),
    ("evppkey_", "the suites of public keys test these algorithms", None),
    ("evprand", "randomness is an argument (spec 063 FR14)", Some("spec 063 DEC-3")),
];

const DIRECTORY: &str = "test/recipes/30-test_evp_data/";

fn what(name: &str) -> Option<Use<Reader>> {
    let Some(file) = name.strip_prefix(DIRECTORY).and_then(|name| name.strip_suffix(".txt")) else {
        return Some(Use::LeftOut("it is the license", Some(NO_TEST)));
    };
    if let Some((_, reader)) = READ.iter().find(|(name, _)| *name == file) {
        return Some(Use::Read(*reader));
    }
    LEFT_OUT.iter().find(|(start, ..)| file.starts_with(start)).map(|(_, why, by)| Use::LeftOut(why, *by))
}

fn sorted(inputs: &Inputs) -> Result<Sorted<Reader>> {
    files::sort(inputs.directory("openssl-vectors")?, what)
}

impl Suite for Evp {
    fn name(&self) -> &str {
        "evp"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (id, asked) in of_openssl(inputs)?.1 {
            let Of(asked) = asked else { continue };
            for (part, request, expected) in asked {
                let id = if part.is_empty() { id.clone() } else { format!("{id}/{part}") };
                cases.push(Case { id, request, expected });
            }
        }
        cases.extend(of_blake2(inputs)?);
        cases.extend(of_siphash(inputs)?);
        cases.extend(hpke::of_boringssl(inputs)?);
        Ok(cases)
    }

    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        landing::some(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let (mut left_out, all) = of_openssl(inputs)?;
        left_out.extend(all.into_iter().filter_map(|(id, asked)| match asked {
            Nothing(why) => Some((id, Cause::left_out(why, Some("spec 063 DEC-3")))),
            Of(_) => None,
        }));
        Ok(left_out)
    }
}

type LeftOut = Vec<(String, Cause)>;

/// The files of OpenSSL's that are left out, and what each group of the others asks.
fn of_openssl(inputs: &Inputs) -> Result<(LeftOut, Vec<(String, Asked)>)> {
    let sorted = sorted(inputs)?;
    let mut all = Vec::new();
    for found in sorted.read {
        let text = std::fs::read_to_string(&found.path)?;
        let name = found.path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
        for (i, group) in groups(&text)?.iter().enumerate() {
            let id = format!("{name}/{}", i + 1);
            let of_fips = group.find("Result").is_some()
                && (group.find("Availablein") == Some("fips") || group.find("FIPSversion").is_some());
            let asked = if of_fips {
                Nothing("what OpenSSL's module for FIPS 140 refuses by its own rules")
            } else {
                (found.reader)(group).with_context(|| format!("in {id}"))?
            };
            all.push((id, asked));
        }
    }
    Ok((sorted.left_out, all))
}

fn groups(text: &str) -> Result<Vec<Group>> {
    let mut all = Vec::new();
    let mut own = Vec::new();
    for line in text.lines().map(str::trim).chain([""]) {
        if line.is_empty() {
            // A title stands alone.
            let has_more = own.iter().any(|(name, _): &(String, String)| name != "Title");
            if has_more {
                all.push(Group(std::mem::take(&mut own)));
            }
            own.clear();
        } else if !line.starts_with('#') {
            let (name, value) = line.split_once('=').with_context(|| format!("`{line}` has no value"))?;
            own.push((name.trim().to_string(), value.trim().to_string()));
        }
    }
    Ok(all)
}

/// The bytes of a value in hexadecimal digits: it has digits, or a text between quotation marks, or is no pointer at all, which is an empty string to OpenSSL.
fn hex(value: &str) -> String {
    if value == "NULL" {
        return String::new();
    }
    match value.strip_prefix('"').and_then(|rest| rest.strip_suffix('"')) {
        Some(text) => text.bytes().map(|byte| format!("{byte:02x}")).collect(),
        None => value.to_ascii_lowercase(),
    }
}

impl Group {
    fn find(&self, name: &str) -> Option<&str> {
        self.0.iter().find(|(own, _)| own.eq_ignore_ascii_case(name)).map(|(_, value)| value.as_str())
    }

    fn get(&self, name: &str) -> Result<&str> {
        self.find(name).with_context(|| format!("no `{name}`"))
    }

    fn all(&self, name: &str) -> Vec<String> {
        self.0.iter().filter(|(own, _)| own == name).map(|(_, value)| hex(value)).collect()
    }

    /// The controls: `Ctrl.iter = iter:3`.
    fn controls(&self) -> BTreeMap<&str, &str> {
        let lines = self.0.iter().filter(|(name, _)| name.starts_with("Ctrl"));
        lines.filter_map(|(_, value)| value.split_once(':')).collect()
    }
}

/// The request for a cipher by OpenSSL's name, and whether it has a tag.
fn named(name: &str) -> Result<(Value, bool)> {
    let name = name.to_ascii_lowercase();
    let name = match name.as_str() {
        "chacha20" => return Ok((json!({ "op": "chacha20" }), false)),
        "chacha20-poly1305" => return Ok((json!({ "op": "chacha20-poly1305", "tag size": 16 }), true)),
        "des-ede3-cbc" | "des-ede3-ecb" | "des-ede3-cfb1" => name.replace("des-ede3-", "des-ede3-0-"),
        "des-ede-ecb" => "des-ede-0-ecb".to_string(),
        other => other
            .trim_start_matches("id-")
            .replace("aes128-", "aes-128-")
            .replace("aes192-", "aes-192-")
            .replace("aes256-", "aes-256-")
            .replace("sm4-", "sm4-128-"),
    };
    let (cipher, mode) = match name.split("-0-").collect::<Vec<_>>()[..] {
        [cipher, mode] => (cipher, mode),
        _ => {
            let mut parts = name.splitn(3, '-');
            let (Some(cipher), Some(_), Some(mode)) = (parts.next(), parts.next(), parts.next()) else {
                bail!("a cipher `{name}`")
            };
            (cipher, mode)
        }
    };
    let chained = |mode: &str, segment: u32| {
        let mut request = json!({ "op": "block cipher", "cipher": cipher, "mode": mode });
        if segment > 0 {
            request["segment"] = json!(segment);
        }
        Ok((request, false))
    };
    let wide = |mode: &str, has_tag: bool| {
        Ok((json!({ "op": "wide cipher", "cipher": cipher, "mode": mode }), has_tag))
    };
    match mode {
        "ecb" | "cbc" | "ofb" => chained(mode, 0),
        "cbc-cts" => chained("cs1", 0),
        "cfb" => chained("cfb", 128),
        "cfb8" => chained("cfb", 8),
        "cfb1" => chained("cfb", 1),
        "ctr" => wide("ctr", false),
        "gcm" | "ccm" | "ocb" => wide(mode, true),
        // OpenSSL has it with AES-192 too, which RFC 8452 does not.
        "gcm-siv" => Ok((json!({ "op": "gcm-siv", "takes 192": true }), true)),
        "siv" => Ok((json!({ "op": "siv", "cipher": cipher }), true)),
        "xts" => Ok((json!({ "op": "xts", "cipher": cipher }), false)),
        "wrap" | "wrap-inv" | "wrap-pad" | "wrap-pad-inv" => {
            let (mut request, has_tag) =
                wide(if mode.contains("pad") { "wrap padded" } else { "wrap" }, false)?;
            request["inverse"] = json!(mode.ends_with("-inv"));
            Ok((request, has_tag))
        }
        other => bail!("a mode `{other}`"),
    }
}

fn cipher(group: &Group) -> Result<Asked> {
    let (mut request, has_tag) = named(group.get("Cipher")?)?;
    let (plaintext, ciphertext) =
        (hex(group.find("Plaintext").unwrap_or_default()), hex(group.find("Ciphertext").unwrap_or_default()));
    request["key"] = json!(hex(group.get("Key")?));
    let iv = hex(group.find("IV").unwrap_or_default());
    match (
        request["op"].as_str().unwrap_or_default().to_string(),
        request["mode"].as_str().unwrap_or_default().to_string(),
    ) {
        // OpenSSL's vector of ChaCha20 has sixteen bytes: the counter with its lowest byte first, and the nonce.
        (op, _) if op == "chacha20" => {
            let counter = u32::from_str_radix(iv.get(..8).context("no counter")?, 16)?.swap_bytes();
            request["counter"] = json!(counter);
            request["iv"] = json!(&iv[8..]);
        }
        (_, mode) if mode == "ctr" => {
            request["counter"] = json!(iv);
            request["bits"] = json!(128);
        }
        _ if !iv.is_empty() || has_tag => request["iv"] = json!(iv),
        _ => {}
    }
    if let Some(variant) = group.find("CTSMode") {
        request["mode"] = json!(variant.to_ascii_lowercase());
    }
    if request["op"] == "xts" {
        // SM4's mode is that of GB/T 17964 unless the other is asked.
        request["gb"] = json!(request["cipher"] == "sm4" && group.find("XTSStandard") != Some("IEEE"));
    }
    let tag = hex(group.find("Tag").unwrap_or_default());
    if request["op"] == "siv" {
        request["strings"] = json!(group.all("AAD"));
        request.as_object_mut().context("a request")?.remove("iv");
    } else if has_tag {
        request["aad"] = json!(hex(group.find("AAD").unwrap_or_default()));
        request["tag size"] = json!(tag.len() / 2);
    }
    let is_siv = request["op"] == "siv";
    if group.find("Unapproved").is_some() && request["mode"] == "gcm" {
        return Ok(Nothing("a tag of another size than the seven of SP 800-38D, 5.2.1.2"));
    }
    let fails = group.find("Result").is_some();
    let sealed = if is_siv { format!("{tag}{ciphertext}") } else { ciphertext.clone() };
    let with = |text: &str, decrypts: bool| {
        let mut own = request.clone();
        own["text"] = json!(text);
        own["decrypt"] = json!(decrypts);
        if has_tag && !is_siv {
            own["tag"] = json!(tag);
        }
        own
    };
    let operation = group.find("Operation").map(str::to_ascii_uppercase);
    let mut asked = Vec::new();
    if operation.as_deref() != Some("DECRYPT") {
        let right = if has_tag && !is_siv {
            json!({ "text": ciphertext, "tag": tag })
        } else {
            json!({ "text": sealed })
        };
        asked.push(("encrypt", with(&plaintext, false), if fails { no_result() } else { right }));
    }
    if operation.as_deref() != Some("ENCRYPT") {
        asked.push((
            "decrypt",
            with(&sealed, true),
            if fails { no_result() } else { json!({ "text": plaintext }) },
        ));
    }
    Ok(Of(asked))
}

/// The names of hash functions, in small letters and without `-` and `_`.
const HASHES: &[(&str, &str)] = &[
    ("md4", "MD4"),
    ("md5", "MD5"),
    ("md5sha1", "MD5-SHA-1"),
    ("ripemd160", "RIPEMD-160"),
    ("sm3", "SM3"),
    ("sha1", "SHA-1"),
    ("sha224", "SHA-224"),
    ("sha256", "SHA-256"),
    ("sha384", "SHA-384"),
    ("sha512", "SHA-512"),
    ("sha512224", "SHA-512/224"),
    ("sha512256", "SHA-512/256"),
    ("sha3224", "SHA3-224"),
    ("sha3256", "SHA3-256"),
    ("sha3384", "SHA3-384"),
    ("sha3512", "SHA3-512"),
    ("keccak224", "KECCAK-224"),
    ("keccak256", "KECCAK-256"),
    ("keccak384", "KECCAK-384"),
    ("keccak512", "KECCAK-512"),
    ("sha256192", "SHA-256/192"),
    ("blake2b512", "BLAKE2b-512"),
    ("blake2s256", "BLAKE2s-256"),
];

fn hash(name: &str) -> Option<&'static str> {
    let name = name.to_ascii_lowercase().replace(['-', '_'], "");
    HASHES.iter().find(|(own, _)| *own == name).map(|(_, hash)| *hash)
}

/// The input of a function that hashes: each `Input`, as many times more as `Ncopy` and `Count` after it say.
fn input(group: &Group) -> Result<String> {
    let mut all = String::new();
    let mut own = String::new();
    for (name, value) in &group.0 {
        match name.as_str() {
            "Input" => {
                all += &own;
                own = hex(value);
            }
            "Ncopy" | "Count" => own = own.repeat(value.parse()?),
            _ => {}
        }
    }
    Ok(all + &own)
}

/// A hash function by OpenSSL's name.
fn digest(group: &Group) -> Result<Asked> {
    let name = group.get("Digest")?.to_ascii_lowercase();
    let message = input(group)?;
    let output = hex(group.find("Output").unwrap_or_default());
    let size = match group.find("OutputSize") {
        Some(size) => size.parse::<usize>()?,
        None => output.len() / 2,
    };
    let (request, expected) = match name.as_str() {
        "blake2b512" | "blake2s256" => {
            let function = if name.starts_with("blake2b") { "BLAKE2b" } else { "BLAKE2s" };
            let request = json!({ "op": "blake2", "function": function, "size": size, "message": message });
            (request, json!({ "digest": output }))
        }
        "shake128" | "shake256" => {
            let request = json!({ "op": "xof", "function": name.to_ascii_uppercase(), "bits": 8 * size, "message": message });
            (request, json!({ "output": output }))
        }
        _ => {
            if name == "md2" {
                return Ok(Nothing("nothing in scope reaches MD2"));
            }
            let hash = hash(&name).with_context(|| format!("a function `{name}`"))?;
            (json!({ "op": "digest", "hash": hash, "message": message }), json!({ "digest": output }))
        }
    };
    Ok(Of(vec![("", request, if group.find("Result").is_some() { no_result() } else { expected })]))
}

fn code(group: &Group) -> Result<Asked> {
    // `CMAC by EVP_PKEY` is the same code by another function of OpenSSL's.
    let name = group.get("MAC")?.to_ascii_lowercase().replace(" by evp_pkey", "");
    let controls = group.controls();
    let (key, message, output) = (
        hex(group.get("Key")?),
        hex(group.find("Input").unwrap_or_default()),
        hex(group.find("Output").unwrap_or_default()),
    );
    let size = match controls.get("size") {
        Some(size) => size.parse::<usize>()?,
        None => output.len() / 2,
    };
    let fails = group.find("Result").is_some();
    let mac = if fails { no_result() } else { json!({ "mac": output }) };
    let request = match name.as_str() {
        "blake2bmac" | "blake2smac" => {
            let function = if name == "blake2bmac" { "BLAKE2b" } else { "BLAKE2s" };
            let optional = |name: &str| hex(group.find(name).unwrap_or_default());
            // A code without a key is none to OpenSSL.
            let request = json!({ "op": "blake2", "function": function, "size": if size == 0 { if function == "BLAKE2b" { 64 } else { 32 } } else { size }, "key": key,
                                  "salt": optional("Salt"), "personalization": optional("Custom"), "message": message });
            return Ok(Of(vec![(
                "",
                request,
                if fails { no_result() } else { json!({ "digest": output }) },
            )]));
        }
        "siphash" => {
            if fails && size != 8 && size != 16 {
                return Ok(Nothing("a code of a size that there is not"));
            }
            let rounds =
                |name: &str, usual: u32| controls.get(name).map_or(Ok(usual), |value| value.parse::<u32>());
            json!({ "op": "siphash", "c": rounds("c-rounds", 2)?, "d": rounds("d-rounds", 4)?, "key": key, "message": message, "long": size != 8 })
        }
        "cmac" => {
            let algorithm = group.get("Algorithm")?.to_ascii_lowercase();
            let Some(cipher) = algorithm.strip_suffix("-cbc") else {
                return Ok(Nothing(
                    "CMAC is asked with the name of another mode than CBC, and the code has no mode",
                ));
            };
            // A cipher's name says how long the key is.
            let bits = cipher.split('-').nth(1).and_then(|bits| bits.parse::<usize>().ok());
            if bits.is_some_and(|bits| bits != 4 * key.len()) {
                return Ok(Nothing("a key of another size than the cipher's name says"));
            }
            json!({ "op": "cmac", "cipher": cipher.split("-1").next().and_then(|name| name.split("-2").next()), "key": key, "message": message,
                    "bits": 4 * output.len() })
        }
        "hmac" => {
            let Some(hash) = hash(group.get("Algorithm")?) else {
                return Ok(Nothing("HMAC with a function whose output has any length"));
            };
            json!({ "op": "hmac", "hash": hash, "key": key, "text": message, "bits": 4 * output.len() })
        }
        // GMAC is GCM without a plaintext (SP 800-38D, 5.2).
        "gmac" => {
            let request = json!({ "op": "wide cipher", "cipher": "aes", "mode": "gcm", "key": key, "iv": hex(group.get("IV")?), "aad": message, "text": "",
                                  "tag size": output.len() / 2, "decrypt": false });
            return Ok(Of(vec![(
                "",
                request,
                if fails { no_result() } else { json!({ "text": "", "tag": output }) },
            )]));
        }
        "poly1305" => json!({ "op": "poly1305", "key": key, "message": message }),
        "kmac128" | "kmac256" => {
            let any_length = controls.get("xof") == Some(&"1") || group.find("XOF") == Some("1");
            if fails {
                return Ok(Nothing("a size of output or key that OpenSSL refuses, and the text does not"));
            }
            json!({ "op": "kmac", "strength": if name == "kmac128" { 128 } else { 256 }, "key": key, "message": message, "bits": 4 * output.len(),
                    "customization": hex(group.find("Custom").unwrap_or_default()), "any length": any_length })
        }
        other => bail!("a code `{other}`"),
    };
    Ok(Of(vec![("", request, mac)]))
}

fn derivation(group: &Group) -> Result<Asked> {
    let name = group.get("KDF")?.to_ascii_lowercase();
    let controls = group.controls();
    let output = hex(group.find("Output").unwrap_or_default());
    // `hexsalt` has digits, and `salt` a text. What comes more than once is one string in pieces.
    let octets = |name: &str| -> String {
        let lines = group
            .0
            .iter()
            .filter(|(own, _)| own.starts_with("Ctrl"))
            .filter_map(|(_, value)| value.split_once(':'));
        let pieces = lines.filter_map(|(own, value)| match own.strip_prefix("hex") {
            Some(rest) if rest == name => Some(value.to_ascii_lowercase()),
            _ if own == name => Some(value.bytes().map(|byte| format!("{byte:02x}")).collect()),
            _ => None,
        });
        pieces.collect()
    };
    let number = |name: &str, usual: u64| {
        let digits =
            controls.get(name).map(|value| value.strip_prefix("0x").map_or((*value, 10), |rest| (rest, 16)));
        digits.map_or(Ok(usual), |(digits, base)| u64::from_str_radix(digits, base))
    };
    let size = number("size", output.len() as u64 / 2)?;
    let fails = group.find("Result").is_some();
    let (request, right) = match name.as_str() {
        "argon2d" | "argon2i" | "argon2id" => {
            if controls.contains_key("threads") && fails || controls.contains_key("version") {
                return Ok(Nothing(
                    "the text has no number of threads, and only one version (RFC 9106, 3.1)",
                ));
            }
            if fails && controls.get("hexsalt").is_some_and(|salt| salt.len() < 16) {
                return Ok(Nothing(
                    "OpenSSL wants a salt of 8 bytes, and the text asks for no least size (RFC 9106, 3.1)",
                ));
            }
            let size = if size == 0 { 64 } else { size };
            let request = json!({ "op": "argon2", "kind": &name[6..], "lanes": number("lanes", 1)?, "memory": number("memcost", 8)?, "passes": number("iter", 3)?,
                                  "size": size, "password": octets("pass"), "salt": octets("salt"), "secret": octets("secret"), "data": octets("ad") });
            (request, json!({ "tag": output }))
        }
        "scrypt" | "id-scrypt" => {
            if fails {
                return Ok(Nothing("a limit of OpenSSL's for memory, which the text does not have"));
            }
            let request = json!({ "op": "scrypt", "password": octets("pass"), "salt": octets("salt"), "cost": number("n", 1)?, "block size": number("r", 8)?,
                                  "parallelism": number("p", 1)?, "size": size });
            (request, json!({ "key": output }))
        }
        "hkdf" => {
            let Some(hash) = hash(controls.get("digest").copied().unwrap_or_default()) else {
                return Ok(Nothing("HKDF without a hash function, or with one whose output has any length"));
            };
            if !controls.contains_key("key") && !controls.contains_key("hexkey") {
                return Ok(Nothing("OpenSSL wants a key to be given, and here it always is"));
            }
            let op = match controls.get("mode").copied().unwrap_or_default() {
                "" | "EXTRACT_AND_EXPAND" => "hkdf",
                "EXTRACT_ONLY" if fails => {
                    return Ok(Nothing("OpenSSL wants to be asked for all of what is extracted"));
                }
                "EXTRACT_ONLY" => "hkdf extract",
                "EXPAND_ONLY" => "hkdf expand",
                other => bail!("a mode `{other}`"),
            };
            let request = json!({ "op": op, "hash": hash, "ikm": octets("key"), "salt": octets("salt"), "info": octets("info"), "size": size });
            (request, json!({ "key": output }))
        }
        "pbkdf2" => {
            let Some(hash) = hash(controls.get("digest").copied().unwrap_or_default()) else {
                return Ok(Nothing("PBKDF2 with a function whose output has any length"));
            };
            if fails {
                return Ok(Nothing(
                    "a limit of OpenSSL's for passwords and salts, which the text does not have",
                ));
            }
            let request = json!({ "op": "pbkdf2", "hash": hash, "password": octets("pass"), "salt": octets("salt"), "iterations": number("iter", 1)?, "size": size });
            (request, json!({ "key": output }))
        }
        other => bail!("a derivation `{other}`"),
    };
    Ok(Of(vec![("", request, if fails { no_result() } else { right })]))
}

fn password(group: &Group) -> Result<Asked> {
    let number = |name: &str| -> Result<u64> { Ok(group.get(name)?.parse()?) };
    let key = hex(group.get("Key")?);
    if group.get("PBE")? == "pbkdf2" {
        let hash = hash(group.get("MD")?).context("another hash function")?;
        let request = json!({ "op": "pbkdf2", "hash": hash, "password": hex(group.get("Password")?), "salt": hex(group.get("Salt")?), "iterations": number("iter")?,
                              "size": key.len() / 2 });
        return Ok(Of(vec![("", request, json!({ "key": key }))]));
    }
    if group.get("PBE")? == "pkcs12" {
        let hash = hash(group.get("MD")?).context("another hash function")?;
        let request = json!({ "op": "pkcs12 derive", "hash": hash, "id": number("id")?, "password": hex(group.get("Password")?), "salt": hex(group.get("Salt")?),
                              "iterations": number("iter")?, "size": key.len() / 2 });
        return Ok(Of(vec![("", request, json!({ "key": key }))]));
    }
    ensure!(group.get("PBE")? == "scrypt", "another scheme");
    if group.find("Result").is_some() {
        return Ok(Nothing("a limit of OpenSSL's for memory, which the text does not have"));
    }
    let request = json!({ "op": "scrypt", "password": hex(group.get("Password")?), "salt": hex(group.get("Salt")?), "cost": number("N")?, "block size": number("r")?,
                          "parallelism": number("p")?, "size": key.len() / 2 });
    Ok(Of(vec![("", request, json!({ "key": key }))]))
}

/// The digests of BLAKE2 by its authors, with and without a key.
fn of_blake2(inputs: &Inputs) -> Result<Vec<Case>> {
    let path = inputs.directory("blake2-vectors")?.join("testvectors/blake2-kat.json");
    let all: Vec<Value> = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    let mut cases = Vec::new();
    for (i, own) in all.iter().enumerate() {
        let text = |name: &str| own[name].as_str().with_context(|| format!("no `{name}`"));
        let function = match text("hash")? {
            "blake2b" => "BLAKE2b",
            "blake2s" => "BLAKE2s",
            // BLAKE2bp, BLAKE2sp, BLAKE2xb and BLAKE2xs: trees and longer outputs (spec 063 DEC-3).
            _ => continue,
        };
        let request = json!({ "op": "blake2", "function": function, "size": text("out")?.len() / 2, "key": text("key")?, "message": text("in")? });
        cases.push(Case { id: format!("blake2/{i}"), request, expected: json!({ "digest": text("out")? }) });
    }
    ensure!(cases.len() == 1024, "{} digests of BLAKE2b and BLAKE2s", cases.len());
    Ok(cases)
}

/// The codes of SipHash by its authors: under the key 00 01 … 0f, of the messages of 0 to 63 bytes 00 01 …
fn of_siphash(inputs: &Inputs) -> Result<Vec<Case>> {
    let text = std::fs::read_to_string(inputs.directory("siphash-vectors")?.join("vectors.h"))?;
    let mut cases = Vec::new();
    for (name, size) in [("vectors_sip64", 8), ("vectors_sip128", 16)] {
        let own = text
            .split_once(name)
            .with_context(|| format!("no `{name}`"))?
            .1
            .split_once("};")
            .context("no end")?
            .0;
        let bytes: Vec<&str> = own.split("0x").skip(1).filter_map(|rest| rest.get(..2)).collect();
        ensure!(bytes.len() == 64 * size, "{} bytes of `{name}`", bytes.len());
        for (n, mac) in bytes.chunks(size).enumerate() {
            let counted = |n: usize| (0..n).map(|i| format!("{i:02x}")).collect::<String>();
            let request = json!({ "op": "siphash", "c": 2, "d": 4, "key": counted(16), "message": counted(n), "long": size == 16 });
            cases.push(Case {
                id: format!("siphash/{}/{n}", 8 * size),
                request,
                expected: json!({ "mac": mac.concat() }),
            });
        }
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR6: a group has all of its lines, also a name that comes twice, and a title is none.
    #[test]
    fn groups_have_their_lines() {
        let all = groups("# a comment\nTitle = one\n\nCipher = aes-128-siv\nAAD = 01\nAAD = 02\nKey = \"ab\"\n\n\nMAC = x\n").unwrap();
        assert_eq!(all.len(), 2);
        assert_eq!(all[0].all("AAD"), ["01", "02"]);
        assert_eq!(hex(all[0].get("Key").unwrap()), "6162");
        assert!(groups("Cipher\n").is_err());
        assert!(all[1].get("Key").is_err());
    }
}
