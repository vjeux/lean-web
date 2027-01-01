//! The examples that the texts of cryptography print with numbers (spec 063 FR6, FR19): the library is asked for every value that stands there, also for those between the input and the output, which its operation `steps` gives.
//!
//! The sentences and figures of a text are those of `rfc-text` and `pdf-text`, and a case is called by the one whose numbers it has, as the text's marks call it: `rfc5297/A.1/7`. A figure of these sections that no case is made of stops the
//! suite, so that none is lost.

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs};
use serde_json::{Value, json};
use units::Tree;
use units::sentences::Form;

use crate::{cms, hpke, ocsp, pkcs12};

/// A text, the sections of its examples, and who reads them.
type Reader = fn(&Parts) -> Result<Vec<Asked>>;

const RFCS: &[(&str, &[&str], Reader)] = &[
    ("arcfour-draft", &["A"], rc4),
    ("concrete-hybrid-kems", &["B."], hpke::hybrids),
    ("hpke-hpke", &["C.", "D."], hpke::examples),
    ("hpke-pq", &["A."], hpke::examples),
    ("rfc2268", &["5"], cms::rc2),
    ("rfc2631", &["2.1.6", "2.1.7"], cms::key_material),
    ("rfc3211", &["3"], cms::wrapped_twice),
    ("rfc3217", &["3.4", "4.4"], wraps),
    ("rfc3565", &["2.3.1."], cms::key_material),
    ("rfc3713", &["A"], camellia),
    ("rfc4134", &["2.1", "7.1", "B"], cms::messages),
    ("rfc5297", &["A.1", "A.2"], siv),
    ("rfc5649", &["6"], wrap_padded),
    ("rfc5794", &["A.1", "A.2", "A.3"], aria),
    ("rfc6070", &["2"], pbkdf2),
    ("rfc7253", &["A"], ocb),
    ("rfc7693", &["A", "B"], blake2),
    ("rfc7748", &["5.2"], ladders),
    ("rfc7914", &["8", "9", "10", "11", "12"], scrypt),
    ("rfc8188", &["3.1", "3.2"], content_coding),
    ("rfc8291", &["5", "A"], web_push),
    ("rfc8439", &["A.1", "A.2", "A.3", "A.4", "A.5"], chacha),
    ("rfc8452", &["7", "C.1", "C.2", "C.3"], gcm_siv),
    ("rfc8998", &["A.1", "A.2"], sm4_modes),
    ("rfc9106", &["5.1", "5.2", "5.3"], argon2),
    ("rfc9180", &["A."], hpke::examples),
    ("rfc9654", &["2.1"], ocsp::nonce),
    ("rfc9861", &["5"], sponges),
    ("rfc9879", &["A."], pkcs12::with_pbmac1),
    ("rfc9919", &["6", "7.2", "B."], ocsp::lightweight),
    ("rsa-guidance", &["B."], implicit_rejection),
];

const PDFS: &[(&str, &[&str], Reader)] = &[
    ("fips197", &["A.1", "A.2", "A.3"], key_schedule),
    ("siphash", &["A"], siphash),
    (
        "sm2",
        &[
            "Part 1, C.2",
            "Part 1, C.3",
            "Part 2, A.1",
            "Part 2, A.2",
            "Part 2, A.3",
            "Part 5, A.1",
            "Part 5, A.2",
        ],
        sm2,
    ),
    ("sm3", &["A.1", "A.2"], sm3),
    ("sm4", &["A.1", "A.2"], sm4),
    ("sp800-38a", &["F.3.", "F.4."], chained),
    ("sp800-38c", &["C.1", "C.2", "C.3", "C.4"], ccm),
];

/// What the two readers of texts need beside them.
const BESIDE_RFCS: &[&str] = &["rfc-errata"];
const BESIDE_PDFS: &[&str] = &["adobe-core14-metrics", "adobe-glyph-list", "encoding", "nist-corrections"];

/// Examples that no suite has the means for, each with why.
const TOO_LARGE: [(&str, &str); 1] =
    [("rfc7914/12/7", "scrypt with N = 1048576 and r = 8 takes 1 GiB of memory (spec 063 FR15)")];

/// A case of a text: the unit by its place there, the request, and what stands there.
pub type Asked = (String, Value, Value);

/// The sentences and figures of the sections with examples.
pub struct Parts {
    /// Each by its place, `A.1/7`, whether it is a sentence, and what it says.
    all: Vec<(String, bool, String)>,
}

impl Parts {
    pub fn of(&self, section: &str) -> impl Iterator<Item = &(String, bool, String)> {
        self.all
            .iter()
            .filter(move |(place, ..)| place.rsplit_once('/').is_some_and(|(own, _)| own == section))
    }

    /// The sections, in the order of the text.
    pub fn sections(&self) -> Vec<String> {
        let mut all: Vec<String> =
            self.all.iter().filter_map(|(place, ..)| Some(place.rsplit_once('/')?.0.to_string())).collect();
        all.dedup();
        all
    }

    /// The figures of a section: its places and what they say.
    pub fn figures(&self, section: &str) -> Vec<(&str, &str)> {
        self.of(section)
            .filter(|(_, is_sentence, _)| !is_sentence)
            .map(|(place, _, text)| (place.as_str(), text.as_str()))
            .collect()
    }

    pub fn get(&self, place: &str) -> Result<&str> {
        let found = self.all.iter().find(|(own, ..)| own == place);
        Ok(&found.with_context(|| format!("nothing stands at {place}"))?.2)
    }
}

/// The cases of all texts, and what is left out.
pub fn cases(inputs: &Inputs) -> Result<Vec<Case>> {
    let tree = Tree::default();
    let mut cases = Vec::new();
    let rfcs = rfc_text::coverage as fn(&[(String, PathBuf)], &Tree) -> _;
    for (texts, beside, read) in [(RFCS, BESIDE_RFCS, rfcs), (PDFS, BESIDE_PDFS, pdf_text::coverage as _)] {
        let names = texts.iter().map(|(name, ..)| *name).chain(beside.iter().copied());
        let given: Vec<(String, PathBuf)> = names
            .map(|name| Ok((name.to_string(), inputs.directory(name)?.to_path_buf())))
            .collect::<Result<_>>()?;
        let read: Vec<units::Counted> = read(&given, &tree)?;
        for (text, sections, reader) in texts {
            let own = read.iter().filter(|own| own.text == *text).flat_map(|own| &own.units);
            let mut all = Vec::new();
            for said in own {
                let section = said.unit.unit.as_str();
                if sections
                    .iter()
                    .any(|own| section == *own || own.ends_with('.') && section.starts_with(own))
                {
                    let parts = said.passage.parts().into_iter().enumerate();
                    all.extend(parts.map(|(i, (form, part))| {
                        (format!("{section}/{}", i + 1), form == Form::Prose, part.to_string())
                    }));
                }
            }
            let parts = Parts { all };
            ensure!(!parts.all.is_empty(), "{text}: no section with examples");
            let asked = reader(&parts).with_context(|| format!("in the examples of {text}"))?;
            let mut count = BTreeMap::new();
            for (place, request, expected) in asked {
                let place = place.replace(' ', "_");
                let n: &mut usize = count.entry(place.clone()).or_default();
                *n += 1;
                let id = if *n == 1 { format!("{text}/{place}") } else { format!("{text}/{place}/{n}") };
                if !TOO_LARGE.iter().any(|(own, _)| *own == id) {
                    cases.push(Case { id, request, expected });
                }
            }
        }
    }
    Ok(cases)
}

pub fn left_out() -> Vec<(String, Cause)> {
    TOO_LARGE
        .iter()
        .map(|(name, why)| (name.to_string(), Cause::left_out(*why, Some("spec 063 FR15"))))
        .collect()
}

/// A request for what an algorithm computes on the way.
pub fn steps(of: &str, mut given: Value) -> Value {
    given["op"] = json!("steps");
    given["of"] = json!(of);
    given
}

/// One value of them by its number.
fn step(i: usize, digits: &str) -> Value {
    json!({ i.to_string(): digits })
}

pub fn is_hex(word: &str) -> bool {
    !word.is_empty() && word.bytes().all(|b| b.is_ascii_hexdigit())
}

/// The digits at the end of a text: all words of pairs of hexadecimal digits behind what it calls them.
fn last(text: &str) -> Result<String> {
    let mut words: Vec<&str> =
        text.split_whitespace().rev().take_while(|word| is_hex(word) && word.len() % 2 == 0).collect();
    words.reverse();
    ensure!(!words.is_empty(), "no digits at the end of `{text}`");
    Ok(words.concat().to_lowercase())
}

/// The digits right behind a word, up to the first that is none. Spaces and, in some texts, colons are between them.
fn after(text: &str, name: &str) -> Result<String> {
    let (_, rest) = text.split_once(name).with_context(|| format!("no `{name}` in `{text}`"))?;
    let words =
        rest.split_whitespace().skip_while(|word| [":", "="].contains(word)).take_while(|word| is_hex(word));
    Ok(words.collect::<String>().to_lowercase())
}

/// The values of a text by the names that stand in it in this order, each with what is between it and the next name.
pub fn fields<'a>(text: &'a str, names: &[&str]) -> Result<Vec<&'a str>> {
    let mut places = Vec::new();
    let mut from = 0;
    for name in names {
        let at = from
            + text[from..]
                .find(name)
                .with_context(|| format!("no `{name}` behind the others in `{text}`"))?;
        places.push((at, at + name.len()));
        from = at + name.len();
    }
    let ends = places.iter().skip(1).map(|(start, _)| *start).chain([text.len()]);
    Ok(places.iter().zip(ends).map(|((_, start), end)| text[*start..end].trim()).collect())
}

/// Digits with anything between them that is none.
pub fn digits(text: &str) -> String {
    text.chars().filter(char::is_ascii_hexdigit).collect::<String>().to_lowercase()
}

fn of_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The octets of a string in base64url, with spaces where its lines end (RFC 4648, 5).
fn base64url(text: &str) -> Result<String> {
    let mut out = String::new();
    let (mut bits, mut count) = (0u32, 0);
    for sign in text.chars().filter(|sign| !sign.is_whitespace()) {
        let value = match sign {
            'A'..='Z' => sign as u32 - 'A' as u32,
            'a'..='z' => sign as u32 - 'a' as u32 + 26,
            '0'..='9' => sign as u32 - '0' as u32 + 52,
            '-' => 62,
            '_' => 63,
            _ => bail!("`{sign}` in base64url"),
        };
        bits = bits << 6 | value;
        count += 6;
        if count >= 8 {
            count -= 8;
            out += &format!("{:02x}", bits >> count & 0xff);
        }
    }
    Ok(out)
}

/// A text encrypted and decrypted by an operation that has `decrypt`.
pub fn both_ways(place: &str, request: &Value, plaintext: &str, ciphertext: &str) -> [Asked; 2] {
    let way = |text: &str, decrypt: bool| {
        let mut own = request.clone();
        own["text"] = json!(text);
        own["decrypt"] = json!(decrypt);
        own
    };
    [
        (place.to_string(), way(plaintext, false), json!({ "text": ciphertext })),
        (place.to_string(), way(ciphertext, true), json!({ "text": plaintext })),
    ]
}

/// SIV (RFC 5297, A): the key and the strings, and then a figure for each value.
fn siv(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, strings) in [("A.1", 1), ("A.2", 3)] {
        let figures = parts.figures(section);
        let given: Vec<String> =
            figures[..strings + 2].iter().map(|(_, text)| last(text)).collect::<Result<_>>()?;
        let (key, data, text) = (&given[0], &given[1..=strings], &given[strings + 1]);
        let request = steps("siv", json!({ "key": key, "strings": data, "text": text }));
        for (i, (place, text)) in figures[strings + 2..].iter().enumerate() {
            asked.push((place.to_string(), request.clone(), step(i, &last(text)?)));
        }
        let sealed = last(figures.last().context("no output")?.1)?;
        let (place, _) = figures[strings + 1];
        asked.push((place.to_string(), json!({ "op": "siv", "cipher": "aes", "key": key, "strings": data, "text": sealed, "decrypt": true }), json!({ "text": text })));
    }
    Ok(asked)
}

/// Key wrap with padding (RFC 5649, 6): a key, what is wrapped, and the result, each in a figure.
fn wrap_padded(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for own in parts.figures("6").chunks(3) {
        let [(_, kek), (_, key), (place, wrapped)] = own else { bail!("not three figures") };
        let value =
            |text: &str| -> Result<String> { Ok(digits(text.split_once(':').context("no colon")?.1)) };
        let request =
            json!({ "op": "wide cipher", "cipher": "aes", "mode": "wrap padded", "key": value(kek)? });
        asked.extend(both_ways(place, &request, &value(key)?, &value(wrapped)?));
    }
    ensure!(asked.len() == 4, "{} questions", asked.len());
    Ok(asked)
}

/// The two wrapped keys of RFC 3217.
fn wraps(parts: &Parts) -> Result<Vec<Asked>> {
    Ok([triple_des_wrap(parts)?, cms::rc2_wrap(parts)?].concat())
}

/// The wrapped key of RFC 3217, 3.4.
fn triple_des_wrap(parts: &Parts) -> Result<Vec<Asked>> {
    let [(place, text)] = parts.figures("3.4")[..] else { bail!("not one figure") };
    let all: Vec<String> =
        fields(text, &["CEK:", "KEK:", "ICV:", "CEKICV:", "IV:", "TEMP1:", "TEMP2:", "TEMP3:", "RESULT:"])?
            .into_iter()
            .map(digits)
            .collect();
    let [cek, kek, icv, both, iv, temp1, temp2, temp3, result] = &all[..] else { bail!("not nine values") };
    let request = steps("triple des wrap", json!({ "key": kek, "iv": iv, "text": cek }));
    let expected = json!({ "0": icv, "1": both, "2": temp1, "3": temp2, "4": temp3, "5": result });
    let back = json!({ "op": "triple des wrap", "key": kek, "text": result, "decrypt": true });
    Ok(vec![(place.into(), request, expected), (place.into(), back, json!({ "text": cek }))])
}

fn camellia(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (place, text) in parts.figures("A") {
        let all: Vec<String> =
            fields(text, &["Key :", "Plaintext :", "Ciphertext:"])?.into_iter().map(digits).collect();
        let request = json!({ "op": "block cipher", "cipher": "camellia", "mode": "ecb", "key": all[0] });
        asked.extend(both_ways(place, &request, &all[1], &all[2]));
    }
    ensure!(asked.len() == 6, "{} questions", asked.len());
    Ok(asked)
}

/// ARIA (RFC 5794, A) with all between its rounds for the key of 128 bits.
fn aria(parts: &Parts) -> Result<Vec<Asked>> {
    let first = parts.figures("A.1");
    let [key, text, sealed, ref rest @ ..] = first[..] else { bail!("no example") };
    let request = steps("aria", json!({ "key": last(key.1)?, "text": last(text.1)? }));
    let mut asked = vec![(sealed.0.to_string(), request.clone(), step(28, &last(sealed.1)?))];
    let mut i = 0;
    for (place, own) in rest {
        // `W0: 0001…`, `e1: d415…`, `P1: 7fc7…`
        let words: Vec<&str> = own.split_whitespace().collect();
        let mut expected = json!({});
        for pair in
            words.windows(2).filter(|pair| pair[0].ends_with(':') && is_hex(pair[1]) && pair[1].len() == 32)
        {
            expected[i.to_string()] = json!(pair[1]);
            i += 1;
        }
        asked.push((place.to_string(), request.clone(), expected));
    }
    ensure!(i == 28, "{i} values between the key and the ciphertext");
    for section in ["A.2", "A.3"] {
        let [(place, own)] = parts.figures(section)[..] else { bail!("not one figure") };
        let all: Vec<String> =
            fields(own, &["Key :", "Plaintext :", "Ciphertext:"])?.into_iter().map(digits).collect();
        let request = json!({ "op": "block cipher", "cipher": "aria", "mode": "ecb", "key": all[0] });
        asked.extend(both_ways(place, &request, &all[1], &all[2]));
    }
    Ok(asked)
}

/// SM4 with GCM and CCM (RFC 8998, A).
fn sm4_modes(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, mode) in [("A.1", "gcm"), ("A.2", "ccm")] {
        let [(place, text)] = parts.figures(section)[..] else { bail!("not one figure") };
        let names = [
            "Initialization Vector:",
            "Key:",
            "Plaintext:",
            "Associated Data:",
            "CipherText:",
            "Authentication Tag:",
        ];
        let all: Vec<String> = fields(text, &names)?.into_iter().map(digits).collect();
        let request = json!({ "op": "wide cipher", "cipher": "sm4", "mode": mode, "iv": all[0], "key": all[1], "aad": all[3], "tag size": 16 });
        let [(_, mut seal, _), (_, mut open, right)] = both_ways(place, &request, &all[2], &all[4]);
        open["tag"] = json!(all[5]);
        seal["tag"] = json!("");
        asked.push((place.into(), seal, json!({ "text": all[4], "tag": all[5] })));
        asked.push((place.into(), open, right));
    }
    Ok(asked)
}

/// OCB (RFC 7253, A): a key for all, and strings in each figure; then one with a shorter tag, and the test that has strings of every length up to 127.
fn ocb(parts: &Parts) -> Result<Vec<Asked>> {
    let mut key = String::new();
    let mut asked = Vec::new();
    for (place, text) in parts.figures("A") {
        if let Some((_, own)) =
            text.split_once("K :").or_else(|| text.strip_prefix("K: ").map(|own| ("", own)))
        {
            key = digits(own);
        } else if text.starts_with("N:") {
            // One figure has two of them.
            for text in text.split("N:").skip(1) {
                let all: Vec<String> = fields(&format!("N:{text}"), &["N:", "A:", "P:", "C:"])?
                    .into_iter()
                    .map(digits)
                    .collect();
                let tag = all[3].len() - all[2].len();
                let (sealed, tag) = all[3].split_at(all[3].len() - tag);
                let request = json!({ "op": "wide cipher", "cipher": "aes", "mode": "ocb", "key": key, "iv": all[0], "aad": all[1], "tag size": tag.len() / 2 });
                let [(_, mut seal, _), (_, mut open, right)] = both_ways(place, &request, &all[2], sealed);
                open["tag"] = json!(tag);
                seal["tag"] = json!("");
                asked.push((place.into(), seal, json!({ "text": sealed, "tag": tag })));
                asked.push((place.into(), open, right));
            }
        } else if text.starts_with("AEAD_AES_") {
            // `AEAD_AES_128_OCB_TAGLEN128 Output: 67E9…`
            for own in text.split("AEAD_AES_").skip(1) {
                let (name, output) = own.split_once("Output").context("no output")?;
                let (bits, tag) = name.trim().split_once("_OCB_TAGLEN").context("another name")?;
                let (bits, tag): (usize, usize) = (bits.parse()?, tag.parse()?);
                asked.push((
                    place.into(),
                    steps("ocb", json!({ "key size": bits / 8, "tag size": tag / 8 })),
                    step(0, &digits(output)),
                ));
            }
        }
    }
    ensure!(asked.len() == 2 * 17 + 9, "{} questions", asked.len());
    Ok(asked)
}

/// BLAKE2b and BLAKE2s of "abc" with the working vector after each round (RFC 7693, A and B).
fn blake2(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, of, count) in [("A", "blake2b", 16), ("B", "blake2s", 14)] {
        let figures = parts.figures(section);
        ensure!(figures.len() == count, "{} figures in {section}", figures.len());
        for (i, (place, text)) in figures.iter().enumerate() {
            let value = digits(text.rsplit_once('=').context("no value")?.1);
            asked.push((place.to_string(), steps(of, json!({ "text": "616263" })), step(i, &value)));
        }
    }
    Ok(asked)
}

/// PBKDF2 where 16,777,216 iterations are asked for (RFC 6070, 2); the others are tests of the library.
fn pbkdf2(parts: &Parts) -> Result<Vec<Asked>> {
    let figures = parts.figures("2");
    let at = figures.iter().position(|(_, text)| text.contains("c = 16777216")).context("no such count")?;
    let (input, output) = (figures[at], figures[at + 1]);
    let request = json!({ "op": "pbkdf2", "hash": "SHA-1", "password": of_bytes(b"password"), "salt": of_bytes(b"salt"), "iterations": 16_777_216, "size": 20 });
    ensure!(
        input.1.contains("P = \"password\"")
            && input.1.contains("S = \"salt\"")
            && input.1.contains("dkLen = 20"),
        "another input"
    );
    let key = json!({ "key": after(output.1, "DK =")? });
    Ok(vec![(output.0.into(), request, key)])
}

/// A value in a call such as `scrypt (P="", S="", N=16, …)`: what stands behind its name, between quotation marks or up to a comma.
fn argument<'a>(text: &'a str, name: &str) -> Result<&'a str> {
    let at =
        text.find(&format!("{name}=")).with_context(|| format!("no `{name}` in `{text}`"))? + name.len() + 1;
    let rest = &text[at..];
    let found = match rest.strip_prefix('"') {
        Some(rest) => rest.split_once('"').map(|(own, _)| own),
        None => rest.split([',', ')']).next(),
    };
    found.with_context(|| format!("no value of `{name}`"))
}

fn scrypt(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    let value =
        |text: &str| -> Result<String> { Ok(digits(text.split_once(['=', ':']).context("no value")?.1)) };
    let of_section = |section: &str, inputs: usize, of: &str, request: Value| -> Result<Asked> {
        let figures = parts.figures(section);
        ensure!(figures.len() == 2 * inputs, "{} figures in {section}", figures.len());
        // `INPUT B[0] = f7 ce …`: the digit in the brackets is none of the value.
        let own = |text: &str| {
            value(text.trim_start_matches("INPUT").trim_start_matches("OUTPUT").trim_start_matches(':'))
        };
        let all: Vec<String> = figures
            .iter()
            .map(|(_, text)| if of == "salsa" { value(text) } else { own(text) })
            .collect::<Result<_>>()?;
        let mut request = steps(of, request);
        request["text"] = json!(all[..inputs].concat());
        Ok((figures[inputs].0.to_string(), request, step(0, &all[inputs..].concat())))
    };
    asked.push(of_section("8", 1, "salsa", json!({}))?);
    asked.push(of_section("9", 2, "block mix", json!({}))?);
    asked.push(of_section("10", 1, "ro mix", json!({ "cost": 16 }))?);
    for (place, text) in parts.figures("11") {
        let request = json!({ "op": "pbkdf2", "hash": "SHA-256", "password": of_bytes(argument(text, "P")?.as_bytes()), "salt": of_bytes(argument(text, "S")?.as_bytes()),
                              "iterations": argument(text, "c")?.parse::<u64>()?, "size": argument(text, "dkLen")?.parse::<u64>()? });
        asked.push((
            place.into(),
            request,
            json!({ "key": digits(text.rsplit_once('=').context("no key")?.1) }),
        ));
    }
    for (place, text) in parts.figures("12") {
        let size = argument(text, "dklen").or_else(|_| argument(text, "dkLen"))?.parse::<u64>()?;
        let request = json!({ "op": "scrypt", "password": of_bytes(argument(text, "P")?.as_bytes()), "salt": of_bytes(argument(text, "S")?.as_bytes()),
                              "cost": argument(text, "N")?.parse::<u64>()?, "block size": argument(text, "r")?.parse::<u64>()?,
                              "parallelism": argument(text, "p")?.parse::<u64>()?, "size": size });
        asked.push((
            place.into(),
            request,
            json!({ "key": digits(text.rsplit_once('=').context("no key")?.1) }),
        ));
    }
    ensure!(asked.len() == 9, "{} questions", asked.len());
    Ok(asked)
}

/// The content coding of RFC 8188, 3.1 and 3.2. The keys and the bodies stand in sentences there.
fn content_coding(parts: &Parts) -> Result<Vec<Asked>> {
    let quoted = |place: &str| -> Result<&str> {
        parts.get(place)?.split('"').nth(1).with_context(|| format!("nothing in quotation marks at {place}"))
    };
    let (ikm, content) = (base64url(quoted("3.1/5")?)?, of_bytes(quoted("3.1/4")?.as_bytes()));
    // The body is followed by a note in the same paragraph.
    let body = base64url(parts.get("3.1/8")?.split("Note").next().unwrap_or_default())?;
    let salt = &body[..32];
    let request = |decode: bool, body: &str| json!({ "op": "content coding", "ikm": ikm, "body": body, "decode": decode, "salt": salt, "record size": 4096 });
    let all = fields(
        parts.get("3.1/11")?,
        &["salt (from header) =", "PRK =", "CEK =", "NONCE =", "unencrypted data ="],
    )?;
    let all: Vec<String> = all.into_iter().map(base64url).collect::<Result<_>>()?;
    // The data that are encrypted have the delimiter behind them.
    ensure!(all[0] == salt && all[4] == format!("{content}02"), "the values don't fit the sentences");
    let second = (base64url(quoted("3.2/1")?)?, base64url(parts.get("3.2/7")?)?);
    Ok(vec![
        ("3.1/8".into(), request(true, &body), json!({ "content": content })),
        ("3.1/8".into(), request(false, &content), json!({ "body": body })),
        (
            "3.1/11".into(),
            steps("content coding", json!({ "iv": salt, "key": ikm })),
            json!({ "0": all[1], "2": all[2], "4": all[3] }),
        ),
        (
            "3.2/7".into(),
            json!({ "op": "content coding", "ikm": second.0, "body": second.1, "decode": true }),
            json!({ "content": content }),
        ),
        (
            "3.2/7".into(),
            json!({ "op": "content coding", "ikm": second.0, "body": content, "salt": second.1[..32], "record size": 25, "key id": of_bytes(b"a1"), "padding": [1] }),
            json!({ "body": second.1 }),
        ),
    ])
}

/// The push message of RFC 8291, 5, and the values of its appendix A.
fn web_push(parts: &Parts) -> Result<Vec<Asked>> {
    let keys = fields(
        parts.get("5/7")?,
        &[
            "Authentication Secret:",
            "Receiver: private key:",
            "public key:",
            "Sender: private key:",
            "public key:",
        ],
    )?;
    let keys: Vec<String> = keys.into_iter().map(base64url).collect::<Result<_>>()?;
    let [auth, ua_private, ua_public, as_private, as_public] = &keys[..] else { bail!("not five keys") };
    ensure!(as_public.len() == 130, "a public key of {} digits", as_public.len());
    let content = of_bytes(parts.get("5/4")?.split('"').nth(1).context("no text")?.as_bytes());
    let body = base64url(parts.get("5/3")?)?;
    let salt = &body[..32];
    let given = json!({ "authentication secret": auth, "user agent": ua_public });
    let with = |more: Value| {
        let mut own = given.clone();
        for (name, value) in more.as_object().into_iter().flatten() {
            own[name] = value.clone();
        }
        own
    };
    let mut asked = vec![
        (
            "5/3".into(),
            with(json!({ "op": "web push", "decode": true, "d": ua_private, "body": body })),
            json!({ "content": content }),
        ),
        (
            "5/3".into(),
            with(json!({ "op": "web push", "d": as_private, "body": content, "salt": salt })),
            json!({ "body": body }),
        ),
    ];
    // Each value with its name, and where it is among those that are computed.
    let request = steps("web push", with(json!({ "key": as_private, "iv": salt })));
    let computed = [
        ("Application server public key", 0),
        ("Shared ECDH secret", 1),
        ("Pseudorandom key (PRK) for key combining", 2),
        ("Info for key combining", 3),
        ("Input keying material for content encryption key derivation", 4),
        ("PRK for content encryption", 5),
        ("Info for content encryption key derivation", 6),
        ("Content encryption key (CEK)", 7),
        ("Info for content encryption nonce derivation", 8),
        ("Nonce (NONCE)", 9),
    ];
    let given = [
        ("Plaintext", &content),
        ("Application server private key", as_private),
        ("User agent public key", ua_public),
        ("User agent private key", ua_private),
        ("Authentication secret", auth),
    ];
    let mut seen = 0;
    for (place, _, text) in parts.of("A") {
        let Some((name, value)) = text.split_once(": ") else { continue };
        let value = value.trim();
        if let Some((_, i)) = computed.iter().find(|(own, _)| name.starts_with(own)) {
            asked.push((place.clone(), request.clone(), step(*i, &base64url(value)?)));
        } else if let Some((_, own)) = given.iter().find(|(own, _)| name.starts_with(own)) {
            ensure!(base64url(value)? == **own, "{place} has another value than section 5");
            // What goes in is what the message is made of: with any other the body is another.
            asked.push((place.clone(), asked[1].1.clone(), json!({ "body": body })));
        } else if name == "Salt" {
            ensure!(base64url(value)? == salt, "another salt");
            asked.push((place.clone(), asked[1].1.clone(), json!({ "body": body })));
        } else {
            continue;
        }
        seen += 1;
    }
    ensure!(seen == 16, "{seen} values in the appendix");
    // The header, the plaintext with its delimiter, and the ciphertext.
    let pieces = [&body[..172], &format!("{content}02"), &body[172..]].map(str::to_string);
    for (place, piece) in ["A/24", "A/26", "A/28"].iter().zip(&pieces) {
        ensure!(base64url(parts.get(place)?)? == *piece, "{place} is no piece of the message");
        asked.push((place.to_string(), asked[1].1.clone(), json!({ "body": body })));
    }
    Ok(asked)
}

/// A dump of RFC 8439: `000 76 b8 … 28 v.....=.@]j.S..( 016 …`. Each line has the place of its first octet, up to sixteen octets, and what these look like in ASCII, which may have spaces in it.
fn dump(text: &str) -> Result<String> {
    let words: Vec<&str> = text.split_whitespace().collect();
    let mut out: Vec<u8> = Vec::new();
    let mut at =
        words.iter().position(|word| *word == "000").with_context(|| format!("no dump in `{text}`"))?;
    loop {
        let pairs: Vec<u8> = words[at + 1..]
            .iter()
            .take(16)
            .take_while(|word| word.len() == 2 && is_hex(word))
            .filter_map(|word| u8::from_str_radix(word, 16).ok())
            .collect();
        // A line of sixteen is followed by the next one somewhere behind its look; in the last one what looks like octets may already be their look.
        let next = format!("{:03}", out.len() + 16);
        let more = (pairs.len() == 16)
            .then(|| words[at + 17..].iter().take(20).position(|word| *word == next))
            .flatten();
        if let Some(more) = more {
            out.extend(&pairs);
            at += 17 + more;
            continue;
        }
        let looks = |n: usize| -> String {
            pairs[..n]
                .iter()
                .map(|byte| if (0x20..0x7f).contains(byte) { *byte as char } else { '.' })
                .filter(|sign| *sign != ' ')
                .collect()
        };
        let n = (1..=pairs.len()).rev().find(|n| words[at + 1 + n..].concat().starts_with(&looks(*n)));
        let n = n.with_context(|| {
            format!("the last line of `{text}` has octets that don't look like what stands behind them")
        })?;
        out.extend(&pairs[..n]);
        return Ok(of_bytes(&out));
    }
}

/// ChaCha20, Poly1305 and both together (RFC 8439, A.1 to A.5). Each vector begins with `Test Vector #n`, and its values stand in the figures behind that.
fn chacha(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for section in ["A.1", "A.2", "A.3", "A.4"] {
        let mut key = String::new();
        let mut nonce = String::new();
        let mut counter = 0u64;
        let mut text = String::new();
        let mut count = 0;
        for (place, _, own) in parts.of(section) {
            let place = place.clone();
            if let Some((_, rest)) = own.split_once("Key").filter(|(_, rest)| !rest.starts_with("stream")) {
                key = dump(rest.split("Text to MAC").next().unwrap_or_default())?;
            }
            if let Some((_, rest)) = own.split_once("once:") {
                nonce = dump(rest)?;
            }
            if let Some((_, rest)) = own.split_once("Block Counter = ") {
                counter = rest.split_whitespace().next().context("no counter")?.parse()?;
            }
            if let Some((_, rest)) = own.split_once("Plaintext:").or_else(|| own.split_once("Text to MAC:")) {
                text = dump(rest)?;
            }
            let chacha = steps("chacha20", json!({ "key": key, "iv": nonce, "counter": counter }));
            if let Some((_, rest)) = own.split_once("ChaCha state at the end") {
                asked.push((place, chacha, step(2, &digits(rest))));
            } else if let Some((_, rest)) = own.split_once("Keystream:") {
                asked.push((place, chacha, step(3, &dump(rest)?)));
                count += 1;
            } else if let Some((_, rest)) = own.split_once("Ciphertext:") {
                asked.push((
                    place,
                    json!({ "op": "chacha20", "key": key, "iv": nonce, "counter": counter, "text": text }),
                    json!({ "text": dump(rest)? }),
                ));
                count += 1;
            } else if let Some((_, rest)) = own.split_once("one-time key:") {
                // The first half of the block with the counter 0 (2.6).
                let block = steps("chacha20", json!({ "key": key, "iv": nonce, "counter": 0, "first": 32 }));
                asked.push((place, block, step(4, &dump(rest)?)));
                count += 1;
            } else if let Some((_, rest)) = own.split_once("Tag:") {
                asked.push((
                    place,
                    json!({ "op": "poly1305", "key": key, "message": text }),
                    json!({ "mac": dump(rest)? }),
                ));
                count += 1;
            } else if own.starts_with("R:") {
                // The short ones, each with the two halves of its key.
                let all: Vec<String> = ["R:", "S:", "data:", "tag:"]
                    .iter()
                    .map(|name| after(own, name))
                    .collect::<Result<_>>()?;
                asked.push((
                    place,
                    json!({ "op": "poly1305", "key": format!("{}{}", all[0], all[1]), "message": all[2] }),
                    json!({ "mac": all[3] }),
                ));
                count += 1;
            }
        }
        let wanted = match section {
            "A.1" => 5,
            "A.3" => 11,
            _ => 3,
        };
        // Of A.2 the second vector has its plaintext in the figure of its counter, and its ciphertext too.
        ensure!(count == wanted, "{count} vectors in {section}");
    }
    let dumped = |place: &str| dump(parts.get(place)?);
    let (key, sealed, nonce, aad, tag) =
        (dumped("A.5/6")?, dumped("A.5/7")?, dumped("A.5/8")?, dumped("A.5/9")?, dumped("A.5/10")?);
    let (one_time, input, plain) = (dumped("A.5/15")?, dumped("A.5/17")?, dumped("A.5/21")?);
    let state = steps("chacha20", json!({ "key": key, "iv": nonce, "counter": 0 }));
    let words = |place: &str, name: &str| -> Result<String> {
        Ok(digits(parts.get(place)?.split_once(name).context("another figure")?.1))
    };
    asked.push(("A.5/12".into(), state.clone(), step(0, &words("A.5/12", "with key setup")?)));
    // This state "after 20 rounds" is the sum with the first one already, as the octets below it show.
    asked.push(("A.5/13".into(), state.clone(), step(2, &words("A.5/13", "after 20 rounds")?)));
    asked.push(("A.5/14".into(), state.clone(), step(4, &words("A.5/14", "out bytes:")?)));
    asked.push(("A.5/15".into(), state, step(4, &one_time)));
    asked.push((
        "A.5/17".into(),
        steps("chacha20-poly1305", json!({ "aad": aad, "text": sealed })),
        step(0, &input),
    ));
    asked.push((
        "A.5/19".into(),
        json!({ "op": "poly1305", "key": one_time, "message": input }),
        json!({ "mac": dumped("A.5/19")? }),
    ));
    let open = json!({ "op": "chacha20-poly1305", "key": key, "iv": nonce, "aad": aad, "text": sealed, "tag": tag, "decrypt": true });
    asked.push(("A.5/21".into(), open, json!({ "text": plain })));
    Ok(asked)
}

/// AES-GCM-SIV (RFC 8452, 7 and C). The figures of C are cut where a page ends, so each section is read as one text, and an example is called by the figure in which it begins.
fn gcm_siv(parts: &Parts) -> Result<Vec<Asked>> {
    let [(place, text)] = parts.figures("7")[..] else { bail!("not one figure") };
    let all: Vec<String> = ["If a = ", " and b = ", " a + b = ", " a * b = ", "dot(a, b) = "]
        .iter()
        .map(|name| {
            let (_, rest) = text.split_once(name).with_context(|| format!("no `{name}`"))?;
            Ok(rest.chars().take_while(char::is_ascii_hexdigit).collect())
        })
        .collect::<Result<_>>()?;
    let mut asked = vec![(
        place.to_string(),
        steps("polyval", json!({ "text": all[0], "key": all[1] })),
        json!({ "0": all[2], "1": all[3], "2": all[4] }),
    )];
    for (section, count) in [("C.1", 24), ("C.2", 24), ("C.3", 2)] {
        let figures = parts.figures(section);
        let mut whole = String::new();
        let mut begins = Vec::new();
        for (place, text) in &figures {
            begins.push((whole.len(), *place));
            whole += text;
            whole.push(' ');
        }
        let starts: Vec<usize> = whole.match_indices("Plaintext (").map(|(at, _)| at).collect();
        ensure!(starts.len() == count, "{} examples in {section}", starts.len());
        for (i, start) in starts.iter().enumerate() {
            let end = starts.get(i + 1).copied().unwrap_or(whole.len());
            let own = &whole[*start..end];
            // All figures with a part of this example.
            let places: Vec<&str> = begins
                .iter()
                .enumerate()
                .filter(|(n, (from, _))| {
                    let to = begins.get(n + 1).map_or(whole.len(), |(to, _)| *to);
                    *from < end && *start < to
                })
                .map(|(_, (_, place))| *place)
                .collect();
            let names = [
                "Plaintext (",
                "AAD (",
                "Key =",
                "Nonce =",
                "Record authentication key =",
                "Record encryption key =",
                "POLYVAL input =",
                "POLYVAL result =",
                "POLYVAL result XOR nonce =",
                "... and masked =",
                "Tag =",
                "Initial counter =",
                "Result (",
            ];
            let all = fields(own, &names)?;
            // `8 bytes) = 0100…`: how many, and then the octets.
            let counted = |text: &str| -> Result<String> {
                let (size, rest) = text.split_once(" bytes) =").context("no number of bytes")?;
                let found = digits(rest);
                ensure!(found.len() == 2 * size.parse::<usize>()?, "{} digits for {size} bytes", found.len());
                Ok(found)
            };
            let (text, aad, result) = (counted(all[0])?, counted(all[1])?, counted(all[12])?);
            let (key, nonce) = (digits(all[2]), digits(all[3]));
            let given = json!({ "key": key, "iv": nonce, "text": text, "aad": aad });
            let mut expected = json!({ "9": result });
            for (n, value) in all[4..12].iter().enumerate() {
                expected[n.to_string()] = json!(digits(value));
            }
            let (sealed, tag) = result.split_at(result.len() - 32);
            let open = json!({ "op": "gcm-siv", "key": key, "iv": nonce, "aad": aad, "text": sealed, "tag": tag, "decrypt": true });
            for place in places {
                asked.push((place.to_string(), steps("gcm-siv", given.clone()), expected.clone()));
            }
            let place = asked.last().map(|(place, ..)| place.clone()).unwrap_or_default();
            asked.push((place, open, json!({ "text": text })));
        }
    }
    Ok(asked)
}

/// Argon2 (RFC 9106, 5): what goes in and H_0 in one figure, and some words of the memory after each pass.
fn argon2(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, kind) in [("5.1", "d"), ("5.2", "i"), ("5.3", "id")] {
        let figures = parts.figures(section);
        let [(place, first), ref passes @ ..] = figures[..] else { bail!("no example in {section}") };
        ensure!(
            passes.len() == 3 && first.contains(&format!("Argon2{kind} version number 19")),
            "another example in {section}"
        );
        let number = |name: &str| -> Result<u64> {
            let (_, rest) = first.split_once(name).with_context(|| format!("no `{name}`"))?;
            Ok(rest.trim().chars().take_while(char::is_ascii_digit).collect::<String>().parse()?)
        };
        let value = |name: &str| after(first, name);
        let mut words = Vec::new();
        let mut values = Vec::new();
        for (pass, (_, text)) in passes.iter().enumerate() {
            let mut own = Vec::new();
            // `Block 0031 [124]: 57cfb9d20479da49`
            for block in text.split("Block ").skip(1) {
                let (block, rest) = block.split_once('[').context("no place")?;
                let (place, value) = rest.split_once("]:").context("no value")?;
                words.push(json!([pass, block.trim().parse::<usize>()?, place.trim().parse::<usize>()?]));
                own.push(value.split_whitespace().next().context("no digits")?.to_string());
            }
            ensure!(own.len() == 8, "{} words", own.len());
            values.push(own);
        }
        let request = steps(
            "argon2",
            json!({
            "kind": kind, "lanes": number("Parallelism:")?, "memory": number("Memory:")?, "passes": number("Passes:")?, "size": number("Tag length:")?, "text": value("Password[32]:")?,
            "iv": value("Salt[16]:")?, "secret": value("Secret[8]:")?, "aad": value("Associated data[12]:")?, "words": words }),
        );
        asked.push((place.to_string(), request.clone(), step(0, &value("Pre-hashing digest:")?)));
        for (pass, ((place, _), own)) in passes.iter().zip(&values).enumerate() {
            let mut expected = json!({});
            for (i, word) in own.iter().enumerate() {
                expected[(1 + 8 * pass + i).to_string()] = json!(word);
            }
            if pass == 2 {
                expected["25"] = json!(after(passes[2].1, "Tag:")?);
            }
            asked.push((place.to_string(), request.clone(), expected));
        }
    }
    Ok(asked)
}

/// RC4's vectors, in which each octet is a number in C's notation (draft-kaukonen-cipher-arcfour-03, A).
fn rc4(parts: &Parts) -> Result<Vec<Asked>> {
    let whole: Vec<(&str, &str)> = parts.figures("A");
    let all = whole.iter().map(|(_, text)| *text).collect::<Vec<_>>().join(" ");
    let value = |text: &str| -> String {
        text.split("0x")
            .skip(1)
            .map(|own| own.chars().take(2).collect::<String>())
            .collect::<String>()
            .to_lowercase()
    };
    let mut asked = Vec::new();
    for own in all.split("Plain Text:").skip(1) {
        let own = fields(own, &["Key:", "Cipher Text:"])
            .map(|found| (own.split("Key:").next().unwrap_or_default(), found[0], found[1]))?;
        let (text, key, sealed) = (value(own.0), value(own.1), value(own.2));
        ensure!(
            text.len() == sealed.len() && !key.is_empty(),
            "a text of {} digits and one of {}",
            text.len(),
            sealed.len()
        );
        // By the figures that have a part of it.
        for (place, figure) in &whole {
            let has = [own.0, own.1, own.2]
                .iter()
                .any(|part| !part.trim().is_empty() && figure.contains(part.trim()));
            if has {
                asked.push((
                    place.to_string(),
                    json!({ "op": "rc4", "key": key, "text": text }),
                    json!({ "text": sealed }),
                ));
            }
        }
    }
    ensure!(asked.len() >= 6, "{} questions", asked.len());
    Ok(asked)
}

/// How many bytes of the pattern 00 01 … FA `ptn(17**2 bytes)` is (RFC 9861, 5).
fn pattern(text: &str) -> Result<Option<usize>> {
    let Some(rest) = text.strip_prefix("ptn(") else { return Ok(None) };
    let count = rest.trim_end_matches(')').trim_end_matches(" bytes");
    Ok(Some(match count.split_once("**") {
        Some((base, power)) => base.parse::<usize>()?.pow(power.parse()?),
        None => count.parse()?,
    }))
}

/// A string as RFC 9861 writes it: `FF FF`, `00`^0 for the empty one, or a pattern.
fn string(text: &str) -> Result<String> {
    if let Some(count) = pattern(text)? {
        return Ok((0..count).map(|i| format!("{:02x}", i % 251)).collect());
    }
    if let Some((_, times)) = text.split_once("`^") {
        ensure!(times.trim() == "0", "a string `{text}`");
        return Ok(String::new());
    }
    Ok(digits(text))
}

/// TurboSHAKE, KT128 and KT256 (RFC 9861, 5): `KT128(M=…, C=…, 32): `1A C2 …``, or the last bytes of a long output.
fn sponges(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    let mut count = 0;
    for (place, text) in parts.figures("5") {
        let (call, value) = text
            .split_once("): `")
            .or_else(|| text.split_once(" bytes: `"))
            .or_else(|| text.split_once(" bytes: ptn"))
            .with_context(|| format!("no value in `{text}`"))?;
        if call.starts_with("Pattern") {
            // What ptn() is: the message of a question whose answer stands below.
            continue;
        }
        let output = digits(value);
        let (name, arguments) = call.split_once('(').context("no call")?;
        let (arguments, last) = match arguments.split_once("), last") {
            Some((own, _)) => (own, true),
            None => (arguments, false),
        };
        let all: Vec<&str> = arguments.split(", ").collect();
        let [message, second, size] = all[..] else { bail!("not three arguments in `{text}`") };
        let message = message.trim_start_matches("M=");
        let size: usize = size.parse()?;
        let strength = if name.ends_with("128") { 128 } else { 256 };
        let mut request = if name.starts_with("Turbo") {
            let domain = u8::from_str_radix(&digits(second.trim_start_matches("D=")), 16)?;
            json!({ "op": "turboshake", "strength": strength, "domain": domain, "size": size, "last": if last { output.len() / 2 } else { size } })
        } else {
            json!({ "op": "kangaroo", "strength": strength, "customization": string(second.trim_start_matches("C="))?, "size": size, "last": if last { output.len() / 2 } else { size } })
        };
        // The longest have 24 million bytes, which the library makes by itself.
        match pattern(message)? {
            Some(count) => request["pattern"] = json!(count),
            None => request["message"] = json!(string(message)?),
        }
        count += 1;
        asked.push((place.into(), request, json!({ "output": output })));
    }
    ensure!(count == 67, "{count} questions");
    Ok(asked)
}

/// AES's key schedules (FIPS 197, A): the key, and then a table with a line for each word that is made: its number, the word before it, that after the steps, the word Nk places before it, and the new one. The table goes over several figures.
fn key_schedule(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, nk) in [("A.1", 4), ("A.2", 6), ("A.3", 8)] {
        let figures = parts.figures(section);
        let from = figures.iter().position(|(_, text)| text.starts_with("w_0")).context("no first words")?;
        let key: String =
            figures[..from].iter().map(|(_, text)| digits(text.trim_start_matches("Key ="))).collect();
        ensure!(key.len() == 8 * nk, "a key of {} digits", key.len());
        let first: String =
            figures[from].1.split_whitespace().filter(|word| word.len() == 8 && is_hex(word)).collect();
        ensure!(first == key, "w_0 and the others are not the key");
        let request = steps("aes key", json!({ "key": key }));
        // The words by their numbers, with the figures that they stand in.
        let mut rows: Vec<(usize, &str, String)> = Vec::new();
        for (place, text) in &figures[from + 1..] {
            for word in text.split_whitespace() {
                let next = rows.last().map_or(nk, |(n, ..)| n + 1);
                if word.len() <= 2 && word.parse() == Ok(next) {
                    rows.push((next, place, String::new()));
                } else if let Some((_, _, own)) = rows.last_mut().filter(|_| word.len() == 8 && is_hex(word))
                {
                    *own += word;
                }
            }
        }
        ensure!(rows.len() == 4 * (nk + 7) - nk, "{} rows in {section}", rows.len());
        let mut by_figure: BTreeMap<&str, Value> = BTreeMap::new();
        for (n, place, own) in &rows {
            by_figure.entry(place).or_insert_with(|| json!({}))[(n - nk).to_string()] = json!(own);
        }
        asked.extend(
            by_figure.into_iter().map(|(place, expected)| (place.to_string(), request.clone(), expected)),
        );
    }
    Ok(asked)
}

/// SM4 (GB/T 32907, A): a round key and a new word for each of 32 rounds, and a text encrypted once and 1,000,000 times.
fn sm4(parts: &Parts) -> Result<Vec<Asked>> {
    let figures = parts.figures("A.1");
    let value = |text: &str| -> Result<String> { Ok(digits(text.split_once(':').context("no value")?.1)) };
    let (text, key) = (value(figures[0].1)?, value(figures[1].1)?);
    let request = steps("sm4", json!({ "key": key, "text": text }));
    let mut asked = Vec::new();
    for (place, own) in &figures[2..] {
        if let Some((_, output)) = own.split_once("ciphertext:") {
            ensure!(asked.len() == 31, "{} figures with rounds", asked.len());
            asked.push((place.to_string(), request.clone(), step(32, &digits(output))));
            asked.push((place.to_string(), json!({ "op": "block cipher", "cipher": "sm4", "mode": "ecb", "key": key, "text": digits(output), "decrypt": true }), json!({ "text": text })));
            continue;
        }
        // `rk[13]=30D895B7 X[17]=D42B7C59`, once two rounds in one figure.
        let words: Vec<(&str, &str)> =
            own.split_whitespace().filter_map(|word| word.split_once("]=")).collect();
        let mut expected = json!({});
        for pair in words.chunks(2) {
            let [(name, rk), (next, x)] = pair else { bail!("half a round in `{own}`") };
            let round: usize = name.trim_start_matches("rk[").parse()?;
            ensure!(next.trim_start_matches("X[").parse::<usize>()? == round + 4, "`{own}`");
            expected[round.to_string()] = json!(format!("{rk}{x}").to_lowercase());
        }
        asked.push((place.to_string(), request.clone(), expected));
    }
    let [(_, text), (_, key), (place, output)] = parts.figures("A.2")[..] else { bail!("not three figures") };
    let request = json!({ "op": "cipher chain", "cipher": "sm4", "mode": "ecb", "key": value(key)?, "text": value(text)?, "count": 1_000_000 });
    asked.push((place.into(), request, json!({ "text": value(output)? })));
    Ok(asked)
}

/// SM3 (GB/T 32905, A): the padded message, the words of each block, the registers after each round, and the digest. Each figure with digits has one of these.
fn sm3(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, blocks) in [("A.1", 1), ("A.2", 2)] {
        // The table of a block has the number of its round before the registers after it.
        let value = |text: &str| -> String {
            let words = text.split_whitespace().filter(|word| {
                is_hex(word)
                    && word.len() != 1
                    && !(word.len() == 2
                        && word.parse::<usize>().is_ok_and(|n| (10..64).contains(&n))
                        && text.starts_with("j A B"))
            });
            words.collect::<String>().to_lowercase()
        };
        let figures: Vec<(&str, String)> = parts
            .figures(section)
            .into_iter()
            .map(|(place, text)| (place, value(text)))
            .filter(|(_, value)| value.len() > 4)
            .collect();
        ensure!(figures.len() == 3 + 3 * blocks, "{} figures with values in {section}", figures.len());
        let message = figures[0].1.clone();
        for (i, (place, own)) in figures[1..].iter().enumerate() {
            asked.push((place.to_string(), steps("sm3", json!({ "text": message })), step(i, own)));
        }
    }
    Ok(asked)
}

/// Where the iterations of RFC 7748 stand after so many of them, by our own runs: a line has the curve, the number, k and u. Each piece between two lines is a case by itself, and together they are the whole way to the number that the text prints.
const ITERATIONS: &str = include_str!("ladders.txt");

/// X25519 and X448 called again and again with what came out before (RFC 7748, 5.2): once, 1,000 times and 1,000,000 times.
fn ladders(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (place, curve, base, size) in [("5.2/15", "Curve25519", 9, 32), ("5.2/17", "Curve448", 5, 56)] {
        let text = parts.get(place)?;
        let printed = |name: &str| -> Result<String> {
            let (_, rest) = text.split_once(name).with_context(|| format!("no `{name}` in {place}"))?;
            let digits: String = rest.split_whitespace().take_while(|word| is_hex(word)).collect();
            ensure!(digits.len() == 2 * size, "{} digits after `{name}`", digits.len());
            Ok(digits)
        };
        let start = format!("{base:02x}{}", "00".repeat(size - 1));
        let request = |count: u64, k: &str, u: &str| json!({ "op": "iterated ladder", "curve": curve, "count": count, "k": k, "u": u });
        asked.push((
            place.to_string(),
            request(1, &start, &start),
            json!({ "k": printed("one iteration:")? }),
        ));
        asked.push((
            place.to_string(),
            request(1_000, &start, &start),
            json!({ "k": printed("1,000 iterations:")? }),
        ));
        let (mut from, mut k, mut u) = (0, start.clone(), start);
        for line in ITERATIONS.lines().filter(|line| line.starts_with(curve)) {
            let fields: Vec<&str> = line.split(' ').collect();
            let [_, to, next, before] = fields[..] else { bail!("`{line}` has other fields") };
            let to: u64 = to.parse()?;
            asked.push((place.to_string(), request(to - from, &k, &u), json!({ "k": next, "u": before })));
            (from, k, u) = (to, next.to_string(), before.to_string());
        }
        ensure!(
            from == 1_000_000 && k == printed("1,000,000 iterations:")?,
            "the pieces for {curve} end after {from} with {k}"
        );
    }
    Ok(asked)
}

/// Decryption with PKCS #1's padding where a wrong one gives another message (rsa-guidance, B.1 to B.4): a private key for each part, and behind it a section for each ciphertext with the message in octets, in letters, or of no length.
fn implicit_rejection(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    let mut sections: Vec<&str> =
        parts.all.iter().filter_map(|(place, ..)| Some(place.rsplit_once('/')?.0)).collect();
    sections.dedup();
    let mut key = None;
    for section in sections.into_iter().filter(|section| section.matches('.').count() == 2) {
        let own: Vec<_> = parts.of(section).collect();
        let whole = own.iter().map(|(_, _, text)| text.as_str()).collect::<Vec<_>>().join(" ");
        if let Some((_, rest)) = whole.split_once("-----BEGIN PRIVATE KEY-----") {
            let (text, _) = rest.split_once("-----END PRIVATE KEY-----").context("a key without an end")?;
            key = Some(base64url(&text.replace('+', "-").replace('/', "_").replace('=', ""))?);
            continue;
        }
        let key = key.as_ref().with_context(|| format!("no key before {section}"))?;
        let (_, rest) =
            whole.split_once("encoded ciphertext:").with_context(|| format!("no ciphertext in {section}"))?;
        let words: Vec<&str> =
            rest.split_whitespace().take_while(|word| is_hex(word) && word.len() % 2 == 0).collect();
        let behind = rest.split_whitespace().skip(words.len()).collect::<Vec<_>>().join(" ");
        let message = if behind.contains("of length 0") {
            String::new()
        } else if let Some((_, text)) = behind
            .split_once("ASCII encoded decrypted message:")
            .or(behind.split_once("ASCII encoded message:"))
        {
            of_bytes(text.trim().as_bytes())
        } else if let Some((_, text)) =
            behind.split_once("Hex encoded decrypted message:").or(behind.split_once("Hex encoded message:"))
        {
            last(text)?
        } else {
            bail!("no message in {section}: `{behind}`")
        };
        let request = json!({ "op": "rsa pkcs1 decrypt implicitly", "pkcs8": key, "ciphertext": words.concat().to_lowercase() });
        // The last unit of a section has the message.
        let (place, ..) = own.last().context("an empty section")?;
        asked.push((place.clone(), request, json!({ "message": message })));
    }
    ensure!(asked.len() == 48, "{} ciphertexts", asked.len());
    Ok(asked)
}

/// Signatures with SM2 (GB/T 32918.2, A; GB/T 32918.5, A), each with every number on the way, and the curves of these examples (GB/T 32918.1, C.2 and C.3). A line of a page is a unit, and a number can go over two of them, so the names of the
/// numbers say where each begins.
fn sm2(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, letters) in [("Part 1, C.2", false), ("Part 1, C.3", true)] {
        // The curve of each example: the polynomial or the prime, a, b, x, y and n, each behind its name.
        let figures: Vec<(&str, &str)> =
            parts.of(section).map(|(place, _, text)| (place.as_str(), text.as_str())).collect();
        let starts: Vec<usize> = figures
            .iter()
            .enumerate()
            .filter(|(_, (_, text))| text.starts_with("Example"))
            .map(|(i, _)| i)
            .collect();
        ensure!(starts.len() == 2, "{} curves in {section}", starts.len());
        for (i, start) in starts.iter().enumerate() {
            let own = &figures[*start..starts.get(i + 1).copied().unwrap_or(figures.len())];
            let whole = own.iter().map(|(_, text)| *text).collect::<Vec<_>>().join(" ");
            let names = if letters {
                [
                    "generating polynomial over base field:",
                    " a:",
                    " b:",
                    "x-coordinate:",
                    "y-coordinate:",
                    "order n:",
                ]
            } else {
                ["prime p:", " a:", " b:", "x-coordinate:", "y-coordinate:", "order n:"]
            };
            let values = fields(&whole, &names)?;
            let number = |text: &str| even(&leading_digits(text));
            let mut request = json!({ "op": "curve check", "sm2": true, "without cofactor": true, "bases": crate::acvp::BASES, "h": 1, "a": number(values[1]), "b": number(values[2]), "gx": number(values[3]), "gy": number(values[4]), "n": number(values[5]) });
            if letters {
                request["exponents"] = json!(exponents(values[0])?);
            } else {
                request["p"] = json!(number(values[0]));
            }
            asked.push((own.last().context("no curve")?.0.to_string(), request, json!({ "valid": true })));
        }
    }
    for (section, identity) in
        [("Part 2, A.2", "Part 2, A.1"), ("Part 2, A.3", "Part 2, A.1"), ("Part 5, A.2", "Part 5, A.1")]
    {
        // Each number by its name, and the unit in which it ends.
        let mut named: Vec<(String, String, String)> = Vec::new();
        for (place, _, text) in parts.of(section) {
            for piece in pieces(text) {
                match piece.split_once(':') {
                    Some((name, value)) => {
                        named.push((name.trim().to_string(), value.trim().to_string(), place.clone()))
                    }
                    None => {
                        // The rest of a number that goes over the end of a line.
                        if let Some((_, value, end)) =
                            named.last_mut().filter(|_| piece.split_whitespace().all(is_hex))
                        {
                            value.push_str(&format!(" {}", piece.trim()));
                            *end = place.clone();
                        }
                    }
                }
            }
        }
        let get = |name: &str, from: usize| {
            named
                .iter()
                .skip(from)
                .position(|(own, ..)| own.starts_with(name))
                .map(|i| i + from)
                .with_context(|| format!("no `{name}` in {section}"))
        };
        let value = |i: usize| even(&leading_digits(&named[i].1));
        let whole = parts.of(identity).map(|(_, _, text)| text.as_str()).collect::<Vec<_>>().join(" ");
        let id = if let Some((_, rest)) = whole.split_once("Its ASCII encoding ID_A is") {
            leading_digits(rest)
        } else {
            leading_digits(whole.split_once("encoding of ID_A is").context("no identifier")?.1)
        };
        let mut curve = json!({ "h": 1, "id": id, "message": of_bytes(b"message digest") });
        if section == "Part 2, A.3" {
            let (_, _, polynomial) =
                parts.of(section).find(|(_, _, text)| text.contains("x^{257}")).context("no polynomial")?;
            curve["exponents"] = json!(exponents(polynomial)?);
        } else {
            curve["p"] = json!(value(get("prime p", 0)?));
        }
        for (name, field) in [
            ("coefficient a", "a"),
            ("coefficient b", "b"),
            ("coordinate x_G", "gx"),
            ("coordinate y_G", "gy"),
            ("order n", "n"),
        ] {
            curve[field] = json!(value(get(name, 0)?));
        }
        let d = get("private key d_A", 0)?;
        let k = get("generate random number k", 0)?;
        let mut request = curve.clone();
        (request["op"], request["d"], request["k"], request["steps"]) =
            (json!("sm2 sign"), json!(value(d)), json!(value(k)), json!(true));
        let check = get("compute t =", 0)?;
        let steps = [
            ("coordinate x_A", "public x", 0),
            ("coordinate y_A", "public y", 0),
            ("Z_A", "z", 0),
            ("cryptographic hash value e =", "e", 0),
            ("coordinate x_1", "kG x", 0),
            ("coordinate y_1", "kG y", 0),
            ("compute r =", "r", 0),
            ("(1 + d_A)^{−1}", "inverse", 0),
            ("ompute s =", "s", 0),
            ("compute t =", "t", 0),
            ("coordinate x_0^′", "sG x", check),
            ("coordinate y_0^′", "sG y", check),
            ("coordinate x_{00}^′", "tP x", check),
            ("coordinate y_{00}^′", "tP y", check),
            ("coordinate x_1^′", "sum x", check),
            ("coordinate y_1^′", "sum y", check),
        ];
        for (name, step, from) in steps {
            let at = named
                .iter()
                .skip(from)
                .position(|(own, ..)| own.contains(name))
                .map(|i| i + from)
                .with_context(|| format!("no `{name}` in {section}"))?;
            let digits = leading_digits(&named[at].1);
            let expected = if step == "z" { digits } else { digits.trim_start_matches('0').to_string() };
            asked.push((named[at].2.clone(), request.clone(), json!({ step: expected })));
        }
        let mut request = curve.clone();
        let (r, s) = (
            named.iter().position(|(own, ..)| own.contains("compute r =")).context("no r")?,
            named.iter().position(|(own, ..)| own.contains("ompute s =")).context("no s")?,
        );
        (request["op"], request["r"], request["s"]) = (json!("sm2 verify"), json!(value(r)), json!(value(s)));
        (request["x"], request["y"]) =
            (json!(value(get("coordinate x_A", 0)?)), json!(value(get("coordinate y_A", 0)?)));
        let end = parts.of(section).last().context("no end")?.0.clone();
        asked.push((end, request, json!({ "valid": true })));
    }
    Ok(asked)
}

/// The parts of a line of a page on which two numbers stand: the name of the second one begins behind the digits of the first.
fn pieces(text: &str) -> Vec<String> {
    let mut out = vec![String::new()];
    let words: Vec<&str> = text.split_whitespace().collect();
    for (i, word) in words.iter().enumerate() {
        let is_start = i > 0
            && is_hex(words[i - 1])
            && words[i - 1].len() == 8
            && !is_hex(word)
            && !word.starts_with(':');
        // `A8639A59compute point …`: no space between them.
        if let Some(at) = word.find("compute").filter(|at| *at > 0 && is_hex(&word[..*at])) {
            out.last_mut().expect("there is one").push_str(&format!(" {}", &word[..at]));
            out.push(word[at..].to_string());
            continue;
        }
        if is_start {
            out.push(String::new());
        }
        let own = out.last_mut().expect("there is one");
        if !own.is_empty() {
            own.push(' ');
        }
        own.push_str(word);
    }
    out
}

/// The digits at the start of a text, in words, of which the last one can end a sentence.
fn leading_digits(text: &str) -> String {
    let words = text.split_whitespace().map(|word| word.trim_end_matches('.'));
    words.take_while(|word| is_hex(word)).collect::<String>().to_lowercase()
}

/// Digits that come in pairs.
fn even(digits: &str) -> String {
    format!("{}{digits}", if digits.len() % 2 == 0 { "" } else { "0" })
}

/// The exponents of a polynomial such as `x^{257} + x^{12} + 1`.
fn exponents(text: &str) -> Result<Vec<u64>> {
    let mut out = Vec::new();
    for piece in text.split("x^{").skip(1) {
        out.push(piece.split_once('}').context("no end of an exponent")?.0.parse()?);
    }
    ensure!(!out.is_empty() && text.contains("+ 1"), "no polynomial in `{text}`");
    out.push(0);
    Ok(out)
}

/// SipHash-2-4 of 15 bytes (A): a figure with the state at each place that the text speaks of, and a sentence with the code.
fn siphash(parts: &Parts) -> Result<Vec<Asked>> {
    let counted = |n: usize| (0..n).map(|i| format!("{i:02x}")).collect::<String>();
    let request = steps("siphash", json!({ "key": counted(16), "text": counted(15) }));
    let mut asked = Vec::new();
    let states = parts.figures("A").into_iter().filter(|(_, text)| {
        text.split_whitespace().filter(|word| word.len() == 16 && is_hex(word)).count() == 4
    });
    // The state at the start, with the first word, after the rounds, with the word again; with the second word, its rounds and the constant; and after the last rounds.
    let numbers = [0, 1, 2, 3, 7, 8];
    let states: Vec<(&str, &str)> = states.collect();
    ensure!(states.len() == numbers.len(), "{} states", states.len());
    for ((place, text), i) in states.iter().zip(numbers) {
        asked.push((place.to_string(), request.clone(), step(i, &digits(text))));
    }
    let (place, _, text) = parts.of("A").last().context("no end")?;
    let code = text.trim_end_matches('.').rsplit(' ').next().context("no code")?;
    ensure!(code.len() == 16 && is_hex(code), "no code at the end of `{text}`");
    asked.push((place.clone(), request, step(9, code)));
    Ok(asked)
}

/// CFB and OFB (SP 800-38A, F.3 and F.4): a figure for each example, with the input and the output block of each segment and its plaintext and ciphertext. In F.3.1 to F.3.6 these are bits.
fn chained(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (place, _, text) in &parts.all {
        let words: Vec<&str> = text.split_whitespace().collect();
        let value = |name: &str, from: usize| -> Result<(usize, String)> {
            let at = (from..words.len())
                .find(|i| words[*i] == name)
                .with_context(|| format!("no `{name}` in {place}"))?;
            let own: Vec<&str> = words[at + 1..].iter().copied().take_while(|word| is_hex(word)).collect();
            Ok((at + 1 + own.len(), own.concat().to_lowercase()))
        };
        let example: usize = place
            .trim_start_matches("F.3.")
            .trim_start_matches("F.4.")
            .split('/')
            .next()
            .context("no number")?
            .parse()?;
        let segment = if place.starts_with("F.4.") { None } else { Some([1, 8, 128][(example - 1) / 6]) };
        let decrypt = example % 2 == 0;
        let (mut at, key) = value("Key", 0)?;
        let (next, iv) = value("IV", at)?;
        at = next;
        let mut expected = json!({});
        let (mut plain, mut sealed) = (String::new(), String::new());
        let mut count = 0;
        // A segment of one bit is a digit that is 0 or 1, and in bytes the first bit of one.
        let in_bytes = |bits: &str| {
            if segment == Some(1) {
                if bits == "1" { "80".to_string() } else { "00".to_string() }
            } else {
                bits.to_string()
            }
        };
        while words[at..].contains(&"Input") {
            let (next, input) = value(
                "Block",
                words[at..].iter().position(|word| *word == "Input").context("no input")? + at,
            )?;
            let (next, output) = value("Block", next)?;
            let (first, second) =
                if decrypt { ("Ciphertext", "Plaintext") } else { ("Plaintext", "Ciphertext") };
            let (next, a) = value(first, next)?;
            let (next, b) = value(second, next)?;
            let (p, c) = if decrypt { (&b, &a) } else { (&a, &b) };
            for (i, own) in [&input, &output, &in_bytes(p), &in_bytes(c)].into_iter().enumerate() {
                expected[(4 * count + i).to_string()] = json!(own);
            }
            plain += p;
            sealed += c;
            count += 1;
            at = next;
        }
        ensure!(
            count
                == match segment {
                    Some(1) => 16,
                    Some(8) => 18,
                    _ => 4,
                },
            "{count} segments in {place}"
        );
        let whole = |own: &str| -> Result<String> {
            if segment != Some(1) {
                return Ok(own.to_string());
            }
            own.as_bytes()
                .chunks(8)
                .map(|bits| Ok(format!("{:02x}", u8::from_str_radix(std::str::from_utf8(bits)?, 2)?)))
                .collect()
        };
        let (plain, sealed) = (whole(&plain)?, whole(&sealed)?);
        let (text, other) = if decrypt { (&sealed, &plain) } else { (&plain, &sealed) };
        expected[(4 * count).to_string()] = json!(other);
        let mut request = steps("chain", json!({ "key": key, "iv": iv, "text": text, "decrypt": decrypt }));
        if let Some(segment) = segment {
            request["segment"] = json!(segment);
        }
        asked.push((place.clone(), request, expected));
    }
    ensure!(asked.len() == 24, "{} examples", asked.len());
    Ok(asked)
}

/// CCM (SP 800-38C, C): a figure for each value. In the fourth example the associated data are 65,536 octets, of which the text has the first ones and says that they repeat, and so it has only the ends of B.
fn ccm(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for section in ["C.1", "C.2", "C.3", "C.4"] {
        let figures = parts.figures(section);
        let named = |name: &str| {
            figures
                .iter()
                .find(|(_, text)| text.starts_with(name))
                .copied()
                .with_context(|| format!("no `{name}` in {section}"))
        };
        let value = |name: &str| -> Result<String> { Ok(digits(named(name)?.1.trim_start_matches(name))) };
        let (key, nonce, payload, tag) = (value("K:")?, value("N:")?, value("P:")?, value("T:")?);
        let mut aad = value("A:")?;
        if section == "C.4" {
            ensure!(
                aad == (0..=255).map(|i| format!("{i:02x}")).collect::<String>(),
                "other associated data"
            );
            aad = aad.repeat(256);
        }
        let request = steps(
            "ccm",
            json!({ "key": key, "iv": nonce, "aad": aad, "text": payload, "tag size": tag.len() / 2 }),
        );
        let sealed = value("C:")?;
        let blocks = figures.iter().filter(|(_, text)| text.starts_with("Ctr_")).count();
        for (place, text) in &figures {
            let words = |from: &str| -> String {
                text.split_once(from)
                    .map(|(_, rest)| rest.split_whitespace().take_while(|word| is_hex(word)).collect())
                    .unwrap_or_default()
            };
            let expected = if text.starts_with("B:") && section != "C.4" {
                step(0, &digits(text.trim_start_matches("B:")))
            } else if text.starts_with("T:") {
                step(1, &tag)
            } else if let Some(rest) = text.strip_prefix("Ctr_") {
                let (number, _) = rest.split_once(':').context("no number")?;
                let i: usize = number.parse()?;
                let (counter, output) = (words(&format!("Ctr_{i}:")), words(&format!("S_{i}:")));
                ensure!(counter.len() == 32 && output.len() == 32, "`{text}`");
                json!({ (2 + 2 * i).to_string(): counter, (3 + 2 * i).to_string(): output })
            } else if text.starts_with("C:") {
                step(2 + 2 * blocks, &sealed)
            } else {
                continue;
            };
            asked.push((place.to_string(), request.clone(), expected));
        }
        let (text, tag) = sealed.split_at(payload.len());
        let open = json!({ "op": "wide cipher", "cipher": "aes", "mode": "ccm", "key": key, "iv": nonce, "aad": aad, "text": text, "tag": tag, "tag size": tag.len() / 2, "decrypt": true });
        asked.push((named("P:")?.0.to_string(), open, json!({ "text": payload })));
    }
    Ok(asked)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR6: a dump ends where what stands behind the octets is what they look like, also when that looks like octets, and its lines have to be there.
    #[test]
    fn a_dump_has_its_octets() {
        assert_eq!(dump("Nonce: 000 00 00 2e 61 ...a").unwrap(), "00002e61");
        // The last octets are `ab` and `ef`, which look like what is there, and not like octets.
        assert_eq!(dump("000 61 62 65 66 abef").unwrap(), "61626566");
        let line = "000 41 6e 79 20 73 75 62 6d 69 73 73 69 6f 6e 20 74 Any submission t 016 6f 20 o";
        assert_eq!(dump(line).unwrap(), "416e79207375626d697373696f6e20746f20");
        assert!(dump("000 41 42 CD").is_err() && dump("no dump").is_err());
    }

    /// spec 063 FR6: the values behind names, in the order of these.
    #[test]
    fn values_stand_behind_their_names() {
        assert_eq!(fields("K: 01 IV: 02 03 K: 04", &["K:", "IV:", "K:"]).unwrap(), ["01", "02 03", "04"]);
        assert!(fields("K: 01", &["IV:"]).is_err());
        assert_eq!(after("a 01 02 x 03", "a").unwrap(), "0102");
        assert_eq!(last("S: 0a 0B").unwrap(), "0a0b");
        assert!(last("S:").is_err());
        assert_eq!(base64url("-_8 A").unwrap(), "fbff00");
        assert_eq!(string("ptn(17**2 bytes)").unwrap().len(), 578);
        assert_eq!(
            (string("`00`^0").unwrap(), string("`FF 01`").unwrap()),
            (String::new(), "ff01".to_string())
        );
    }
}
