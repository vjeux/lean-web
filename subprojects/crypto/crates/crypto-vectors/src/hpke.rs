//! Vectors of HPKE and of hybrid key encapsulation: BoringSSL's, Wycheproof's, and the examples that RFC 9180, draft-ietf-hpke-pq and draft-irtf-cfrg-concrete-hybrid-kems print (spec 063 FR13, FR7).

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs};
use serde_json::{Value, json};

use crate::json::{Asked, text};
use crate::judge::no_result;
use crate::worked::{self, Parts, fields, is_hex};

/// The names of the modes, by their numbers (RFC 9180, 5).
const MODES: [&str; 4] = ["base", "psk", "auth", "auth-psk"];

/// What both sides of a context take: its three algorithms, its mode, what the application says, and the key that both have.
fn common(op: &str, of: &Value) -> Value {
    let mut request = json!({ "op": op, "kem": of["kem_id"], "kdf": of["kdf_id"], "aead": of["aead_id"], "mode": of["mode"], "info": of["info"] });
    if let Some(psk) = of.get("psk") {
        request["psk"] = psk.clone();
        request["psk id"] = of["psk_id"].clone();
    }
    request
}

/// The sender's side of a vector, without messages.
fn sender(of: &Value) -> Value {
    let mut request = common("hpke sender", of);
    request["public"] = of["pkRm"].clone();
    request["random"] = of["ikmE"].clone();
    // BoringSSL's vectors for MLKEM768-P256 are the examples of the version 04 of draft-ietf-hpke-pq, which give the curve 96 random bytes, and not the 128 that its text asks for.
    if of["kem_id"] == 0x50 && of["ikmE"].as_str().is_some_and(|own| own.len() == 2 * (32 + 96)) {
        request["curve seed"] = json!(96);
    }
    if let Some(key) = of.get("skSm") {
        request["sender private"] = key.clone();
    }
    request
}

/// The recipient's side.
fn recipient(of: &Value) -> Value {
    let mut request = common("hpke recipient", of);
    request["private"] = of["skRm"].clone();
    request["ciphertext"] = of["enc"].clone();
    if let Some(key) = of.get("pkSm") {
        request["sender public"] = key.clone();
    }
    request
}

/// What a context has: its key, its base nonce and the secret for others.
fn keys(of: &Value) -> Value {
    json!({ "key": of["key"], "base nonce": of["base_nonce"], "exporter secret": of["exporter_secret"] })
}

/// The values that the sender computes on the way, as far as a vector has them.
fn on_the_way(of: &Value) -> Value {
    let mut expected = keys(of);
    expected["ciphertext"] = of["enc"].clone();
    expected["shared secret"] = of["shared_secret"].clone();
    for (name, field) in [("schedule context", "key_schedule_context"), ("secret", "secret")] {
        if let Some(own) = of.get(field) {
            expected[name] = own.clone();
        }
    }
    expected
}

/// Key pairs, each from its input. What a private key looks like differs: some vectors have it as it was derived, and others as it is written, with the bits of X25519 and X448 set and cleared.
fn key_pairs(of: &Value) -> Vec<(String, Value, Value)> {
    let mut all = Vec::new();
    for party in ["R", "E", "S"] {
        let field = |name: &str| of.get(format!("{name}{party}{}", if name == "ikm" { "" } else { "m" }));
        let (Some(input), Some(public)) = (field("ikm"), field("pk")) else { continue };
        let private = field("sk").cloned().unwrap_or(Value::Null);
        // The number of random bytes for an encapsulation is no input for a key pair where a mechanism has other ones.
        all.push((
            format!("key-{party}"),
            json!({ "op": "hpke key pair", "kem": of["kem_id"], "input": input, "private": private }),
            json!({ "has": true, "public": public }),
        ));
    }
    all
}

/// BoringSSL's vectors, which are those of the texts' authors: 128 of RFC 9180 and 13 of its successor with ML-KEM. Each is asked for its key pairs, for the sender's side with all messages and exported secrets, and for the recipient's.
pub fn of_boringssl(inputs: &Inputs) -> Result<Vec<Case>> {
    let directory = inputs.directory("boringssl")?.join("crypto/hpke");
    let mut cases = Vec::new();
    for (file, slice, count) in [("test-vectors.json", "hpke", 128), ("test-vectors-pq.json", "hpke-pq", 13)]
    {
        let path = directory.join(file);
        let own: Vec<Value> = serde_json::from_slice(&std::fs::read(&path)?)
            .with_context(|| format!("reading {}", path.display()))?;
        ensure!(own.len() == count, "{file} has {} vectors in place of {count}", own.len());
        for of in &own {
            let mode = of["mode"]
                .as_u64()
                .and_then(|mode| MODES.get(mode as usize))
                .context("a mode that nobody knows")?;
            let id = format!("{slice}/{}-{}-{}-{mode}", of["kem_id"], of["kdf_id"], of["aead_id"]);
            let list = |name: &str| of[name].as_array().with_context(|| format!("no {name}"));
            let (messages, exports) = (list("encryptions")?, list("exports")?);
            let wanted: Vec<Value> = exports
                .iter()
                .map(|one| json!({ "context": one["exporter_context"], "size": one["L"] }))
                .collect();
            let values: Vec<&Value> = exports.iter().map(|one| &one["exported_value"]).collect();
            let column = |name: &str| messages.iter().map(|one| one[name].clone()).collect::<Vec<_>>();
            let given = |name: &str| {
                messages.iter().map(|one| json!({ "aad": one["aad"], "text": one[name] })).collect::<Vec<_>>()
            };
            for (mut request, mut expected, from, to, side) in [
                (sender(of), on_the_way(of), "pt", "ct", "sent"),
                (recipient(of), keys(of), "ct", "pt", "received"),
            ] {
                request["messages"] = json!(given(from));
                request["exports"] = json!(wanted);
                expected[side] = json!(column(to));
                expected["exports"] = json!(values);
                cases.push(Case { id: format!("{id}/{side}"), request, expected });
            }
            cases.extend(key_pairs(of).into_iter().map(|(name, request, expected)| Case {
                id: format!("{id}/{name}"),
                request,
                expected,
            }));
        }
    }
    Ok(cases)
}

/// Wycheproof's tests of HPKE in its first mode: one message opened, one sealed with the input that the ephemeral key comes from, and several ones in a row, among which wrong ones leave the context as it was. What it calls acceptable is
/// what the text says: an info of 1,024 bytes is far below its limits (RFC 9180, 7.2.1), and X25519 takes every string of 32 bytes but those with a secret of zeros (RFC 7748, 5; RFC 9180, 7.1.4).
pub fn wycheproof(group: &Value, test: &Value) -> Result<Asked> {
    let suite = |op: &str| json!({ "op": op, "kem": group["kemId"], "kdf": group["kdfId"], "aead": group["aeadId"], "info": test["info"] });
    let is_right = match text(test, "result")? {
        "valid" | "acceptable" => true,
        "invalid" => false,
        other => bail!("a result `{other}`"),
    };
    let or_nothing = |right: Value| if is_right { right } else { no_result() };
    Ok(match text(group, "type")? {
        "HpkeTest" => {
            let mut request = suite("hpke once");
            request["ask"] = json!("decrypt");
            for (name, field) in [("private", "skRm"), ("ciphertext", "enc"), ("aad", "aad"), ("text", "ct")]
            {
                request[name] = test[field].clone();
            }
            vec![("", request, or_nothing(json!({ "text": test["pt"] })))]
        }
        "HpkeEncapTest" => {
            let mut request = suite("hpke once");
            request["ask"] = json!("encrypt");
            for (name, field) in [("public", "pkRm"), ("random", "ikmE"), ("aad", "aad"), ("text", "pt")] {
                request[name] = test[field].clone();
            }
            vec![("", request, or_nothing(json!({ "ciphertext": test["enc"], "text": test["ct"] })))]
        }
        "HpkeSequenceTest" => {
            ensure!(is_right, "a sequence that is wrong as a whole");
            let all = test["decryptions"].as_array().context("no messages")?;
            let mut request = suite("hpke recipient");
            request["private"] = test["skRm"].clone();
            request["ciphertext"] = test["enc"].clone();
            request["messages"] = json!(
                all.iter().map(|one| json!({ "aad": one["aad"], "text": one["ct"] })).collect::<Vec<_>>()
            );
            let received = all
                .iter()
                .map(|one| Ok(if text(one, "result")? == "valid" { one["pt"].clone() } else { Value::Null }));
            vec![("", request, json!({ "received": received.collect::<Result<Vec<_>>>()? }))]
        }
        other => bail!("a group of the type `{other}`"),
    })
}

/// The values of a unit `name: digits name: digits`, by their names. Digits go over lines, and sometimes over a page.
fn values(text: &str, names: &[&str]) -> Result<Value> {
    let there: Vec<&str> = names.iter().copied().filter(|name| text.contains(&format!("{name}:"))).collect();
    let marked: Vec<String> = there.iter().map(|name| format!("{name}:")).collect();
    let marked: Vec<&str> = marked.iter().map(String::as_str).collect();
    let mut out = json!({});
    for (name, value) in there.iter().zip(fields(text, &marked)?) {
        let words: Vec<&str> = value.split_whitespace().collect();
        out[*name] = match name.ends_with("_id") && *name != "psk_id"
            || *name == "mode"
            || *name == "L"
            || *name == "sequence number"
        {
            true => json!(words.concat().parse::<u64>().with_context(|| format!("`{name}` is no number"))?),
            false => {
                ensure!(words.iter().all(|word| is_hex(word)), "`{name}` has more than digits: `{value}`");
                json!(words.concat().to_lowercase())
            }
        };
    }
    Ok(out)
}

/// What stands in the parts of a section behind one another, cut before each of these words, with the unit in which each piece ends.
fn pieces(parts: &Parts, section: &str, start: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    for (place, _, text) in parts.of(section) {
        let mut rest = text.as_str();
        // The first piece of a unit goes on with the one before, unless it begins with the word.
        if let Some(at) =
            rest.find(start).filter(|at| *at > 0).or((!rest.starts_with(start)).then_some(rest.len()))
        {
            if let Some((end, own)) = out.last_mut() {
                own.push_str(&format!(" {}", &rest[..at]));
                *end = place.clone();
            }
            rest = &rest[at..];
        }
        while !rest.is_empty() {
            let next = rest[start.len()..].find(start).map_or(rest.len(), |at| at + start.len());
            out.push((place.clone(), rest[..next].trim().to_string()));
            rest = &rest[next..];
        }
    }
    out
}

const SETUP: &[&str] = &[
    "mode",
    "kem_id",
    "kdf_id",
    "aead_id",
    "info",
    "ikmE",
    "pkEm",
    "skEm",
    "ikmR",
    "pkRm",
    "skRm",
    "ikmS",
    "pkSm",
    "skSm",
    "psk",
    "psk_id",
    "enc",
    "shared_secret",
    "key_schedule_context",
    "secret",
    "suite_id",
    "key",
    "base_nonce",
    "exporter_secret",
    "rejected_candidate",
];

/// The examples of HPKE in RFC 9180, A, in draft-ietf-hpke-pq, A and in draft-ietf-hpke-hpke, C and D: a section for each setup, and below it one with messages and one with exported secrets. Each is asked of both sides.
pub fn examples(parts: &Parts) -> Result<Vec<worked::Asked>> {
    let mut asked = Vec::new();
    // A setup is a section with a mode, whatever its depth, and its messages and secrets are in the sections right below it.
    for section in parts.sections().into_iter().filter(|section| whole_has(parts, section, "mode: ")) {
        let own: Vec<_> = parts.of(&section).collect();
        let whole = own.iter().map(|(_, _, text)| text.as_str()).collect::<Vec<_>>().join(" ");
        let place = own.last().context("an empty section")?.0.clone();
        let of = setup(&whole).with_context(|| format!("in {section}"))?;
        asked.push((place.clone(), sender(&of), on_the_way(&of)));
        asked.push((place.clone(), recipient(&of), keys(&of)));
        for (_, request, expected) in key_pairs(&of) {
            asked.push((place.clone(), request, expected));
        }
        if let Some(refused) = of.get("rejected_candidate") {
            let request =
                json!({ "op": "hpke key pair", "kem": of["kem_id"], "input": of["ikmR"], "counter": 0 });
            asked.push((place.clone(), request, json!({ "candidate": refused, "refused": true })));
        }
        let (below, with_messages) =
            (|n: u8| format!("{section}.{n}"), whole_has(parts, &format!("{section}.1"), "sequence number:"));
        if with_messages {
            for (place, text) in pieces(parts, &below(1), "sequence number:") {
                let one = values(&text, &["sequence number", "pt", "aad", "nonce", "ct"])?;
                let (mut sends, mut receives) = (sender(&of), recipient(&of));
                sends["from"] = one["sequence number"].clone();
                receives["from"] = one["sequence number"].clone();
                sends["messages"] = json!([{ "aad": one["aad"], "text": one["pt"] }]);
                receives["messages"] = json!([{ "aad": one["aad"], "text": one["ct"] }]);
                asked.push((place.clone(), sends, json!({ "nonce": one["nonce"], "sent": [one["ct"]] })));
                asked.push((place, receives, json!({ "received": [one["pt"]] })));
            }
        }
        for (place, text) in pieces(parts, &below(if with_messages { 2 } else { 1 }), "exporter_context:") {
            let one = values(&text, &["exporter_context", "L", "exported_value"])?;
            for mut request in [sender(&of), recipient(&of)] {
                request["exports"] = json!([{ "context": one["exporter_context"], "size": one["L"] }]);
                asked.push((place.clone(), request, json!({ "exports": [one["exported_value"]] })));
            }
        }
    }
    ensure!(!asked.is_empty(), "no setup");
    Ok(asked)
}

fn whole_has(parts: &Parts, section: &str, words: &str) -> bool {
    parts.of(section).any(|(_, _, text)| text.contains(words))
}

/// The values of a setup. Names that stand in others, as `secret` in `shared_secret`, are found in the order of the text.
fn setup(whole: &str) -> Result<Value> {
    let mut out = json!({});
    let mut name = None;
    // An example names the candidate that a counter gives and that is refused (see draft-ietf-hpke-hpke, D.1).
    let whole = whole.replace("rejected_candidate (counter=0):", "rejected_candidate:");
    for word in whole.split_whitespace() {
        match word.strip_suffix(':') {
            Some(own) => {
                ensure!(SETUP.contains(&own), "nobody knows `{own}`");
                out[own] = json!("");
                name = Some(own);
            }
            None => {
                let name = name.context("digits before a name")?;
                ensure!(is_hex(word), "`{name}` has `{word}`");
                out[name] =
                    json!(format!("{}{}", out[name].as_str().unwrap_or_default(), word.to_lowercase()));
            }
        }
    }
    for name in ["mode", "kem_id", "kdf_id", "aead_id"] {
        out[name] = json!(out[name].as_str().context("no number")?.parse::<u64>()?);
    }
    // A context that encrypts nothing has neither key nor nonce.
    Ok(out)
}

/// The examples of the three hybrid mechanisms (draft-irtf-cfrg-concrete-hybrid-kems, B): the keys of a seed, whole and of each part, where ML-KEM's private key is its seed, whatever the text says (docs/spec-issues/hybrid-kems-long-keys.md), an encapsulation with random bytes, and its secret from the other side.
pub fn hybrids(parts: &Parts) -> Result<Vec<worked::Asked>> {
    const NAMES: [&str; 8] = [
        "seed",
        "randomness",
        "encapsulation_key",
        "decapsulation_key",
        "decapsulation_key_pq",
        "decapsulation_key_t",
        "ciphertext",
        "shared_secret",
    ];
    let mut asked = Vec::new();
    for (section, name) in [("B.1", "MLKEM768-P256"), ("B.2", "MLKEM768-X25519"), ("B.3", "MLKEM1024-P384")] {
        for (place, text) in pieces(parts, section, "seed = ") {
            let mut of = json!({});
            let mut field = None;
            let words: Vec<&str> = text.split_whitespace().collect();
            for (i, word) in words.iter().enumerate() {
                if words.get(i + 1) == Some(&"=") {
                    ensure!(NAMES.contains(word), "nobody knows `{word}`");
                    of[*word] = json!("");
                    field = Some(*word);
                } else if *word != "=" {
                    let field = field.context("digits before a name")?;
                    ensure!(is_hex(word), "`{field}` has `{word}`");
                    of[field] = json!(format!("{}{word}", of[field].as_str().unwrap_or_default()));
                }
            }
            for name in NAMES {
                ensure!(
                    of[name].as_str().is_some_and(|own| !own.is_empty() && own.len() % 2 == 0),
                    "no `{name}` at {place}"
                );
            }
            let request = |ask: &str| json!({ "op": "encapsulation", "name": name, "ask": ask });
            let mut pair = request("key pair");
            pair["seed"] = of["seed"].clone();
            asked.push((
                place.clone(),
                pair,
                json!({ "private": of["decapsulation_key"], "public": of["encapsulation_key"] }),
            ));
            let split = json!({ "op": "hybrid parts", "name": name, "seed": of["seed"] });
            asked.push((place.clone(), split, json!({ "first private": of["decapsulation_key_pq"], "second private": of["decapsulation_key_t"] })));
            let mut sends = request("encapsulate");
            (sends["public"], sends["random"]) = (of["encapsulation_key"].clone(), of["randomness"].clone());
            asked.push((
                place.clone(),
                sends,
                json!({ "ciphertext": of["ciphertext"], "secret": of["shared_secret"] }),
            ));
            let mut receives = request("decapsulate");
            (receives["private"], receives["ciphertext"]) =
                (of["decapsulation_key"].clone(), of["ciphertext"].clone());
            asked.push((place, receives, json!({ "secret": of["shared_secret"] })));
        }
    }
    ensure!(asked.len() == 120, "{} questions in place of 120", asked.len());
    Ok(asked)
}
