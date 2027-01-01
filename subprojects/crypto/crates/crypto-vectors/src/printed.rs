//! The keys and certificates that the texts of cryptography print in PEM (spec 063 FR9, FR10, FR19): the library reads each block where it stands and writes it back, and a text that says of a key that it is none has one that is refused.
//!
//! A case is a block by its text, its section and its number there, `rfc9881/C.1.1.1/1`. What is right of it stands in the text: the DER of a block whose label is a public key, a private key or a certificate has the same octets when it is
//! written again, a certificate that signs itself verifies, and a key beside which the text says "purposely bad" is refused. A text that has no such block stops the suite (spec 063 FR6).

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Asked, Case, Cause, Inputs, Over, Status, Suite, Verdict};
use serde_json::{Value, json};

use crate::ascii_der;
use crate::cms;
use crate::files;
use crate::jose;
use crate::judge::{judge, no_result};
use crate::worked;

pub struct Printed;

/// The texts whose blocks are read.
const TEXTS: [&str; 5] = ["rfc7468", "rfc8410", "rfc9881", "rfc9909", "rfc9935"];

/// The blocks that have no key, by their names, each with what it is instead, or why the text calls its key a bad one.
const NO_KEY: [(&str, &str); 20] = [
    ("rfc7468/6/1", "a revocation list"),
    ("rfc7468/7/1", "a request for a certificate"),
    ("rfc7468/8/1", "a message of PKCS #7"),
    ("rfc7468/9/1", "a message of CMS"),
    ("rfc7468/11/1", "a private key under a password, which the text doesn't say"),
    ("rfc7468/12/1", "an attribute certificate"),
    (
        "rfc7468/A/1",
        "the label \"X509 CERTIFICATE\": \"Parsers SHOULD NOT treat\" it as \"CERTIFICATE\" (5.1)",
    ),
    ("rfc7468/A/2", "the label \"X.509 CERTIFICATE\", as well"),
    ("rfc7468/A/3", "a request for a certificate with another label"),
    ("rfc7468/A/4", "a message of PKCS #7 with another label"),
    (
        "rfc8410/7/2",
        "its last line has six hyphens: \"Should be five dashes instead of six, at the end\" (erratum 5459)",
    ),
    (
        "rfc8410/A/3",
        "its public key is \"the wrong length because an all-zero byte has been removed\", the first one",
    ),
    ("rfc8410/A/4", "the same with the last one"),
    ("rfc9881/C.4/1", "\"[t]he seed and expandedKey values can be checked for inconsistencies\""),
    ("rfc9881/C.4/2", "\"[t]he public key fails to match the tr hash value in the private key\""),
    (
        "rfc9881/C.4/3",
        "a \"t vector whose private low bits do not match the t_0 vector portion of the private key\"",
    ),
    ("rfc9935/C.4.1/1", "\"seed and expanded values can be checked for inconsistencies\""),
    ("rfc9935/C.4.1/2", "\"the public key fails to match private\""),
    ("rfc9935/C.4.1/3", "\"a mutated H(ek)\""),
    (
        "rfc9935/C.4.1/4",
        "a \"mismatch of the seed and expanded private key in only the z implicit rejection secret\"",
    ),
];

/// The blocks that are in BER and not in DER.
const IN_BER: [&str; 5] = [
    // The defaults of `critical` are written out (errata 5707, 6936 and 7070).
    "rfc8410/10.2/1",
    // "The following is a BER encoding of a private key".
    "rfc8410/A/1",
    // The public key is a string in pieces, of which there is one (X.690, 8.6.4): the octets are those of an explicit tag as well. So it is in the two that are keys by no rule.
    "rfc8410/A/2",
    "rfc8410/A/3",
    "rfc8410/A/4",
];

/// The certificates with the one that signed them: RFC 9881's and RFC 9909's are "self-signed", and RFC 9935's are "signed with the ML-DSA-44 private key from [RFC9881]", and so with the other two.
const SIGNED: [(&str, &str); 7] = [
    ("rfc9881/C.3/1", "rfc9881/C.3/1"),
    ("rfc9881/C.3/2", "rfc9881/C.3/2"),
    ("rfc9881/C.3/3", "rfc9881/C.3/3"),
    ("rfc9909/C.3/1", "rfc9909/C.3/1"),
    ("rfc9935/C.3/1", "rfc9881/C.3/1"),
    ("rfc9935/C.3/2", "rfc9881/C.3/2"),
    ("rfc9935/C.3/3", "rfc9881/C.3/3"),
];

/// The public keys with the private keys and the certificates that the text says they correspond to, by the blocks that have each.
const PAIRS: [(&str, &[&str]); 8] = [
    ("rfc8410/10.1/1", &["rfc8410/4/1", "rfc8410/7/1", "rfc8410/10.3/1", "rfc8410/10.3/2"]),
    ("rfc9881/C.2/1", &["rfc9881/C.1.1.1/1", "rfc9881/C.1.1.2/1", "rfc9881/C.1.1.3/1", "rfc9881/C.3/1"]),
    ("rfc9881/C.2/2", &["rfc9881/C.1.2.1/1", "rfc9881/C.1.2.2/1", "rfc9881/C.1.2.3/1", "rfc9881/C.3/2"]),
    ("rfc9881/C.2/3", &["rfc9881/C.1.3.1/1", "rfc9881/C.1.3.2/1", "rfc9881/C.1.3.3/1", "rfc9881/C.3/3"]),
    ("rfc9909/C.1/1", &["rfc9909/C.2/1", "rfc9909/C.3/1"]),
    ("rfc9935/C.2/1", &["rfc9935/C.1.1.1/1", "rfc9935/C.1.1.2/1", "rfc9935/C.1.1.3/1", "rfc9935/C.3/1"]),
    ("rfc9935/C.2/2", &["rfc9935/C.1.2.1/1", "rfc9935/C.1.2.2/1", "rfc9935/C.1.2.3/1", "rfc9935/C.3/2"]),
    ("rfc9935/C.2/3", &["rfc9935/C.1.3.1/1", "rfc9935/C.1.3.2/1", "rfc9935/C.1.3.3/1", "rfc9935/C.3/3"]),
];

/// How many strings of 20 octets or more stand beside blocks, in dumps of what is in them: six in RFC 8410, 10, and seven in RFC 9909, C. The public key at the end of RFC 8410, 10.3 begins on a line with words, so that only 17 of its octets stand in lines of
/// their own, and it isn't among them.
const DUMPED: usize = 13;

/// How many blocks stand there twice, in PEM and as their elements: nine private keys, three public keys and three certificates in each of RFC 9881 and RFC 9935.
const TWICE: usize = 30;

/// A time at which all of these are valid, the first second of 2030.
const NOW: u64 = 1_893_456_000;

/// A block of a text.
struct Block {
    /// By its text, its section and its number there.
    name: String,
    label: String,
    /// As it stands there, without the spaces before its lines.
    pem: String,
    der: String,
    /// The same once more in the notation of `ascii_der`, where the text has that under it.
    again: Option<String>,
}

/// The blocks of a text. A section has its heading at the start of a line, as its number with a point, or as `Appendix A.`.
fn blocks_of(text: &str, own: &str) -> Result<Vec<Block>> {
    let mut blocks: Vec<Block> = Vec::new();
    let mut section = String::new();
    let mut lines: Option<Vec<&str>> = None;
    let mut at = 0;
    for whole in own.split_inclusive('\n') {
        at += whole.len();
        let line = whole.trim_end();
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(open) = &mut lines {
            // What a page ends and begins with stands between the lines of a block.
            if line.contains("[Page ") || line.starts_with("RFC ") {
                continue;
            }
            open.push(trimmed);
            if trimmed.starts_with("-----END ") {
                let open = lines.take().unwrap_or_default();
                let label = open[0].trim_start_matches("-----BEGIN ").trim_end_matches("-----").to_string();
                let number = 1 + blocks
                    .iter()
                    .filter(|block| block.name.starts_with(&format!("{text}/{section}/")))
                    .count();
                let pem = open.join("\n") + "\n";
                blocks.push(Block {
                    name: format!("{text}/{section}/{number}"),
                    label,
                    der: files::pem(&pem)?,
                    pem,
                    again: again(&own[at..]),
                });
            }
        } else if trimmed.starts_with("-----BEGIN ") && trimmed.ends_with("-----") {
            lines = Some(vec![trimmed]);
        } else if !line.starts_with(' ') {
            let first = trimmed.trim_start_matches("Appendix ").split_whitespace().next().unwrap_or_default();
            let number = first.trim_end_matches('.');
            let is_number = number.split('.').all(|part| {
                !part.is_empty() && part.len() <= 2 && part.chars().all(|c| c.is_ascii_alphanumeric())
            });
            if first.ends_with('.') && is_number && !line.contains(" . ") {
                section = number.to_string();
            }
        }
    }
    ensure!(lines.is_none(), "{text}: a block that doesn't end");
    ensure!(!blocks.is_empty(), "{text}: no block");
    Ok(blocks)
}

/// The strings of octets in the dumps of RFC 8410 and RFC 9909, each of which has to be in one of the blocks of its section: pairs of hexadecimal digits with a space or a colon between them, over as many lines as there are. Shorter ones than 20 octets stand in
/// the words of a line, and count nothing here. How many there were.
fn dumps(own: &str, blocks: &[Block]) -> Result<usize> {
    let mut count = 0;
    let mut run = String::new();
    let mut end = |run: &mut String| -> Result<()> {
        if run.len() >= 40 {
            ensure!(
                blocks.iter().any(|block| block.der.contains(run.as_str())),
                "the dumped octets {run} are in no block"
            );
            count += 1;
        }
        run.clear();
        Ok(())
    };
    for line in own
        .lines()
        .filter(|line| !line.trim().is_empty() && !line.contains("[Page ") && !line.starts_with("RFC "))
    {
        let pairs: Vec<&str> =
            line.trim().trim_start_matches(": ").split([' ', ':']).filter(|part| !part.is_empty()).collect();
        let is_dump =
            pairs.iter().all(|pair| pair.len() == 2 && pair.bytes().all(|digit| digit.is_ascii_hexdigit()));
        if is_dump {
            run.push_str(&pairs.concat().to_lowercase());
        } else {
            end(&mut run)?;
        }
    }
    end(&mut run)?;
    Ok(count)
}

/// What stands under a block in the notation of `ascii_der`, up to the brace that closes the first one. Nothing else comes before it.
fn again(own: &str) -> Option<String> {
    let own = own.trim_start();
    if !own.starts_with("SEQUENCE {") {
        return None;
    }
    let mut depth = 0;
    for (at, sign) in own.char_indices() {
        depth += match sign {
            '{' => 1,
            '}' => -1,
            _ => 0,
        };
        if sign == '}' && depth == 0 {
            return Some(own[..=at].to_string());
        }
    }
    None
}

/// The codes of the PKCS #12 files that RFC 9879, A prints, each a PBMAC1 over the content of the file with the password "1234". The elements are found by their places: PFX has a version, the content and MacData, whose first part is a DigestInfo (RFC 7292, 4).
fn codes(own: &str) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    let own = own.split("\nAppendix B.").next().unwrap_or_default();
    let all: Vec<&str> =
        own.split("\nA.").filter(|part| part.contains("base64-encoded PKCS #12 file")).collect();
    for part in &all {
        let name = part.split('.').next().unwrap_or_default();
        // The file is all that stands there without a space and a point, which the words and the headings of pages have.
        let lines =
            part.lines().skip(1).map(str::trim).filter(|line| !line.is_empty() && !line.contains([' ', '.']));
        let file = files::pem(&format!(
            "-----BEGIN PFX-----\n{}\n-----END PFX-----",
            lines.collect::<Vec<_>>().join("\n")
        ))?;
        let file = ascii_der::octets(&format!("`{file}`"))?;
        let at = |path: &[usize]| {
            ascii_der::at(&file, path).with_context(|| format!("rfc9879/A.{name}: no element {path:?}"))
        };
        let hex = |own: &[u8]| own.iter().map(|octet| format!("{octet:02x}")).collect::<String>();
        let (algorithm, code, content) = (at(&[0, 2, 0, 0])?, at(&[0, 2, 0, 1])?, at(&[0, 1, 1, 0])?);
        // "Valid" ones "MUST be readable" or "SHOULD" be, and "Invalid" ones "MUST NOT be readable […] when it is verifying integrity protection".
        let is_valid = part.contains("  Valid PKCS #12 File");
        ensure!(is_valid != part.contains("  Invalid PKCS #12 File"), "rfc9879/A.{name}: valid or not?");
        cases.push(Case {
            id: format!("rfc9879/A.{name}/code"),
            request: json!({ "op": "password code", "password": hex(b"1234"), "algorithm": hex(algorithm.whole),
                             "message": hex(content.inside), "code": hex(code.inside) }),
            expected: json!({ "verifies": is_valid }),
        });
    }
    ensure!(cases.len() == 6, "{} files in RFC 9879", cases.len());
    Ok(cases)
}

/// Octets with the last bit of the last one turned, which is in the signature of a certificate.
fn turned(own: &str) -> String {
    let last = u8::from_str_radix(&own[own.len() - 2..], 16).unwrap_or_default();
    format!("{}{:02x}", &own[..own.len() - 2], last ^ 1)
}

/// What stands under the label of a block of RFC 7468: a value of the type that the text gives for the label (4, figure 4), and for the older labels of its appendix only for who takes them as the newer ones.
fn of_label((name, label, pem, der): &(String, String, String, String)) -> Vec<Case> {
    let newer = match label.as_str() {
        "X509 CERTIFICATE" | "X.509 CERTIFICATE" => Some("CERTIFICATE"),
        "NEW CERTIFICATE REQUEST" => Some("CERTIFICATE REQUEST"),
        "CERTIFICATE CHAIN" => Some("PKCS7"),
        _ => None,
    };
    let case = |what: &str, request: Value, expected: Value| Case {
        id: format!("{name}/{what}"),
        request,
        expected,
    };
    let all = json!({ "op": "pem", "basic": true, "text": pem });
    let block = json!({ "label": label, "octets": der, "is what the label says": newer.is_none() });
    let mut cases = vec![case("label", all, json!({ "blocks": [block] }))];
    if let Some(newer) = newer {
        let first =
            |older: bool| json!({ "op": "pem", "text": pem, "first": newer, "takes older labels": older });
        cases.push(case("older", first(true), json!({ "block": der })));
        cases.push(case("refused", first(false), no_result()));
    }
    cases
}

/// What is asked of a block, and what is right.
fn asked(block: &Block) -> Result<(Value, Value)> {
    let request = json!({ "op": "key formats", "basic": true, "key": { "pem": block.pem } });
    if NO_KEY.iter().any(|(name, _)| *name == block.name) {
        return Ok((request, no_result()));
    }
    let expected = match block.label.as_str() {
        "PUBLIC KEY" => json!({ "spki": block.der }),
        "CERTIFICATE" => json!({ "type": "public" }),
        // The key in it and the whole with what stands beside it are two cases.
        "PRIVATE KEY" => json!({ "type": "private" }),
        other => bail!("{}: the label {other}, which nothing here reads and nothing says why", block.name),
    };
    Ok((request, expected))
}

impl Suite for Printed {
    fn name(&self) -> &str {
        "printed"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        let mut seen = Vec::new();
        let mut written_twice = 0;
        let mut labelled = Vec::new();
        let mut ders = BTreeMap::new();
        let mut pems = BTreeMap::new();
        let mut dumped = 0;
        for text in TEXTS {
            let own = std::fs::read_to_string(inputs.directory(text)?.join(format!("{text}.txt")))
                .with_context(|| format!("reading {text}"))?;
            let blocks = blocks_of(text, &own)?;
            dumped += dumps(&own, &blocks)?;
            for block in blocks {
                if text == "rfc7468" {
                    labelled.push((
                        block.name.clone(),
                        block.label.clone(),
                        block.pem.clone(),
                        block.der.clone(),
                    ));
                }
                let (request, expected) = asked(&block)?;
                seen.push(block.name.clone());
                if let Some(own) = &block.again {
                    let own = ascii_der::octets(own).with_context(|| format!("under {}", block.name))?;
                    let own: String = own.iter().map(|octet| format!("{octet:02x}")).collect();
                    ensure!(
                        own == block.der,
                        "{}: what stands under the block is something else",
                        block.name
                    );
                    written_twice += 1;
                }
                ders.insert(block.name.clone(), block.der.clone());
                pems.insert(block.name.clone(), block.pem.clone());
                if block.label == "PRIVATE KEY"
                    && !IN_BER.contains(&block.name.as_str())
                    && block.name != "rfc8410/7/2"
                {
                    cases.push(Case {
                        id: format!("{}/info", block.name),
                        request: json!({ "op": "key info", "pkcs8": block.der }),
                        expected: json!({ "pkcs8": block.der }),
                    });
                }
                cases.push(Case { id: block.name, request, expected });
            }
        }
        cases.extend(labelled.iter().flat_map(of_label));
        cases.extend(jose::cases(inputs)?);
        cases.extend(worked::cases(inputs)?);
        cases.extend(cms::corrected(inputs)?);
        cases.extend(codes(&std::fs::read_to_string(inputs.directory("rfc9879")?.join("rfc9879.txt"))?)?);
        for (public, others) in PAIRS {
            for own in others {
                cases.push(Case {
                    id: format!("{own}/public"),
                    request: json!({ "op": "key formats", "basic": true, "key": { "pem": pems.get(*own).with_context(|| format!("no block {own}"))? } }),
                    expected: json!({ "spki": ders.get(public).with_context(|| format!("no block {public}"))? }),
                });
            }
        }
        for (own, issuer) in SIGNED {
            let der = |name: &str| ders.get(name).with_context(|| format!("no certificate {name}"));
            cases.push(Case {
                id: format!("{own}/path"),
                request: json!({ "op": "certificate path", "certificate": der(own)?, "anchors": [der(issuer)?], "now": NOW }),
                expected: json!({ "path": [der(own)?] }),
            });
            // With another signature there is no path.
            let wrong = json!({ "op": "certificate path", "certificate": turned(der(own)?), "anchors": [der(issuer)?], "now": NOW });
            cases.push(Case { id: format!("{own}/wrong"), request: wrong, expected: no_result() });
        }
        ensure!(dumped == DUMPED, "{dumped} dumped strings instead of {DUMPED}");
        ensure!(written_twice == TWICE, "{written_twice} blocks are written twice instead of {TWICE}");
        let gone: Vec<&str> =
            NO_KEY.iter().map(|(name, _)| *name).filter(|name| !seen.iter().any(|own| own == name)).collect();
        ensure!(gone.is_empty(), "blocks that are on the list and in no text: {}", gone.join(", "));
        Ok(cases)
    }

    /// All but the one example with 16,777,216 iterations, and the pieces of RFC 7748's 1,000,000.
    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        let is_long = |case: &&Case| {
            let most = |name: &str, most: u64| {
                case.request.get(name).and_then(Value::as_u64).is_some_and(|n| n > most)
            };
            most("iterations", 1 << 20) || most("count", 1_000)
        };
        cases.into_iter().filter(|case| !is_long(case)).collect()
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }

    fn left_out(&self, _: &Inputs) -> Result<Vec<(String, Cause)>> {
        Ok(worked::left_out())
    }

    /// A block in BER is a key as well, "valid, but it may not be accepted by many systems" (RFC 8410, A), and DER refuses it.
    fn converse(&self, case: &Case, program: &mut Asked) -> Result<Verdict, Over> {
        let verdict = self.judge(case, &program.ask(&case.request)?);
        let in_ber = IN_BER.contains(&case.id.as_str());
        if verdict.status == Status::Pass && case.request["basic"] == true && case.expected != no_result() {
            let mut strict = case.request.clone();
            strict["basic"] = json!(false);
            let is_taken = program.ask(&strict)?.get("error").is_none();
            if is_taken == in_ber {
                return Ok(Verdict::fail(if in_ber { "DER takes it" } else { "DER refuses it" }));
            }
        }
        Ok(verdict)
    }
}
