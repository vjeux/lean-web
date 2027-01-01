//! Messages of OCSP (spec 063 FR12): the responses among BoringSSL's test data, each in a file with a certificate, its issuer, the request and a line that says what is wrong with it, and the examples of RFC 9654, 2.1 and RFC 9919, 6, 7.2 and B.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs};
use serde_json::json;

use crate::files;
use crate::judge::no_result;
use crate::worked::{Asked, Parts, digits};

/// March 5, 2017, when the answers of the files hold that are meant to.
const NOW: i64 = 1_488_672_000;

/// A week, which is the longest that an answer may be old for `old_response`, "over a week before the current time".
const WEEK: u32 = 604_800;

/// What comes of each file by RFC 6960 and X.690: a status, or none.
const ANSWERS: [(&str, Option<&str>); 42] = [
    ("bad_ocsp_type", None),
    ("bad_signature", None),
    ("bad_status", None),
    ("future_response", None),
    ("good_response", Some("good")),
    // It is the serial number of the certificate that X.690 refuses, and not the response.
    ("good_response_invalid_serial", None),
    ("good_response_invalid_status", None),
    ("good_response_next_update", Some("good")),
    ("good_response_sha256", Some("good")),
    ("has_critical_ct_extension", None),
    ("has_critical_response_extension", None),
    ("has_critical_single_extension", None),
    ("has_extension", Some("good")),
    ("has_single_extension", Some("good")),
    // A version that is written out although it is the default, which DER refuses.
    ("has_version", None),
    ("invalid_response", None),
    ("invalid_response_data", None),
    ("malformed_request", None),
    ("missing_response", None),
    ("multiple_response", Some("unknown")),
    ("multiple_response_good_revoked", Some("revoked")),
    ("no_response", None),
    ("ocsp_extra_certs", Some("good")),
    ("ocsp_sign_bad_indirect", None),
    ("ocsp_sign_bad_indirect_critical_extension", None),
    ("ocsp_sign_bad_indirect_expired", None),
    ("ocsp_sign_bad_indirect_wrong_issuer", None),
    ("ocsp_sign_direct", Some("good")),
    ("ocsp_sign_indirect", Some("good")),
    ("ocsp_sign_indirect_missing", None),
    ("old_response", None),
    ("other_response", None),
    // "This state does not necessarily mean […] that the time at which the response was produced is within the certificate's validity interval" (RFC 6960, 2.2).
    ("produced_early_response", Some("good")),
    ("produced_late_response", Some("good")),
    ("responder_id", Some("good")),
    ("responder_name", Some("good")),
    ("revoke_response", Some("revoked")),
    ("revoke_response_invalid_status", None),
    ("revoke_response_reason", Some("revoked")),
    ("stale_response", None),
    ("unknown_response", Some("unknown")),
    ("unknown_response_invalid_status", None),
];

/// The files that are asked a second time, by a client that takes more: BER, or the extension with the timestamps of a certificate.
const LENIENT: [(&str, &str, &str); 2] =
    [("has_version", "basic", "good"), ("has_critical_ct_extension", "knows", "good")];

/// The list of timestamps in an answer of OCSP (RFC 6962, 3.3).
const TIMESTAMPS: &str = "1.3.6.1.4.1.11129.2.4.5";

fn is_answer(name: &str) -> bool {
    name.starts_with("ocsp_unittest/") && name.ends_with(".pem")
}

fn data(inputs: &Inputs) -> Result<Vec<(String, std::path::PathBuf)>> {
    files::below(&inputs.directory("boringssl")?.join("pki/testdata"))
}

/// The octets under a label, as digits.
fn block(text: &str, label: &str) -> Result<String> {
    let begin = format!("-----BEGIN {label}-----");
    let (_, own) = text.split_once(&begin).with_context(|| format!("no {label}"))?;
    files::base64(own.split("-----END").next().unwrap_or_default())
}

/// Each file: its response for its certificate, and its request, which is read and made again.
pub fn cases(inputs: &Inputs) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    let all: Vec<_> = data(inputs)?.into_iter().filter(|(name, _)| is_answer(name)).collect();
    ensure!(all.len() == ANSWERS.len(), "{} files of OCSP", all.len());
    for (name, path) in all {
        let name = Path::new(&name).file_stem().and_then(|own| own.to_str()).context("no name")?;
        let (_, status) = ANSWERS
            .iter()
            .find(|(own, _)| *own == name)
            .with_context(|| format!("nothing is known of {name}"))?;
        let text = std::fs::read_to_string(&path)?;
        let (certificate, issuer) = (block(&text, "CERTIFICATE")?, block(&text, "CA CERTIFICATE")?);
        let response = json!({ "op": "ocsp status", "response": block(&text, "OCSP RESPONSE")?, "certificate": certificate, "issuer": issuer, "now": NOW, "most age": WEEK });
        let id = format!("ocsp/{name}");
        let expected = status.map_or_else(no_result, |own| json!({ "status": own }));
        cases.push(Case { id: id.clone(), request: response.clone(), expected });
        for (_, more, status) in LENIENT.iter().filter(|(own, ..)| *own == name) {
            let mut request = response.clone();
            request[*more] = if *more == "knows" { json!([TIMESTAMPS]) } else { json!(true) };
            cases.push(Case { id: format!("{id}/{more}"), request, expected: json!({ "status": status }) });
        }
        // The request has the serial number of the certificate, which X.690 refuses in one of them.
        let request = block(&text, "OCSP REQUEST")?;
        let is_right = name != "good_response_invalid_serial";
        let read = json!({ "op": "ocsp read", "request": request });
        let expected = if is_right { json!({ "same": true, "signed": false }) } else { no_result() };
        cases.push(Case { id: format!("{id}/request"), request: read, expected });
        if is_right {
            let made = json!({ "op": "ocsp ask", "hash": "SHA-1", "certificates": [{ "certificate": certificate, "issuer": issuer }] });
            cases.push(Case {
                id: format!("{id}/made"),
                request: made,
                expected: json!({ "request": request }),
            });
        }
    }
    Ok(cases)
}

/// The other files among BoringSSL's data about certificates, which nobody here reads yet.
pub fn left_out(inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
    let why = |name: &str| {
        if !name.starts_with("ocsp_unittest/") {
            return Some(Cause::left_out(
                "the certificates of BoringSSL's other tests are not there yet",
                None,
            ));
        }
        let is_made_of = name.ends_with(".key") || name.ends_with(".go") || name.ends_with(".py");
        is_made_of
            .then(|| Cause::left_out("it is what the responses were made with", Some(conformance::NO_TEST)))
    };
    Ok(data(inputs)?
        .into_iter()
        .filter_map(|(name, _)| why(&name).map(|why| (format!("ocsp/{name}"), why)))
        .collect())
}

/// An element of DER around some octets, both as digits; none here is longer than 65,535.
fn element(tag: &str, inside: &str) -> String {
    let size = inside.len() / 2;
    let length = match size {
        0..128 => format!("{size:02x}"),
        128..256 => format!("81{size:02x}"),
        _ => format!("82{size:04x}"),
    };
    format!("{tag}{length}{inside}")
}

/// The nonce that RFC 9654, 2.1 prints as an extension: in a request around it.
pub fn nonce(parts: &Parts) -> Result<Vec<Asked>> {
    let figures = parts.figures("2.1");
    let (place, text) = figures.iter().find(|(_, text)| text.starts_with("30 2f")).context("no extension")?;
    let extension = digits(text);
    ensure!(extension.len() == 2 * 49, "an extension of {} digits", extension.len());
    // A certificate by SHA-1 and two digests of zeros, with the serial number 1.
    let zeros = element("04", &"00".repeat(20));
    let id = element("30", &format!("{}{zeros}{zeros}020101", element("30", "06052b0e03021a")));
    let list = element("30", &element("30", &id));
    let request =
        element("30", &element("30", &format!("{list}{}", element("a2", &element("30", &extension)))));
    let read = json!({ "op": "ocsp read", "request": request });
    let nonce = json!([{ "id": "1.3.6.1.5.5.7.48.1.2", "critical": false, "nonce": &extension[extension.len() - 64..] }]);
    Ok(vec![(place.to_string(), read, json!({ "same": true, "extensions": nonce }))])
}

/// The octets of a figure that is base64, with or without the lines of PEM around it.
fn written(text: &str) -> Result<String> {
    let own = text.replace("-----BEGIN CERTIFICATE-----", "").replace("-----END CERTIFICATE-----", "");
    files::base64(&own)
}

/// RFC 9919: the address of 6 with the request in it, the fields of 7.2 by the times above them, and the certificates, the request and the response of B.
pub fn lightweight(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    let only = |section: &str, starts: &str| -> Result<(String, String)> {
        let found = parts.of(section).find(|(_, _, text)| text.starts_with(starts));
        let (place, _, text) = found.with_context(|| format!("no `{starts}` in {section}"))?;
        Ok((place.clone(), text.clone()))
    };
    let (place, address) = only("6", "http://ocsp.example.com/")?;
    let address = address.replace(' ', "");
    let (url, encoded) = address.rsplit_once('/').context("no request in the address")?;
    let request = files::base64(&encoded.replace("%2F", "/").replace("%3D", "=").replace("%2B", "+"))?;
    let read = json!({ "op": "ocsp read", "request": request, "url": url });
    asked.push((place.clone(), read, json!({ "same": true, "address": address })));
    asked.push((
        place,
        json!({ "op": "ocsp read", "address": address, "url": url }),
        json!({ "request": request }),
    ));
    let (ca, _) = (written(&only("B.1", "-----BEGIN")?.1)?, ());
    let leaf = written(&only("B.2", "-----BEGIN")?.1)?;
    for (section, certificate) in [("B.1", &ca), ("B.2", &leaf)] {
        let read = json!({ "op": "ocsp status", "certificate": certificate, "issuer": ca, "now": TIME });
        asked.push((only(section, "-----BEGIN")?.0, read, json!({ "may ask": true })));
    }
    let (place, request) = only("B.4", "MGEw")?;
    let request = written(&request)?;
    let made = json!({ "op": "ocsp ask", "certificates": [{ "certificate": leaf, "issuer": ca }] });
    asked.push((place.clone(), made, json!({ "request": request })));
    let read = json!({ "op": "ocsp read", "request": request });
    asked.push((place, read, json!({ "same": true, "against the profile": [] })));
    let (place, response) = only("B.5", "MIID")?;
    let response = written(&response)?;
    let asks = |now: i64| json!({ "op": "ocsp status", "response": response, "certificate": leaf, "issuer": ca, "now": now, "lightweight": true });
    // Within the week in which the answer holds, a second before it and a second after it.
    for (now, expected) in [
        (TIME, json!({ "status": "good", "this": THIS, "next": THIS + 604_800 })),
        (THIS, json!({ "status": "good" })),
        (THIS - 1, no_result()),
        (THIS + 604_800, json!({ "status": "good" })),
        (THIS + 604_801, no_result()),
    ] {
        asked.push((place.clone(), asks(now), expected));
    }
    let (_, responder) = only("B.3", "-----BEGIN")?;
    let read = json!({ "op": "ocsp read", "response": response });
    asked.push((place, read, json!({ "same": true, "certificates": 1, "produced": THIS - 86_400 })));
    let (place, _) = only("B.3", "-----BEGIN")?;
    // The certificate of who has signed is the one of B.3.
    if !response.contains(&written(&responder)?) {
        bail!("{place}: the response has another certificate of its responder");
    }
    asked.push((place, asks(TIME), json!({ "status": "good" })));
    let (place, fields) = only("7.2", "Content-Type: application/ocsp-response")?;
    asked.push((
        place,
        json!({ "op": "ocsp dates", "times": [1_679_187_600, 1_679_274_000, 1_679_360_400] }),
        json!({ "dates": dates(&fields)? }),
    ));
    Ok(asked)
}

/// 12:37:47 of April 3, 2024, from when the answer of RFC 9919, B.5 holds.
const THIS: i64 = 1_712_147_867;

/// An hour later.
const TIME: i64 = THIS + 3600;

/// The dates of the three fields of RFC 9919, 7.2: `Last-Modified`, `Date` and `Expires`, in the order of their times.
fn dates(fields: &str) -> Result<Vec<String>> {
    ["Last-Modified: ", "Date: ", "Expires: "]
        .iter()
        .map(|name| {
            let (_, own) = fields.split_once(name).with_context(|| format!("no `{name}`"))?;
            let (date, _) = own.split_once(" GMT").context("no time of GMT")?;
            Ok(format!("{date} GMT"))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR12: the dates of the example are those of the fields, whatever stands between them.
    #[test]
    fn dates_of_the_fields() {
        let fields = "Date: Mon, 20 Mar 2023 01:00:00 GMT Last-Modified: Sun, 19 Mar 2023 01:00:00 GMT ETag: \"97\" Expires: Tue, 21 Mar 2023 01:00:00 GMT Cache-Control: max-age=1";
        let found = dates(fields).unwrap();
        assert_eq!(
            found,
            [
                "Sun, 19 Mar 2023 01:00:00 GMT",
                "Mon, 20 Mar 2023 01:00:00 GMT",
                "Tue, 21 Mar 2023 01:00:00 GMT"
            ]
        );
        assert!(dates("Date: Mon, 20 Mar 2023 01:00:00 GMT").is_err());
    }
}
