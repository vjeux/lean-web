//! C2SP's x509-limbo: certificates with the anchors and the others that are there, and whether there is a path.

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST};
use serde_json::{Value, json};

use crate::files::{self, Sorted, Use};
use crate::json::{list, text};
use crate::judge::no_result;

/// The purposes by the names of the cases (RFC 5280, 4.2.1.12).
const PURPOSES: &[(&str, &str)] = &[
    ("anyExtendedKeyUsage", "2.5.29.37.0"),
    ("serverAuth", "1.3.6.1.5.5.7.3.1"),
    ("clientAuth", "1.3.6.1.5.5.7.3.2"),
    ("codeSigning", "1.3.6.1.5.5.7.3.3"),
    ("emailProtection", "1.3.6.1.5.5.7.3.4"),
    ("timeStamping", "1.3.6.1.5.5.7.3.8"),
    ("OCSPSigning", "1.3.6.1.5.5.7.3.9"),
];

/// The seconds from 1970 on of a time as RFC 3339 writes it, in UTC.
fn seconds(written: &str) -> Result<i64> {
    let digits: Vec<i64> =
        written.split(|c: char| !c.is_ascii_digit()).filter_map(|part| part.parse().ok()).collect();
    let [year, month, day, hour, minute, second, ..] = digits[..] else { bail!("a time: {written}") };
    ensure!(written.ends_with('Z') || written.ends_with("+00:00"), "a time that is not in UTC: {written}");
    // The days from the beginning of March of the year 0 on, so that a leap day is the last of a year.
    let (year, month) = if month < 3 { (year - 1, month + 9) } else { (year, month - 3) };
    let days = 365 * year + year / 4 - year / 100 + year / 400 + (153 * month + 2) / 5 + day - 1;
    Ok(86400 * (days - 719_468) + 3600 * hour + 60 * minute + second)
}

/// The octets of an address, as hexadecimal digits.
fn address(written: &str) -> Result<String> {
    let octets = match written.parse::<std::net::IpAddr>()? {
        std::net::IpAddr::V4(own) => own.octets().to_vec(),
        std::net::IpAddr::V6(own) => own.octets().to_vec(),
    };
    Ok(octets.iter().map(|b| format!("{b:02x}")).collect())
}

fn purpose(name: &str) -> Result<&'static str> {
    let found = PURPOSES.iter().find(|(own, _)| *own == name);
    found.map(|(_, id)| *id).with_context(|| format!("a purpose {name}"))
}

fn certificates(case: &Value, name: &str) -> Result<Vec<String>> {
    list(case, name)?.iter().map(|own| files::pem(own.as_str().context("no text")?)).collect()
}

/// The groups of cases that ask for what RFC 5280 demands of whoever makes a certificate, and those that are about browsers, of which Firefox's rules are the stricter ones (spec 063 FR16). The cases of `webpki` are for both: they
/// follow the CA/Browser Forum, whose rules stand on RFC 5280. What the others ask for is a path that is valid.
const STRICT: [&str; 3] = ["rfc5280", "rfc9881", "webpki"];
const BROWSERS: [&str; 2] = ["bettertls", "webpki"];

/// The names of registries in the Public Suffix List (its part between the two lines with ICANN) that end a name, itself left out: right below them anybody can have a name. Rules with a wildcard or an exception are none of these cases.
fn registries(list: &str, name: &str) -> Vec<String> {
    let icann = list.split("===BEGIN ICANN DOMAINS===").nth(1).unwrap_or_default();
    let rules = icann.split("===END ICANN DOMAINS===").next().unwrap_or_default().lines();
    let own = rules.filter(|rule| !rule.starts_with("//") && !rule.is_empty());
    own.filter(|rule| name.ends_with(&format!(".{rule}"))).map(str::to_string).collect()
}

fn request(case: &Value, suffixes: &str) -> Result<Value> {
    let group = text(case, "id")?.split("::").next().unwrap_or_default();
    let mut request = json!({
        "op": "certificate path",
        "certificate": files::pem(text(case, "peer_certificate")?)?,
        "anchors": certificates(case, "trusted_certs")?,
        "others": certificates(case, "untrusted_intermediates")?,
        "strict": STRICT.contains(&group),
        "pairs": 1 << 20,
        "anchor": true,
        "now": seconds(case["validation_time"].as_str().unwrap_or("2026-12-22T00:00:00Z"))?,
    });
    if group == "webpki" {
        // The Forum wants the purpose in every server's certificate, which RFC 5280 leaves to the application (4.2.1.12).
        request["needs the purpose"] = json!(true);
    }
    if BROWSERS.contains(&group) {
        request["browser"] = json!("firefox");
    }
    let name = &case["expected_peer_name"];
    match name["kind"].as_str() {
        None => {}
        Some("DNS") => {
            request["name"] = name["value"].clone();
            if group == "webpki" {
                request["registries"] = json!(registries(suffixes, text(name, "value")?));
            }
        }
        Some("IP") => request["address"] = json!(address(text(name, "value")?)?),
        Some(other) => bail!("a name of the kind {other}"),
    }
    // Who connects to a server wants a certificate for one, also where a case says nothing of it.
    let of_kind = if case["validation_kind"] == "SERVER" { "serverAuth" } else { "clientAuth" };
    match &list(case, "extended_key_usage")?[..] {
        [] => request["purpose"] = json!(purpose(of_kind)?),
        [one] => {
            request["purpose"] = json!(purpose(one.as_str().context("no text")?)?);
        }
        more => bail!("{} purposes", more.len()),
    }
    // The depth is that of the certificates between the anchor and the last one that are not self-issued.
    if let Some(depth) = case["max_chain_depth"].as_u64() {
        request["between"] = json!(depth);
    }
    if !list(case, "crls")?.is_empty() {
        request["lists"] = json!(certificates(case, "crls")?);
    }
    Ok(request)
}

fn sorted(inputs: &Inputs) -> Result<Sorted<()>> {
    files::sort(inputs.directory("x509-limbo")?, |name| match name {
        "limbo.json" => Some(Use::Read(())),
        "limbo-schema.json" => Some(Use::LeftOut("it says what the other file can have", Some(NO_TEST))),
        "LICENSE" => Some(Use::LeftOut("it is the license", Some(NO_TEST))),
        _ => None,
    })
}

/// The cases, each with its name behind `limbo/`.
pub fn cases(inputs: &Inputs) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    let suffixes =
        std::fs::read_to_string(inputs.directory("public-suffix-list")?.join("public_suffix_list.dat"))?;
    for found in sorted(inputs)?.read {
        let whole: Value = serde_json::from_str(&std::fs::read_to_string(&found.path)?)?;
        let read = |case: &Value| -> Result<Case> {
            let id = format!("limbo/{}", text(case, "id")?.replace("::", "/"));
            let expected = match text(case, "expected_result")? {
                "SUCCESS" => json!({ "path": true }),
                "FAILURE" => no_result(),
                other => bail!("{id}: a result {other}"),
            };
            Ok(Case { request: request(case, &suffixes).with_context(|| id.clone())?, id, expected })
        };
        for case in processors::in_parallel(list(&whole, "testcases")?, read) {
            cases.push(case?);
        }
    }
    Ok(cases)
}

/// The files that have no cases, each with why.
pub fn left_out(inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
    Ok(sorted(inputs)?.left_out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR16: a registry's names end the name that is wanted, and none of the list's second part counts.
    #[test]
    fn registries_end_a_name() {
        let list = "// ===BEGIN ICANN DOMAINS===\n// uk\nuk\nco.uk\ncom\n// ===END ICANN DOMAINS===\nexample.co.uk\n";
        assert_eq!(registries(list, "foo.example.co.uk"), ["uk", "co.uk"]);
        assert!(registries(list, "com").is_empty());
    }

    /// spec 063 FR6: times and addresses of the cases as the library takes them.
    #[test]
    fn times_and_addresses_are_read() {
        assert_eq!(seconds("1970-01-01T00:00:00Z").unwrap(), 0);
        assert_eq!(seconds("2000-02-29T12:00:01+00:00").unwrap(), 951_825_601);
        assert_eq!(seconds("2100-03-01T00:00:00Z").unwrap(), 4_107_542_400);
        assert!(seconds("2000-02-29T12:00:01+01:00").is_err());
        assert_eq!(address("192.0.2.1").unwrap(), "c0000201");
        assert_eq!(address("2001:db8::1").unwrap(), "20010db8000000000000000000000001");
    }
}
