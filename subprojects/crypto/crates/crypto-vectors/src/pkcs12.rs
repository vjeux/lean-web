//! Files of PKCS #12 (spec 063 FR19): NIST's, one for each certificate of PKITS with its key, and those that Node's tests of TLS have.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs};
use serde_json::{Value, json};

use crate::files;
use crate::judge::no_result;
use crate::worked::{Asked, Parts};

/// "password", of all of NIST's files.
const PASSWORD: &str = "password";

/// What Node has of a key in PEM and of its certificate.
type Pair = Option<(&'static str, &'static str)>;

/// Node's files: the password, and the names of the key and of the certificate beside it, without a key none, and how many other certificates there are. The passwords stand in Node's `Makefile` and in its tests.
const NODE: [(&str, &str, Pair, usize); 11] = [
    ("agent1.pfx", "sample", Some(("agent1-key.pem", "agent1-cert.pem")), 1),
    ("agent1-fips.pfx", "password", Some(("agent1-key.pem", "agent1-cert.pem")), 1),
    ("agent6.pfx", "sample", Some(("agent6-key.pem", "agent6-cert.pem")), 2),
    ("agent10.pfx", "sample", Some(("agent10-key.pem", "agent10-cert.pem")), 2),
    ("cert-without-key.pfx", "test", None, 1),
    ("cert-without-key-fips.pfx", "password", None, 1),
    ("ec.pfx", "", Some(("ec-key.pem", "ec-cert.pem")), 0),
    ("ec-fips.pfx", "password", Some(("ec-key.pem", "ec-cert.pem")), 0),
    ("ec10.pfx", "sample", Some(("ec10-key.pem", "ec10-cert.pem")), 2),
    ("legacy.pfx", "legacy", Some(("", "")), 0),
    ("rsa_cert.pfx", "sample", Some(("rsa_private.pem", "rsa_cert.crt")), 0),
];

fn open(file: &str, password: &str) -> Value {
    json!({ "op": "pkcs12 open", "file": file, "password": password })
}

/// The octets of the first block of PEM in a file, and its label.
fn block(path: &Path) -> Result<(String, String)> {
    let text = std::fs::read_to_string(path)?;
    let (_, own) = text.split_once("-----BEGIN ").with_context(|| format!("no PEM in {}", path.display()))?;
    let (label, own) = own.split_once("-----").context("no end of the label")?;
    Ok((label.to_string(), files::base64(own.split("-----END").next().unwrap_or_default())?))
}

/// Each file with its password, and with another one.
pub fn cases(inputs: &Inputs) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    let both = |name: &str, file: &str, password: &str, expected: Value| {
        let wrong = open(file, &format!("{password}x"));
        [
            Case { id: format!("pkcs12/{name}"), request: open(file, password), expected },
            Case { id: format!("pkcs12/{name}/wrong"), request: wrong, expected: no_result() },
        ]
    };
    let data = inputs.directory("pkits")?.join("data");
    let all: BTreeMap<String, _> = files::below(&data.join("pkcs12"))?.into_iter().collect();
    ensure!(all.len() == 405, "{} files of PKCS #12", all.len());
    for (name, path) in &all {
        let name = name.strip_suffix(".p12").with_context(|| format!("{name} is no file of PKCS #12"))?;
        let certificate = files::hex(&data.join("certs").join(format!("{name}.crt")))?;
        cases.extend(both(
            name,
            &files::hex(path)?,
            PASSWORD,
            json!({ "certificate": certificate, "others": [], "code": true }),
        ));
    }
    let keys = inputs.directory("node")?.join("test/fixtures/keys");
    for (name, password, pair, others) in NODE {
        let file = files::hex(&keys.join(name))?;
        let mut expected = json!({ "code": true, "lists": 0, "unknown": [] });
        if let Some((key, certificate)) = pair.filter(|(key, _)| !key.is_empty()) {
            expected["certificate"] = json!(block(&keys.join(certificate))?.1);
            let (label, key) = block(&keys.join(key))?;
            // A key in its own format is compared by the certificate that goes with it.
            if label == "PRIVATE KEY" {
                expected["key"] = json!(key);
            }
        }
        cases.extend(both(&format!("node/{name}"), &file, password, expected));
        let count = json!({ "op": "pkcs12 open", "file": file, "password": password, "counts": true });
        let counts =
            json!({ "counts": [usize::from(pair.is_some()), usize::from(pair.is_some()) + others, others] });
        cases.push(Case { id: format!("pkcs12/node/{name}/counts"), request: count, expected: counts });
    }
    Ok(cases)
}

/// RFC 9879, A: six files with "1234" as the password, of which three are "Valid" and three "Invalid", and the two that are open to whoever doesn't ask for the code.
pub fn with_pbmac1(parts: &Parts) -> Result<Vec<Asked>> {
    let mut asked = Vec::new();
    for (section, is_valid) in
        [("A.1", true), ("A.2", true), ("A.3", true), ("A.4", false), ("A.5", false), ("A.6", false)]
    {
        let all: Vec<_> = parts.of(section).collect();
        let found = all.iter().find(|(_, _, text)| text.starts_with("MII"));
        let (place, _, text) = found.with_context(|| format!("no file in {section}"))?;
        let file = files::base64(text)?;
        let expected = if is_valid { json!({ "code": true, "counts": [1, 1, 0] }) } else { no_result() };
        asked.push((
            place.clone(),
            json!({ "op": "pkcs12 open", "file": file, "password": "1234", "counts": true }),
            expected,
        ));
        let open = json!({ "op": "pkcs12 open", "file": file, "password": "1234", "counts": true, "without code": true });
        asked.push((place.clone(), open, json!({ "counts": [1, 1, 0] })));
    }
    Ok(asked)
}
