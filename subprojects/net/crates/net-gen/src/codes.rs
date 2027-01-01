//! Codes that stand in tables, in lists and in sentences, and not in an enumeration of TLS's language.

use anyhow::{Context as _, Result, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

/// A code of a type: where it stands, its name and its number.
pub struct Said {
    pub section: String,
    pub of: &'static str,
    pub name: String,
    pub value: u64,
    /// What the text says of it.
    pub comments: Vec<String>,
}

/// What a text says of the names of a type.
pub struct Note {
    pub of: &'static str,
    pub text: String,
}

/// The numbers that sentences give, by the text and the section: the type, the name, and the sentence with a hole for the number.
const SENTENCES: [(&str, &str, &str, &str, &str); 15] = [
    (
        "rfc5077",
        "7",
        "ExtensionType",
        "SessionTicket",
        "IANA has assigned a TLS extension number of {n} to the SessionTicket TLS extension from the TLS registry of ExtensionType values",
    ),
    (
        "rfc5077",
        "7",
        "HandshakeType",
        "session_ticket",
        "IANA has assigned a TLS HandshakeType number {n} to the NewSessionTicket handshake type",
    ),
    (
        "rfc5746",
        "6",
        "ExtensionType",
        "renegotiation_info",
        "IANA has added the extension code point 65281 ({n}), which has been used for prototype implementations, for the \
         \"renegotiation_info\" extension to the TLS ExtensionType values registry.",
    ),
    (
        "rfc6962",
        "6",
        "ExtensionType",
        "signed_certificate_timestamp",
        "IANA has allocated an RFC 5246 ExtensionType value ({n}) for the SCT TLS extension.",
    ),
    (
        "rfc7627",
        "5.1",
        "ExtensionType",
        "extended_master_secret",
        "This document defines a new TLS extension, \"extended_master_secret\" (with extension type {n})",
    ),
    (
        "rfc7366",
        "5",
        "ExtensionType",
        "encrypt_then_mac",
        "IANA has added the extension code point 22 ({n}) for the encrypt_then_mac extension",
    ),
    (
        "rfc8449",
        "7",
        "ExtensionType",
        "record_size_limit",
        "The \"record_size_limit\" extension has been assigned a code point of {n}.",
    ),
    (
        "rfc8879",
        "3",
        "ExtensionType",
        "compress_certificate",
        "This document defines a new extension type (compress_certificate({n}))",
    ),
    (
        "rfc8879",
        "7.2",
        "HandshakeType",
        "compressed_certificate",
        "IANA has created an entry, compressed_certificate({n}), in the \"TLS Handshake Type\" registry",
    ),
    (
        "rfc8422",
        "9",
        "HashAlgorithm",
        "Intrinsic",
        "IANA has assigned one value from the \"TLS HashAlgorithm\" registry for Intrinsic ({n})",
    ),
    (
        "rfc9147",
        "14",
        "ContentType",
        "ack",
        "IANA has allocated the content type value {n} in the \"TLS ContentType\" registry for the ACK message",
    ),
    (
        "rfc9147",
        "14",
        "AlertDescription",
        "too_many_cids_requested",
        "IANA has allocated value {n} for the \"too_many_cids_requested\" alert in the \"TLS Alerts\" registry.",
    ),
    (
        "rfc9849",
        "11.2",
        "AlertDescription",
        "ech_required",
        "IANA has created an entry, ech_required ({n}) in the existing \"TLS Alerts\" registry",
    ),
    (
        "rfc10024",
        "7.4",
        "NamedGroup",
        "X25519Kyber768Draft00",
        "were added to the \"TLS Supported Groups\" registry as X25519Kyber768Draft00 ({n})",
    ),
    (
        "rfc10024",
        "7.4",
        "NamedGroup",
        "SecP256r1Kyber768Draft00",
        "SecP256r1Kyber768Draft00 ({n}). This document obsoletes these entries.",
    ),
];

/// `{0x13,0x01}`: the two bytes of a cipher suite as a number.
fn pair(text: &str) -> Result<u64> {
    let inside = text.trim().strip_prefix('{').and_then(|text| text.strip_suffix('}'));
    let (first, second) =
        inside.and_then(|text| text.split_once(',')).with_context(|| format!("`{text}` are no two bytes"))?;
    let (first, second) = (number(first)?, number(second)?);
    ensure!(first < 256 && second < 256, "`{text}` are no bytes");
    Ok(256 * first + second)
}

/// What a text says of codes besides its enumerations.
#[derive(Default)]
pub struct Codes {
    pub all: Vec<Said>,
    pub notes: Vec<Note>,
}

impl Codes {
    pub fn read(name: &str, text: &mut Reading) -> Result<Codes> {
        let mut found = Codes::default();
        match name {
            "rfc9846" => found.suites_of_tls13(text)?,
            "rfc8422" => found.suites_in_groups(text)?,
            "rfc7905" => found.suites_in_lines(text)?,
            "rfc7714" => {
                let lines = text.paragraph("§14.2", "SRTP_AEAD_AES_128_GCM    =")?.lines;
                found.pairs("14.2", "SRTPProtectionProfile", &lines)?;
            }
            "rfc10024" => found.groups_with_their_registrations(text)?,
            "tls-mldsa" => found.schemes_of_ml_dsa(text)?,
            _ => {}
        }
        for (_, section, of, code, sentence) in SENTENCES.iter().filter(|(of, ..)| *of == name) {
            let [value] = text.numbers::<1>(&format!("§{section}"), sentence)?;
            found.add(section, of, code, value);
        }
        if name == "rfc5746" {
            let suite = "TLS_EMPTY_RENEGOTIATION_INFO_SCSV";
            let sentence = format!("IANA has added TLS cipher suite number {{n}},{{n}} with name {suite}");
            let [first, second] = text.numbers::<2>("§6", &sentence)?;
            found.add("6", "CipherSuite", suite, 256 * first + second);
        }
        Ok(found)
    }

    fn add(&mut self, section: &str, of: &'static str, name: &str, value: u64) {
        let name = name.trim().into();
        self.all.push(Said { section: section.into(), of, name, value, comments: vec![] });
    }

    /// `SRTP_AEAD_AES_128_GCM    = {0x00, 0x07}`
    fn pairs(&mut self, section: &str, of: &'static str, lines: &[String]) -> Result<()> {
        for line in lines {
            let (name, value) = line.split_once('=').with_context(|| format!("`{line}` has no value"))?;
            self.add(section, of, name, pair(value)?);
        }
        Ok(())
    }

    /// The suites of TLS 1.3, and how their names are made.
    fn suites_of_tls13(&mut self, text: &mut Reading) -> Result<()> {
        let parts = text.boxed("§B.4", &["Component", "Contents"])?;
        let parts: Vec<String> = parts.rows.iter().map(|row| format!("{}: {}", row[0], row[1])).collect();
        let note = format!("How a suite of TLS 1.3 is called, TLS_AEAD_HASH = VALUE. {}.", parts.join(". "));
        self.notes.push(Note { of: "CipherSuite", text: note });
        for row in &text.boxed("§B.4", &["Description", "Value"])?.rows {
            self.add("B.4", "CipherSuite", &row[0], pair(&row[1])?);
        }
        Ok(())
    }

    /// The suites of one key exchange stand together, in the order of their numbers.
    fn suites_in_groups(&mut self, text: &mut Reading) -> Result<()> {
        let table = text.lined("§6", &["CipherSuite", "Identifier"])?;
        let mut exchanges = Vec::new();
        for group in table.groups() {
            let of =
                |row: &Vec<String>| row[0].split_once("_WITH_").map(|(exchange, _)| exchange.to_string());
            let exchange = group.first().and_then(of).context("a group without a key exchange")?;
            let is_one = group.iter().all(|row| of(row).as_ref() == Some(&exchange));
            ensure!(is_one, "a suite with another key exchange");
            let is_sorted = group.is_sorted_by_key(|row| pair(&row[1]).unwrap_or(u64::MAX));
            ensure!(is_sorted, "the numbers are in another order");
            ensure!(!exchanges.contains(&exchange), "{exchange} has two groups");
            exchanges.push(exchange);
            for row in group {
                self.add("6", "CipherSuite", &row[0], pair(&row[1])?);
            }
        }
        Ok(())
    }

    /// The suites are defined in lines, and what is registered are the same lines.
    fn suites_in_lines(&mut self, text: &mut Reading) -> Result<()> {
        let mut lists = Vec::new();
        for section in ["2", "3"] {
            let mut list = Vec::new();
            for beginning in ["TLS_ECDHE_RSA", "TLS_PSK"] {
                list.extend(text.paragraph(&format!("§{section}"), beginning)?.lines);
            }
            self.pairs(section, "CipherSuite", &list)?;
            lists.push(list);
        }
        ensure!(lists[0] == lists[1], "what is registered is another list than what is defined");
        Ok(())
    }

    /// Each group has a section with what is registered of it.
    fn groups_with_their_registrations(&mut self, text: &mut Reading) -> Result<()> {
        for section in ["7.1", "7.2", "7.3"] {
            let paragraph = text.paragraph(&format!("§{section}"), "Value:")?;
            let line =
                |line: &String| line.split_once(':').map(|(key, own)| (key.trim().into(), own.trim().into()));
            let lines: Option<Vec<(String, String)>> = paragraph.lines.iter().map(line).collect();
            let lines = lines.context("a line without a key")?;
            let keys: Vec<&str> = lines.iter().map(|(key, _)| key.as_str()).collect();
            let expected = ["Value", "Description", "DTLS-OK", "Recommended", "Reference", "Comment"];
            ensure!(keys == expected, "§{section} says {keys:?}");
            ensure!(lines[4].1 == "RFC 10024", "§{section} refers to {}", lines[4].1);
            // `4588 (0x11EC)`
            let value =
                lines[0].1.split_once(" (").and_then(|(own, hex)| Some((own, hex.strip_suffix(')')?)));
            let (own, hex) = value.with_context(|| format!("`{}` is no code", lines[0].1))?;
            let value = number(own)?;
            ensure!(value == number(hex)?, "{own} is not {hex}");
            self.add(section, "NamedGroup", &lines[1].1, value);
            let said = [&lines[2], &lines[3]].map(|(key, own)| format!("{key}: {own}"));
            let comments = said.into_iter().chain([lines[5].1.clone()]).collect();
            self.all.last_mut().context("no code")?.comments = comments;
        }
        Ok(())
    }

    /// `mldsa44(0x0904)`, with the parameter set and the algorithm of keys and signatures, and the same codes as they are registered.
    fn schemes_of_ml_dsa(&mut self, text: &mut Reading) -> Result<()> {
        let head = ["SignatureScheme", "FIPS 204", "Signature AlgorithmIdentifier"];
        for row in &text.boxed("§3", &head)?.rows {
            let parts = row[0].split_once('(').and_then(|(own, code)| Some((own, code.strip_suffix(')')?)));
            let (own, code) = parts.with_context(|| format!("`{}` is no code", row[0]))?;
            self.add("3", "SignatureScheme", own, number(code)?);
            self.all.last_mut().context("no code")?.comments = row[1..].to_vec();
        }
        let defined: Vec<(String, u64)> = self.all.iter().map(|own| (own.name.clone(), own.value)).collect();
        let registered = text.boxed("§5", &["Value", "Description", "Recommended", "Reference"])?;
        for (row, (name, value)) in registered.rows.iter().zip(&defined) {
            let is_it = row[1] == *name && number(&row[0])? == *value && row[2..] == ["N", "This document."];
            ensure!(is_it, "{row:?} is registered, and {name} is defined");
            self.add("5", "SignatureScheme", name, *value);
        }
        ensure!(registered.rows.len() == defined.len(), "{} are registered", registered.rows.len());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR10: the two bytes of a cipher suite are one number, the first one before the second.
    #[test]
    fn pairs_of_bytes_are_numbers() {
        for (text, expected) in
            [("{0x13,0x01}", 0x1301), ("{ 0xC0, 0x06 }", 0xc006), (" {0xCC, 0xA8}", 0xcca8)]
        {
            assert_eq!(pair(text).unwrap(), expected);
        }
        for text in ["0x13,0x01", "{0x13}", "{0x100,0x01}", "{0x13,VALUE}"] {
            assert!(pair(text).is_err(), "{text}");
        }
    }
}
