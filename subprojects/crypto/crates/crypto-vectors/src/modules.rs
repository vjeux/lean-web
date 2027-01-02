//! The modules of ASN.1 that the texts of cryptography print, and what they print of it beside what they say (spec 063 FR8 to FR13). The library has them as Lean that `asn1-gen` writes. Here the texts
//! are read once more, and their words are taken apart by a scanner that knows nothing of the library's grammar:
//!
//! - `read/<text>/<module>`: what the library has read of a module prints the module back, item for item;
//! - `rules/<text>/<module>`: the module breaks no rule of X.680 to X.683 beside all the others, so no name in it is without a definition;
//! - `pieces/<text>/<section>/<n>`: each assignment beside the words is one that a module has, or stands in a list here with why it isn't, and every object identifier leads to its numbers.

use std::collections::BTreeSet;
use std::path::PathBuf;

use anyhow::{Result, ensure};
use asn1_gen::lean::as_it_may_be_here;
use asn1_gen::modules::{Piece, Place, Printed};
use asn1_gen::tables::{Item, items_of};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::landing;

pub struct Modules;

/// Modules that others import and that are not here: with an identifier of theirs an import is about one version, and names that come from that have no definition here. Each with which version of
/// the module is here instead, or why none is.
const ELSEWHERE: [(&str, &str); 20] = [
    ("AuthenticationFramework", "the one of X.509 (10/2019); older texts import that of an older edition"),
    ("CertificateExtensions", "the same"),
    (
        "CryptographicMessageSyntax-2010",
        "CryptographicMessageSyntax-2009, that of RFC 5911; RFC 6268 has the other one",
    ),
    ("DirectoryAbstractService", "none: X.511, what a directory does"),
    ("InformationFramework", "the one of X.501 (10/2019); older texts import that of an older edition"),
    ("NIST-SHA2", "none: RFC 8017, B.1, prints the identifiers that it takes from there"),
    ("PKCS-15", "none: tokens"),
    ("PKCS-5", "PKCS5v2-1, that of RFC 8018"),
    ("PKCS-7", "CryptographicMessageSyntax2004, that of RFC 5652"),
    ("PKCS5v2-0", "PKCS5v2-1, that of RFC 8018"),
    ("PKIXCMP", "PKIXCMP-2009, that of RFC 5912"),
    ("PKIX1Explicit88", "that of RFC 5280, which has another identifier than that of RFC 3280"),
    ("PKIX1Implicit88", "the same"),
    ("PasswordPolicy", "none: passwords of a directory"),
    ("PkiPmiExternalDataTypes", "none: types of other standards, for the certificates of directories"),
    ("SchemaAdministration", "none: the schema of a directory"),
    ("SelectedAttributeTypes", "the one of X.520 (10/2019); older texts import that of an older edition"),
    ("ServiceAdministration", "none: the services of a directory"),
    ("UpperBounds", "the one of X.520 (10/2019); older texts import that of an older edition"),
    ("UsefulDefinitions", "the one of X.501 (10/2019); older texts import that of an older edition"),
];

/// The modules that break a rule as they are printed, each with the rule and why it is read all the same (docs/spec-issues/asn1-modules.md). A rule that is on the list and is kept is a fault, too.
const SLIPS: [(&str, &str, &str); 12] = [
    (
        "AttributeCertificateDefinitions",
        "25.6.1",
        "the parameters of `AlgorithmIdentifier` can be left out right before `...`",
    ),
    ("AuthenticationFramework", "25.6.1", "the same"),
    ("AuthenticationFramework", "X.683, 8.6", "a parameter of `FINGERPRINT` that nothing uses"),
    ("CertificateExtensions", "25.6.1", "the same with what qualifies a policy"),
    ("CryptographicMessageSyntax-2009", "13.20", "a name with its module that is imported once"),
    (
        "ETSI-CAdES-19122v121",
        "13.13",
        "`EXPORTS All`, where the sign for everything is `ALL`: it exports a type `All`, which it lacks",
    ),
    ("ETSI-CAdES-19122v121", "13.16", "RFC 6211's module has `id-aa-cmsAlgorithmProtect` for the identifier"),
    ("ETSI-CAdES-ExplicitSyntax97", "X.683, 9.6", "`AlgorithmIdentifier` without its parameters"),
    ("ExtendedSecurityServices-2006", "14.4", "the same as of PKIXAttributeCertificate"),
    (
        "PKIX1Explicit88",
        "31.2.5",
        "three types with tags of the universal class, which its notation of 1988 lacks",
    ),
    ("PKIXAttributeCertificate", "14.4", "only a comment says that UTF8String has to be defined"),
    ("SEC1-v1-9", "X.683, 9.6", "`AlgorithmIdentifier` without its parameters"),
];

/// The assignments that a section prints otherwise than each module that has the name, or that no module has, with why. One that stands here and is what a module has is a fault, too.
const OTHERWISE: [(&str, &str, &[&str], &str); 47] = [
    ("rfc2315", "§13", &["EncryptedData"], "RFC 5652 has attributes in it too"),
    (
        "rfc2315",
        "§14",
        &[
            "pkcs-7",
            "data",
            "signedData",
            "envelopedData",
            "signedAndEnvelopedData",
            "digestedData",
            "encryptedData",
        ],
        "RFC 5652 calls them id-data and so on",
    ),
    ("rfc2315", "§7", &["ContentInfo"], "RFC 5652 has it without OPTIONAL"),
    ("rfc2315", "§8", &["Data"], "nothing imports it"),
    ("rfc2315", "§9.4", &["DigestInfo"], "RFC 8017 calls the types of its components otherwise"),
    ("rfc2985", "§5.6.2", &["smimeCapabilities"], "the text leaves out the TRUE behind SINGLE VALUE"),
    ("rfc2985", "§6.1", &["pkcs9CaseIgnoreMatch"], "the module names its parts differently"),
    (
        "rfc3161",
        "§A",
        &["id-aa-timeStampToken"],
        "the module, which the text prints behind this annex, doesn't have it",
    ),
    ("rfc3279", "§2.2.1", &["sha-1WithRSAEncryption"], "the module calls it sha1WithRSAEncryption"),
    ("rfc3279", "§2.2.3", &["Ecdsa-Sig-Value"], "RFC 5912 calls it ECDSA-Sig-Value"),
    (
        "rfc3739",
        "§3.2.6",
        &["QCStatement", "SupportedStatements"],
        "the text has a shorter set, and `&Id` for `&id`",
    ),
    (
        "rfc4055",
        "§2.1",
        &["sha1Identifier", "sha224Identifier", "sha256Identifier", "sha384Identifier", "sha512Identifier"],
        "the text leaves out the names of components",
    ),
    (
        "rfc4055",
        "§2.2",
        &[
            "mgf1SHA1Identifier",
            "mgf1SHA224Identifier",
            "mgf1SHA256Identifier",
            "mgf1SHA384Identifier",
            "mgf1SHA512Identifier",
        ],
        "the text leaves out the names of components",
    ),
    (
        "rfc4055",
        "§3.1",
        &["rSASSA-PSS-Default-Identifier", "rSASSA-PSS-Default-Params"],
        "the text leaves out the names of components",
    ),
    (
        "rfc4055",
        "§4.1",
        &[
            "pSpecifiedEmptyIdentifier",
            "nullOctetString",
            "rSAES-OAEP-Default-Identifier",
            "rSAES-OAEP-Default-Params",
        ],
        "the text leaves out the names of components",
    ),
    (
        "rfc5208",
        "§5",
        &["PrivateKeyInfo", "Version", "PrivateKeyAlgorithmIdentifier"],
        "the text leaves out what the sets of the module say",
    ),
    (
        "rfc5208",
        "§6",
        &["EncryptionAlgorithmIdentifier"],
        "the text leaves out what the sets of the module say",
    ),
    (
        "rfc5280",
        "§4.1",
        &["Certificate", "TBSCertificate"],
        "the text calls the signature signatureValue, and writes the tags that the module has by default",
    ),
    ("rfc5280", "§4.2.1.4", &["Qualifier"], "the module names it in a comment"),
    ("rfc5280", "§4.2.1.6", &["GeneralName", "OtherName"], "the module calls the type AnotherName"),
    (
        "rfc5280",
        "§5.1",
        &["CertificateList", "TBSCertList"],
        "the text calls the signature signatureValue, and writes the tags that the module has by default",
    ),
    ("rfc5639", "§4.1", &["ellipticCurve"], "RFC 3279 calls another object identifier so"),
    ("rfc5652", "§6.2", &["RecipientInfo"], "a small letter in the name of a type, a slip of the text"),
    ("rfc5911", "§1.1", &["PublicKeyAlgorithms"], "it is an example, with the names of drafts"),
    ("rfc5912", "§1.1", &["PublicKeyAlgorithms"], "it is an example, with the names of drafts"),
    (
        "rfc6211",
        "§2",
        &["aa-cmsAlgorithmProtection", "id-aa-CMSAlgorithmProtection"],
        "the module calls the same identifier id-aa-cmsAlgorithmProtect",
    ),
    ("rfc6960", "§4.4.1", &["Nonce"], "RFC 9654 gives it a size"),
    ("rfc6960", "§4.4.6", &["ServiceLocator"], "the module does not let the locator be absent"),
    (
        "rfc6960",
        "§4.4.7.1",
        &["PreferredSignatureAlgorithm"],
        "the module calls the second component certIdentifier",
    ),
    ("rfc7292", "§C", &["Pkcs-12PbeParams"], "the module does not have it"),
    ("rfc8017", "§9.2", &["DigestInfo"], "the module calls the type of its first component DigestAlgorithm"),
    ("rfc8017", "§B.1", &["id-sha512-224", "id-sha512-256"], "the module imports them"),
    ("rfc8410", "§6", &["Certificate"], "it is quoted from RFC 5280, 4.1"),
    (
        "rfc9881",
        "§4",
        &["pk-ml-dsa-44", "pk-ml-dsa-65", "pk-ml-dsa-87"],
        "the text leaves out that there are no parameters, which it says in words",
    ),
    ("rfc9881", "§6", &["OneAsymmetricKey"], "it is RFC 5958's with a type written out"),
    ("rfc9909", "§5", &["SLH-DSA-PublicKey", "SLH-DSA-PrivateKey"], "RFC 9814 gives their sizes"),
    ("rfc9909", "§7", &["OneAsymmetricKey"], "it is RFC 5958's as RFC 8410 had it before its erratum"),
    ("rfc9935", "§6", &["OneAsymmetricKey"], "it is RFC 5958's with a type written out"),
    ("sec2", "§A.1", &["ECParameters"], "RFC 3279 has another type with this name"),
    ("sec2", "§A.2", &["ellipticCurve"], "RFC 3279 calls another object identifier so"),
    ("sec2", "§A.2.3", &["SECGCurveNames"], "SEC 1 leaves the set open"),
    ("sec2-1.0", "§A.1", &["ECParameters"], "RFC 3279 has another type with this name"),
    ("sec2-1.0", "§A.2", &["ellipticCurve"], "RFC 3279 calls another object identifier so"),
    ("sec2-1.0", "§A.2.3", &["SECGCurveNames"], "SEC 1 leaves the set open"),
    ("x509", "§6.2.1", &["SIGNATURE"], "the module has a letter less in the name of a component"),
    (
        "x509",
        "§6.2.1",
        &["SIGNED"],
        "the module writes out the components that the text takes from SIGNATURE",
    ),
    (
        "x509",
        "§7.2.1",
        &["TBSCertificate", "SubjectPublicKeyInfo"],
        "the module adds a constraint, and gives the type of a component a name",
    ),
];

/// The texts that print assignments and have no module: what they name anew is their own.
const ALONE: [&str; 9] =
    ["pkcs3", "rfc1320", "rfc1321", "rfc3713", "rfc5639", "rfc7468", "rfc7693", "sec2", "sec2-1.0"];

/// A piece with a brace too much at its end (docs/spec-issues/asn1-modules.md): it is read without that.
const TOO_MANY: (&str, &str, usize) = ("x509", "6.2.1", 2);

impl Suite for Modules {
    fn name(&self) -> &str {
        "modules"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.own().join("../../..");
        let directory = |name: &str| -> Result<PathBuf> { Ok(inputs.directory(name)?.to_path_buf()) };
        let place = Place { root: &root, directory: &directory };
        let pages = asn1_gen::pages(&place)?;
        let different = asn1_gen::sections_that_differ(&place, &pages)?;
        ensure!(
            different.is_empty(),
            "`COUNTED` of `asn1-gen` and spec-data/scope.txt differ in what counts: {different:?}"
        );
        let (modules, pieces) = asn1_gen::read_printed(&place, &pages)?;
        let mut cases = Vec::new();
        for own in &modules {
            cases.push(read(own)?);
            cases.push(rules(own));
        }
        for (number, own) in asn1_gen::modules::numbered(&pieces) {
            cases.push(piece(number, own));
        }
        Ok(cases)
    }

    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        landing::some(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if let Some(why) = answer.get("error") {
            return Verdict::fail(format!("it is not read: {}", why.as_str().unwrap_or_default()));
        }
        let wrong = match case.id.split('/').next() {
            Some("read") => wrong_items(&case.expected, answer),
            Some("rules") => wrong_rules(&case.expected, answer),
            _ => wrong_names(&case.expected, answer),
        };
        wrong.map_or(Verdict::pass(), Verdict::fail)
    }
}

/// The items of a module as the text has them, in the one of two ways of writing the same that the library prints: explicit tags and `EXPORTS ALL`, which are meant where nothing is said, are not said
/// (X.680, 13.2 and 13.13); the empty braces of a parameterized name in an import go without saying (X.683, 9.1); a size in front of `OF` and a single value behind `EXCEPT` need no parentheses
/// around them (X.680, 49.5 and 50.1); and two brackets side by side in the syntax of a class are two items (X.681, 10.5, note 2). Of the ITU's texts the library has no words, but the place where they stand.
fn read(own: &Printed) -> Result<Case> {
    let as_here = |item: &Item| as_it_may_be_here(&own.text, &own.section, item).written();
    let all: Vec<String> = items_of(&own.written)?.iter().flatten().map(as_here).collect();
    let all: Vec<&str> = all.iter().map(String::as_str).collect();
    let mut items: Vec<&str> = Vec::new();
    let mut is_import = false;
    // How many braces are open since `WITH SYNTAX`.
    let mut syntax: Option<usize> = None;
    let mut left_out: BTreeSet<usize> = BTreeSet::new();
    let mut i = 0;
    while let Some(first) = all.get(i) {
        let skipped = match &all[i..] {
            ["EXPLICIT", "TAGS", "::=", ..] => 2,
            ["EXPORTS", "ALL", ";", ..] => 3,
            ["{", "}", ..] if is_import => 2,
            _ => usize::from(left_out.contains(&i)),
        };
        if skipped > 0 {
            i += skipped;
            continue;
        }
        is_import = *first == "IMPORTS" || is_import && *first != ";";
        let (inner, behind): (usize, &[&str]) = match &all[i..] {
            ["SEQUENCE" | "SET", "(", "SIZE", "(", ..] => (i + 3, &[")", "OF"]),
            ["EXCEPT", "(", "{", ..] => (i + 2, &[")"]),
            _ => (i, &[]),
        };
        let end = closing(&all, inner);
        if !behind.is_empty() && all[end + 1..].starts_with(behind) {
            left_out.extend([i + 1, end + 1]);
        }
        syntax = match (syntax, *first) {
            (None, "SYNTAX") => Some(0),
            (Some(open), "{") => Some(open + 1),
            (Some(open), "}") => (open > 1).then(|| open - 1),
            (open, _) => open,
        };
        match *first {
            "[[" if syntax.is_some() => items.extend(["[", "["]),
            "]]" if syntax.is_some() => items.extend(["]", "]"]),
            other => items.push(other),
        }
        i += 1;
    }
    Ok(Case {
        id: format!("read/{}/{}", own.text, own.name),
        request: json!({ "op": "asn1 module", "text": own.text, "name": own.name }),
        expected: json!({ "items": items }),
    })
}

/// Where the parenthesis or the brace that begins at a place is closed.
fn closing(all: &[&str], from: usize) -> usize {
    let mut depth = 0_usize;
    for (i, own) in all.iter().enumerate().skip(from) {
        depth = match *own {
            "(" | "{" => depth + 1,
            ")" | "}" => depth.saturating_sub(1),
            _ => depth,
        };
        if depth == 0 {
            return i;
        }
    }
    all.len() - 1
}

fn rules(own: &Printed) -> Case {
    let slips: Vec<&str> =
        SLIPS.iter().filter(|(name, ..)| *name == own.name).map(|(_, rule, _)| *rule).collect();
    Case {
        id: format!("rules/{}/{}", own.text, own.name),
        request: json!({ "op": "asn1 module check", "text": own.text, "name": own.name }),
        expected: json!({ "rules": slips }),
    }
}

fn piece(number: usize, own: &Piece) -> Case {
    let place = format!("§{}", own.section);
    let known = OTHERWISE.iter().filter(|(text, section, ..)| *text == own.text && *section == place);
    let known: Vec<&str> = known.flat_map(|(_, _, names, _)| names.iter().copied()).collect();
    let is_too_long = (own.text.as_str(), own.section.as_str(), number + 1) == TOO_MANY;
    let written = if is_too_long { own.written.trim_end().trim_end_matches('}') } else { &own.written };
    Case {
        id: format!("pieces/{}/{}/{}", own.text, own.section.replace(' ', "_"), number + 1),
        request: json!({ "op": "asn1 piece", "text": own.text, "written": written }),
        expected: json!({ "otherwise": known, "is alone": ALONE.contains(&own.text.as_str()) }),
    }
}

/// The texts of a list in an answer.
fn texts<'a>(own: &'a Value, name: &str) -> Vec<&'a str> {
    own.get(name)
        .and_then(Value::as_array)
        .map_or(vec![], |all| all.iter().filter_map(Value::as_str).collect())
}

/// Where the items that come out first differ from those of the text.
fn wrong_items(expected: &Value, answer: &Value) -> Option<String> {
    let (theirs, ours) = (texts(expected, "items"), texts(answer, "items"));
    if theirs == ours && !theirs.is_empty() {
        return None;
    }
    let at = theirs.iter().zip(&ours).take_while(|(a, b)| a == b).count();
    let around = |own: &[&str]| own.iter().skip(at).take(6).copied().collect::<Vec<_>>().join(" ");
    Some(format!("it has `{}` where the text has `{}`", around(&ours), around(&theirs)))
}

/// The rules that a module breaks, without what comes from a module that nobody has, beside those that it is known to break.
fn wrong_rules(expected: &Value, answer: &Value) -> Option<String> {
    let faults = answer.get("wrong").and_then(Value::as_array)?;
    let is_missing = |rule: &str, what: &str| {
        rule == "13.10" && ELSEWHERE.iter().any(|(name, _)| what.contains(&format!("`{name}`")))
    };
    let mut found: BTreeSet<&str> = BTreeSet::new();
    let known: BTreeSet<&str> = texts(expected, "rules").into_iter().collect();
    let mut wrong: Vec<String> = Vec::new();
    for own in faults {
        let part = |name: &str| own.get(name).and_then(Value::as_str).unwrap_or_default();
        let (rule, what) = (part("rule"), part("what"));
        if known.contains(rule) {
            found.insert(rule);
        } else if !is_missing(rule, what) {
            wrong.push(format!("{rule}: {what}"));
        }
    }
    wrong.extend(known.difference(&found).map(|rule| format!("{rule} is on the list and is not broken")));
    (!wrong.is_empty()).then(|| wrong.join("; "))
}

/// The assignments that no module has as they are and that are not on the list, those on the list that a module has or that are not there, and the object identifiers without numbers.
fn wrong_names(expected: &Value, answer: &Value) -> Option<String> {
    let known = texts(expected, "otherwise");
    let is_alone = expected.get("is alone") == Some(&Value::Bool(true));
    let (other, new) = (texts(answer, "other"), texts(answer, "new"));
    let mut wrong: Vec<String> = Vec::new();
    let is_unknown = |own: &&&str| !known.contains(own);
    wrong.extend(other.iter().filter(is_unknown).map(|own| format!("{own}: a module has it otherwise")));
    wrong.extend(
        new.iter().filter(is_unknown).filter(|_| !is_alone).map(|own| format!("{own}: no module has it")),
    );
    wrong.extend(texts(answer, "unnumbered").iter().map(|own| format!("{own}: it leads to no numbers")));
    // A list is of a whole section, and this may be one piece of several.
    wrong.extend(
        texts(answer, "same")
            .iter()
            .filter(|own| known.contains(own))
            .map(|own| format!("{own} is on the list, and a module has it")),
    );
    (!wrong.is_empty()).then(|| wrong.join("; "))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn printed(written: &str) -> Printed {
        Printed {
            text: "rfc1".to_string(),
            section: "A".to_string(),
            name: "Lids".to_string(),
            is_old: false,
            written: written.to_string(),
            errata: vec![],
            is_beside_others: false,
        }
    }

    /// spec 063 FR8: two ways of writing the same are one here, and each of them has to be just that: a word, a sign or a pair of parentheses more or less is another module.
    #[test]
    fn what_means_the_same_is_the_same() -> Result<()> {
        let items = |written: &str| -> Result<String> {
            Ok(texts(&read(&printed(written))?.expected, "items").join(" "))
        };
        let long = "Lids DEFINITIONS EXPLICIT TAGS ::= BEGIN EXPORTS ALL; IMPORTS Lid {}, Jar FROM Jars { a(1) };\n -- a comment -- A ::= SEQUENCE (SIZE (1..3)) OF Lid { } B ::= Jar (ALL EXCEPT ({})) END";
        let short = "Lids DEFINITIONS ::= BEGIN IMPORTS Lid , Jar FROM Jars { a ( 1 ) } ; A ::= SEQUENCE SIZE ( 1 .. 3 ) OF Lid { } B ::= Jar ( ALL EXCEPT { } ) END";
        assert_eq!(items(long)?, short);
        assert_eq!(
            items("C ::= CLASS { &a } WITH SYNTAX { [A [&a]] } D ::= SEQUENCE { [[ a B ]] }")?,
            "C ::= CLASS { &a } WITH SYNTAX { [ A [ &a ] ] } D ::= SEQUENCE { [[ a B ]] }"
        );
        assert_eq!(
            items("A ::= B (SIZE (1)) C ::= SEQUENCE ((SIZE (1)) | X) OF D")?,
            "A ::= B ( SIZE ( 1 ) ) C ::= SEQUENCE ( ( SIZE ( 1 ) ) | X ) OF D"
        );
        Ok(())
    }

    /// spec 063 FR8: an answer passes only when nothing in it is wrong, and when all is there that the lists say.
    #[test]
    fn whatever_is_wrong_is_said() {
        let case = |id: &str, expected: Value| Case { id: id.to_string(), request: Value::Null, expected };
        let why = |case: &Case, answer: Value| Modules.judge(case, &answer).why;
        let items = case("read/a/b", json!({ "items": ["A", "::=", "NULL"] }));
        assert_eq!(why(&items, json!({ "items": ["A", "::=", "NULL"] })), "");
        assert!(why(&items, json!({ "items": ["A", "::="] })).starts_with("it has `` where"));
        assert!(!why(&items, json!({ "error": "no" })).is_empty());
        let rules = case("rules/a/b", json!({ "rules": ["25.6.1"] }));
        let fault = |rule: &str, what: &str| json!({ "rule": rule, "what": what });
        assert_eq!(
            why(
                &rules,
                json!({ "wrong": [fault("25.6.1", "x"), fault("13.10", "`PKCS-15` is no module that is here")] })
            ),
            ""
        );
        assert_eq!(
            why(
                &rules,
                json!({ "wrong": [fault("25.6.1", "x"), fault("13.10", "`Lids` is no module that is here")] })
            ),
            "13.10: `Lids` is no module that is here"
        );
        assert_eq!(why(&rules, json!({ "wrong": [] })), "25.6.1 is on the list and is not broken");
        let names = |known: &[&str], is_alone: bool| {
            case("pieces/a/1/1", json!({ "otherwise": known, "is alone": is_alone }))
        };
        let answer = |same: &str, other: &str, new: &str, unnumbered: &str| {
            let list = |own: &str| own.split_whitespace().map(str::to_string).collect::<Vec<_>>();
            json!({ "same": list(same), "other": list(other), "new": list(new), "unnumbered": list(unnumbered) })
        };
        assert_eq!(why(&names(&["b"], false), answer("a", "b", "", "")), "");
        assert_eq!(why(&names(&[], false), answer("a", "b", "", "")), "b: a module has it otherwise");
        assert_eq!(why(&names(&[], false), answer("a", "", "c", "")), "c: no module has it");
        assert_eq!(why(&names(&[], true), answer("a", "", "c", "")), "");
        assert_eq!(
            why(&names(&["a"], false), answer("a", "", "", "")),
            "a is on the list, and a module has it"
        );
        assert_eq!(why(&names(&[], true), answer("", "", "c", "c")), "c: it leads to no numbers");
    }
}
