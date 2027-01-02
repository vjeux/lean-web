//! Tests of the library that take Lean's interpreter too long while it builds: `Crypto.Test.Held` has them by name, and the compiled program says whether each holds (spec 003 FR2; spec 004 FR10).

use anyhow::Result;
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

/// spec 063 FR8: which types of ASN.1 have a value; spec 063 FR19: the parameters of curves, other shapes of them, and key pairs; spec 063 FR13 and FR7: HPKE and hybrid key encapsulation there and back, and what they refuse; spec 063 FR7: signatures of SLH-DSA; spec 063 FR19: DSA; spec 063 FR4, FR10, FR11 and FR12:
/// certificates, paths and lists, those of the texts and some that are made for one rule each; spec 063 FR9 and FR19: keys in their formats, agreement, and encryption with passwords.
const HELD: &[&str] = &[
    "empty_types_have_no_value",
    "tables_of_every_field",
    "empty_tables_have_no_value",
    "curves_hold",
    "edwards448_holds",
    "openssl_agrees",
    "openssl_agrees_on_binary_ones",
    "openssl_agrees_on_long_ones",
    "oakley_groups",
    "openssl_identifiers",
    "slh_sizes",
    "slh_round_trip",
    "slh_limits",
    "certificate_paths_cases",
    "certificate_names_and_policies_cases",
    "certificate_extensions_cases",
    "certificate_departures_cases",
    "key_uses_cases",
    "server_names_cases",
    "revocation_cases",
    "path_search_cases",
    "self_signed_ca",
    "end_entity",
    "dsa_end_entity",
    "revocation_list",
    "ed25519_key",
    "x25519_certificate",
    "smtp_utf8_mailbox",
    "key_cases",
    "dsa_1024_examples",
    "dsa_2048_examples",
    "private_key_info_cases",
    "ec_private_key_cases",
    "curves_written_out",
    "groups_cases",
    "password_cases",
    "rsa_private_key_cases",
    "web_key_numbers",
    "cose_key_cases",
    "hybrid_keys_cases",
    "curve_signature_cases",
    "named_groups",
    "pkcs3_keys",
    "ephemeral_pairs",
    "points_are_a_group",
    "curves_are_valid",
    "other_curves_are_valid",
    "each_parameter_is_checked",
    "weak_curves_are_refused",
    "seeds_fit",
    "base_points_of_seeds",
    "other_shapes_hold",
    "multiples_agree",
    "maps_of_rfc7748",
    "key_pairs",
    "primes_of_old_editions",
    "agreement_parameters",
    "algorithms_are_signed",
    "revocation_in_messages",
    "advanced_attributes",
    "three_judgments",
    "timestamp_proofs",
    "timestamp_authority",
    "timestamp_clients",
    "timestamp_messages",
    "timestamp_windows",
    "cms_signing_certificates",
    "cms_named_certificates",
    "pkcs12_keys",
    "pkcs12_files",
    "pkcs12_rules",
    "status_responses_cases",
    "ocsp_responders",
    "ocsp_messages",
    "ocsp_http",
    "cms_signatures",
    "cms_countersignatures",
    "cms_messages",
    "cms_wraps",
    "cms_ciphers",
    "cms_readers",
    "cms_writers",
    "cms_identifiers",
    "cms_empty_sets",
    "cms_aes_envelopes",
    "cms_pss_signatures",
    "every_mechanism_gives_back",
    "p521_gives_back",
    "every_pair_gives_back",
    "every_change_is_refused",
    "hybrid_frameworks",
    "wrong_keys_and_ciphertexts",
];

pub struct Held;

impl Suite for Held {
    fn name(&self) -> &str {
        "held"
    }

    /// Each test, and whether these are all that the program has.
    fn cases(&self, _: &Inputs) -> Result<Vec<Case>> {
        let of = |name: &&str| Case {
            id: name.to_string(),
            request: json!({ "op": "held", "name": name }),
            expected: json!({ "holds": true }),
        };
        let all =
            Case { id: "all".into(), request: json!({ "op": "held" }), expected: json!({ "names": HELD }) };
        Ok(HELD.iter().map(of).chain([all]).collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match *answer == case.expected {
            true => Verdict::pass(),
            false if answer.get("holds").is_some() => Verdict::fail("it does not hold"),
            false => Verdict::fail("the program has other tests than these"),
        }
    }
}
