import Crypto.Test.Asn1Empty
import Crypto.Test.Certificates
import Crypto.Test.Advanced
import Crypto.Test.Cms
import Crypto.Test.Curves
import Crypto.Test.Examples.Certificates
import Crypto.Test.Examples.Dsa
import Crypto.Test.Groups
import Crypto.Test.Hpke
import Crypto.Test.Jose
import Crypto.Test.Keys
import Crypto.Test.Ocsp
import Crypto.Test.Parameters
import Crypto.Test.Pkcs12
import Crypto.Test.Tsp
import Crypto.Test.SlhDsa

/-!
# What the compiled program says of the library

Tests that take Lean's interpreter from five seconds to two minutes, for which everybody would wait who builds the library. `lean-web-crypto` says of each whether it holds, and the suite `crypto/held` asks for all of
them by these names.
-/

namespace Crypto.Test

/-- The tests by name. -/
def held : List (String × (Unit → Bool)) := [
  ("empty_types_have_no_value", Asn1.empty_types_have_no_value), ("tables_of_every_field", Asn1.tables_of_every_field), ("empty_tables_have_no_value", Asn1.empty_tables_have_no_value),
  ("curves_hold", Curves.curves_hold), ("edwards448_holds", Curves.edwards448_holds), ("openssl_agrees", Curves.openssl_agrees), ("openssl_agrees_on_binary_ones", Curves.openssl_agrees_on_binary_ones), ("openssl_agrees_on_long_ones", Curves.openssl_agrees_on_long_ones), ("oakley_groups", Curves.oakley_groups),
  ("openssl_identifiers", Curves.openssl_identifiers), ("slh_sizes", SlhDsa.slh_sizes), ("slh_round_trip", SlhDsa.slh_round_trip), ("slh_limits", SlhDsa.slh_limits),
  ("certificate_paths_cases", Certificates.certificate_paths_cases), ("certificate_names_and_policies_cases", Certificates.certificate_names_and_policies_cases), ("certificate_extensions_cases", Certificates.certificate_extensions_cases), ("certificate_departures_cases", Certificates.certificate_departures_cases), ("key_uses_cases", Certificates.key_uses_cases),
  ("server_names_cases", Certificates.server_names_cases), ("revocation_cases", Certificates.revocation_cases), ("path_search_cases", Certificates.path_search_cases),
  ("self_signed_ca", Examples.Certificates.self_signed_ca), ("end_entity", Examples.Certificates.end_entity), ("dsa_end_entity", Examples.Certificates.dsa_end_entity),
  ("revocation_list", Examples.Certificates.revocation_list), ("ed25519_key", Examples.Certificates.ed25519_key), ("x25519_certificate", Examples.Certificates.x25519_certificate),
  ("smtp_utf8_mailbox", Examples.Certificates.smtp_utf8_mailbox), ("key_cases", Certificates.key_cases), ("dsa_1024_examples", Examples.Dsa.dsa_1024_examples),
  ("dsa_2048_examples", Examples.Dsa.dsa_2048_examples), ("private_key_info_cases", Keys.private_key_info_cases), ("ec_private_key_cases", Keys.ec_private_key_cases), ("curves_written_out", Keys.curves_written_out),
  ("groups_cases", Keys.groups_cases), ("password_cases", Keys.password_cases), ("rsa_private_key_cases", Keys.rsa_private_key_cases),
  ("web_key_numbers", Jose.web_key_numbers), ("cose_key_cases", Jose.cose_key_cases), ("hybrid_keys_cases", Jose.hybrid_keys_cases), ("curve_signature_cases", Jose.curve_signature_cases),
  ("named_groups", Groups.named_groups), ("pkcs3_keys", Groups.pkcs3_keys), ("ephemeral_pairs", Groups.ephemeral_pairs),
  ("points_are_a_group", Parameters.points_are_a_group), ("curves_are_valid", Parameters.curves_are_valid), ("other_curves_are_valid", Parameters.other_curves_are_valid), ("each_parameter_is_checked", Parameters.each_parameter_is_checked), ("weak_curves_are_refused", Parameters.weak_curves_are_refused), ("seeds_fit", Parameters.seeds_fit),
  ("base_points_of_seeds", Parameters.base_points_of_seeds), ("other_shapes_hold", Parameters.other_shapes_hold), ("multiples_agree", Parameters.multiples_agree), ("maps_of_rfc7748", Parameters.maps_of_rfc7748),
  ("key_pairs", Parameters.key_pairs), ("primes_of_old_editions", Parameters.primes_of_old_editions), ("agreement_parameters", Parameters.agreement_parameters),
  ("algorithms_are_signed", Advanced.protection_cases), ("revocation_in_messages", Advanced.revocation_information_cases), ("advanced_attributes", Advanced.attribute_cases), ("three_judgments", Advanced.judgment_cases),
  ("timestamp_proofs", Tsp.proof_cases), ("timestamp_authority", Tsp.authority_cases), ("timestamp_clients", Tsp.client_cases), ("timestamp_messages", Tsp.message_cases), ("timestamp_windows", Tsp.window_cases), ("cms_signing_certificates", Tsp.signer_cases), ("cms_named_certificates", Tsp.named_certificate_cases), ("pkcs12_keys", Pkcs12.derivation_cases), ("pkcs12_files", Pkcs12.file_cases), ("pkcs12_rules", Pkcs12.file_rule_cases), ("status_responses_cases", Ocsp.client_cases), ("ocsp_responders", Ocsp.responder_cases), ("ocsp_messages", Ocsp.message_cases), ("ocsp_http", Ocsp.http_cases), ("cms_signatures", Cms.signature_cases), ("cms_countersignatures", Cms.countersignature_cases), ("cms_messages", Cms.message_cases), ("cms_wraps", Cms.wrap_cases), ("cms_ciphers", Cms.cipher_cases), ("cms_readers", Cms.reader_cases), ("cms_writers", Cms.writer_cases), ("cms_identifiers", Cms.identifier_cases), ("cms_empty_sets", Cms.empty_set_cases), ("cms_aes_envelopes", Cms.aes_cases), ("cms_pss_signatures", Cms.pss_cases), ("every_mechanism_gives_back", Hpke.every_mechanism_gives_back), ("p521_gives_back", Hpke.p521_gives_back), ("every_pair_gives_back", Hpke.every_pair_gives_back), ("every_change_is_refused", Hpke.every_change_is_refused), ("hybrid_frameworks", Hpke.hybrid_frameworks), ("wrong_keys_and_ciphertexts", Hpke.wrong_keys_and_ciphertexts)]

end Crypto.Test
