import Crypto.Test.Asn1Empty
import Crypto.Test.Curves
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
  ("curves_hold", Curves.curves_hold), ("edwards448_holds", Curves.edwards448_holds), ("openssl_agrees", Curves.openssl_agrees), ("oakley_groups", Curves.oakley_groups),
  ("openssl_identifiers", Curves.openssl_identifiers), ("slh_sizes", SlhDsa.slh_sizes), ("slh_round_trip", SlhDsa.slh_round_trip), ("slh_limits", SlhDsa.slh_limits)]

end Crypto.Test
