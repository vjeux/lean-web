import Crypto.Basic.Bytes

/-! # Octets of the examples, as numbers -/

namespace Crypto.Test.Examples

open Crypto

/-- `size` octets from numbers of 32 octets, the last of which has the rest. -/
def octets (size : Nat) (rows : List Nat) : ByteArray :=
  (rows.zipIdx.foldl (fun all (row, i) => all ++ ofNatBE (min 32 (size - 32 * i)) row) .empty)

end Crypto.Test.Examples
