import Crypto.Curve.Encoding
import Crypto.Curve.Nist
import Crypto.Curve.X25519
import Crypto.Curve.X448
import Crypto.Kem.Hybrid
import Crypto.Lattice.MlKem

/-!
# The groups and mechanisms by name

draft-irtf-cfrg-concrete-hybrid-kems: three curves as nominal groups, ML-KEM as a mechanism whose private key is its seed, and the three hybrids that Web Crypto names. P-521 and curve448 are here too, for HPKE has them (RFC 9180, 7.1).
-/

namespace Crypto

open Curves

/-- The first number from 1 to n - 1 among the pieces of a seed, each of `size` bytes, or `none` after the last whole one (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.1: RandomScalar). -/
def firstScalar (n size : Nat) (seed : ByteArray) : (pieces at_ : Nat) → Option ByteArray
  | 0, _ => none
  | pieces + 1, at_ =>
    let piece := seed.extract at_ (at_ + size)
    let k := toNatBE piece
    if piece.size = size ∧ 0 < k ∧ k < n then some piece else firstScalar n size seed pieces (at_ + size)

namespace NominalGroup

/-- A curve over a prime field: elements are points without compression, and numbers have as many bytes as the field, the most significant first (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.1). A string that is no point of the
curve gives nothing, and neither does the point at infinity, as an element or as what comes out. -/
def ofCurve (c : Curve) (seedSize : Nat) : NominalGroup :=
  let size := c.fieldSize
  { seedSize
    scalarSize := size
    elementSize := 2 * size + 1
    secretSize := size
    generator := (Point.base c).encode false
    exp := fun element scalar => do
      guard (element.size = 2 * size + 1 && scalar.size = size)
      let p : Point c ← Point.decode element
      let q := p.mul (toNatBE scalar)
      guard (q != .infinity)
      return q.encode false
    randomScalar := fun seed => firstScalar c.n size seed (seed.size / size) 0
    secretOf := fun element => element.extract 1 (size + 1) }

/-- P-256, whose seeds have room for four numbers, and P-384 with room for one (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.1). -/
def p256 : NominalGroup := ofCurve P256 128
@[inherit_doc p256] def p384 : NominalGroup := ofCurve P384 48

/-- P-521, which the draft doesn't have: HPKE's private keys on it have 66 bytes (RFC 9180, 7.1). -/
def p521 : NominalGroup := ofCurve P521 66

/-- Curve25519: every string of 32 bytes is an element, a number and a seed, and the secret is the element (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.2). -/
def curve25519 : NominalGroup where
  seedSize := 32
  scalarSize := 32
  elementSize := 32
  secretSize := 32
  generator := X25519.basePoint
  exp element scalar := X25519.derive scalar element
  randomScalar seed := if seed.size = 32 then some seed else none
  secretOf element := element

/-- Curve448 in the same way, for HPKE (RFC 9180, 4.1 and 7.1). -/
def curve448 : NominalGroup where
  seedSize := 56
  scalarSize := 56
  elementSize := 56
  secretSize := 56
  generator := X448.basePoint
  exp element scalar := X448.derive scalar element
  randomScalar seed := if seed.size = 56 then some seed else none
  secretOf element := element

end NominalGroup

/-- ML-KEM as a mechanism: its private key is the seed of 64 bytes, d and z one behind the other, from which the long key is made each time (draft-irtf-cfrg-concrete-hybrid-kems, 3.2.1; draft-ietf-hpke-pq, 3: expandDecapsKey). -/
def MlKem.kem (P : MlKem.Params) : Kem :=
  let expand := fun (seed : ByteArray) => if seed.size = 64 then MlKem.keyGen P (seed.extract 0 32) (seed.extract 32 64) else none
  { seedSize := 64
    publicSize := 384 * P.k + 32
    privateSize := 64
    ciphertextSize := P.ciphertextSize
    secretSize := 32
    randomSize := 32
    deriveKeyPair := fun seed => (expand seed).map fun (publicKey, _) => (seed, publicKey)
    publicOf := fun seed => (expand seed).map (·.1)
    encaps := MlKem.encaps P
    decaps := fun seed ciphertext => do MlKem.decaps P (← expand seed).2 ciphertext }

namespace Hybrid

/-- A mechanism of the framework CG with SHAKE256 and SHA3-256 (draft-irtf-cfrg-concrete-hybrid-kems, 3.3.1, 3.4.1 and 4). -/
def concrete (P : MlKem.Params) (group : NominalGroup) (label : ByteArray) : Hybrid where
  pq := MlKem.kem P
  traditional := group.kem
  prg seed size := Sha3.shake256 seed (8 * size)
  kdf input := Sha3.digest 32 input
  label
  isUniversal := false
  seedSize := 32
  secretSize := 32

/-- MLKEM768-P256 (draft-irtf-cfrg-concrete-hybrid-kems, 4.1). The examples of an older version of draft-ietf-hpke-pq, which BoringSSL has as its vectors, give the curve 96 random bytes in
place of 128. Its key is another one only where three numbers in a row are refused. -/
def mlKem768P256 (seedOfCurve : Nat := 128) : Hybrid := concrete MlKem.mlKem768 (.ofCurve P256 seedOfCurve) "MLKEM768-P256".toUTF8

/-- MLKEM768-X25519, which others call X-Wing: its label is a drawing of six characters (draft-irtf-cfrg-concrete-hybrid-kems, 4.2). -/
def mlKem768X25519 : Hybrid := concrete MlKem.mlKem768 .curve25519 (ofNatBE 6 0x5c2e2f2f5e5c)

/-- MLKEM1024-P384 (draft-irtf-cfrg-concrete-hybrid-kems, 4.3). -/
def mlKem1024P384 : Hybrid := concrete MlKem.mlKem1024 .p384 "MLKEM1024-P384".toUTF8

/-- The registry of hybrid mechanisms by their labels (draft-irtf-cfrg-concrete-hybrid-kems, 6). -/
def named : List (String × Hybrid) := [("MLKEM768-P256", mlKem768P256), ("MLKEM768-X25519", mlKem768X25519), ("MLKEM1024-P384", mlKem1024P384)]

end Hybrid

end Crypto
