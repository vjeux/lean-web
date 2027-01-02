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
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/13]
  | 0, _ => none
  | pieces + 1, at_ =>
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/12]
    let piece := seed.extract at_ (at_ + size)
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/12]
    let k := toNatBE piece
    -- [draft-irtf-cfrg-hybrid-kems: 4.2/12; draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/9, 13]
    if piece.size = size ∧ 0 < k ∧ k < n then some piece else firstScalar n size seed pieces (at_ + size)

namespace NominalGroup

/-- A curve over a prime field: elements are points without compression, and numbers have as many bytes as the field, the most significant first (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.1). A string that is no point of the
curve gives nothing, and neither does the point at infinity, as an element or as what comes out. -/
def ofCurve (c : Curve) (seedSize : Nat) : NominalGroup :=
  let size := c.fieldSize
  { seedSize
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/22, 24]
    scalarSize := size
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/22, 24]
    elementSize := 2 * size + 1
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/22, 24]
    secretSize := size
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/4, 6]
    generator := (Point.base c).encode false
    exp := fun element scalar => do
      guard (element.size = 2 * size + 1 && scalar.size = size)
      let p : Point c ← Point.decode element
      -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/5, 8; B/16]
      let q := p.mul (toNatBE scalar)
      -- [draft-irtf-cfrg-hybrid-kems: 4.2/11]
      guard (q != .infinity)
      -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/4]
      return q.encode false
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/12]
    randomScalar := fun seed => firstScalar c.n size seed (seed.size / size) 0
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/10]
    secretOf := fun element => element.extract 1 (size + 1) }

/-- P-256, whose seeds have room for four numbers, and P-384 with room for one (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.1). [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/22] -/
def p256 : NominalGroup := ofCurve P256 128
@[inherit_doc p256] def p384 : NominalGroup := ofCurve P384 48 -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/24]

/-- P-521, which the draft doesn't have: HPKE's private keys on it have 66 bytes (RFC 9180, 7.1). -/
def p521 : NominalGroup := ofCurve P521 66

/-- Curve25519: every string of 32 bytes is an element, a number and a seed, and the secret is the element (draft-irtf-cfrg-concrete-hybrid-kems, 3.1.2). -/
def curve25519 : NominalGroup where
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/7]
  seedSize := 32
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/7]
  scalarSize := 32
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/7]
  elementSize := 32
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/7]
  secretSize := 32
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/1]
  generator := X25519.basePoint
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/3]
  exp element scalar := X25519.derive scalar element
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/4; B/15]
  randomScalar seed := if seed.size = 32 then some seed else none
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.2/5]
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
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/8, 10]
  { seedSize := 64
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/8, 10]
    publicSize := 384 * P.k + 32
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/8, 10; B/14]
    privateSize := 64
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/8, 10]
    ciphertextSize := P.ciphertextSize
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/8, 10]
    secretSize := 32
    -- [draft-irtf-cfrg-concrete-hybrid-kems: A/5]
    randomSize := 32
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/3; B/14]
    deriveKeyPair := fun seed => (expand seed).map fun (publicKey, _) => (seed, publicKey)
    publicOf := fun seed => (expand seed).map (·.1)
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/5; A/5]
    encaps := MlKem.encaps P
    -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.2.1/6]
    decaps := fun seed ciphertext => do MlKem.decaps P (← expand seed).2 ciphertext }

namespace Hybrid

/-- A mechanism of the framework CG with SHAKE256 and SHA3-256 (draft-irtf-cfrg-concrete-hybrid-kems, 3.3.1, 3.4.1 and 4). -/
def concrete (P : MlKem.Params) (group : NominalGroup) (label : ByteArray) : Hybrid where
  pq := MlKem.kem P
  traditional := group.kem
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.3.1/2; 4.1/5; 4.2/6; 4.3/5]
  prg seed size := Sha3.shake256 seed (8 * size)
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.4.1/2; 4.1/6; 4.2/7; 4.3/6]
  kdf input := Sha3.digest 32 input
  label
  isUniversal := false
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 4.1/9; 4.2/10; 4.3/9]
  seedSize := 32
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.4.1/2; 4.1/9; 4.2/10; 4.3/9]
  secretSize := 32

/-- MLKEM768-P256 (draft-irtf-cfrg-concrete-hybrid-kems, 4.1). The examples of an older version of draft-ietf-hpke-pq, which BoringSSL has as its vectors, give the curve 96 random bytes in
place of 128. Its key is another one only where three numbers in a row are refused. [draft-irtf-cfrg-concrete-hybrid-kems: 4/2; 4.1/1, 3, 4, 7] -/
def mlKem768P256 (seedOfCurve : Nat := 128) : Hybrid := concrete MlKem.mlKem768 (.ofCurve P256 seedOfCurve) "MLKEM768-P256".toUTF8

/-- MLKEM768-X25519, which others call X-Wing: its label is a drawing of six characters (draft-irtf-cfrg-concrete-hybrid-kems, 4.2). [draft-irtf-cfrg-concrete-hybrid-kems: 4/3; 4.2/1, 4, 5, 8] -/
def mlKem768X25519 : Hybrid := concrete MlKem.mlKem768 .curve25519 (ofNatBE 6 0x5c2e2f2f5e5c)

/-- MLKEM1024-P384 (draft-irtf-cfrg-concrete-hybrid-kems, 4.3). [draft-irtf-cfrg-concrete-hybrid-kems: 4/5; 4.3/1, 3, 4, 7] -/
def mlKem1024P384 : Hybrid := concrete MlKem.mlKem1024 .p384 "MLKEM1024-P384".toUTF8

/-- The registry of hybrid mechanisms by their labels (draft-irtf-cfrg-concrete-hybrid-kems, 6). -/
def named : List (String × Hybrid) := [("MLKEM768-P256", mlKem768P256), ("MLKEM768-X25519", mlKem768X25519), ("MLKEM1024-P384", mlKem1024P384)]

end Hybrid

end Crypto
