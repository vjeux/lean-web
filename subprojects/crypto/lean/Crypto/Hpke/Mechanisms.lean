import Crypto.Hash.TurboShake
import Crypto.Kdf.Hkdf
import Crypto.Kem.Concrete

/-!
# What HPKE builds on: derivation with labels, and its mechanisms for key encapsulation

RFC 9180, 4, 4.1 and 7.1, with the functions for derivation in one step that its successor has (see draft-ietf-hpke-hpke, 4.2 and 4.4) and draft-ietf-hpke-pq names: SHAKE and TurboSHAKE, and ML-KEM by itself and with a curve.
-/

namespace Crypto.Hpke

/-! ## Derivation -/

/-- A function for deriving keys: HKDF, which extracts and then expands, or an extendable-output function that does it in one step (draft-ietf-hpke-pq, 5), with Nh. -/
inductive Kdf where
  | twoStages (hash : Hash)
  | oneStage (derive : (input : ByteArray) → (length : Nat) → ByteArray) (size : Nat)

/-- Nh: how many bytes an extracted key has, and the exporter's secret. -/
def Kdf.size : Kdf → Nat
  | .twoStages hash => hash.outputSize
  | .oneStage _ size => size

/-- A string with its length in two bytes before it; an error for a longer one (see draft-ietf-hpke-hpke, 3). -/
def lengthPrefixed (own : ByteArray) : Option ByteArray := if own.size < 2 ^ 16 then some (ofNatBE 2 own.size ++ own) else none

/-- The longest input of a hash function in bytes: below 2^61 for those on words of 32 bits and below 2^125 for the others (FIPS 180-4, 1). -/
def longestInput (hash : Hash) : Nat := if hash.blockSize = 64 then 2 ^ 61 - 1 else 2 ^ 125 - 1

/-- How long an input of LabeledExtract can be: what its label, the suite's and the first block of HMAC leave (RFC 9180, 7.2.1). -/
def longestExtracted (hash : Hash) (suiteSize : Nat) (label : String) : Nat := longestInput hash - hash.blockSize - 7 - suiteSize - label.utf8ByteSize

/-- How long the context of an exported secret can be, which also shares its input with a digest, two bytes of a length and one of a counter (RFC 9180, 7.2.1). -/
def longestExpanded (hash : Hash) (suiteSize : Nat) (label : String) : Nat := longestInput hash - hash.blockSize - hash.outputSize - 7 - suiteSize - label.utf8ByteSize - 2 - 1

/-- Whether an input isn't too long for LabeledExtract. In one step there is no such limit (see draft-ietf-hpke-hpke, 7.2.1). -/
def Kdf.takes (kdf : Kdf) (suiteSize : Nat) (label : String) (input : ByteArray) : Bool :=
  match kdf with
  | .twoStages hash => input.size ≤ longestExtracted hash suiteSize label
  | .oneStage .. => true

/-- Whether the function works in two steps. -/
def Kdf.isTwoStages : Kdf → Bool
  | .twoStages _ => true
  | .oneStage .. => false

/-- LabeledExtract (RFC 9180, 4). -/
def labeledExtract (hash : Hash) (suite salt : ByteArray) (label : String) (input : ByteArray) : ByteArray :=
  Hkdf.extract hash salt ("HPKE-v1".toUTF8 ++ suite ++ label.toUTF8 ++ input)

/-- LabeledExpand (RFC 9180, 4): an error for more than 255 digests, and for a length that two bytes can't say. -/
def labeledExpand (hash : Hash) (suite key : ByteArray) (label : String) (info : ByteArray) (length : Nat) : Option ByteArray :=
  if length < 2 ^ 16 then Hkdf.expand hash key (ofNatBE 2 length ++ "HPKE-v1".toUTF8 ++ suite ++ label.toUTF8 ++ info) length else none

/-- LabeledDerive, for a function of one step (see draft-ietf-hpke-hpke, 4.4). -/
def labeledDerive (derive : (input : ByteArray) → (length : Nat) → ByteArray) (suite input : ByteArray) (label : String) (context : ByteArray) (length : Nat) : Option ByteArray := do
  guard (length < 2 ^ 16)
  return derive (input ++ "HPKE-v1".toUTF8 ++ suite ++ (← lengthPrefixed label.toUTF8) ++ ofNatBE 2 length ++ context) length

/-- So many bytes from an input, a label and a context: in two steps with a label for each (RFC 9180, 4.1 and 7.1.3), or in one. -/
def Kdf.deriveLabeled (kdf : Kdf) (suite input : ByteArray) (extractLabel label : String) (context : ByteArray) (length : Nat) : Option ByteArray :=
  match kdf with
  | .twoStages hash => labeledExpand hash suite (labeledExtract hash suite .empty extractLabel input) label context length
  | .oneStage derive _ => labeledDerive derive suite input label context length

/-! ## Mechanisms -/

/-- A mechanism as HPKE takes it: with its number, and with the two functions that say who the sender is, where it has them (RFC 9180, 4). `deriveKeyPair` takes an input of any length here. -/
structure Mechanism extends Kem where
  id : Nat
  /-- SerializePrivateKey of what DeserializePrivateKey reads: a number modulo the order of its curve, and a private key of X25519 or X448 with the bits that these two set and clear (RFC 9180, 7.1.2, where both "MUST clamp"). The successor of the text
  leaves such keys as they are (see draft-ietf-hpke-hpke, 7.1.2), and no secret depends on it. -/
  serializePrivate : ByteArray → ByteArray := fun own => own
  /-- AuthEncap: the shared secret and the ciphertext, made with the sender's private key too. -/
  authEncaps : Option ((publicKey random senderKey : ByteArray) → Option (ByteArray × ByteArray)) := none
  /-- AuthDecap: the shared secret of a ciphertext that the holder of this public key has made. -/
  authDecaps : Option ((privateKey ciphertext senderKey : ByteArray) → Option ByteArray) := none

/-- suite_id of a mechanism: "KEM" and its number (RFC 9180, 4.1). -/
def suiteOfKem (id : Nat) : ByteArray := "KEM".toUTF8 ++ ofNatBE 2 id

/-- The number that a counter gives for a private key below n. The bits that n doesn't have are masked in the first byte, which is the text's `bitmask` (RFC 9180, 7.1.3). -/
def candidate (kdf : Kdf) (suite input : ByteArray) (n size counter : Nat) : Option ByteArray := do
  return ofNatBE size (toNatBE (← kdf.deriveLabeled suite input "dkp_prk" "candidate" (ofNatBE 1 counter) size) % 2 ^ (n.log2 + 1))

/-- DeriveKeyPair for the curves with a prime order: candidates by a counter until one is from 1 to n - 1 (RFC 9180, 7.1.3). -/
def candidates (kdf : Kdf) (suite input : ByteArray) (n size : Nat) : (left : Nat) → Option ByteArray
  | 0 => none
  | left + 1 => do
    let key ← candidate kdf suite input n size (255 - left)
    if 0 < toNatBE key ∧ toNatBE key < n then some key else candidates kdf suite input n size left

/-- DHKEM (RFC 9180, 4.1): the shared secret comes of the one that Diffie and Hellman have, of the ciphertext and of the public keys. `n` is the order for the curves whose numbers are tried, and without it the derived bytes are the
key. A secret that is all zeros is refused, as RFC 7748 allows and this text asks (7.1.4), and a point at infinity is none. -/
def dhkem (id : Nat) (G : NominalGroup) (kdf : Kdf) (n : Option Nat) (clamp : ByteArray → ByteArray := fun own => own) : Mechanism :=
  let suite := suiteOfKem id
  let agree := fun (privateKey publicKey : ByteArray) => do
    let secret := G.secretOf (← G.exp publicKey privateKey)
    guard !(X25519.isAllZero secret)
    return secret
  let finish := fun (secret context : ByteArray) => kdf.deriveLabeled suite secret "eae_prk" "shared_secret" context kdf.size
  let publicOf := fun (privateKey : ByteArray) => G.exp G.generator privateKey
  let isKey := fun (privateKey : ByteArray) => privateKey.size = G.scalarSize && n.all fun n => 0 < toNatBE privateKey && toNatBE privateKey < n
  let derive := fun (input : ByteArray) => do
    guard (kdf.takes suite.size "dkp_prk" input)
    let privateKey ← match n with
      | some n => candidates kdf suite input n G.scalarSize 256
      | none => kdf.deriveLabeled suite input "dkp_prk" "sk" .empty G.scalarSize
    return (privateKey, ← publicOf privateKey)
  { id
    serializePrivate := fun own => match n with | some n => ofNatBE G.scalarSize (toNatBE own % n) | none => clamp own
    seedSize := G.scalarSize
    publicSize := G.elementSize
    privateSize := G.scalarSize
    ciphertextSize := G.elementSize
    secretSize := kdf.size
    randomSize := G.scalarSize
    deriveKeyPair := derive
    publicOf := fun privateKey => if isKey privateKey then publicOf privateKey else none
    encaps := fun publicKey random => do
      let (ephemeral, ciphertext) ← derive random
      return (← finish (← agree ephemeral publicKey) (ciphertext ++ publicKey), ciphertext)
    decaps := fun privateKey ciphertext => do
      guard (isKey privateKey)
      finish (← agree privateKey ciphertext) (ciphertext ++ (← publicOf privateKey))
    authEncaps := some fun publicKey random senderKey => do
      guard (isKey senderKey)
      let (ephemeral, ciphertext) ← derive random
      return (← finish ((← agree ephemeral publicKey) ++ (← agree senderKey publicKey)) (ciphertext ++ publicKey ++ (← publicOf senderKey)), ciphertext)
    authDecaps := some fun privateKey ciphertext senderKey => do
      guard (isKey privateKey)
      finish ((← agree privateKey ciphertext) ++ (← agree privateKey senderKey)) (ciphertext ++ (← publicOf privateKey) ++ senderKey) }

/-- A mechanism that only takes a number in HPKE: its keys are derived with SHAKE256 from an input of any length (draft-ietf-hpke-pq, 3 and 4), and who the sender is it can't say (7.2). -/
def ofKem (id : Nat) (K : Kem) : Mechanism :=
  { K with
    id
    deriveKeyPair := fun input => do K.deriveKeyPair (← labeledDerive (fun input length => Sha3.shake256 input (8 * length)) (suiteOfKem id) input "DeriveKeyPair" .empty K.seedSize) }

/-- The functions for derivation by their numbers (RFC 9180, 7.2, table 3; draft-ietf-hpke-pq, 5, table 1). -/
def kdfs : List (Nat × Kdf) :=
  let shake := fun strength (input : ByteArray) (length : Nat) => Sha3.cshake strength (.ofBytes input) (8 * length) (.ofBytes .empty) (.ofBytes .empty)
  let turbo := fun strength (input : ByteArray) (length : Nat) => TurboShake.turbo strength input 0x1f length
  [(0x0001, .twoStages .sha256), (0x0002, .twoStages .sha384), (0x0003, .twoStages .sha512),
   (0x0010, .oneStage (shake .s128) 32), (0x0011, .oneStage (shake .s256) 64), (0x0012, .oneStage (turbo .s128) 32), (0x0013, .oneStage (turbo .s256) 64)]

/-- The mechanisms by their numbers (RFC 9180, 7.1, table 2; draft-ietf-hpke-pq, 8.1 and 8.2). -/
def mechanisms : List Mechanism := [
  dhkem 0x0010 .p256 (.twoStages .sha256) (some Curves.P256.n), dhkem 0x0011 .p384 (.twoStages .sha384) (some Curves.P384.n), dhkem 0x0012 .p521 (.twoStages .sha512) (some Curves.P521.n),
  dhkem 0x0020 .curve25519 (.twoStages .sha256) none (fun own => ofNatLE 32 (X25519.decodeScalar own)), dhkem 0x0021 .curve448 (.twoStages .sha512) none (fun own => ofNatLE 56 (X448.decodeScalar own)),
  ofKem 0x0040 (MlKem.kem MlKem.mlKem512), ofKem 0x0041 (MlKem.kem MlKem.mlKem768), ofKem 0x0042 (MlKem.kem MlKem.mlKem1024),
  ofKem 0x0050 Hybrid.mlKem768P256.kem, ofKem 0x0051 Hybrid.mlKem1024P384.kem, ofKem 0x647a Hybrid.mlKem768X25519.kem]

end Crypto.Hpke
