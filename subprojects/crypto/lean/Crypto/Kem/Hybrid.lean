import Crypto.Basic.Lemmas
import Crypto.Kem.Basic

/-!
# Two mechanisms for key encapsulation as one

draft-irtf-cfrg-hybrid-kems, 5: a mechanism that holds against quantum computers and a traditional one, whose secrets are hashed into one. The draft has four frameworks. The traditional part is a mechanism or a nominal group,
which `NominalGroup.kem` makes one of; and the hash takes in all public values, or leaves out those of the first part, whose ciphertext then has to be hard to replace (C2PRI).
-/

namespace Crypto

/-- What a hybrid mechanism is made of (draft-irtf-cfrg-hybrid-kems, 5). -/
structure Hybrid where
  /-- The mechanism that holds against quantum computers: KEM_PQ. -/
  pq : Kem
  /-- The traditional one, KEM_T, or the group Group_T as one. -/
  traditional : Kem
  /-- PRG: so many bytes from a seed. -/
  prg : (seed : ByteArray) → (size : Nat) → ByteArray
  /-- KDF, whose output has `secretSize` bytes. -/
  kdf : ByteArray → ByteArray
  /-- What tells this combination from every other one. -/
  label : ByteArray
  /-- Whether the hash takes in the ciphertext and the public key of the first part too: the frameworks UG and UK; and CG and CK without it (table 1). -/
  isUniversal : Bool
  /-- Nseed, by default the recommended one. -/
  seedSize : Nat := max pq.seedSize traditional.seedSize
  /-- Nss, by default the recommended one. -/
  secretSize : Nat := min pq.secretSize traditional.secretSize

/-- The keys of both parts, which a seed gives; or those that were made apart and are kept together, where nobody can make them from one seed (draft-irtf-cfrg-hybrid-kems, 5.2). -/
structure Hybrid.Keys where
  (publicPq publicT privatePq privateT : ByteArray)
deriving DecidableEq

namespace Hybrid

/-- expandDecapsKeyG and expandDecapsKeyK: one seed gives a longer one, whose two pieces are the seeds of the parts (draft-irtf-cfrg-hybrid-kems, 5.1.1 and 5.1.2). -/
def expand (H : Hybrid) (seed : ByteArray) : Option Keys := do
  let (one, two) := (H.pq.seedSize, H.traditional.seedSize)
  let full := H.prg seed (one + two)
  let (privatePq, publicPq) ← H.pq.deriveKeyPair (full.extract 0 one)
  let (privateT, publicT) ← H.traditional.deriveKeyPair (full.extract one (one + two))
  return { publicPq, publicT, privatePq, privateT }

/-- UniversalCombiner and C2PRICombiner (draft-irtf-cfrg-hybrid-kems, 5.1.3). -/
def combine (H : Hybrid) (secretPq secretT ciphertextPq ciphertextT publicPq publicT : ByteArray) : ByteArray :=
  H.kdf (if H.isUniversal then secretPq ++ secretT ++ ciphertextPq ++ ciphertextT ++ publicPq ++ publicT ++ H.label
    else secretPq ++ secretT ++ ciphertextT ++ publicT ++ H.label)

/-- The shared secret of a ciphertext by the keys of both parts. -/
def decapsWith (H : Hybrid) (own : Keys) (ciphertext : ByteArray) : Option ByteArray := do
  let size := H.pq.ciphertextSize
  guard (ciphertext.size = size + H.traditional.ciphertextSize)
  let (ciphertextPq, ciphertextT) := (ciphertext.extract 0 size, ciphertext.extract size ciphertext.size)
  let secretPq ← H.pq.decaps own.privatePq ciphertextPq
  let secretT ← H.traditional.decaps own.privateT ciphertextT
  return H.combine secretPq secretT ciphertextPq ciphertextT own.publicPq own.publicT

/-- The hybrid mechanism: its private key is the seed, and its public key and its ciphertext are those of the two parts, one behind the other (draft-irtf-cfrg-hybrid-kems, 5.3 to 5.6). The first random bytes of an encapsulation
are for the first part, and the rest for the second (A). -/
def kem (H : Hybrid) : Kem :=
  let size := H.pq.publicSize
  let publicOf := fun (seed : ByteArray) => if seed.size = H.seedSize then (H.expand seed).map fun own => own.publicPq ++ own.publicT else none
  { seedSize := H.seedSize
    publicSize := size + H.traditional.publicSize
    privateSize := H.seedSize
    ciphertextSize := H.pq.ciphertextSize + H.traditional.ciphertextSize
    secretSize := H.secretSize
    randomSize := H.pq.randomSize + H.traditional.randomSize
    deriveKeyPair := fun seed => (publicOf seed).map (seed, ·)
    publicOf
    encaps := fun publicKey random => do
      guard (publicKey.size = size + H.traditional.publicSize && random.size = H.pq.randomSize + H.traditional.randomSize)
      let (publicPq, publicT) := (publicKey.extract 0 size, publicKey.extract size publicKey.size)
      let (secretPq, ciphertextPq) ← H.pq.encaps publicPq (random.extract 0 H.pq.randomSize)
      let (secretT, ciphertextT) ← H.traditional.encaps publicT (random.extract H.pq.randomSize random.size)
      return (H.combine secretPq secretT ciphertextPq ciphertextT publicPq publicT, ciphertextPq ++ ciphertextT)
    decaps := fun seed ciphertext => if seed.size = H.seedSize then do H.decapsWith (← H.expand seed) ciphertext else none }

/-- spec 063 FR7, FR5: both sides have the same secret. Where each part gives back the secret that it has encapsulated, the two ciphertexts one behind the other give the secret that the sender makes of both. -/
theorem decapsWith_append {H : Hybrid} {own : Keys} {secretPq secretT ciphertextPq ciphertextT : ByteArray} (sizePq : ciphertextPq.size = H.pq.ciphertextSize)
    (sizeT : ciphertextT.size = H.traditional.ciphertextSize) (pq : H.pq.decaps own.privatePq ciphertextPq = some secretPq)
    (traditional : H.traditional.decaps own.privateT ciphertextT = some secretT) :
    H.decapsWith own (ciphertextPq ++ ciphertextT) = some (H.combine secretPq secretT ciphertextPq ciphertextT own.publicPq own.publicT) := by
  have size : (ciphertextPq ++ ciphertextT).size = H.pq.ciphertextSize + H.traditional.ciphertextSize := by rw [ByteArray.size_append, sizePq, sizeT]
  have one : (ciphertextPq ++ ciphertextT).extract 0 H.pq.ciphertextSize = ciphertextPq := ByteArray.extract_append_eq_left sizePq.symm
  have two : (ciphertextPq ++ ciphertextT).extract H.pq.ciphertextSize (H.pq.ciphertextSize + H.traditional.ciphertextSize) = ciphertextT :=
    ByteArray.extract_append_eq_right sizePq.symm (by rw [sizePq, sizeT])
  simp only [decapsWith, size, one, two, pq, traditional, guard, ite_true]
  rfl

end Hybrid

end Crypto
