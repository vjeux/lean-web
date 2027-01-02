import Crypto.Basic.Bytes

/-!
# Key encapsulation

What a key encapsulation mechanism is (draft-irtf-cfrg-hybrid-kems, 4.1; RFC 9180, 4), and how a group for Diffie-Hellman becomes one (4.2 and 5.1.1 of that draft). Keys, ciphertexts and secrets are strings of bytes
of fixed lengths. What a text draws at random is an argument, as its appendix A has it for tests, so that nothing here draws a number (spec 063 FR14).
-/

namespace Crypto

/-- A key encapsulation mechanism. -/
structure Kem where
  /-- How many bytes the seed of a key pair has: Nseed. -/
  seedSize : Nat
  /-- The length of a public key: Nek, which HPKE calls Npk. -/
  publicSize : Nat
  /-- The length of a private key: Ndk, which HPKE calls Nsk. -/
  privateSize : Nat
  /-- The length of a ciphertext: Nct, which HPKE calls Nenc. -/
  ciphertextSize : Nat
  /-- The length of a shared secret: Nss, which HPKE calls Nsecret. -/
  secretSize : Nat
  /-- How many random bytes an encapsulation takes: Nrandom. -/
  randomSize : Nat
  /-- DeriveKeyPair: the private and the public key of a seed. With a seed that was drawn at random it's GenerateKeyPair. [draft-irtf-cfrg-hybrid-kems: 4.1/1, 2] -/
  deriveKeyPair : (seed : ByteArray) → Option (ByteArray × ByteArray)
  /-- The public key of a private one. -/
  publicOf : (privateKey : ByteArray) → Option ByteArray
  /-- Encaps with these random bytes, which is EncapsDerand: the shared secret and the ciphertext. `none` for a public key that is none. [draft-irtf-cfrg-hybrid-kems: 4.1/3; draft-irtf-cfrg-concrete-hybrid-kems: A/3] -/
  encaps : (publicKey random : ByteArray) → Option (ByteArray × ByteArray)
  /-- Decaps: the shared secret of a ciphertext. `none` where the mechanism refuses a ciphertext, or a key; one that rejects implicitly gives another secret instead. [draft-irtf-cfrg-hybrid-kems: 4.1/3] -/
  decaps : (privateKey ciphertext : ByteArray) → Option ByteArray

/-- A nominal group: a set with an element g and a map that takes an element as many times as a number says (draft-irtf-cfrg-hybrid-kems, 4.2). Elements and numbers are strings of bytes. -/
structure NominalGroup where
  /-- How many bytes a seed has for `randomScalar`: Nseed. -/
  seedSize : Nat
  /-- The length of a number: Nscalar. -/
  scalarSize : Nat
  /-- The length of an element: Nelem. -/
  elementSize : Nat
  /-- The length of a shared secret: Nss. -/
  secretSize : Nat
  /-- The element g. -/
  generator : ByteArray
  /-- Exp: an element taken so many times. `none` for a string that is no element, and where nothing comes out that is one. -/
  exp : (element scalar : ByteArray) → Option ByteArray
  /-- RandomScalar: a number that is not 0, from a seed. -/
  randomScalar : (seed : ByteArray) → Option ByteArray
  /-- ElementToSharedSecret. -/
  secretOf : (element : ByteArray) → ByteArray

/-- A nominal group as a mechanism by itself: a private key is a number, the public one and the ciphertext are elements, and the secret is the one that Diffie and Hellman have from two of them (draft-irtf-cfrg-hybrid-kems, 5.1.1:
what its three functions do for the group). -/
def NominalGroup.kem (G : NominalGroup) : Kem where
  seedSize := G.seedSize
  publicSize := G.elementSize
  privateSize := G.scalarSize
  ciphertextSize := G.elementSize
  secretSize := G.secretSize
  randomSize := G.seedSize
  deriveKeyPair seed := do
    -- [draft-irtf-cfrg-hybrid-kems: 5.1.1/4]
    let privateKey ← G.randomScalar seed
    -- [draft-irtf-cfrg-hybrid-kems: 5.1.1/4]
    return (privateKey, ← G.exp G.generator privateKey)
  publicOf privateKey := G.exp G.generator privateKey
  encaps publicKey random := do
    -- [draft-irtf-cfrg-hybrid-kems: 5.1.1/6]
    let ephemeral ← G.randomScalar random
    -- [draft-irtf-cfrg-hybrid-kems: 5.1.1/6]
    let ciphertext ← G.exp G.generator ephemeral
    -- [draft-irtf-cfrg-hybrid-kems: 5.1.1/6]
    return (G.secretOf (← G.exp publicKey ephemeral), ciphertext)
  -- [draft-irtf-cfrg-hybrid-kems: 5.1.1/7]
  decaps privateKey ciphertext := (G.exp ciphertext privateKey).map G.secretOf

end Crypto
