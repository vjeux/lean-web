import Crypto.HashBased.SlhDsa

/-!
# Examples of SLH-DSA

The numbers of FIPS 205's tables, one key and whole signatures with the quickest parameter sets, and the checks of keys, contexts and signatures on both sides of
their limits. All but the first take whole signatures, so the compiled program says whether they hold (`Crypto.Test.Held`).
-/

namespace Crypto.Test.SlhDsa

open Crypto Crypto.SlhDsa

/-- spec 063 FR7: the lengths of public keys and signatures are those of Table 2, and a private key is twice as long as a public one (Figures 15 and 16). -/
def slh_sizes (_ : Unit) : Bool :=
  sets.map (fun (_, P, _) => (2 * P.n, P.signatureSize)) ==
    [(32, 7856), (32, 7856), (32, 17088), (32, 17088), (48, 16224), (48, 16224), (48, 35664), (48, 35664), (64, 29792), (64, 29792), (64, 49856), (64, 49856)] &&
    ["SLH-DSA-SHA2-128f", "SLH-DSA-SHAKE-192f", "SLH-DSA-SHA2-256f"].all fun name => match sets.lookup name with
      | some (P, _) => match keyGen P (zeros P.n) (zeros P.n) (zeros P.n) with
        | some (pk, sk) => pk.size == 2 * P.n && sk.size == 4 * P.n
        | none => false
      | none => false

/-- spec 063 FR7: base_2^b takes the bits of a string from its first byte on, the most significant ones first (Algorithm 4). -/
theorem slh_base2b : base2b (ofNatBE 2 0x1234) 4 4 = [1, 2, 3, 4] ∧ base2b (ofNatBE 2 0x1234) 6 2 = [4, 35] ∧ base2b (ofNatBE 1 0b10110001) 1 8 = [1, 0, 1, 1, 0, 0, 0, 1] := by
  decide +kernel

/-- `n` bytes: the numbers from `first` on. -/
def bytesFrom (first n : Nat) : ByteArray := tabulate n fun i => (first + i).toUInt8

/-- What was made with a parameter set: its numbers, the public key, the private key, and a signature of "message" with a context. -/
structure Made where
  P : Params
  (pk sk signature : ByteArray)

def message : ByteArray := "message".toUTF8
def context : ByteArray := "context".toUTF8

def made (name : String) : Option Made := do
  let (P, _) ← sets.lookup name
  let (pk, sk) ← keyGen P (bytesFrom 1 P.n) (bytesFrom 2 P.n) (bytesFrom 3 P.n)
  return { P, pk, sk, signature := ← sign P sk message context none }

/-- Whether a signature is as long as Table 2 says and verifies, and doesn't for another message, no context, or when a bit of any of its parts is another one: R, FORS,
and the last layer of the hypertree. -/
def Made.isRight (own : Made) : Bool :=
  let isSigned := verify own.P own.pk message context
  let changed (at_ : Nat) := own.signature.set! at_ (own.signature[at_]! ^^^ 1)
  own.signature.size == own.P.signatureSize && isSigned own.signature && !verify own.P own.pk "massage".toUTF8 context own.signature &&
    !verify own.P own.pk message .empty own.signature && [0, 16, own.signature.size - 1].all fun at_ => !isSigned (changed at_)

/-- spec 063 FR5, FR7: with SHA-2, whose signature is the deterministic one (9.2). -/
def slh_round_trip (_ : Unit) : Bool := (made "SLH-DSA-SHA2-128f").any Made.isRight

/-- spec 063 FR7, FR14, FR15: the same with SHAKE. A private key is checked by its length and its root (3.1), a context has at most 255 bytes, a random string as many
as the security parameter, and a signature not one more or less (Algorithms 20 to 22 and 24). A random string gives another signature of the same message. -/
def slh_limits (_ : Unit) : Bool :=
  (made "SLH-DSA-SHAKE-128f").any fun own =>
    let P := own.P
    own.isRight && !verify P (own.pk.set! 0 0) message context own.signature && !verify P (own.pk.set! 31 0) message context own.signature &&
      !verify P own.pk message context (own.signature.push 0) && !verify P own.pk message context (own.signature.extract 0 (own.signature.size - 1)) &&
      !verify P own.pk message (zeros 256) own.signature && !verify P (own.pk.push 0) message context own.signature &&
      isPrivateKey P own.sk && !isPrivateKey P (own.sk.set! 63 0) && !isPrivateKey P (own.sk.push 0) && !isPrivateKey P (own.sk.extract 0 63) &&
      (keyGen P (zeros 15) (zeros 16) (zeros 16)).isNone && (keyGen P (zeros 16) (zeros 17) (zeros 16)).isNone && (keyGen P (zeros 16) (zeros 16) .empty).isNone &&
      (sign P (own.sk.push 0) message context none).isNone && (sign P own.sk message (zeros 256) none).isNone &&
      (sign P own.sk message context (some (zeros 15))).isNone &&
      (sign P own.sk message (zeros 255) (some (zeros 16))).any fun other =>
        verify P own.pk message (zeros 255) other && !verify P own.pk message (zeros 254) other && other.extract 0 16 != own.signature.extract 0 16

end Crypto.Test.SlhDsa
