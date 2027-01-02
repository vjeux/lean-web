import Crypto.Rsa.More
import Crypto.Rsa.Signing
import Crypto.Number.Primes

/-!
# Examples of RSA

A case on each side of each limit, computed by the kernel with a key of 508 bits: its primes, 2^255 - 19 and the order of
edwards25519's base point, are two that the library has certificates for, so the theorems hold for it. NIST's and Wycheproof's
vectors, with keys of 1,024 to 8,192 bits, run in the suites. `Test/RsaOaep.lean` and `Test/RsaPss.lean` have the other two schemes with
the same key.
-/

namespace Crypto.Test.Rsa

open Crypto Crypto.Rsa

/-- The two primes. -/
def p : Nat := 2 ^ 255 - 19
def q : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- The key with e = 65537, in both forms of the private key; it is there, by `rsa_key_limits`. -/
def made : PublicKey × Nat × PrivateKey := (ofPrimes p q 65537).getD (⟨1, 1⟩, 1, .exponent 1 1)
def pub : PublicKey := made.1
def key : PrivateKey := made.2.2
def plain : PrivateKey := .exponent pub.n made.2.1

/-- `n` bytes: the numbers from 1 on. -/
def bytes (n : Nat) : ByteArray := tabulate n fun i => (i + 1).toUInt8

set_option maxRecDepth 100000 in
/-- spec 063 FR15: a key needs two different odd primes and an e from 3 to n - 1 with an inverse modulo λ(n) (RFC 8017, 3.1): 3 divides
p - 1, and 2 divides every λ(n); and 13 is below 3 · 5 and has an inverse modulo 4, as 17 has, which is above. -/
theorem rsa_key_limits :
    (ofPrimes p q 65537).isSome ∧ ofPrimes p p 65537 = none ∧ ofPrimes p q 3 = none ∧ ofPrimes p q 2 = none ∧ ofPrimes p q 1 = none ∧
      ofPrimes 2 q 65537 = none ∧ (ofPrimes 3 5 13).isSome ∧ ofPrimes 3 5 17 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: the primitives take numbers below n (5), and I2OSP one that has room (4.1); the greatest, n - 1, is its own
encryption, since it is -1 and e is odd. -/
theorem rsa_number_limits :
    ep pub pub.n = none ∧ ep pub (pub.n - 1) = some (pub.n - 1) ∧ dp key pub.n = none ∧ dp key (pub.n - 1) = some (pub.n - 1) ∧
      i2osp 255 1 = some (ByteArray.empty.push 255) ∧ i2osp 256 1 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: PKCS #1 v1.5 has room for 64 - 11 = 53 bytes (7.2.1), after 8 bytes of padding that are not 0; one more is
"too long", and a padding with a 0 is none. Fewer than 8 bytes of padding do not decrypt (7.2.2). -/
theorem rsa_pkcs1_encryption_limits :
    (pkcs1Encrypt pub (bytes 53) (bytes 8)).any (fun c =>
      pkcs1Decrypt key c == some (bytes 53) && pkcs1Decrypt plain c == some (bytes 53) && pkcs1Decrypt key (c.extract 0 63) == none) ∧
      pkcs1Encrypt pub (bytes 54) (bytes 7) = none ∧ pkcs1Encrypt pub (bytes 53) (zeros 8) = none ∧
      ((ep pub (os2ip ((((ByteArray.empty.push 0).push 2) ++ bytes 7).push 0 ++ bytes 54))).bind (i2osp · 64)).any
        (fun c => pkcs1Decrypt key c == none) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: a signature of PKCS #1 v1.5 with SHA-256 takes 51 + 11 = 62 bytes, and with SHA-384 67 + 11 = 78, for
which 64 are "too short" (9.2). A signature is refused for another message, another hash function of the same length, and a byte
less (8.2.2). -/
theorem rsa_pkcs1_signature_limits :
    (pkcs1Sign key .sha256 (bytes 3)).any (fun s =>
      pkcs1Verify pub .sha256 (bytes 3) s && !pkcs1Verify pub .sha256 (bytes 4) s && !pkcs1Verify pub .sha3_256 (bytes 3) s &&
      !pkcs1Verify pub .sha256 (bytes 3) (s.extract 0 63) && pkcs1Sign plain .sha256 (bytes 3) == some s) ∧
      pkcs1Sign key .sha384 (bytes 3) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: a DigestInfo without parameters is right by the rule of RFC 5246, 4.7 and wrong by the steps of RFC 8017, 8.2.2; for another message it is wrong by both, and one with
NULL is right by both. It has two bytes less, so 64 bytes have room for no other hash function either. -/
theorem rsa_absent_parameters :
    (pkcs1Sign key .sha256 (bytes 3) false).any (fun s =>
      pkcs1Verify pub .sha256 (bytes 3) s true && !pkcs1Verify pub .sha256 (bytes 3) s && !pkcs1Verify pub .sha256 (bytes 4) s true && !pkcs1Verify pub .sha3_256 (bytes 3) s true) ∧
      (pkcs1Sign key .sha256 (bytes 3)).any (fun s => pkcs1Verify pub .sha256 (bytes 3) s true) ∧ pkcs1Sign key .sha384 (bytes 3) false = none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15, FR19: what makes the message that stands for a wrong padding has limits of its own (draft-irtf-cfrg-rsa-guidance, 7.1 and 7.2): a key of 32 octets, and no more than 8191, for the bits of 8192 don't fit into two octets; and a private exponent that fits
into as many octets as the modulus has. That message is made first, so with another exponent nothing comes of a right padding either. -/
theorem rsa_rejection_limits :
    (irprf (zeros 32) .empty 8191).isSome ∧ irprf (zeros 32) .empty 8192 = none ∧ irprf (zeros 31) .empty 1 = none ∧ irprf (zeros 33) .empty 1 = none ∧
      (rejectionKey 64 (256 ^ 64 - 1) (bytes 64)).isSome ∧ rejectionKey 64 (256 ^ 64) (bytes 64) = none ∧
      (pkcs1Encrypt pub (bytes 3) (bytes 58)).any (fun c => pkcs1DecryptImplicitly key made.2.1 c == some (bytes 3) && pkcs1DecryptImplicitly key (256 ^ 64) c == none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Rsa
