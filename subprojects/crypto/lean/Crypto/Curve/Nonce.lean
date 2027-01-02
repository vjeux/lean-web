import Crypto.Mac.Hmac

/-!
# What ECDSA needs of the order alone

FIPS 186-5, 6.4.1 and A.3.3: which bits of a digest count, the number `k` that deterministic ECDSA computes, and a signature as a string of bytes. All go by the order `n` alone, so they are the same for the three curves of
Web Crypto, whose sums are proved, and for all others.
-/

namespace Crypto.Ecdsa

/-- How many bits a number has that isn't 0, len(n). -/
def bitsOf (n : Nat) : Nat := n.log2 + 1

/-- How many bytes a number modulo n has. -/
def bytesOf (n : Nat) : Nat := (bitsOf n + 7) / 8

/-- The number of the leftmost len(n) bits of a string of bytes, or of all of them when it has fewer (see FIPS 186-5, 6.4.1, step 2;
B.2.1). The text says log₂(n) bits, which one of NIST's corrections of FIPS 186-5 reads as len(n) (spec 063 DEC-6). -/
def leftmostBits (n : Nat) (bytes : ByteArray) : Nat :=
  let length := 8 * bytes.size
  -- [SEC 1: 4.1.3/19, 21, 23, 25; 4.1.4/21, 23, 25, 27]
  if bitsOf n ≥ length then toNatBE bytes else toNatBE bytes >>> (length - bitsOf n)

/-- Candidates for k from the state of HMAC_DRBG, until one is from 1 to n - 1 (see FIPS 186-5, A.3.3, step 4). The standard tries
until it finds one; after `fuel` candidates, which no computer reaches with the default of 2^64, the answer is `none`. -/
def candidates (n : Nat) (hash : Hash) : (fuel : Nat) → (key v : ByteArray) → Option Nat
  | 0, _, _ => none
  | fuel + 1, key, v =>
    -- As many digests as len(n) bits need, each the HMAC of the one before (4.2).
    let count := (bitsOf n + 8 * hash.outputSize - 1) / (8 * hash.outputSize)
    let (v, temp) := (List.range count).foldl (fun (v, temp) _ => let v := hmac hash key v; (v, temp ++ v)) (v, .empty)
    let k := leftmostBits n temp
    if 0 < k ∧ k < n then some k
    else
      let key := hmac hash key (v.push 0)
      candidates n hash fuel key (hmac hash key v)

/-- The number k of deterministic ECDSA for a private key and a message, by the order of the curve (see FIPS 186-5, A.3.3; RFC 6979, 3.2). RFC 6979 also
draws another k when r would be 0, which FIPS 186-5 leaves to its step 11 (its footnote 16): this is FIPS 186-5's. -/
def deterministicNumber (n : Nat) (hash : Hash) (d : Nat) (message : ByteArray) (fuel : Nat := 2 ^ 64) : Option Nat := deterministicOf n hash d (hash.digest message) fuel
where
 /-- The same from the digest of the message on. -/
 deterministicOf (n : Nat) (hash : Hash) (d : Nat) (digest : ByteArray) (fuel : Nat := 2 ^ 64) : Option Nat :=
  let size := bytesOf n
  -- The digest as len(n) bits, modulo n, in as many bytes as n has (B.2.4); the private key in as many (B.2.3).
  let seed := ofNatBE size d ++ ofNatBE size (leftmostBits n digest % n)
  let key := zeros hash.outputSize
  let v := tabulate hash.outputSize fun _ => 1
  let key := hmac hash key ((v.push 0) ++ seed)
  let v := hmac hash key v
  let key := hmac hash key ((v.push 1) ++ seed)
  candidates n hash fuel key (hmac hash key v)

/-! ## Signatures as strings of bytes -/

/-- r and s, each in as many bytes as n has, one after the other: as Web Crypto, JWS (RFC 7518, 3.4) and IEEE 1363 write them. -/
def writeP1363 (n : Nat) (rs : Nat × Nat) : ByteArray := ofNatBE (bytesOf n) rs.1 ++ ofNatBE (bytesOf n) rs.2

/-- r and s from that encoding: `none` for a string of another length. Whether they are below n is for the verification to say. -/
def readP1363 (n : Nat) (bytes : ByteArray) : Option (Nat × Nat) :=
  if bytes.size = 2 * bytesOf n then some (toNatBE (bytes.extract 0 (bytesOf n)), toNatBE (bytes.extract (bytesOf n) bytes.size)) else none

end Crypto.Ecdsa
