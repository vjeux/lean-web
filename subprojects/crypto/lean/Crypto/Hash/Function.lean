import Crypto.Hash.Blake2
import Crypto.Hash.Md
import Crypto.Hash.Ripemd160
import Crypto.Hash.Sha1
import Crypto.Hash.Sha2
import Crypto.Hash.Sha3
import Crypto.Hash.Sm3

/-!
# Hash functions

What the constructions on top of a hash function need of it, and the functions there are.
-/

namespace Crypto

/-- A hash function on strings of bytes. The standards of SHA-1 and SHA-2 have no digest of a message of 2^64 bits or more, or of
2^128 for the functions on words of 64 bits (FIPS 180-4, 1). No computer holds such a message, so `digest` does not ask: it takes
the length modulo that number. -/
structure Hash where
  /-- How many bytes a block has: `B` in RFC 2104, 2. -/
  blockSize : Nat
  /-- How many bytes a digest has: `L` in RFC 2104, 2. [SEC 1: 3.5/35] -/
  outputSize : Nat
  /-- The digest of a message. [SEC 1: 3.5/35 to 37, 50, 51] -/
  digest : ByteArray → ByteArray
  /-- [SEC 1: 3.5/37] -/
  size_digest : ∀ message, (digest message).size = outputSize

attribute [simp] Hash.size_digest

namespace Hash

/-- How many bits a digest has. -/
def bits (hash : Hash) : Nat := 8 * hash.outputSize

def md4 : Hash := ⟨64, 16, fun m => Md4.digest ⟨m, 0⟩, by simp⟩
def md5 : Hash := ⟨64, 16, fun m => Md5.digest ⟨m, 0⟩, by simp⟩
/-- [SEC 1: 3.5/31, 34, 44, 46 to 48] -/
def sha1 : Hash := ⟨64, 20, fun m => Sha1.digest ⟨m, 0⟩, by simp⟩
/-- [SEC 1: 3.5/31, 34, 44, 46 to 48] -/
def sha224 : Hash := ⟨64, 28, fun m => Sha2.digest224 ⟨m, 0⟩, by simp [Sha2.digest224]⟩
/-- [SEC 1: 3.5/31, 34, 44, 46 to 48] -/
def sha256 : Hash := ⟨64, 32, fun m => Sha2.digest256 ⟨m, 0⟩, by simp [Sha2.digest256]⟩
/-- [SEC 1: 3.5/31, 34, 44, 46 to 48] -/
def sha384 : Hash := ⟨128, 48, fun m => Sha2.digest384 ⟨m, 0⟩, by simp [Sha2.digest384]⟩
/-- [SEC 1: 3.5/31, 34, 44, 46 to 48] -/
def sha512 : Hash := ⟨128, 64, fun m => Sha2.digest512 ⟨m, 0⟩, by simp [Sha2.digest512]⟩
def sha512_224 : Hash := ⟨128, 28, fun m => Sha2.digest512_224 ⟨m, 0⟩, by simp [Sha2.digest512_224]⟩
def sha512_256 : Hash := ⟨128, 32, fun m => Sha2.digest512_256 ⟨m, 0⟩, by simp [Sha2.digest512_256]⟩

/-- The block sizes are those of FIPS 202, Table 3. -/
def sha3_224 : Hash := ⟨144, 28, fun m => Sha3.digest 28 m, fun _ => Sha3.size_digest (by decide) ..⟩
def sha3_256 : Hash := ⟨136, 32, fun m => Sha3.digest 32 m, fun _ => Sha3.size_digest (by decide) ..⟩
def sha3_384 : Hash := ⟨104, 48, fun m => Sha3.digest 48 m, fun _ => Sha3.size_digest (by decide) ..⟩
def sha3_512 : Hash := ⟨72, 64, fun m => Sha3.digest 64 m, fun _ => Sha3.size_digest (by decide) ..⟩

/-- SHAKE128 with an output of 256 bits and SHAKE256 with one of 512, as ECDSA and RSA's signatures take them (FIPS 186-5, 5.4
and 6.4). HMAC is not defined with them: the block size is the rate, for completeness only. -/
def shake128_256 : Hash := ⟨168, 32, fun m => Sha3.shake128 m 256, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩
def shake256_512 : Hash := ⟨136, 64, fun m => Sha3.shake256 m 512, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩

/-- RIPEMD-160. -/
def ripemd160 : Hash := ⟨64, 20, fun m => Ripemd160.digest ⟨m, 0⟩, by simp⟩
/-- SM3, a hash function with digests of 256 bits. [GB/T 32918.2: Part 2, A.1/1 to 3; GB/T 32918.5: Part 5, A.1/1 to 3] -/
def sm3 : Hash := ⟨64, 32, fun m => Sm3.digest ⟨m, 0⟩, by simp⟩

/-- BLAKE2b and BLAKE2s without a key, with a digest of `size` bytes. -/
def blake2b (size : Nat) (h : size ≤ 64) : Hash := ⟨128, size, fun m => Blake2.final UInt64 size {} m, fun m => Blake2.size_final64 size {} m h⟩
@[inherit_doc blake2b] def blake2s (size : Nat) (h : size ≤ 32) : Hash := ⟨64, size, fun m => Blake2.final UInt32 size {} m, fun m => Blake2.size_final32 size {} m h⟩

/-- BLAKE2b and BLAKE2s with their longest digests, which Node has. -/
def blake2b512 : Hash := blake2b 64 (by decide)
@[inherit_doc blake2b512] def blake2s256 : Hash := blake2s 32 (by decide)

/-- MD5 and SHA-1 of a message, one after the other: the 36 octets that TLS 1.0 and 1.1 sign with RSA (see RFC 4346, 7.4.3), and Node's `md5-sha1`. -/
def md5Sha1 : Hash := ⟨64, 36, fun m => Md5.digest ⟨m, 0⟩ ++ Sha1.digest ⟨m, 0⟩, by simp⟩

/-- The first 192 bits of SHA-256 (see SP 800-208, 2.3), which Node has as `sha256-192`. -/
def sha256_192 : Hash := ⟨64, 24, fun m => (Sha2.digest256 ⟨m, 0⟩).extract 0 24, by simp [Sha2.digest256]⟩

/-- KECCAK[c] of a message by itself, without the suffix of SHA-3 (see FIPS 202, 5.2), as Node has it by the names `keccak-224` to `keccak-512`. -/
def keccak224 : Hash := ⟨144, 28, fun m => Sha3.keccak 144 .none m (8 * m.size) 224, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩
@[inherit_doc keccak224] def keccak256 : Hash := ⟨136, 32, fun m => Sha3.keccak 136 .none m (8 * m.size) 256, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩
@[inherit_doc keccak224] def keccak384 : Hash := ⟨104, 48, fun m => Sha3.keccak 104 .none m (8 * m.size) 384, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩
@[inherit_doc keccak224] def keccak512 : Hash := ⟨72, 64, fun m => Sha3.keccak 72 .none m (8 * m.size) 512, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩

/-- KECCAK[256] and KECCAK[512] with cSHAKE's suffix (see SP 800-185, 3.3) and digests of 32 and 64 octets, as Node has them by the names `keccak-kmac-128` and `keccak-kmac-256`. -/
def keccakKmac128 : Hash := ⟨168, 32, fun m => Sha3.keccak 168 .custom m (8 * m.size) 256, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩
@[inherit_doc keccakKmac128] def keccakKmac256 : Hash := ⟨136, 64, fun m => Sha3.keccak 136 .custom m (8 * m.size) 512, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩

/-- Hash functions by their object identifiers, which Node's `createHash` takes in dots too: MD4 (see RFC 1320, 1), MD5 (see RFC 1321, 1), SHA-1 and SHA-2 (see RFC 8017, B.1), SHA-3, SHAKE128 and SHAKE256 with digests of 32 and 64 octets, RIPEMD-160, BLAKE2 (see RFC 7693, 4), and SM3 (see draft-sca-cfrg-sm3, 8.1.2), also by the
name that says that there is no key. -/
def identifiers : List (List Nat × Hash) :=
  let rsadsi (n : Nat) : List Nat := [1, 2, 840, 113549, 2, n]
  let nist (n : Nat) : List Nat := [2, 16, 840, 1, 101, 3, 4, 2, n]
  let blake (kind n : Nat) : List Nat := [1, 3, 6, 1, 4, 1, 1722, 12, 2, kind, n]
  [(rsadsi 4, md4), (rsadsi 5, md5), ([1, 3, 14, 3, 2, 26], sha1), (nist 1, sha256), (nist 2, sha384), (nist 3, sha512), (nist 4, sha224), (nist 5, sha512_224), (nist 6, sha512_256),
   (nist 7, sha3_224), (nist 8, sha3_256), (nist 9, sha3_384), (nist 10, sha3_512), (nist 11, shake128_256), (nist 12, shake256_512), ([1, 3, 36, 3, 2, 1], ripemd160),
   (blake 1 5, blake2b 20 (by decide)), (blake 1 8, blake2b 32 (by decide)), (blake 1 12, blake2b 48 (by decide)), (blake 1 16, blake2b512),
   (blake 2 4, blake2s 16 (by decide)), (blake 2 5, blake2s 20 (by decide)), (blake 2 7, blake2s 28 (by decide)), (blake 2 8, blake2s256),
   ([1, 2, 156, 10197, 1, 401], sm3), ([1, 2, 156, 10197, 1, 401, 1], sm3)]

end Hash

end Crypto
