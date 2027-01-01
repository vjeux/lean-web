import Crypto.Cipher.Cbc
import Net.Gen.Registries.Tls
import Net.Gen.Tls.Tls12
import Net.Tls.Keys

/-!
# The keys of TLS 1.2

What RFC 5246 computes from the secrets of a handshake: the pseudorandom function (5), the master secret (8.1), the keys of the
records (6.3) and `Finished` (7.4.9), with the extended master secret of RFC 7627 and the exporter of RFC 5705; and what each
cipher suite is made of (C). All of it is one function of values each.

The suites here are those that a browser can be told to offer: with AES in GCM (RFC 5288, RFC 5289) or in CBC mode, and with
ChaCha20 and Poly1305 (RFC 7905), whose key exchange is with RSA, or ephemeral over a finite field or an elliptic curve (RFC
8422). The others of RFC 5246 have no protection, RC4, Triple DES, DSS, a certificate with a fixed key or none at all.
-/

namespace Net.Tls12

open Crypto

/-! ## The pseudorandom function -/

/-- `P_hash(secret, seed) = HMAC_hash(secret, A(1) + seed) + HMAC_hash(secret, A(2) + seed) + …`, where `A(0) = seed` and `A(i)
= HMAC_hash(secret, A(i-1))`: it "can be iterated as many times as necessary to produce the required quantity of data", and what
is left of the last iteration is thrown away (RFC 5246, 5). -/
def pHash (hash : Hash) (secret seed : Bytes) (length : Nat) : Bytes :=
  (go ((length + hash.outputSize - 1) / hash.outputSize) seed .empty).extract 0 length
where
  /-- So many more pieces, with `A` of the one before. -/
  go : Nat → Bytes → Bytes → Bytes
    | 0, _, out => out
    | more + 1, a, out =>
      let a := hmac hash secret a
      go more a (out ++ hmac hash secret (a ++ seed))

/-- `PRF(secret, label, seed) = P_<hash>(secret, label + seed)`: "The label is an ASCII string. It should be included in the
exact form it is given without a length byte or trailing null character" (RFC 5246, 5). -/
def prf (hash : Hash) (secret : Bytes) (label : String) (seed : Bytes) (length : Nat) : Bytes :=
  pHash hash secret (label.toUTF8 ++ seed) length

/-! ## Cipher suites -/

/-- How a suite protects what a record has: its `CipherType` and what belongs to it (RFC 5246, 6.1). -/
inductive Protection where
  /-- An AEAD: "No MAC key is used" (RFC 5246, 6.2.3.3). Of its nonce `fixed` bytes come from the key block, which is
  `fixed_iv_length`, and `explicit` bytes stand in each record, which is `record_iv_length`. -/
  | aead (withKey : (key : Bytes) → Option Aead) (fixed explicit : Nat)
  /-- A block cipher in CBC mode, and HMAC with a hash. Its blocks have 16 bytes, and so has the initialization vector in each
  record (RFC 5246, C). -/
  | block (withKey : (key : Bytes) → Option BlockCipher) (mac : Hash)

/-- What a cipher suite stands for: "Each cipher suite defines a key exchange algorithm, a bulk encryption algorithm (including
secret key length), a MAC algorithm, and a PRF" (RFC 5246, 7.4.1.2). -/
structure Suite where
  /-- `rsa`, `dhe_rsa` or `ec_diffie_hellman`. -/
  exchange : Tls.KeyExchangeAlgorithm
  /-- What the key of the server's certificate is for: `rsa`, or `ecdsa`, which has EdDSA with it: "In ECDHE_ECDSA, the server's
  certificate MUST contain an ECDSA- or EdDSA-capable public key" (RFC 8422, 2.1). -/
  signature : Tls.SignatureAlgorithm
  /-- The hash of the PRF and of `Finished`. -/
  hash : Hash
  /-- `enc_key_length` -/
  keySize : Nat
  protection : Protection

/-- `mac_key_length`: as many bytes as the hash gives (RFC 5246, C), and none for an AEAD. -/
def Protection.macKeySize : Protection → Nat
  | .aead .. => 0
  | .block _ mac => mac.outputSize

/-- `fixed_iv_length`: "the client_write_IV and server_write_IV are only generated for implicit nonce techniques" (RFC 5246,
6.3). -/
def Protection.fixedSize : Protection → Nat
  | .aead _ fixed _ => fixed
  | .block .. => 0

/-- The key exchanges by the name of a suite, each with the algorithm of the server's key: "The signing algorithm used by the
server is specified after the DHE component of the CipherSuite name" (RFC 5246, A.5). -/
def exchanges : List (String × Tls.KeyExchangeAlgorithm × Tls.SignatureAlgorithm) :=
  [("RSA", .rsa, .rsa), ("DHE_RSA", .dhe_rsa, .rsa), ("ECDHE_RSA", .ec_diffie_hellman, .rsa),
    ("ECDHE_ECDSA", .ec_diffie_hellman, .ecdsa)]

/-- The ciphers with their keys by the name of a suite. AES in GCM has 4 bytes of its nonce from the key block, the salt, and 8
in each record (RFC 5288, 3); with ChaCha20 and Poly1305 "SecurityParameters.fixed_iv_length is twelve bytes and
SecurityParameters.record_iv_length is zero bytes" (RFC 7905, 2). -/
def ciphers : List (String × Nat × (Hash → Protection)) :=
  [("AES_128_CBC", 16, .block Aes.withKey), ("AES_256_CBC", 32, .block Aes.withKey),
    ("AES_128_GCM", 16, fun _ => .aead Tls13.aesGcm 4 8), ("AES_256_GCM", 32, fun _ => .aead Tls13.aesGcm 4 8),
    ("CHACHA20_POLY1305", 32, fun _ => .aead Tls13.chaCha20Poly1305 12 0)]

/-- The hashes by the end of the name of a suite: that of its MAC, and that of its PRF. "This PRF with the SHA-256 hash function
is used for all cipher suites defined in this document and in TLS documents published prior to this document when TLS 1.2 is
negotiated" (RFC 5246, 5), so also for those with SHA-1 as their MAC; "For cipher suites ending with _SHA384, the PRF is the TLS
PRF [RFC5246] with SHA-384 as the hash function" (RFC 5288, 3). -/
def hashes : List (String × Hash × Hash) :=
  [("SHA", .sha1, .sha256), ("SHA256", .sha256, .sha256), ("SHA384", .sha384, .sha384)]

/-- The parts of the name of a suite: `TLS_`, its key exchange, `_WITH_`, its cipher, and its hash. "The key exchange method,
cipher, and hash algorithm for each of these cipher suites are easily determined by examining the name" (RFC 8422, 6). -/
def partsOf (name : String) : Option (String × String × String) := do
  let [exchange, rest] := name.splitOn "_WITH_" | none
  let "TLS" :: exchange := exchange.splitOn "_" | none
  let hash :: cipher := (rest.splitOn "_").reverse | none
  return ("_".intercalate exchange, "_".intercalate cipher.reverse, hash)

/-- The suite with a name, when it is one of those here. -/
def Suite.named (name : String) : Option Suite := do
  let (exchange, cipher, hash) ← partsOf name
  let (exchange, signature) ← exchanges.lookup exchange
  let (keySize, protection) ← ciphers.lookup cipher
  let (mac, hash) ← hashes.lookup hash
  return { exchange, signature, hash, keySize, protection := protection mac }

/-- The suite with a number. -/
def Suite.of (suite : Tls.CipherSuite) : Option Suite := do
  Suite.named (← Tls.CipherSuite.names.lookup suite.value)

/-! ## The master secret and the keys -/

/-- `master_secret = PRF(pre_master_secret, "master secret", ClientHello.random + ServerHello.random) [0..47]`, which "is always
exactly 48 bytes in length" (RFC 5246, 8.1). -/
def masterSecret (hash : Hash) (preMaster clientRandom serverRandom : Bytes) : Bytes :=
  prf hash preMaster "master secret" (clientRandom ++ serverRandom) 48

/-- `master_secret = PRF(pre_master_secret, "extended master secret", session_hash) [0..47]`: "The "session_hash" is used
instead of the "ClientHello.random" and "ServerHello.random"" (RFC 7627, 4). -/
def extendedMasterSecret (hash : Hash) (preMaster sessionHash : Bytes) : Bytes :=
  prf hash preMaster "extended master secret" sessionHash 48

/-- What one side writes with (RFC 5246, 6.3). -/
structure Keys where
  mac : Bytes
  key : Bytes
  iv : Bytes
  /-- Whether the MAC is that of what is encrypted, and stands behind it (`Direction.protectFirst`), once both hellos had `encrypt_then_mac`. -/
  encryptsFirst : Bool := false
deriving DecidableEq

/-- The keys of the client and those of the server: `key_block = PRF(SecurityParameters.master_secret, "key expansion",
SecurityParameters.server_random + SecurityParameters.client_random)`, "which is then split to a client write MAC key, a server
write MAC key, a client write encryption key, and a server write encryption key", and then the two initialization vectors: "Each
of these is generated from the byte sequence in that order. Unused values are empty" (RFC 5246, 6.3). -/
def Suite.keys (own : Suite) (master clientRandom serverRandom : Bytes) : Keys × Keys :=
  let (mac, key, iv) := (own.protection.macKeySize, own.keySize, own.protection.fixedSize)
  let block := prf own.hash master "key expansion" (serverRandom ++ clientRandom) (2 * mac + 2 * key + 2 * iv)
  let piece (start size : Nat) : Bytes := block.extract start (start + size)
  ({ mac := piece 0 mac, key := piece (2 * mac) key, iv := piece (2 * mac + 2 * key) iv },
    { mac := piece mac mac, key := piece (2 * mac + key) key, iv := piece (2 * mac + 2 * key + iv) iv })

/-- `Hash(handshake_messages)`: "the Hash MUST be the Hash used as the basis for the PRF", over "the concatenation of all the
Handshake structures" (RFC 5246, 7.4.9). It is `session_hash` when the last of them is the ClientKeyExchange (RFC 7627, 3). -/
def handshakeHash (hash : Hash) (messages : List Bytes) : Bytes :=
  hash.digest (messages.foldl (· ++ ·) .empty)

/-- `verify_data`: `PRF(master_secret, finished_label, Hash(handshake_messages)) [0..verify_data_length-1]`, where the label is
"client finished" or "server finished", and the length 12: "Any cipher suite which does not explicitly specify
verify_data_length has a verify_data_length equal to 12. This includes all existing cipher suites" (RFC 5246, 7.4.9). -/
def verifyData (hash : Hash) (isClient : Bool) (master transcript : Bytes) : Bytes :=
  prf hash master (if isClient then "client finished" else "server finished") transcript 12

/-- An exporter of RFC 5705, 4: `PRF(SecurityParameters.master_secret, label, SecurityParameters.client_random +
SecurityParameters.server_random) [length]`, and with a context its length in two bytes and itself behind the random values.
`none` for a context that is longer than such a length can say. -/
def exporter (hash : Hash) (master clientRandom serverRandom : Bytes) (label : String) (context : Option Bytes) (length : Nat) :
    Option Bytes := do
  let own := context.getD .empty
  guard (own.size < 65536)
  let last := if context.isSome then ofNatBE 2 own.size ++ own else .empty
  return prf hash master label (clientRandom ++ serverRandom ++ last) length

end Net.Tls12
