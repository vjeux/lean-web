# Cryptography

The cryptography that a browser computes, for Web Crypto and TLS: hashes, MACs, ciphers, key agreement, signatures, key formats and certificates.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Crypto`.

**Hashes, MACs and derived keys:**

```lean
import Crypto.Hash.Function
import Crypto.Kdf.Pbkdf2
import Crypto.Mac.Hmac

open Crypto

/-- Bytes in hexadecimal digits. -/
def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b => String.ofList (Nat.toDigits 16 (256 + b.toNat)).tail!)

#eval hex (Hash.sha256.digest "abc".toUTF8)
-- "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#eval hex (hmac Hash.sha256 "key".toUTF8 "The quick brown fox jumps over the lazy dog".toUTF8)
-- "f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8"
#eval (Pbkdf2.derive Hash.sha1 "password".toUTF8 "salt".toUTF8 1 20).map hex
-- some "0c60c80f961f0e71f3a9b524af6012062fe037a6"
```

`Hash` has MD4, MD5, SHA-1, SHA-2, SHA-3, RIPEMD-160, SM3 and BLAKE2, and SHAKE with outputs of 256 and 512 bits (`shake128_256`, `shake256_512`). `Sha3.shake128` and `Sha3.shake256` give as many bits as you ask for.

Keyed codes and keys from passwords have functions of their own: KMAC and cSHAKE (`Crypto.Hash.Cshake`), TurboSHAKE, KT128 and KT256 (`Crypto.Hash.TurboShake`), BLAKE2 with a key (`Crypto.Hash.Blake2`), CMAC (`Crypto.Mac.Cmac`), SipHash (`Crypto.Mac.SipHash`), scrypt (`Crypto.Kdf.Scrypt`) and Argon2 (`Crypto.Kdf.Argon2`):

```lean
import Crypto.Cipher.Aes
import Crypto.Kdf.Argon2
import Crypto.Kdf.Scrypt
import Crypto.Mac.Cmac

open Crypto

def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b => String.ofList (Nat.toDigits 16 (256 + b.toNat)).tail!)

-- 16 bytes with N = 16, r = 1 and p = 1, for no password and no salt (RFC 7914, 12)
#eval (Scrypt.derive .empty .empty 16 1 1 16).map hex
-- some "77d6576238657b203b19ca42c18a0497"

-- Argon2id with one lane, 32 KiB and three passes
def parameters : Argon2.Parameters := { kind := .id, lanes := 1, memory := 32, passes := 3, tagLength := 16 }
#eval (Argon2.derive parameters "password".toUTF8 "somesalt".toUTF8).map (·.size)
-- some 16
#eval (Argon2.derive { parameters with memory := 7 } "password".toUTF8 "somesalt".toUTF8).isNone
-- true

-- CMAC takes any block cipher under a key.
#eval (Aes.withKey (zeros 16)).map fun aes => hex (Cmac.mac aes .empty)
-- some "4387c14b46ef7e176dceefa862d72ff9"
```

**Encrypt and decrypt.** The tag comes last in what `encrypt` gives, and `decrypt` gives `none` when it is wrong, or when the key or the nonce has another length:

```lean
import Crypto.Cipher.ChaCha20Poly1305

open Crypto

def key : ByteArray := zeros 32
def nonce : ByteArray := zeros 12
def aad : ByteArray := "header".toUTF8

def sealed : ByteArray := (ChaCha20Poly1305.encrypt key nonce "hello".toUTF8 aad).get!

#eval (ChaCha20Poly1305.decrypt key nonce sealed aad).map String.fromUTF8!
-- some "hello"
#eval (ChaCha20Poly1305.decrypt key nonce (sealed.set! 0 0) aad).isNone
-- true
```

AES-GCM takes a key of 16, 24 or 32 bytes, and the length of the tag. This is test case 2 of "The Galois/Counter Mode of Operation (GCM)", which Node has among its tests. `ofNatBE 32 n` is the number `n` as 32 bytes:

```lean
import Crypto.Cipher.Aes
import Crypto.Cipher.Gcm

open Crypto

/-- 16 zeros under a nonce of 12 zeros, with a tag of 16 bytes. -/
def sealed (key : ByteArray) : Option ByteArray := do
  let aes ← Aes.withKey key
  Gcm.encrypt aes (zeros 12) (zeros 16) .empty 16

#eval sealed (zeros 16) == some (ofNatBE 32 0x0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf)
-- true
#eval (sealed (zeros 15)).isNone
-- true
```

**Every cipher in every mode.** AES, ARIA (`Crypto.Cipher.Aria`), Camellia (`Crypto.Cipher.Camellia`) and SM4 (`Crypto.Cipher.Sm4`) give a `BlockCipher` for a key, Triple DES (`Crypto.Cipher.Des`) one with blocks of 64 bits, and a mode takes any of them: `Ecb`, `Cbc`, `Cfb`, `Ofb`, `Ctr`, `Cts`, `Xts`, `Gcm`, `Ccm`, `Ocb`, `Siv`, `GcmSiv`, `KeyWrap` and `KeyWrapPadded`, each in the module of its name.

```lean
import Crypto.Cipher.Cfb
import Crypto.Cipher.Named
import Crypto.Cipher.Ocb

open Crypto

def text : ByteArray := "attack at dawn".toUTF8

/-- What comes out again of OCB with each cipher, with a tag of 12 bytes. -/
def backAndForth (cipher : Blocks128) : Option String := do
  let own ← cipher.withKey (zeros 16)
  let sealed ← Ocb.encrypt own 12 (zeros 12) text .empty
  return String.fromUTF8! (← Ocb.decrypt own 12 (zeros 12) sealed .empty)

#eval [Blocks128.aes, .aria, .camellia, .sm4].map backAndForth
-- [some "attack at dawn", some "attack at dawn", some "attack at dawn", some "attack at dawn"]

/-- Triple DES with three keys, in CFB mode with segments of one byte. -/
def old : Option ByteArray := do Cfb.encrypt (← TripleDes.withKey (ofNatBE 24 0x0123456789abcdef23456789abcdef01456789abcdef0123)) 1 0 text

#eval old.map (·.size)
-- some 14
```

**Sign and verify, and agree on a key:**

```lean
import Crypto.Curve.Ed25519
import Crypto.Curve.X25519

open Crypto

def seed : ByteArray := zeros 32
def publicKey : ByteArray := (Ed25519.publicKey seed).get!
def signature : ByteArray := (Ed25519.sign seed "hello".toUTF8).get!

#eval Ed25519.verify .rfc publicKey "hello".toUTF8 signature
-- true
#eval Ed25519.verify .rfc publicKey "Hello".toUTF8 signature
-- false

-- both sides compute the same secret
def a : ByteArray := ofNatLE 32 1234567
def b : ByteArray := ofNatLE 32 7654321
#eval (X25519.derive a X25519.basePoint).bind (X25519.derive b) == (X25519.derive b X25519.basePoint).bind (X25519.derive a)
-- true
```

`.rfc` verifies as RFC 8032 says, and `.webCrypto` as the Web Crypto standard does, which accepts fewer keys and signatures.

ECDSA on P-256, with the key and the signature that RFC 6979 gives for "sample" (A.2.5):

```lean
import Crypto.Curve.Ecdsa
import Crypto.Curve.Nist

open Crypto Curves

def d : Nat := 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
def r : Nat := 0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
def s : Nat := 0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8

#eval Ecdsa.signDeterministic P256 .sha256 d "sample".toUTF8 == some (r, s)
-- true
#eval (P256.publicKey d).map (Ecdsa.verify P256 .sha256 · "sample".toUTF8 r s)
-- some true
#eval (P256.publicKey d).map (Ecdsa.verify P256 .sha256 · "Sample".toUTF8 r s)
-- some false
```

**Any other curve.** `Crypto.Curve.General` has ECDH and ECDSA for a curve that is a value: its field, its coefficients, its base point with the order and the cofactor. `Crypto.Curve.Gen` has the 82 curves that Node knows by name, binary ones too: 60 as the texts print them, and OpenSSL's list with all of them. 20 of the others are ANSI X9.62's, which is not free to read. This is Bitcoin's:

```lean
import Crypto.Curve.Gen.Sec2

open Crypto Ec

def T : Domain := Sec2.secp256k1.domain
def d : Nat := 0x1234567890

#eval (T.publicKey d).map T.isPublicKey
-- some true

/-- Deterministic ECDSA, as RFC 6979 has it. -/
def signature : Option (Nat × Nat) := do
  let k ← Crypto.Ecdsa.deterministicNumber T.n .sha256 d "sample".toUTF8
  Ec.Ecdsa.sign T .sha256 d k "sample".toUTF8

#eval signature.bind fun (r, s) => (T.publicKey d).map (Ec.Ecdsa.verify T .sha256 · "sample".toUTF8 r s)
-- some true

-- a point in 33 bytes, and back
#eval (T.decode (T.encode .compressed T.base)) == some T.base
-- true
```

Ed448 is `Crypto.Curve.Ed448`, with `publicKey`, `sign` and `verify`, each with a context where you want one. Both curves also sign a digest of the message, as Ed25519ph and Ed448ph, with `isHashed`.

**SM2, and whether a curve can be trusted.** A signer of SM2 has an identifier, which is hashed with the message; where nobody has agreed on one it is the text below. `isValid` asks what SEC 1 says of a curve's parameters for a level of security: a prime order, the base point's, and none of the curves whose logarithms are easy. What needs random numbers takes them from a list, here the bases of a test for primes:

```lean
import Crypto.Curve.Gen.Sec2
import Crypto.Curve.Gen.Sm2
import Crypto.Curve.Parameters
import Crypto.Curve.Sm2

open Crypto Ec

def T : Domain := Sm2.sm2p256v1.domain
def signer : ByteArray := "1234567812345678".toUTF8

/-- The signature with a private key and a number that is used once. -/
def signature : Option (Nat × Nat) := Sm2.sign T .sm3 signer 0x1234567890 42 "message".toUTF8

#eval signature.bind fun (r, s) => (T.publicKey 0x1234567890).map (Sm2.verify T .sm3 signer · "message".toUTF8 r s)
-- some true

def isPrime : Nat → Draws Bool := Number.Test.run ⟨2, false⟩

#eval (Sec2.secp256k1.domain.isValid 128 isPrime).from? [2, 3, 5, 7]
-- some true
#eval ({ Sec2.secp256k1.domain with b := 8 }.isValid 128 isPrime).from? [2, 3, 5, 7]
-- some false
```

**Primes.** `Crypto.Number.PrimeGeneration` has the five ways of FIPS 186-5 to the primes of an RSA key, and `Crypto.Dsa.Parameters` those of FIPS 186-4 to DSA's parameters. Two of the five prove their primes, from a seed alone:

```lean
import Crypto.Number.PrimeGeneration

open Crypto Number

/-- Primes for a modulus of 2,048 bits and the exponent 65537, from a seed of 224 bits. -/
def primes : Option (Nat × Nat) := provablePrimes .sha256 2048 65537 224 0x1234567890

#eval primes.map fun (p, q) => (len p, len q, len (p * q))
-- some (1024, 1024, 2048)
```

ML-KEM: one side makes a pair of keys, the other one a secret and a ciphertext, from which the first gets the same secret. From a ciphertext that was changed it gets another secret, not `none`. Nothing here draws random bytes: you pass them in, here zeros.

```lean
import Crypto.Lattice.MlKem

open Crypto MlKem

def agreed : Option Bool := do
  let (publicKey, privateKey) ← keyGen mlKem768 (zeros 32) (zeros 32)
  let (secret, ciphertext) ← encaps mlKem768 publicKey (zeros 32)
  return decaps mlKem768 privateKey ciphertext == some secret

#eval agreed
-- some true
```

**Encrypt to a public key** with HPKE. A suite has three numbers: how a key is encapsulated, how others are derived from it, and how texts are encrypted. The recipient's context reads what the sender's has encrypted, message by message. Here ML-KEM-768 and X25519 protect the key together:

```lean
import Crypto.Hpke.Context

open Crypto Hpke

/-- MLKEM768-X25519, HKDF with SHA-256, and AES-128-GCM. -/
def suite : Option Suite := suite? 0x647a 0x0001 0x0001

def sent : Option (List String) := do
  let S ← suite
  let (privateKey, publicKey) ← S.kem.deriveKeyPair "32 random bytes or more, as a rule".toUTF8
  let inputs : Inputs := { info := "example".toUTF8 }
  let (ciphertext, sender) ← setupSender S .base publicKey (zeros S.kem.randomSize) inputs
  let recipient ← setupRecipient S .base ciphertext privateKey inputs
  let (first, sender) ← sender.encrypt .empty "one".toUTF8
  let (second, _) ← sender.encrypt .empty "two".toUTF8
  let (one, recipient) ← recipient.decrypt .empty first
  let (two, _) ← recipient.decrypt .empty second
  return [one, two].map String.fromUTF8!

#eval sent
-- some ["one", "two"]
#eval mechanisms.map (·.id)
-- [16, 17, 18, 32, 33, 64, 65, 66, 80, 81, 25722]
```

Each mechanism is there by itself, too: `MlKem.kem`, the groups of `NominalGroup`, and `Hybrid`, which makes one of any two.

**Read what is written in ASN.1.** A module says which types there are, and `read?` and `write` go from octets to a value and back, by BER, CER or DER. DER refuses every other encoding of a value, here a number with an octet too many:

```lean
import Crypto.Ber.Decode

open Crypto.Asn1 Crypto.Ber

def text : String := "
  Shapes DEFINITIONS IMPLICIT TAGS ::= BEGIN
    Shape ::= CHOICE { point NULL, circle [1] INTEGER, line [2] SEQUENCE { from INTEGER, to INTEGER DEFAULT 0 } }
  END"

/-- What the module says, or why it says nothing. -/
def shapes : Except String Spec := return Spec.of [← readModule text]

def encode (value : Val) : Except String (List UInt8) := do
  let spec ← shapes
  let type ← (spec.type? "Shapes" "Shape").mapError (·.what)
  let octets ← (Crypto.Ber.write spec .distinguished type value).mapError (·.what)
  return octets.toList

/-- The name of the alternative that some octets have, or the clause that is against them. -/
def decode (octets : List UInt8) : Except String String := do
  let spec ← shapes
  let type ← (spec.type? "Shapes" "Shape").mapError (·.what)
  match ← (Crypto.Ber.read? spec .distinguished type ⟨octets.toArray⟩).mapError (·.rule) with
  | Val.choice name _ => return name
  | _ => throw "no choice"

#eval encode (.choice "circle" (.integer 300))
-- Except.ok [129, 2, 1, 44]
#eval encode (.choice "line" (.components [("from", .integer 7), ("to", .integer 0)]))
-- Except.ok [162, 3, 2, 1, 7]
#eval decode [129, 2, 1, 44]
-- Except.ok "circle"
#eval decode [129, 2, 0, 44]
-- Except.error "X.690, 8.3.2"
```

**Use what a text defines.** The modules of the RFCs, of SEC 1 and of the ITU's directories are in the library, as `Crypto.Modules.all` has them; `Crypto.Pkix.specOf` reads some of them together:

```lean
import Crypto.Pkix.Modules
import Crypto.Ber.Decode

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-- What some octets are as a type of RFC 5280, or the clause that is against them. -/
def inCertificates (module type : String) (octets : List UInt8) : Except String Val := do
  let spec := specOf ["PKIX1Explicit88", "PKIX1Implicit88"]
  let type ← (spec.type? module type).mapError (·.what)
  (Crypto.Ber.read? spec .distinguished type ⟨octets.toArray⟩).mapError (·.rule)

-- The bits of a key's usage, in a certificate for signatures alone:
#eval (inCertificates "PKIX1Implicit88" "KeyUsage" [3, 2, 7, 0x80]).toOption.map fun
  | .bits own => own
  | _ => []
-- some [true]
#eval (inCertificates "PKIX1Explicit88" "Validity" [0x30, 0]).toOption.isSome
-- false
```

`Spec.of` takes several modules that import from each other, `Spec.wrong` says what the texts are against in them, and `Val` has the forms of all values. The suite `crypto/modules` holds the library's modules to their texts. That what is read by DER is written back as it was, is `Crypto.Ber.write_read`.

**Certificates.** `Crypto.Pkix.Certificate.read` takes the DER of one, `Crypto.Pkix.publicKeyOf` says what key it is for, and `Certificate.isFor` whom it names:

```lean
import Crypto.Test.Examples.Certificates

open Crypto.Pkix

/-- The second certificate that RFC 5280 prints, in its appendix C.2. -/
def printed : Option Certificate := (Certificate.read Crypto.Test.Examples.Certificates.entity).toOption

#eval printed.map (·.serial)
-- some 18
#eval printed.map (·.isCa)
-- some false
#eval printed.map (·.isFor (.mail "end.entity@example.com"))
-- some true
#eval printed.map (·.isFor (.dns "example.com"))
-- some false
```

`Crypto.Pkix.validate` says whether certificates are a valid path from an anchor at some time, or which rule of RFC 5280, 6.1 stops it at which of them. `findPath` looks for a path among certificates, with what a browser asks besides (`PathRule`). Revocation lists are in `revocationStatus`, and `Certificate.departures` has what the profile of RFC 5280 asks of whoever makes a certificate. Time, the anchors and the lists are arguments. Strings of names with other characters than ASCII need a `Preparation` that knows Unicode, which is an argument too.

**Keys.** `publicKeyOfPem` and `privateKeyOfPem` read keys from text, `publicKeyOfInfo` and `privateKeyOfInfo` from DER, `toPem` and `toDer` write them, and `agree?` makes the secret of two keys. This private key is the first one that RFC 8410 prints in its section 7:

```lean
import Crypto.Pkix.Agreement
import Crypto.Pkix.Formats

open Crypto Crypto.Pkix

def text : String := "-----BEGIN PRIVATE KEY-----\nMC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC\n-----END PRIVATE KEY-----\n"

/-- The public key of a private one, as text. -/
def publicHalf (own : String) : Option String := do
  let key ← (privateKeyOfPem own).toOption
  (← key.publicKey?).toPem.toOption

#eval (publicHalf text).map (·.splitOn "\n")
-- some ["-----BEGIN PUBLIC KEY-----", "MCowBQYDK2VwAyEAGb9ECWmEzf6FQbrBZ9w7lshQhqowtrbLDFw4rXAxZuE=",
--  "-----END PUBLIC KEY-----", ""]

-- Two keys have the same secret from either side:
def a : PrivateKey := .x25519 (ofNatLE 32 1234567)
def b : PrivateKey := .x25519 (ofNatLE 32 7654321)
#eval (b.publicKey?.bind (agree? a ·)) == (a.publicKey?.bind (agree? b ·))
-- true
```

**Diffie-Hellman modulo a prime.** `Crypto.Curve.Gen.Groups` has the 13 groups that RFC 2409, RFC 3526 and RFC 7919 name, and `Crypto.Group.Pkcs3` the two phases of PKCS #3, which is what Node's `DiffieHellman` does:

```lean
import Crypto.Curve.Gen.Groups

open Crypto Crypto.Group

-- The group that Node calls modp14, and one of TLS.
#eval [modp14, ffdhe2048].map fun own => (own.number, own.bits, own.g, own.isRight)
-- [(14, 2048, 2, true), (256, 2048, 2, true)]

def group : Pkcs3 := modp14.pkcs3

-- Each side sends its public value, and raises the other one to its own private value.
#eval do
  let (a, b) := (2 ^ 224 + 1234567, 2 ^ 224 + 7654321)
  let (one, other) := (← group.secretKey a (← group.publicValue b), ← group.secretKey b (← group.publicValue a))
  return (one == other, one.size)
-- some (true, 256)
```

There are keys of RSA, DSA, Diffie-Hellman with both kinds of parameters, all curves, Ed25519, Ed448, X25519, X448, ML-DSA, SLH-DSA and ML-KEM. `Crypto.Pkix.Passwords` has private keys under a password (PBES2 with PBKDF2 or scrypt, and AES, Triple DES, Camellia, ARIA or SM4), and `Crypto.Encoding.Base` the bases 64, 32 and 16.

**JSON Web Keys, signatures and tokens.** `WebKey.read` and `WebKey.write` are for keys, `Jws.readCompact`, `Jws.readJson` and `Jws.check` for signatures, and `Token.read` and `Token.write` for tokens. Who checks one says what is acceptable: nothing is taken that nothing secures, and no parameter that the header calls critical, unless an argument says so. This key signs a text, and its public half checks that:

```lean
import Crypto.Jose.Tokens

open Crypto Crypto.Jose

/-- The first key that RFC 8037 prints, in its appendix A.1. -/
def printed : String := "{\"kty\":\"OKP\",\"crv\":\"Ed25519\",\"d\":\"nWGxne_9WmC6hEr0kuwsxERJxWl7MmkZcDusAxyuf2A\",\"x\":\"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo\"}"

def own : Option WebKey := (WebKey.read printed).toOption
def half : Option WebKey := own.bind fun own => own.material.public?.map fun key => { material := .publicKey key }

-- What the key's name is made of (RFC 7638), which is the same for both halves:
#eval half.bind (·.material.thumbprintInput)
-- some "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo\"}"

/-- A token that ends at second 100. -/
def token : Option String := Token.write "{\"iss\":\"me\",\"exp\":100}" "{\"alg\":\"EdDSA\"}" own

/-- Who wrote a token, for somebody who has the public key, at some time. -/
def issuer (now : Nat) : Option String := do
  let claims := (← (Token.read (← token) half.toList).toOption).claims
  if (claims.wrong? now).isNone then claims.issuer else none

#eval issuer 99
-- some "me"
#eval issuer 100
-- none
```

`Crypto.Jose.CoseKeys` reads and writes keys of COSE, which is what an authenticator of Web Authentication gives, and `Crypto.Encoding.Cbor` and `Crypto.Encoding.Json` have what they are written in.

**Read and write messages of CMS** (RFC 5652, and PKCS #7 before it), which signed mail, signed documents and the encryption of PDF with certificates are made of. Somebody signs here, and an envelope goes to whoever knows a password:

```lean
import Crypto.Cms.Enveloped

open Crypto
open Crypto.Cms
open Crypto.Pkix (AlgorithmIdentifier PrivateKey idEd25519)

def sha256 : AlgorithmIdentifier := { algorithm := [2, 16, 840, 1, 101, 3, 4, 2, 1] }
def key : PrivateKey := .ed25519 (zeros 32)
def signer : Signer := { identifier := .subjectKey "me".toUTF8, key, digestAlgorithm := sha256, signatureAlgorithm := { algorithm := idEd25519 } }

/-- Signed and written, and then read and checked with the signer's public key. -/
def isSigned : Option Bool := do
  let message ← (SignedData.make "Hello".toUTF8 [signer] >>= fun own => (Message.signed own).write).toOption
  let .ok (.signed own) := Message.read message | none
  let content ← own.content.content
  return own.signers.all fun one => (key.publicKey?.map fun half => (one.verify (some own.content.type) content half).toBool).getD false

/-- An envelope with a key for its content that somebody has drawn, and what a reader with a password finds in it. -/
def opened (password : String) : Option String := do
  let cipher : ContentCipher := .of (.of128 .aes 16) (zeros 16)
  let to : To := .password "open sesame".toUTF8 (some (.pbkdf2 { salt := "salt".toUTF8, iterations := 1000 })) (.twice cipher) (zeros 12)
  let message ← (EnvelopedData.make "Hello".toUTF8 ("0123456789abcdef".toUTF8) cipher [to] >>= fun own => (Message.enveloped own).write).toOption
  match openEnvelope message { passwords := [password.toUTF8] } with
  | .content _ own => String.fromUTF8? own
  | .notForReader => none
  | .fault why => some why.what

#eval isSigned
-- some true
#eval [opened "open sesame", opened "open barley"]
-- [some "Hello", none]
```

`openEnvelope` says which of three things holds: here is the content, nothing in the message is for this reader, or something in it can't be read, with the name of an algorithm that this library doesn't have. A reader has certificates with their private keys, keys with names, and passwords.

**Ask whether a certificate was revoked** with OCSP (RFC 6960, RFC 9919). Somebody asks about a certificate that the issuer with the key 1 has signed, a responder answers, and the answer is checked at a time. Nobody here has a network: `Crypto.Ocsp.Http` says what goes over HTTP.

```lean
import Crypto.Ocsp.Http
import Crypto.Pkix.Certificate

open Crypto
open Crypto.Ocsp
open Crypto.Pkix (PrivateKey idEd25519 publicKeyOf momentAt)

def now := momentAt 2027 1 15 12 0 0

/-- What a client gets to know of a certificate from the responder of its issuer, for which a serial number may be revoked. -/
def ask (certificate issuer : Pkix.Certificate) (key : PrivateKey) (revoked : List Int) : Option String := do
  let request ← (Request.make [(certificate, issuer)] >>= (·.write)).toOption
  let responder : Responder :=
    { issuer, signer := issuer, key, algorithms := [{ algorithm := idEd25519 }], revoked := revoked.map (·, now - 3600, none), thisUpdate := now - 60, nextUpdate := some (now + 86400) }
  let .basic response := responder.answer request now | none
  let some (.ok issuerKey) := publicKeyOf issuer.key | none
  let .ok answer := response.status certificate issuer issuerKey now | none
  return match answer.status with
    | .good => "good"
    | .revoked .. => "revoked"
    | .unknown => "unknown"

#eval (httpRequest "http://ocsp.example.com" "a request".toUTF8).address
-- "http://ocsp.example.com/YSByZXF1ZXN0"
#eval httpDate now
-- "Fri, 15 Jan 2027 12:00:00 GMT"
```

**Keep a key and its certificate in one file** under a password (PKCS #12, RFC 7292), and open it again. What is drawn, the salt and the vector, is an argument.

```lean
import Crypto.Pkcs12.File

open Crypto
open Crypto.Pkcs12
open Crypto.Pkix (PrivateKey AlgorithmIdentifier nullParameters)

def sha256 : AlgorithmIdentifier := { algorithm := Rsa.DigestAlgorithm.sha256.oid, parameters := some nullParameters }

/-- The file with a key under a password, and its certificate beside it. -/
def save (key : PrivateKey) (certificate : Pkix.Certificate) (password : String) (salt iv : ByteArray) : Option ByteArray := do
  let by_ : Encryption := .pbes2 { derivation := .pbkdf2 { salt, iterations := 600000, prf := [1, 2, 840, 113549, 2, 9] }, cipher := .of (.of128 .aes 32) iv }
  let held ← (shroud key by_ (.of password)).toOption
  let file ← (make [([(.certificate certificate.encoded, [])], .password by_), ([(held, [])], .open_)] (.mac sha256 salt 600000) (.of password)).toOption
  file.write.toOption

/-- The key of such a file with its certificate, and the other certificates in it. -/
def load (file : ByteArray) (password : String) : Option ((PrivateKey × Option Pkix.Certificate) × List Pkix.Certificate) := do
  let (some pair, others) := (← (openFile file (Password.formsOf (some password))).toOption).pair | none
  return (pair, others)

#eval (passwordOctets "ab").toList
-- [0, 97, 0, 98, 0, 0]
#eval match openFile .empty [.of "secret"] with | .ok _ => "a file" | .error why => why.rule
-- "X.690, 8.1.1.1"
```

**Prove when something was there** with a time stamp (RFC 3161). A client asks, an authority answers, and the client checks that the answer is one to its request; the time, the serial number and the key are arguments.

```lean
import Crypto.Tsp.Accept

open Crypto
open Crypto.Tsp
open Crypto.Pkix (idEd25519 momentAt)

def request : Request := { imprint := .of "a contract".toUTF8, nonce := some 20270102, wantsCertificate := true }

/-- The time at which an authority says that it has seen the contract, if the client takes its answer. -/
def stampBy (authority : Authority) (time : StampTime) (serial : Int) : Option StampTime := do
  let response := authority.answer (← request.write.toOption) (some time) serial
  let (token, _) ← (response.accept request).toOption
  return token.info.time

#eval (request.write >>= Request.read).toOption.map fun own => (own.nonce, own.wantsCertificate)
-- some (some 20270102, true)
#eval ({ second := momentAt 1992 7 22 13 21 0, fraction := [3] } : StampTime).micros
-- 711811260300000
```

`Tsp.validate` says whether a signature of CMS counts at the time that its stamps prove, and by which certificates.

**Say more than who signed** with the attributes of an advanced signature (EN 319 122-1): where and as whom somebody signed, to what they commit, by which policy, and of which type the content is. A signature can have a copy of its own algorithms too, so that nobody puts weaker ones in their place (RFC 6211).

```lean
import Crypto.Cms.Advanced

open Crypto
open Crypto.Cms
open Crypto.Pkix (AlgorithmIdentifier PrivateKey idEd25519)

def sha256 : AlgorithmIdentifier := { algorithm := [2, 16, 840, 1, 101, 3, 4, 2, 1] }
def ed25519 : AlgorithmIdentifier := { algorithm := idEd25519 }
def key : PrivateKey := .ed25519 (zeros 32)

/-- A text in DER with a tag around it: here the place where somebody signs, and the type of what they sign. -/
def tagged (tag : UInt8) (own : ByteArray) : ByteArray := ⟨#[tag, own.size.toUInt8]⟩ ++ own
def place : Attribute := { type := Advanced.location.oid, values := [tagged 0x30 (tagged 0xA1 (tagged 12 "Paris".toUTF8))] }
def medium : Attribute := { type := Advanced.mimeType.oid, values := [tagged 12 "text/plain".toUTF8] }

/-- A message that says both, and that protects its algorithms. -/
def message : Option SignedData := do
  let copy ← (AlgorithmProtection.attribute { digest := sha256, signature := some ed25519 }).toOption
  (SignedData.make "Hello".toUTF8 [{ identifier := .subjectKey "me".toUTF8, key, digestAlgorithm := sha256, signatureAlgorithm := ed25519, attributes := some [place, medium, copy] }]).toOption

/-- What a reader finds of the signature, or the rule that an attribute breaks. -/
def said (own : SignedData) : Except String (Option String × Option String) := match own.advancedFacts with
  | .ok [(facts, _)] => .ok (facts.mimeType, facts.location.bind (·.locality) |>.map fun text => .ofList (text.map Char.ofNat))
  | .ok _ => .error "one signature was asked for"
  | .error why => .error why.rule

#eval message.map said
-- some (Except.ok (some "text/plain", some "Paris"))
#eval message.map fun own => said { own with signers := own.signers.map fun one => { one with signedAttributes := some [{ medium with values := [tagged 12 "plain".toUTF8] }] } }
-- some (Except.error "EN 319 122-1, 5.2.4.2")
```

`Evidence.withMaterial` puts the certificates, lists and answers that a message brings (RFC 5652, 10.2; RFC 5940) in front of those that you have, and `Evidence.judge` says of a certificate whether it is good, bad, or whether something is missing to tell.

**Prove something about it:**

```lean
import Crypto.Cipher.ChaCha20Poly1305

open Crypto

/-- What was encrypted is what comes out again, for every key and every text. -/
example (key nonce text aad sealed : ByteArray) (h : ChaCha20Poly1305.encrypt key nonce text aad = some sealed) :
    ChaCha20Poly1305.decrypt key nonce sealed aad = some text :=
  ChaCha20Poly1305.decrypt_encrypt h
```

There are also the message encryption of Web Push (`Crypto.Http.WebPush`) and the content coding it is made of (`Crypto.Http.Aes128Gcm`), RC4 for old files (`Crypto.Cipher.Rc4`), HKDF (`Crypto.Kdf.Hkdf`), ECDH on P-256, P-384 and P-521 (`Crypto.Curve.Ecdh`), X448 (`Crypto.Curve.X448`), the points of curve25519, edwards448 and their like by themselves, with RFC 7748's maps between them (`Crypto.Curve.Shapes`), RSA (`Crypto.Rsa.Schemes`, and in `Crypto.Rsa.More` decryption that gives another message for a wrong padding, X9.31's signatures and SP 800-56B's RSASVE), DSA (`Crypto.Dsa.Dsa`), ML-DSA (`Crypto.Lattice.MlDsa`) and SLH-DSA (`Crypto.HashBased.SlhDsa`).

**Not there yet:** timestamps of certificates and TLS; the [plan](specs/063-cryptography/plan.md) has the whole list. This library says what the right answers are, to compare with and to prove things about. It isn't made to keep secrets from somebody who measures how long it takes.

- [Spec 063](specs/063-cryptography/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Crypto/` is its library, `Crypto`. It imports nothing but Lean's own library.
- `crates/cipher-tables` reads the tables of ciphers and hash functions from the texts that print them, into `lean/Crypto/Cipher/Gen/`.
- `crates/asn1-gen` reads the grammar and the tables of ASN.1 from the ITU's texts, and the modules that the texts of cryptography print. What it writes is in `lean/Crypto/Gen/`.
- `crates/crypto-vectors` reads the test vectors that others publish, and `lean/Crypto/Run/` answers them. `tests/expectations/` has what does not pass, and why.
- `spec-data/` has the notices of the texts that the project quotes, and is for what it transcribes from them.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Crypto
cargo xtask full-check --cycle --sub-project crypto
```

To run the vectors of NIST, the older and the newer ones, and of Project Wycheproof:

```
cargo xtask fetch --sub-project crypto
cargo xtask conformance crypto/cavp
cargo xtask conformance crypto/acvp
cargo xtask conformance crypto/wycheproof
```

That is every case. With `--landing` a suite runs what a landing waits for: of each operation with the same choices, and of each file, the shortest case, the longest and one between them.

To run what OpenSSL, BLAKE2's authors and SipHash's authors test with:

```
cargo xtask conformance crypto/evp
```

To look for paths among the certificates of C2SP's x509-limbo and NIST's PKITS:

```
cargo xtask conformance crypto/x509
```

To read the keys, certificates, signatures, tokens and items of CBOR that the texts themselves print, and to compute their examples with every number between the input and the output:

```
cargo xtask conformance crypto/printed
```

The library's own tests run while it builds, but for some that take Lean's interpreter too long. The compiled program answers those:

```
cargo xtask conformance crypto/held
```

Whoever writes a text's Lean first writes down inputs on either side of what a sentence asks for, in `spec-data/<text>/<version>/examples.txt`, and OpenSSL says what is right (spec 006 FR17):

```
cargo xtask examples --ask sp800-38d
cargo xtask conformance crypto/examples
```
