import Crypto.Hash.Cshake
import Crypto.Kdf.Argon2
import NodeHost.Openssl.CipherState

/-!
# What a code and a derivation on their way keep

An `EVP_MAC_CTX` and an `EVP_KDF_CTX` ([`crypto/evp/evp_local.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_local.h)) have for their algorithm what the provider keeps, a structure at the head of each file that `NodeHost.Openssl.Codes` and
`NodeHost.Openssl.Derivations` name. A message is kept in pieces, the last one first, and `Crypto` computes from all of it at the end.
-/

namespace NodeHost.Openssl

open Crypto (AnyCipher)

/-- HMAC (`hmac_data_st` and its `HMAC_CTX`). A digest stands for its place among those of the provider. -/
structure HmacState where
  /-- The digest that the settings name, which the next key comes with. -/
  named : Option Nat := none
  /-- The digest that the code says to have, and the one with which its key came: the first one has changed already when somebody has given one that is refused. -/
  digest : Option Nat := none
  keyed : Option Nat := none
  key : ByteArray := .empty
  pieces : List ByteArray := []
  hasEnded : Bool := false

/-- CMAC (`cmac_data_st` and its `CMAC_CTX`). -/
structure CmacState where
  /-- The cipher that the settings name, until a key takes it over, and the one that the code has. -/
  named : Option Nat := none
  cipher : Option Nat := none
  /-- That cipher under a key. -/
  keyed : Option AnyCipher := none
  pieces : List ByteArray := []
  hasEnded : Bool := false

/-- KMAC (`kmac_data_st`): key and customization as encode_string of SP 800-185 makes them. -/
structure KmacState where
  /-- Whether it is KMAC-256, and not KMAC-128. -/
  isLong : Bool
  size : Nat
  isXof : Bool := false
  key : Option ByteArray := none
  custom : Option ByteArray := none
  /-- The message with what a beginning puts in front of it. -/
  pieces : Option (List ByteArray) := none
  hasEnded : Bool := false

/-- How many bytes of a message go into the sponge at once. -/
def KmacState.rate (own : KmacState) : Nat := (if own.isLong then Crypto.Sha3.Strength.s256 else .s128).rate

/-- BLAKE2 with a key (`blake2_mac_data_st`). -/
structure Blake2State where
  /-- Whether it is BLAKE2b, and not BLAKE2s. -/
  isLong : Bool
  size : Nat
  key : ByteArray := .empty
  custom : ByteArray := .empty
  salt : ByteArray := .empty
  /-- What was there when it began: the size, the key, the customization, the salt, and the pieces of the message. -/
  begun : Option (Nat × ByteArray × ByteArray × ByteArray × List ByteArray) := none

/-- The longest key and digest, and the longest salt and customization. -/
def Blake2State.most (own : Blake2State) : Nat × Nat := if own.isLong then (64, 16) else (32, 8)

/-- Poly1305 (`poly1305_data_st`). -/
structure Poly1305State where
  key : Option ByteArray := none
  pieces : List ByteArray := []
  hasUpdated : Bool := false
  hasEnded : Bool := false

/-- SipHash (`siphash_data_st`). -/
structure SipHashState where
  /-- The rounds that somebody has asked for, and 0 for the usual ones. -/
  c : Nat := 0
  d : Nat := 0
  /-- 0 before there is a key or somebody has said a size. -/
  size : Nat := 0
  /-- The last key, with the rounds that were there then. -/
  keyed : Option (Nat × Nat × ByteArray) := none
  /-- Whether the message under way has that key, and whether somebody has changed the size in the middle of it. -/
  isBegun : Bool := false
  isLost : Bool := false
  pieces : List ByteArray := []

inductive CodeState where
  | hmac (own : HmacState)
  | cmac (own : CmacState)
  | gmac (own : Ciphering)
  | kmac (own : KmacState)
  | blake2 (own : Blake2State)
  | poly1305 (own : Poly1305State)
  | siphash (own : SipHashState)

/-- An algorithm of the provider, by its place, and the library context that it comes from: the number of its item, and nothing for that of the process. -/
structure Fetched where
  place : Nat
  context : Option Nat := none
deriving Inhabited

/-- A code on its way: an `EVP_MAC_CTX`. -/
structure Coding where
  code : Fetched
  state : CodeState

/-- HKDF (`KDF_HKDF`). -/
structure HkdfState where
  /-- 0 is extraction and expansion, 1 only the first, 2 only the second. -/
  mode : Nat := 0
  digest : Option Nat := none
  key : Option ByteArray := none
  salt : Option ByteArray := none
  info : ByteArray := .empty

/-- PBKDF2 (`KDF_PBKDF2`). -/
structure Pbkdf2State where
  digest : Option Nat := none
  password : Option ByteArray := none
  salt : Option ByteArray := none
  iterations : Nat := 2048
  /-- Whether the least sizes of SP 800-132 count. -/
  isStrict : Bool := false

/-- scrypt (`KDF_SCRYPT`). -/
structure ScryptState where
  /-- The query with which its digest is fetched, and whether it is. -/
  query : Option String := none
  hasDigest : Bool := false
  password : Option ByteArray := none
  salt : Option ByteArray := none
  n : Nat := 2 ^ 20
  r : Nat := 8
  p : Nat := 1
  most : Nat := 1025 * 2 ^ 20

/-- Argon2 (`KDF_ARGON2`). -/
structure Argon2State where
  kind : Crypto.Argon2.Kind
  query : Option String := none
  hasCode : Bool := false
  hasDigest : Bool := false
  password : Option ByteArray := none
  salt : Option ByteArray := none
  secret : Option ByteArray := none
  data : Option ByteArray := none
  size : Nat := 64
  passes : Nat := 3
  memory : Nat := 8
  lanes : Nat := 1
  threads : Nat := 1
  version : Nat := 0x13
  /-- Whether password and secret go as soon as they are used. -/
  forgets : Bool := false

inductive DerivationState where
  | hkdf (own : HkdfState)
  | pbkdf2 (own : Pbkdf2State)
  | scrypt (own : ScryptState)
  | argon2 (own : Argon2State)

/-- A derivation on its way: an `EVP_KDF_CTX`. -/
structure Deriving where
  derivation : Fetched
  state : DerivationState

end NodeHost.Openssl
