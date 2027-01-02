import Crypto.Cipher.Cts
import Crypto.Cipher.GcmSiv
import Crypto.Cipher.Named
import Crypto.Cipher.Ocb
import Crypto.Cipher.Xts
import NodeHost.Gen.OpensslNames

/-!
# What a cipher on its way keeps

An `EVP_CIPHER_CTX` ([`crypto/evp/evp_local.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_local.h)) has for its cipher what the provider keeps, and each family of ciphers keeps other things: most are in
[`ciphercommon.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/include/prov/ciphercommon.h), and the others in the header beside each file that `NodeHost.Openssl.Modes` names. What a mode computes is `Crypto`'s, which has it from its standard; here is where a message is when it
comes in pieces.
-/

namespace NodeHost.Openssl

open Crypto (Block BlockCipher AnyCipher)

/-- What a cipher of the provider does with a block cipher, or without one. -/
inductive Mode where
  | null
  | ecb | cbc | ofb | ctr
  /-- CFB with segments of a block, of 8 bits and of one. -/
  | cfb | cfb8 | cfb1
  /-- CBC with ciphertext stealing. -/
  | stealing
  | xts
  /-- AES key wrap, with padding or without, and with the inverse cipher. -/
  | wrap (pads isInverse : Bool)
  /-- The key wrap of Triple DES (RFC 3217). -/
  | tripleWrap
  | gcm | ccm | ocb | siv | gcmSiv
  | chacha | chachaPoly
  /-- CBC and a code for the records of TLS. -/
  | withCode
deriving DecidableEq, Repr, Inhabited

/-- The mode of a cipher of the provider, by its mode `EVP_CIPH_…_MODE`, its flags and its name. -/
def modeOf (own : Gen.Cipher) : Mode :=
  let name := own.names.headD ""
  match own.mode with
  | 0 => if name == "ChaCha20" then .chacha else if name == "ChaCha20-Poly1305" then .chachaPoly else .null
  | 1 => .ecb
  | 2 => if own.flags / 4 % 2 = 1 then .stealing else if own.flags / 8 % 2 = 1 then .withCode else .cbc
  | 3 => if name.endsWith "CFB1" then .cfb1 else if name.endsWith "CFB8" then .cfb8 else .cfb
  | 4 => .ofb
  | 5 => .ctr
  | 6 => .gcm
  | 7 => .ccm
  | 0x10001 => .xts
  | 0x10002 => if name == "DES3-WRAP" then .tripleWrap else .wrap (own.ivBits = 32) (own.flags / 0x200 % 2 = 1)
  | 0x10003 => .ocb
  | 0x10004 => .siv
  | _ => .gcmSiv

/-- The block cipher under it, by the name that `Crypto` has for it. -/
def blocksOf (own : Gen.Cipher) : String :=
  let name := own.names.headD ""
  if name.startsWith "AES" then "aes" else if name.startsWith "ARIA" then "aria" else if name.startsWith "CAMELLIA" then "camellia" else if name.startsWith "SM4" then "sm4"
  else if name.startsWith "DES-EDE3" || name == "DES3-WRAP" then "des-ede3" else "des-ede"

/-- What there is of a vector for a message: none yet, one that somebody has given, one that a message goes on with, and one whose message is over (`IV_STATE_…`). Another key takes the ground from under a message that goes on. -/
inductive VectorState where
  | none | given | used | over | lost
deriving DecidableEq, Repr, Inhabited

/-- What most ciphers keep (`PROV_CIPHER_CTX`). -/
structure PlainState where
  encrypts : Bool := false
  keySize : Nat
  vectorSize : Nat
  /-- The block cipher under the key. -/
  cipher : Option AnyCipher := none
  /-- The one for the tweaks of XTS. -/
  tweaks : Option BlockCipher := none
  /-- Whether the key came for encryption: with most block ciphers, it then does nothing else. -/
  encryptsByKey : Bool := false
  /-- The key itself, for ChaCha20. -/
  key : ByteArray := .empty
  /-- The vector with which the next block begins, and the one that somebody gave. -/
  vector : ByteArray := .empty
  original : ByteArray := .empty
  hasVector : Bool := false
  pads : Bool := true
  /-- What has come of a block that isn't whole yet, or of a segment or a block of the key stream that isn't used up. -/
  input : ByteArray := .empty
  /-- Whether a text has come, for a cipher that takes only one. -/
  hasUpdated : Bool := false
  /-- Whether the length of a text is in bits, for CFB with segments of one. -/
  usesBits : Bool := false
  stealing : Crypto.Cts.Variant := .cs1
  standard : Crypto.Xts.Standard := .ieee

/-- GCM (`PROV_GCM_CTX`). -/
structure GcmState where
  encrypts : Bool := false
  keySize : Nat
  vectorSize : Nat := 12
  cipher : Option BlockCipher := none
  vector : ByteArray := .empty
  state : VectorState := .none
  /-- How long the tag is, when somebody has given or made one. -/
  tagSize : Option Nat := none
  tag : ByteArray := Crypto.zeros 16
  aad : ByteArray := .empty
  /-- The pieces of the ciphertext, the last one first. -/
  text : List ByteArray := []
  /-- The counter block for the next block, and what of the one before has been used. -/
  counter : Block := .zero
  input : ByteArray := .empty

/-- CCM (`PROV_CCM_CTX`, `CCM128_CONTEXT`). -/
structure CcmState where
  encrypts : Bool := false
  keySize : Nat
  /-- How many bytes the length of a text has, and how many the tag has. -/
  l : Nat := 8
  m : Nat := 12
  cipher : Option BlockCipher := none
  vector : ByteArray := .empty
  hasVector : Bool := false
  hasTag : Bool := false
  hasLength : Bool := false
  /-- The tag that somebody has given. -/
  tag : ByteArray := Crypto.zeros 16
  /-- The first block, whose flags are made with the key, and the code as far as it is. -/
  first : ByteArray := Crypto.zeros 16
  code : ByteArray := Crypto.zeros 16

/-- OCB (`PROV_AES_OCB_CTX`). -/
structure OcbState where
  encrypts : Bool := false
  keySize : Nat
  vectorSize : Nat := 12
  tagSize : Nat := 16
  cipher : Option BlockCipher := none
  vector : ByteArray := .empty
  state : VectorState := .none
  tag : ByteArray := Crypto.zeros 16
  /-- What has come of a block that isn't whole yet, of the text and of what is only authenticated. -/
  input : ByteArray := .empty
  aadInput : ByteArray := .empty
  /-- The offset behind the last block, how many blocks there were, and the pieces of the plaintext and of the other data, the last one first. -/
  offset : Block := .zero
  blocks : Nat := 0
  text : List ByteArray := []
  aad : List ByteArray := []

/-- SIV (`PROV_AES_SIV_CTX`, `SIV128_CONTEXT`). -/
structure SivState where
  encrypts : Bool := false
  keySize : Nat
  /-- The ciphers for the code and for the key stream. -/
  ciphers : Option (BlockCipher × BlockCipher) := none
  /-- The strings that are only authenticated, the last one first. -/
  aad : List ByteArray := []
  tag : ByteArray := Crypto.zeros 16
  /-- Whether the last text went well. -/
  isDone : Bool := false
  /-- How many texts may come, and nothing for any number. -/
  left : Option Nat := some 0

/-- GCM-SIV (`PROV_AES_GCM_SIV_CTX`). -/
structure GcmSivState where
  encrypts : Bool := false
  keySize : Nat
  key : ByteArray
  vector : ByteArray := Crypto.zeros 12
  aad : ByteArray := .empty
  /-- The tag that was made, and the one that somebody has given. -/
  tag : ByteArray := Crypto.zeros 16
  given : ByteArray := Crypto.zeros 16
  hasGiven : Bool := false
  hasMade : Bool := false
  hasEncrypted : Bool := false
  hasDecrypted : Bool := false
  takesMany : Bool := false

/-- ChaCha20 with Poly1305 (`PROV_CHACHA20_POLY1305_CTX`). -/
structure ChaChaPolyState where
  encrypts : Bool := false
  key : ByteArray := Crypto.zeros 32
  vector : ByteArray := Crypto.zeros 12
  /-- Whether a message has begun (`mac_inited`). -/
  hasBegun : Bool := false
  aad : ByteArray := .empty
  /-- The pieces of the ciphertext, the last one first, and how many bytes they have. -/
  text : List ByteArray := []
  count : Nat := 0
  tag : ByteArray := Crypto.zeros 16
  tagSize : Nat := 0

inductive CipherState where
  | null
  | plain (own : PlainState)
  | gcm (own : GcmState)
  | ccm (own : CcmState)
  | ocb (own : OcbState)
  | siv (own : SivState)
  | gcmSiv (own : GcmSivState)
  | chachaPoly (own : ChaChaPolyState)

/-- A cipher on its way: an `EVP_CIPHER_CTX`. -/
structure Ciphering where
  /-- The cipher, by its place among those of the provider. -/
  cipher : Option Nat := none
  state : Option CipherState := none
  encrypts : Bool := false
  flags : UInt32 := 0
  /-- The lengths of key and vector, as far as somebody has asked for them: 0, or -1, before that. -/
  keyLength : Int32 := 0
  vectorLength : Int32 := -1
deriving Inhabited

end NodeHost.Openssl
