import Crypto.Hash.Blake2
import Crypto.Hash.Cshake
import Crypto.Mac.Cmac
import Crypto.Mac.Hmac
import Crypto.Mac.Poly1305
import Crypto.Mac.SipHash
import NodeHost.Openssl.Ciphers
import NodeHost.Openssl.Digests

/-!
# OpenSSL's message authentication codes

`EVP_MAC(3)` and `HMAC(3)`. What a code computes is `Crypto`'s, from its standard, and which settings it takes is on its page (`EVP_MAC-HMAC(7)` and the others). Which order of calls there may be is in `life_cycle-mac(7)`. What an algorithm
of the provider does with a wrong setting, and with calls that are not in that table, is from its own file: [`providers/implementations/macs/`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs), each above its part, and the contexts are from
[`crypto/evp/mac_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/mac_lib.c). `NodeHost.Calls.CodesTest` holds it to the release.
-/

namespace NodeHost.Openssl

open Node.Cpp (M Ptr load store undefined unsupported)
open Crypto

/-! ## What codes and derivations have in common -/

/-- The text that a parameter gives. -/
def textIn (own : Parameter) : String := .ofList ((own.data.getD .empty).toList.map fun b => Char.ofNat b.toNat)
/-- A text as a parameter. -/
def ofText (name text : String) : Parameter := let bytes := text.toUTF8; ⟨name, typeOfText, some bytes, bytes.size⟩

/-- The digest or the cipher that settings name (`ossl_prov_digest_load_from_params`, `ossl_prov_cipher_load_from_params` in [`provider_util.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/common/provider_util.c)), or the one from before when they name none, and whether
all went well. One that can't be had leaves none. -/
def chosen (kind : Kind) (name : String) (words : List Parameter) (context : Option Nat) (before : Option Nat) : M (Option Nat × Bool) := do
  let mut query := none
  if let some word := named words "properties" then
    if word.kind != typeOfText then return (before, false)
    query := some (textIn word)
  let some word := named words name | return (before, true)
  if word.kind != typeOfText then return (before, false)
  let found ← fetch kind (textIn word) query context
  return (found, found.isSome)

/-- Whether a digest gives as many bytes as somebody asks for (`EVP_MD_xof`), and its size. -/
def isExtendable (digest : Nat) : Bool := (Digests.saidAt digest).flags / 2 % 2 = 1
/-- `EVP_MD_get_size(3)` of a digest that may not be there. -/
def digestSize (digest : Option Nat) : M Nat := match digest with
  | some i => return (Digests.saidAt i).size
  | none => do
    raise ofDigests 159  -- `EVP_R_MESSAGE_DIGEST_IS_NULL`
    return 0
/-- The hash function of a digest, and nothing for one that gives no bytes. -/
def functionOf (digest : Nat) : M (Option Hash) := return (← Digests.functionAt digest).hash?

namespace Codes

def piecesOf (pieces : List ByteArray) : ByteArray := Modes.piecesOf pieces

/-! ## HMAC: [`hmac_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/hmac_prov.c), [`crypto/hmac/hmac.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/hmac/hmac.c) -/

/-- `HMAC_Init_ex(3)`: another digest needs a key, and one whose length somebody can choose is refused. -/
def beginHmac (own : HmacState) (key : Option ByteArray) (digest : Option Nat) : HmacState × Bool :=
  if digest.isSome && digest ≠ own.digest && key.isNone then (own, false) else
    let own := { own with digest := digest <|> own.digest }
    match own.digest with
    | none => (own, false)
    | some i => if isExtendable i then (own, false) else ({ own with key := key.getD own.key, keyed := if key.isSome then some i else own.keyed, pieces := [], hasEnded := false }, true)
/-- `hmac_setkey` -/
def keyHmac (own : HmacState) (key : Option ByteArray) : HmacState × Bool := if key.isSome || own.named.isSome then beginHmac own key own.named else (own, true)

/-- `hmac_set_ctx_params` -/
def setHmac (own : HmacState) (context : Option Nat) (words : List Parameter) : M (HmacState × Bool) := do
  let (digest, isRight) ← chosen .digest "digest" words context own.named
  let mut own := { own with named := digest }
  if !isRight then return (own, false)
  if let some word := named words "key" then
    if word.kind != typeOfOctets then return (own, false)
    if word.data.isNone && word.size ≠ 0 then undefined "a key that isn't there"
    let (next, isRight) := keyHmac own word.data
    own := next
    if !isRight then return (own, false)
  if let some word := named words "tls-data-size" then
    let some n ← word.asNumber (2 ^ 64) | return (own, false)
    if n ≠ 0 then unsupported "HMAC for the records of OpenSSL's own TLS"
  return (own, true)

/-- `HMAC_Update(3)`: a digest that has ended takes nothing more. -/
def updateHmac (own : HmacState) (piece : ByteArray) : M (HmacState × Bool) := do
  if own.digest.isNone then return (own, false)
  if piece.isEmpty then return (own, true)
  if own.hasEnded then
    raise ofDigests 189  -- `EVP_R_UPDATE_ERROR`
    return (own, false)
  return ({ own with pieces := piece :: own.pieces }, own.keyed.isSome)
/-- `HMAC_Final(3)` -/
def endHmac (own : HmacState) : M (HmacState × Option ByteArray) := do
  let (some _, some i) := (own.digest, own.keyed) | return (own, none)
  if own.hasEnded then
    raise ofDigests 188  -- `EVP_R_FINAL_ERROR`
    return (own, none)
  let code := match ← functionOf i with
    | some hash => Crypto.hmac hash own.key (piecesOf own.pieces)
    | none => .empty
  return ({ own with hasEnded := true }, some code)

/-! ## CMAC: [`cmac_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/cmac_prov.c), [`crypto/cmac/cmac.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/cmac/cmac.c) -/

/-- `CMAC_Init` with nothing: another message under the same key. -/
def againCmac (own : CmacState) : CmacState × Bool := if own.keyed.isNone then (own, false) else ({ own with pieces := [], hasEnded := false }, true)
/-- `cmac_setkey`, by `ossl_cmac_init`: the cipher that was named comes in without a key, or with one of its length. -/
def keyCmac (own : CmacState) (key : Option ByteArray) : M (CmacState × Bool) := do
  if key.isNone && own.named.isNone then return againCmac own
  let own := { own with named := none, cipher := own.named <|> own.cipher, keyed := none, pieces := [], hasEnded := false }
  let some key := key | return (own, true)
  let some about := own.cipher.bind (Ciphers.provided[·]?) | return (own, false)
  if modeOf about = .withCode then unsupported "a cipher for the records of OpenSSL's own TLS"
  if about.mode ≠ 2 then undefined "a code over a cipher that it has refused"
  if key.size * 8 ≠ about.keyBits then
    raise ofDigests Ciphers.invalidKeyLength
    return (own, false)
  return ({ own with keyed := Modes.underKey about key }, true)

/-- `cmac_set_ctx_params` -/
def setCmac (own : CmacState) (context : Option Nat) (words : List Parameter) : M (CmacState × Bool) := do
  let mut own := own
  if (named words "cipher").isSome then
    let (cipher, isRight) ← chosen .cipher "cipher" words context own.named
    own := { own with named := cipher }
    if !isRight then return (own, false)
    if (cipher.bind (Ciphers.provided[·]?)).any (·.mode ≠ 2) then return ← Modes.refused own 125  -- `PROV_R_INVALID_MODE`
  let some word := named words "key" | return (own, true)
  if word.kind != typeOfOctets then return (own, false)
  if word.data.isNone && word.size ≠ 0 then undefined "a key that isn't there"
  keyCmac own word.data

/-- Behind the end a message can't go on (`life_cycle-mac(7)`), and OpenSSL would take the code for a part of it. -/
def updateCmac (own : CmacState) (piece : ByteArray) : M (CmacState × Bool) := do
  if own.keyed.isNone then return (own, false)
  if piece.isEmpty then return (own, true)
  if own.hasEnded then undefined "a code that goes on behind its end"
  return ({ own with pieces := piece :: own.pieces }, true)
def endCmac (own : CmacState) : M (CmacState × Option ByteArray) := do
  let some cipher := own.keyed | return (own, none)
  if own.hasEnded then undefined "a code that ends twice"
  let message := piecesOf own.pieces
  return ({ own with hasEnded := true }, some (match cipher with | .of128 cipher => Cmac.mac cipher message | .of64 cipher => Cmac.mac cipher message))

/-! ## GMAC: [`gmac_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/gmac_prov.c)

GCM whose text is only authenticated (SP 800-38D, 3). All of it is a context of a cipher. -/

/-- `gmac_setkey` -/
def keyGmac (own : Ciphering) (key : ByteArray) : M (Ciphering × Bool) := do
  let (own, n) ← Ciphers.keyLength own
  if key.size ≠ n then return ← Modes.refused own Modes.invalidKeyLength
  Ciphers.beginOn own .null (some fun _ => return key) none 1

/-- `gmac_set_ctx_params` -/
def setGmac (own : Ciphering) (context : Option Nat) (words : List Parameter) : M (Ciphering × Bool) := do
  let mut own := own
  if (named words "cipher").isSome then
    let (some i, true) ← chosen .cipher "cipher" words context none | return (own, false)
    if (Ciphers.provided[i]?).any (·.mode ≠ 6) then return ← Modes.refused own 125  -- `PROV_R_INVALID_MODE`
    let (next, isRight) ← Ciphers.beginOn own (constant providedCipher i) none none 1
    own := next
    if !isRight then return (own, false)
  if let some word := named words "key" then
    if word.kind != typeOfOctets then return (own, false)
    let (next, isRight) ← match word.data with
      | some key => keyGmac own key
      | none => undefined "a key that isn't there"
    own := next
    if !isRight then return (own, false)
  if let some word := named words "iv" then
    if word.kind != typeOfOctets then return (own, false)
    let (next, isRight) ← Ciphers.lengthOn own (Int32.ofNat word.size)
    own := next
    if !isRight then return (own, false)
    let some vector := word.data | undefined "a vector that isn't there"
    return ← Ciphers.beginOn own .null none (some fun _ => return vector) 1
  return (own, true)

/-- A context that nobody has begun with decrypts, and `EVP_EncryptUpdate(3)` refuses it for that. -/
def encrypts (own : Ciphering) : M Bool := do
  if !own.encrypts then raise ofDigests 148  -- `EVP_R_INVALID_OPERATION`
  return own.encrypts
def updateGmac (own : Ciphering) (piece : ByteArray) : M (Ciphering × Bool) := do
  if piece.isEmpty then return (own, true)
  if !(← encrypts own) then return (own, false)
  let (own, done) ← Ciphers.updateOn own (some piece) piece.size false
  return (own, done.isSome)
def endGmac (own : Ciphering) : M (Ciphering × Option ByteArray) := do
  if !(← encrypts own) then return (own, none)
  let (own, done) ← Ciphers.finalOn own
  if done.isNone then return (own, none)
  Ciphers.tagOn own 16

/-! ## KMAC: [`kmac_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/kmac_prov.c)

SP 800-185, 4, with `Crypto.Sha3`'s encodings, for what a key that isn't there gives no text has. -/


/-- `kmac_setkey`: from 4 to 512 bytes. -/
def keyKmac (own : KmacState) (key : Option ByteArray) (size : Nat) : M (KmacState × Bool) := do
  if size < 4 || size > 512 then return ← Modes.refused own Modes.invalidKeyLength
  return ({ own with key := some (Sha3.bytepad ((key.map fun key => Sha3.encodeString (.ofBytes key)).getD (.ofBytes .empty)) own.rate) }, true)

/-- `kmac_set_ctx_params` -/
def setKmac (own : KmacState) (words : List Parameter) : M (KmacState × Bool) := do
  let mut own := own
  if let some word := named words "xof" then
    let some n ← word.asSigned | return (own, false)
    own := { own with isXof := n ≠ 0 }
  if let some word := named words "size" then
    let some n ← word.asNumber (2 ^ 64) | return (own, false)
    if n > 0xFFFFFF / 8 then return ← Modes.refused own 217  -- `PROV_R_INVALID_OUTPUT_LENGTH`
    own := { own with size := n }
  if let some word := named words "key" then
    let (next, isRight) ← keyKmac own word.data word.size
    own := next
    if !isRight then return (own, false)
  if let some word := named words "custom" then
    if word.size > 512 then return ← Modes.refused own 111  -- `PROV_R_INVALID_CUSTOM_LENGTH`
    own := { own with custom := word.data.map fun custom => (Sha3.encodeString (.ofBytes custom)).bytes }
  return (own, true)

/-- `kmac_init` -/
def beginKmac (own : KmacState) (key : Option ByteArray) (words : List Parameter) : M (KmacState × Bool) := do
  let (own, isRight) ← setKmac own words
  if !isRight then return (own, false)
  let (own, isRight) ← match key with
    | some bytes => keyKmac own key bytes.size
    | none => if own.key.isSome then pure (own, true) else Modes.refused own Modes.noKeySet
  let some key := own.key | return (own, false)
  if !isRight then return (own, false)
  let empty := (Sha3.encodeString (.ofBytes .empty)).bytes
  let own := { own with custom := own.custom <|> some empty }
  let first := Sha3.bytepad (.ofBytes ((Sha3.encodeString (.ofBytes "KMAC".toUTF8)).bytes ++ own.custom.getD empty)) own.rate
  return ({ own with pieces := some [key, first], hasEnded := false }, true)

def updateKmac (own : KmacState) (piece : ByteArray) : M (KmacState × Bool) := do
  if piece.isEmpty then return (own, true)
  if own.hasEnded then
    raise ofDigests 189  -- `EVP_R_UPDATE_ERROR`
    return (own, false)
  let some pieces := own.pieces | return (own, false)
  return ({ own with pieces := some (piece :: pieces) }, true)
/-- `kmac_final`: the length stands behind the message, or 0 for any length. -/
def endKmac (own : KmacState) : M (KmacState × Option ByteArray) := do
  let (own, isRight) ← updateKmac own (Sha3.rightEncode (if own.isXof then 0 else own.size * 8))
  if !isRight then return (own, none)
  let message := piecesOf (own.pieces.getD [])
  return ({ own with hasEnded := true }, some (if own.size = 0 then .empty else Sha3.keccak own.rate .custom message (8 * message.size) (8 * own.size)))

/-! ## BLAKE2: [`blake2_mac_impl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/blake2_mac_impl.c), [`blake2b_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/digests/blake2b_prov.c) -/


/-- `blake2_setkey` -/
def keyBlake2 (own : Blake2State) (key : Option ByteArray) (size : Nat) : M (Blake2State × Bool) := do
  if size > own.most.1 || size = 0 then return ← Modes.refused own Modes.invalidKeyLength
  let some key := key | undefined "a key that isn't there"
  return ({ own with key }, true)

/-- `blake2_mac_set_ctx_params` -/
def setBlake2 (own : Blake2State) (words : List Parameter) : M (Blake2State × Bool) := do
  let mut own := own
  if let some word := named words "size" then
    let n := (← word.asNumber (2 ^ 64)).getD 0
    if n < 1 || n > own.most.1 then return ← Modes.refused own 113  -- `PROV_R_NOT_XOF_OR_INVALID_LENGTH`
    own := { own with size := n }
  if let some word := named words "key" then
    let (next, isRight) ← keyBlake2 own word.data word.size
    own := next
    if !isRight then return (own, false)
  for (name, reason) in [("custom", 111), ("salt", 112)] do  -- `PROV_R_INVALID_CUSTOM_LENGTH`, `PROV_R_INVALID_SALT_LENGTH`
    if let some word := named words name then
      if word.size > own.most.2 then return ← Modes.refused own reason
      let bytes ← match word.data with
        | some bytes => pure bytes
        | none => if word.size = 0 then pure .empty else undefined "a text that isn't there"
      own := if name == "salt" then { own with salt := bytes } else { own with custom := bytes }
  return (own, true)

/-- `blake2_mac_init` -/
def beginBlake2 (own : Blake2State) (key : Option ByteArray) (words : List Parameter) : M (Blake2State × Bool) := do
  let (own, isRight) ← setBlake2 own words
  if !isRight then return (own, false)
  let (own, isRight) ← match key with
    | some bytes => keyBlake2 own key bytes.size
    | none => if own.key.isEmpty then Modes.refused own Modes.noKeySet else pure (own, true)
  if !isRight then return (own, false)
  return ({ own with begun := some (own.size, own.key, own.custom, own.salt, []) }, true)

/-- Without a beginning, and behind the end, a message goes nowhere. -/
def updateBlake2 (own : Blake2State) (piece : ByteArray) : Blake2State :=
  { own with begun := own.begun.map fun (size, key, custom, salt, pieces) => (size, key, custom, salt, piece :: pieces) }
def endBlake2 (own : Blake2State) : Blake2State × ByteArray := match own.begun with
  | none => (own, .empty)
  | some (size, key, personalization, salt, pieces) =>
    let (words, message) : Blake2.Parameters × ByteArray := ({ key, salt, personalization }, piecesOf pieces)
    ({ own with begun := none }, if own.isLong then Blake2.final UInt64 size words message else Blake2.final UInt32 size words message)

/-! ## Poly1305: [`poly1305_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/poly1305_prov.c) -/

def keyPoly1305 (own : Poly1305State) (key : Option ByteArray) (size : Nat) : M (Poly1305State × Bool) := do
  if key.isNone || size ≠ 32 then return ← Modes.refused own Modes.invalidKeyLength
  return ({ key }, true)
def setPoly1305 (own : Poly1305State) (words : List Parameter) : M (Poly1305State × Bool) := match named words "key" with
  | some word => keyPoly1305 own word.data word.size
  | none => return (own, true)
/-- `poly1305_init`: no key is for two messages (RFC 8439, 2.5). -/
def beginPoly1305 (own : Poly1305State) (key : Option ByteArray) (words : List Parameter) : M (Poly1305State × Bool) := do
  let (own, isRight) ← setPoly1305 own words
  if !isRight then return (own, false)
  match key with
  | some bytes => keyPoly1305 own key bytes.size
  | none => return (own, !own.hasUpdated)
def updatePoly1305 (own : Poly1305State) (piece : ByteArray) : M (Poly1305State × Bool) := do
  if own.key.isNone then return ← Modes.refused own Modes.noKeySet
  if own.hasEnded && !piece.isEmpty then undefined "a code that goes on behind its end"
  return ({ own with hasUpdated := true, pieces := piece :: own.pieces }, true)
def endPoly1305 (own : Poly1305State) : M (Poly1305State × Option ByteArray) := do
  let some key := own.key | Modes.refuse own Modes.noKeySet
  if own.hasEnded then undefined "a code that ends twice"
  return ({ own with hasUpdated := true, hasEnded := true }, Poly1305.mac key (piecesOf own.pieces))

/-! ## SipHash: [`siphash_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/macs/siphash_prov.c), [`crypto/siphash/siphash.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/siphash/siphash.c) -/

/-- `siphash_setkey`: 16 bytes, and nothing says what is wrong with others. -/
def keySipHash (own : SipHashState) (key : Option ByteArray) (size : Nat) : M (SipHashState × Bool) := do
  if size ≠ 16 then return (own, false)
  let some key := key | undefined "a key that isn't there"
  return ({ own with size := if own.size = 0 then 16 else own.size, keyed := some (if own.c = 0 then 2 else own.c, if own.d = 0 then 4 else own.d, key), isBegun := true, isLost := false, pieces := [] }, true)

/-- `siphash_set_params`: a code of 8 bytes or of 16, and 0 stands for 16. -/
def setSipHash (own : SipHashState) (words : List Parameter) : M (SipHashState × Bool) := do
  let mut own := own
  if let some word := named words "size" then
    let some n ← word.asNumber (2 ^ 64) | return (own, false)
    let n := if n = 0 then 16 else n
    if n ≠ 8 && n ≠ 16 then return (own, false)
    own := { own with size := n, isLost := own.isLost || (own.size ≠ 0 && own.size ≠ n && !own.pieces.isEmpty) }
  if let some word := named words "c-rounds" then
    let some n ← word.asNumber (2 ^ 32) | return (own, false)
    own := { own with c := n }
  if let some word := named words "d-rounds" then
    let some n ← word.asNumber (2 ^ 32) | return (own, false)
    own := { own with d := n }
  let some word := named words "key" | return (own, true)
  if word.kind != typeOfOctets then return (own, false)
  keySipHash own word.data word.size

/-- `siphash_init`: without a key the last one counts, and without any the code can't end. -/
def beginSipHash (own : SipHashState) (key : Option ByteArray) (words : List Parameter) : M (SipHashState × Bool) := do
  let (own, isRight) ← setSipHash own words
  if !isRight then return (own, false)
  match key with
  | some bytes => keySipHash own key bytes.size
  | none => return ({ own with isBegun := own.keyed.isSome, isLost := false, pieces := [] }, true)
/-- `siphash_final`, which changes nothing, so that the message can go on. -/
def endSipHash (own : SipHashState) : M (SipHashState × Option ByteArray) := match own.keyed, own.isBegun with
  | some (c, d, key), true => if own.isLost then undefined "another size in the middle of a message" else return (own, SipHash.mac c d key (piecesOf own.pieces) (own.size = 16))
  | _, _ => return (own, none)

/-! ## All of them -/

/-- `OSSL_FUNC_mac_newctx`, by the first name of a code. KMAC fetches its digest, and has its size. -/
def new (code : Fetched) : M (Option CodeState) := do
  let name := ((Gen.macs[code.place]?).bind (·.names.head?)).getD ""
  match name with
  | "HMAC" => return some (.hmac {})
  | "CMAC" => return some (.cmac {})
  | "GMAC" => return some (.gmac {})
  | "BLAKE2BMAC" => return some (.blake2 { isLong := true, size := 64 })
  | "BLAKE2SMAC" => return some (.blake2 { isLong := false, size := 32 })
  | "POLY1305" => return some (.poly1305 {})
  | "SIPHASH" => return some (.siphash {})
  | "KMAC-128" | "KMAC-256" =>
    let some i ← fetch .digest ("KECCAK-" ++ name) none code.context | return none
    return some (.kmac { isLong := name == "KMAC-256", size := (Digests.saidAt i).size })
  | _ => undefined "a code that is none"
-- Each has one.
#guard Gen.macs.all fun own => own.names.headD "" ∈ ["HMAC", "CMAC", "GMAC", "BLAKE2BMAC", "BLAKE2SMAC", "POLY1305", "SIPHASH", "KMAC-128", "KMAC-256"]

@[inline] def as_ {σ α : Type} (to_ : σ → CodeState) (own : M (σ × α)) : M (CodeState × α) := do
  let (own, done) ← own
  return (to_ own, done)

/-- `OSSL_FUNC_mac_set_ctx_params` -/
def set (own : CodeState) (context : Option Nat) (words : List Parameter) : M (CodeState × Bool) := match own with
  | .hmac own => as_ .hmac (setHmac own context words)
  | .cmac own => as_ .cmac (setCmac own context words)
  | .gmac own => as_ .gmac (setGmac own context words)
  | .kmac own => as_ .kmac (setKmac own words)
  | .blake2 own => as_ .blake2 (setBlake2 own words)
  | .poly1305 own => as_ .poly1305 (setPoly1305 own words)
  | .siphash own => as_ .siphash (setSipHash own words)

/-- `OSSL_FUNC_mac_init`: the settings first, and then the key, or the one from before. -/
def begin_ (own : CodeState) (context : Option Nat) (key : Option ByteArray) (words : List Parameter) : M (CodeState × Bool) := do
  match own with
  | .kmac own => return ← as_ .kmac (beginKmac own key words)
  | .blake2 own => return ← as_ .blake2 (beginBlake2 own key words)
  | .poly1305 own => return ← as_ .poly1305 (beginPoly1305 own key words)
  | .siphash own => return ← as_ .siphash (beginSipHash own key words)
  | _ => pure ()
  let (own, isRight) ← set own context words
  if !isRight then return (own, false)
  match own with
  | .hmac own => as_ .hmac (return if key.isSome then keyHmac own key else beginHmac own none none)
  | .cmac own => as_ .cmac (if key.isSome then keyCmac own key else return againCmac own)
  | .gmac own => as_ .gmac (match key with | some key => keyGmac own key | none => Ciphers.beginOn own .null none none 1)
  | own => return (own, false)

/-- `OSSL_FUNC_mac_update` -/
def update (own : CodeState) (piece : ByteArray) : M (CodeState × Bool) := match own with
  | .hmac own => as_ .hmac (updateHmac own piece)
  | .cmac own => as_ .cmac (updateCmac own piece)
  | .gmac own => as_ .gmac (updateGmac own piece)
  | .kmac own => as_ .kmac (updateKmac own piece)
  | .blake2 own => return (.blake2 (updateBlake2 own piece), true)
  | .poly1305 own => as_ .poly1305 (updatePoly1305 own piece)
  | .siphash own => return (.siphash { own with pieces := if piece.isEmpty then own.pieces else piece :: own.pieces }, true)

/-- `OSSL_FUNC_mac_final`: the code, and how many bytes it says that there are. -/
def final (own : CodeState) : M (CodeState × Option (ByteArray × Nat)) := do
  let sized {σ : Type} (to_ : σ → CodeState) (own : M (σ × Option ByteArray)) : M (CodeState × Option (ByteArray × Nat)) := do
    let (own, done) ← own
    return (to_ own, done.map fun code => (code, code.size))
  match own with
  | .hmac own => sized .hmac (endHmac own)
  | .cmac own => sized .cmac (endCmac own)
  | .gmac own => sized .gmac (endGmac own)
  | .kmac own => sized .kmac (endKmac own)
  | .blake2 own =>
    let (own, code) := endBlake2 own
    return (.blake2 own, some (code, own.size))
  | .poly1305 own => sized .poly1305 (endPoly1305 own)
  | .siphash own => sized .siphash (endSipHash own)

/-- The size, by `OSSL_FUNC_mac_get_ctx_params`. -/
def sizeOf (own : CodeState) : M Nat := match own with
  | .hmac own => digestSize own.digest
  | .cmac own => return ((own.cipher.bind (Ciphers.provided[·]?)).map (·.blockBits / 8)).getD 0
  | .gmac _ | .poly1305 _ => return 16
  | .kmac own => return own.size
  | .blake2 own => return own.size
  | .siphash own => return own.size

/-! ## The functions -/

/-- `EVP_MAC_fetch(3)`, `EVP_MAC_do_all_provided(3)` -/
def fetch_ (library name query : Ptr) : M Ptr := fetched providedCode .code library name query
def allProvided (call : (f own data : Ptr) → M Unit) (library f data : Ptr) : M Unit := do
  let context ← contextOf library
  for place in ← inOrder .code context do call f (ofFetched providedCode { place, context }) data

def says (own : Ptr) : M Gen.Algorithm := match (fetched? providedCode own).bind fun own => Gen.macs[own.place]? with
  | some says => return says
  | none => undefined "a code that is none"
/-- `EVP_MAC_get0_name(3)`, `EVP_MAC_get0_provider(3)`, `EVP_MAC_is_a(3)`, `EVP_MAC_names_do_all(3)` -/
def name (own : Ptr) : M Ptr := do textOf ((← says own).names.headD "")
def providerOf (own : Ptr) : M Ptr := do
  let _ ← says own
  return provider
def isA (own name : Ptr) : M Int32 := do
  if own == .null then return 0
  let names ← names
  let n := names.number (← C.pathAt name)
  return if n = names.number ((← says own).names.headD "") then 1 else 0
def allNames (call : (f name data : Ptr) → M Unit) (own f data : Ptr) : M Int32 := do
  let says ← says own
  let names ← bring .code
  for name in names.named (names.number (says.names.headD "")) do call f (← textOf name) data
  return 1

def codingAt (context : Ptr) : M Coding := do match ← itemAt context with
  | .coding own => return own
  | _ => undefined "a context of a code that is none"
/-- Something that becomes of what a context has. -/
@[inline] def onContext {α : Type} (context : Ptr) (f : Coding → M (CodeState × α)) : M α := do
  let own ← codingAt context
  let (state, done) ← f own
  setItem context (.coding { own with state })
  return done

/-- `EVP_MAC_CTX_new(3)` -/
def newContext (code : Ptr) : M Ptr := do
  let some code := fetched? providedCode code | undefined "a code that is none"
  let some state ← new code
    | raise ofDigests (common 6)  -- `ERR_R_EVP_LIB`
      return .null
  newItem (.coding { code, state })
/-- `EVP_MAC_CTX_dup(3)`: there is no other CMAC of one without a key, and no other GMAC of one without a cipher. -/
def copyContext (context : Ptr) : M Ptr := do
  let own ← codingAt context
  match own.state with
  | .cmac { keyed := none, .. } => return .null
  | .gmac { cipher := none, .. } =>
    raise ofDigests 111  -- `EVP_R_INPUT_NOT_INITIALIZED`
    return .null
  | _ => newItem (.coding own)

def ofBool (isRight : Bool) : Int32 := if isRight then 1 else 0
/-- `EVP_MAC_CTX_set_params(3)`, `EVP_MAC_CTX_settable_params(3)`, `EVP_MAC_CTX_get_mac_size(3)` -/
def setParameters (context all : Ptr) : M Int32 := do
  let words ← given all
  ofBool <$> onContext context fun own => set own.state own.code.context words
def settable (context : Ptr) : M Ptr := do
  let i := (← codingAt context).code.place
  describe (2 ^ 32 * providedCode + i) ((Gen.macs[i]?).map (·.settings) |>.getD [])
def size (context : Ptr) : M UInt64 := return UInt64.ofNat (← sizeOf (← codingAt context).state)

/-- `EVP_MAC_init(3)` -/
def beginContext (context key : Ptr) (n : UInt64) (all : Ptr) : M Int32 := do
  let words ← given all
  let key ← if key == .null then pure none else some <$> readBytes key n.toNat
  ofBool <$> onContext context fun own => begin_ own.state own.code.context key words
/-- `EVP_MAC_update(3)` -/
def updateContext (context data : Ptr) (n : UInt64) : M Int32 := do
  let piece ← readBytes data n.toNat
  ofBool <$> onContext context fun own => update own.state piece
/-- `EVP_MAC_final(3)`: without a place only the size, and a place that is too small is refused. When it fails, what it says of a length is nothing that somebody has written. -/
def finalContext (context to_ size : Ptr) (room : UInt64) : M Int32 := do
  let n ← sizeOf (← codingAt context).state
  if to_ == .null then
    if size == .null then
      raise ofDigests (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
      return 0
    store size (UInt64.ofNat n)
    return 1
  if room.toNat < n then
    raise ofDigests 155  -- `EVP_R_BUFFER_TOO_SMALL`
    return 0
  let some (code, n) ← onContext context fun own => final own.state | return 0
  putBytes to_ code
  if size != .null then store size (UInt64.ofNat n)
  return 1

/-- `EVP_Q_mac(3)` with HMAC: it is fetched, and then its digest by the name of one. -/
def hmacOf (digest : String) (context : Option Nat) (key : Option ByteArray) (message : ByteArray) : M (Option ByteArray) := do
  if (← fetch .code "HMAC" none context).isNone then return none
  let (own, true) ← setHmac {} context [ofText "digest" digest] | return none
  let (own, true) := if key.isSome then keyHmac own key else beginHmac own none none | return none
  let (own, true) ← updateHmac own message | return none
  return (← endHmac own).2

/-- `HMAC(3)`, which [`crypto/hmac/hmac.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/hmac/hmac.c) gives by `EVP_Q_mac(3)`, also with an older digest. Where nobody gives a place, the code stands in one of the library's own. There is none for a digest that says no size,
for one whose length somebody can choose, and without a key, for which the data's place stands in when the key has no bytes. -/
def hmac (type key : Ptr) (keySize : Int32) (data : Ptr) (n : UInt64) (to_ size : Ptr) : M Ptr := do
  if (← Digests.size type) ≤ 0 then return .null
  if size != .null then store size (0 : UInt32)
  let key := if key == .null && keySize == 0 then data else key
  if keySize < 0 && key != .null then return ← orNoMemory .null
  let key ← if key == .null then pure none else some <$> readBytes key keySize.toNatClampNeg
  let some code ← hmacOf (← Digests.says type).name none key (← readBytes data n.toNat) | return .null
  if to_ == .null && (← library).code == .null then
    let p ← Node.Cpp.alloc 64
    modifyLibrary fun l => { l with code := p }
  let to_ ← if to_ == .null then pure (← library).code else pure to_
  putBytes to_ code
  if size != .null then store size (UInt32.ofNat code.size)
  return to_

end NodeHost.Openssl.Codes
