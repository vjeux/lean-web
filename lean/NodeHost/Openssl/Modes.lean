import Crypto.Cipher.Ccm
import Crypto.Cipher.Cfb
import Crypto.Cipher.ChaCha20Poly1305
import Crypto.Cipher.Ecb
import Crypto.Cipher.KeyWrapPadded
import Crypto.Cipher.Ofb
import Crypto.Cipher.Siv
import Crypto.Cipher.TripleDesWrap
import NodeHost.Openssl.Memory

/-!
# The ciphers of OpenSSL's provider

What `provider-cipher(7)` asks of each cipher: to begin with a key and a vector, to take a text in pieces, to end, and to be told and asked for a tag or a length. What they compute is `Crypto`'s. Which bytes come out at which call, in
which order somebody may call, and which error there is otherwise, is in the provider's own files, and nowhere else: the page EVP_EncryptInit(3) has the order that goes well. They are
[`ciphercommon.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon.c), [`ciphercommon_block.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon_block.c) and [`ciphercommon_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon_hw.c) for most, and the others stand above their parts.
-/

namespace NodeHost.Openssl.Modes

open Node.Cpp (M Ptr undefined unsupported)
open Crypto

/-! ## What all have -/

/-- The reasons of the provider, `PROV_R_…` of `openssl/proverr.h`. -/
def badDecrypt : Nat := 100
def operationFailed : Nat := 102
def failedToGet : Nat := 103
def failedToSet : Nat := 104
def invalidKeyLength : Nat := 105
def wrongFinalBlockLength : Nat := 107
def invalidVectorLength : Nat := 109
def invalidTag : Nat := 110
def noKeySet : Nat := 114
def invalidTagLength : Nat := 118
def tagNotSet : Nat := 119
def tagNotNeeded : Nat := 120
def unitTooLarge : Nat := 148
def duplicatedKeys : Nat := 149
def invalidInputLength : Nat := 230
def outOfOrder : Nat := 240

/-- What an update gives: the bytes that it writes and how many it says that there are, or nothing when it fails. -/
abbrev Given := Option (ByteArray × Nat)
def all (bytes : ByteArray) : Given := some (bytes, bytes.size)
def nothing : Given := some (.empty, 0)

def refuse {σ α : Type} (state : σ) (reason : Nat) : M (σ × Option α) := do
  raise ofProvider reason
  return (state, none)
/-- The same for what answers only whether it went well. -/
def refused {σ : Type} (state : σ) (reason : Nat) : M (σ × Bool) := do
  raise ofProvider reason
  return (state, false)

/-- What `RAND_bytes_ex(3)` gives. -/
def randomOf (n : Nat) : M ByteArray := do
  let p ← Node.Cpp.alloc n
  C.randomBytes p n
  let own ← readBytes p n
  Node.Cpp.free p
  return own

/-- A string of octets for a place of so many bytes (`OSSL_PARAM_get_octet_string(3)`). -/
def octetsOf (own : Parameter) (room : Nat) : M (Option ByteArray) := do
  if own.kind != typeOfOctets then
    raise ofLibrary 129  -- `CRYPTO_R_PARAM_OF_INCOMPATIBLE_TYPE`
    return none
  let some bytes := own.data
    | raise ofLibrary (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
      return none
  if own.size > room then
    raise ofLibrary 116  -- `CRYPTO_R_TOO_SMALL_BUFFER`
    return none
  return some bytes

/-- A length that somebody gives by a name, if they do: outside is whether it could be read. -/
def lengthNamed (words : List Parameter) (name : String) : M (Option (Option Nat)) := do
  let some own := named words name | return some none
  match ← own.asNumber (2 ^ 64) with
  | some n => return some (some n)
  | none =>
    raise ofProvider failedToGet
    return none

/-- A counter block after so many others, of which the last `m` bits count. -/
def after (m n : Nat) (counter : Block) : Block :=
  let v := toNatBE counter.bytes
  Block.read (ofNatBE 16 (v / 2 ^ m * 2 ^ m + (v % 2 ^ m + n) % 2 ^ m)) 0

/-- A text that goes on in a key stream of counter blocks: the bytes, the next counter block, and what has been used of the block before. -/
def goOn (cipher : BlockCipher) (m : Nat) (counter : Block) (input text : ByteArray) : ByteArray × Block × ByteArray :=
  let whole := input ++ text
  let n := whole.size / 16
  ((Ctr.combine cipher m counter whole).extract input.size whole.size, after m n counter, whole.extract (16 * n) whole.size)

def piecesOf (pieces : List ByteArray) : ByteArray := pieces.foldr (fun piece all => all ++ piece) .empty

/-- The block cipher of a cipher under a key. -/
def underKey (own : Gen.Cipher) (key : ByteArray) : Option AnyCipher := AnyCipher.named (blocksOf own) key
def underKey128 (own : Gen.Cipher) (key : ByteArray) : Option BlockCipher := (Blocks128.named (blocksOf own)).bind (·.withKey key)

/-! ## ECB, CBC, CFB, OFB and CTR -/

/-- Something with a cipher whose blocks have either size. -/
@[inline] def onBlocks {α : Type} (cipher : AnyCipher) (f : {B : Type} → [BlockType B] → CipherOn B → α) : α := match cipher with
  | .of128 cipher => f cipher
  | .of64 cipher => f cipher
def sizeOfBlock (cipher : AnyCipher) : Nat := onBlocks cipher fun {B} _ _ => BlockType.size B

/-- The next bytes of a text, whole blocks with ECB and CBC, and how the mode goes on. -/
def run (own : PlainState) (mode : Mode) (cipher : AnyCipher) (text : ByteArray) : PlainState × ByteArray := onBlocks cipher fun {B} _ c =>
  let size := BlockType.size B
  let vector : B := BlockType.read own.vector 0
  let end_ (bytes : ByteArray) : ByteArray := bytes.extract (bytes.size - size) bytes.size
  let whole := own.input ++ text
  let n := whole.size / size * size
  let new (out : ByteArray) : ByteArray := out.extract own.input.size out.size
  match mode with
  | .ecb => (own, ((if own.encrypts then Ecb.encrypt c text else Ecb.decrypt c text).getD .empty))
  | .cbc | .stealing | .tripleWrap =>
    let out := (if own.encrypts then Cbc.encrypt c vector text else Cbc.decrypt c vector text).getD .empty
    ({ own with vector := if text.isEmpty then own.vector else end_ (if own.encrypts then out else text) }, out)
  | .cfb =>
    let out := (if own.encrypts then Cfb.encrypt c size vector whole else Cfb.decrypt c size vector whole).getD .empty
    ({ own with vector := if n = 0 then own.vector else end_ ((if own.encrypts then out else whole).extract 0 n), input := whole.extract n whole.size }, new out)
  | .cfb8 =>
    let out := (if own.encrypts then Cfb.encrypt c 1 vector text else Cfb.decrypt c 1 vector text).getD .empty
    ({ own with vector := end_ (own.vector ++ if own.encrypts then out else text) }, out)
  | .cfb1 =>
    let out := ((if own.encrypts then Cfb.encryptBits c 1 vector { bytes := text } else Cfb.decryptBits c 1 vector { bytes := text }).map (·.bytes)).getD .empty
    ({ own with vector := end_ (own.vector ++ if own.encrypts then out else text) }, out)
  | .withCode => (own, .empty)
  | .ofb =>
    let out := Ofb.apply c vector whole
    ({ own with vector := if n = 0 then own.vector else end_ ((xor out whole).extract 0 n), input := whole.extract n whole.size }, new out)
  | _ => (own, .empty)

/-- CFB with segments of a bit, for a text of so many bits. -/
def runBits (own : PlainState) (cipher : AnyCipher) (text : ByteArray) (length : Nat) : PlainState × ByteArray := onBlocks cipher fun {B} _ c =>
  let vector : B := BlockType.read own.vector 0
  let bits := (Bits.toList { bytes := text }).take length
  let out := ((if own.encrypts then Cfb.encryptBits else Cfb.decryptBits) c 1 vector (.ofList bits)).getD { bytes := .empty }
  let all := Bits.toList { bytes := own.vector } ++ if own.encrypts then out.toList else bits
  ({ own with vector := (Bits.ofList (all.drop (all.length - 8 * BlockType.size B))).bytes }, out.bytes)

/-- CTR besides, which only blocks of 128 bits have here. -/
def runAny (own : PlainState) (mode : Mode) (cipher : AnyCipher) (text : ByteArray) : PlainState × ByteArray := match mode, cipher with
  | .ctr, .of128 c =>
    let (out, counter, input) := goOn c 128 (Block.read own.vector 0) own.input text
    ({ own with vector := counter.bytes, input }, out)
  | _, _ => run own mode cipher text

/-- The cipher under the key. With most, a key that came for one direction is none for the other, and OpenSSL goes on with it. -/
def cipherOf (own : PlainState) (mode : Mode) : M (Option AnyCipher) := do
  let hasDirection := mode matches .ecb | .cbc | .stealing | .xts | .wrap ..
  if hasDirection && own.encrypts != own.encryptsByKey && own.cipher.any (fun cipher => cipher matches .of128 _) then undefined "a key for the other direction"
  return own.cipher

/-- `ossl_cipher_generic_block_update`: whole blocks go at once, but when it decrypts and there is padding, the last one waits for what comes. -/
def updateBlocks (own : PlainState) (mode : Mode) (text : ByteArray) : M (PlainState × Given) := do
  let some cipher ← cipherOf own mode | refuse own noKeySet
  let size := sizeOfBlock cipher
  let fills := if own.input.isEmpty then 0 else min (size - own.input.size) text.size
  let (held, rest) := (own.input ++ text.extract 0 fills, text.extract fills text.size)
  let waits := !own.encrypts && own.pads
  let goes := held.size = size && (!rest.isEmpty || !waits)
  let n := rest.size / size * size
  let n := if waits && n ≠ 0 && n = rest.size then n - size else n
  let (own, out) := run own mode cipher ((if goes then held else .empty) ++ rest.extract 0 n)
  return ({ own with input := (if goes then .empty else held) ++ rest.extract n rest.size }, all out)

/-- `ossl_cipher_generic_block_final`: the padding of RFC 5652, 6.3, or a text that ended with a block. -/
def endBlocks (own : PlainState) (mode : Mode) : M (PlainState × Given) := do
  let some cipher ← cipherOf own mode | refuse own noKeySet
  let size := sizeOfBlock cipher
  if own.encrypts then
    if !own.pads && own.input.isEmpty then return (own, nothing)
    if !own.pads && own.input.size ≠ size then return ← refuse own wrongFinalBlockLength
    let (own, out) := run own mode cipher (if own.pads then Cbc.pad own.input size else own.input)
    return ({ own with input := .empty }, all out)
  if own.input.size ≠ size then
    if own.input.isEmpty && !own.pads then return (own, nothing)
    return ← refuse own wrongFinalBlockLength
  let (own, out) := run own mode cipher own.input
  if !own.pads then return ({ own with input := .empty }, all out)
  let some text := Cbc.unpad? out size | refuse { own with input := out } badDecrypt
  return ({ own with input := .empty }, all text)

/-! ## ChaCha20

[`cipher_chacha20_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_chacha20_hw.c). Its vector begins with a counter of 64 bits, and has a nonce of 64 bits behind that (EVP_chacha20(3)). RFC 8439 has 32 bits and 96 bits. `input` is as long as what has been used
of the block with the counter. -/

/-- A text from a counter on, of blocks that `Crypto` has with a counter of 32 bits. -/
def chacha (key nonce : ByteArray) (counter : Nat) (text : ByteArray) : ByteArray :=
  let from_ (counter : Nat) := ChaCha20.combine key (counter % 2 ^ 32).toUInt32 (ofNatLE 4 (counter / 2 ^ 32 % 2 ^ 32) ++ nonce)
  let first := 64 * (2 ^ 32 - counter % 2 ^ 32)
  if text.size ≤ first then from_ counter text else from_ counter (text.extract 0 first) ++ from_ (counter + first / 64) (text.extract first text.size)

def runChaCha (own : PlainState) (text : ByteArray) : PlainState × ByteArray :=
  let (counter, nonce) := (toNatLE (own.vector.extract 0 8), own.vector.extract 8 16)
  let used := own.input.size
  let out := (chacha own.key nonce counter (zeros used ++ text)).extract used (used + text.size)
  let count := used + text.size
  if used ≠ 0 && count ≤ 64 then ({ own with input := zeros count }, out)
  else ({ own with vector := ofNatLE 8 ((counter + count / 64) % 2 ^ 64) ++ nonce, input := zeros (count % 64) }, out)

/-- `ossl_cipher_generic_stream_update` -/
def updateStream (own : PlainState) (mode : Mode) (text : ByteArray) (size : Nat) : M (PlainState × Given) := do
  if mode = .chacha then
    if own.key.isEmpty then return ← refuse own noKeySet
    if text.isEmpty then return (own, nothing)
    let (own, out) := runChaCha own text
    return (own, all out)
  let some cipher ← cipherOf own mode | refuse own noKeySet
  if text.isEmpty then return (own, nothing)
  let (own, out) := if mode = .cfb1 && own.usesBits then runBits own cipher text size else runAny own mode cipher text
  return (own, some (out, size))
/-- `ossl_cipher_generic_stream_final` -/
def endStream (own : PlainState) : M (PlainState × Given) := if own.cipher.isNone && own.key.isEmpty then refuse own noKeySet else return (own, nothing)

/-! ## CBC with ciphertext stealing: [`cipher_cts.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_cts.c) -/

/-- One text of a block or more, and no other behind it. What `Crypto` has for bits is asked for the last two blocks. -/
def updateStealing (own : PlainState) (text : ByteArray) (hasPlace : Bool) : M (PlainState × Given) := do
  if text.size < 16 then return (own, none)
  if !hasPlace then return (own, some (.empty, text.size))
  if own.hasUpdated then return (own, none)
  let some (.of128 cipher) ← cipherOf own .stealing | undefined "a text without a key"
  let n := (text.size - 17) / 16 * 16
  let (own, start) := run own .cbc (.of128 cipher) (text.extract 0 n)
  let rest : Bits := { bytes := text.extract n text.size }
  let vector := Block.read own.vector 0
  let some out := if own.encrypts then Cts.encryptBits cipher own.stealing vector rest else Cts.decryptBits cipher own.stealing vector rest | return (own, none)
  return ({ own with hasUpdated := true }, all (start ++ out.bytes))

/-! ## XTS: [`cipher_aes_xts.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_xts.c), [`cipher_sm4_xts.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_sm4_xts.c) -/

/-- Each text is a data unit, and each has the same vector. -/
def updateUnit (own : PlainState) (text : ByteArray) (hasPlace : Bool) : M (PlainState × Given) := do
  let (some (.of128 cipher), some tweaks) := (← cipherOf own .xts, own.tweaks) | refuse own operationFailed
  if !own.hasVector || !hasPlace || text.size < 16 then return ← refuse own operationFailed
  if text.size > 2 ^ 20 * 16 then
    raise ofProvider unitTooLarge
    return ← refuse own operationFailed
  let tweak := tweaks.encrypt (Block.read own.vector 0)
  let some out := (if own.encrypts then Xts.encryptUnit else Xts.decryptUnit) own.standard cipher tweak { bytes := text } | refuse own operationFailed
  return (own, all out.bytes)

/-! ## Key wraps: [`cipher_aes_wrp.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_wrp.c), [`cipher_tdes_wrap.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_tdes_wrap.c) -/

/-- RFC 3394 and RFC 5649: each text is a key, and without a place it says how long the other one is. Where it fails, it says a number that no length has. -/
def updateWrap (own : PlainState) (pads isInverse : Bool) (text : ByteArray) (hasPlace : Bool) : M (PlainState × Given) := do
  if text.isEmpty then return (own, nothing)
  let fails (reason : Nat) : M (PlainState × Given) := do
    raise ofProvider reason
    return (own, some (.empty, 2 ^ 64 - 1))
  if (!own.encrypts && text.size < 16) || ((!own.encrypts || !pads) && text.size % 8 ≠ 0) then return ← fails invalidInputLength
  if !hasPlace then return (own, some (.empty, if own.encrypts then (if pads then (text.size + 7) / 8 * 8 else text.size) + 8 else text.size - 8))
  let some (.of128 cipher) ← cipherOf own (.wrap pads isInverse) | undefined "a key wrap without a key"
  let cipher := if isInverse then cipher.inverse else cipher
  let vector := if own.hasVector then some own.vector else none
  let out := if pads then
      let first := (vector.map fun own => (toNatBE own).toUInt32).getD KeyWrapPadded.icv2
      if own.encrypts then KeyWrapPadded.wrap cipher text first else KeyWrapPadded.unwrap cipher text first
    else
      let first := (vector.map fun own => (toNatBE own).toUInt64).getD KeyWrap.initialValue
      if own.encrypts then KeyWrap.wrap cipher text first else KeyWrap.unwrap cipher text first
  let some out := out | fails operationFailed
  return (own, all out)

/-- RFC 3217, 3, for any text of blocks, with a random vector. -/
def updateTripleWrap (own : PlainState) (text : ByteArray) (hasPlace : Bool) : M (PlainState × Given) := do
  if text.isEmpty then return (own, nothing)
  if text.size % 8 ≠ 0 || (!own.encrypts && text.size < 24) then return ← refuse own operationFailed
  if !hasPlace then return (own, some (.empty, if own.encrypts then text.size + 16 else text.size - 16))
  let some (.of64 cipher) := own.cipher | undefined "a key wrap without a key"
  let out ← if own.encrypts then return (own, ((TripleDesWrap.wrapText cipher (toNatBE (← randomOf 8)).toUInt64 text).bind all)) else pure (TripleDesWrap.unwrapText cipher text)
  let some out := out | refuse own operationFailed
  return (own, all out)

/-! ## The beginning and the settings of these -/

/-- `ossl_cipher_generic_initkey`, by what each cipher hands over. -/
def newPlain (about : Gen.Cipher) : PlainState :=
  let size := about.ivBits / 8
  { keySize := about.keyBits / 8, vectorSize := size, vector := zeros 16, original := zeros 16, standard := if blocksOf about == "sm4" then .gb else .ieee }

/-- `ossl_cipher_generic_initiv`, and what it does when nobody gives a vector: CBC, CFB and OFB begin again with the last one, and CTR goes on. -/
def withVector (own : PlainState) (mode : Mode) (vector : Option ByteArray) : M (PlainState × Bool) := do
  match vector with
  | some vector =>
    if vector.size ≠ own.vectorSize then return ← refused own invalidVectorLength
    -- One of no bytes, with ECB, changes nothing.
    if vector.isEmpty then return ({ own with hasVector := true }, true)
    return ({ own with vector, original := vector, hasVector := true }, true)
  | none =>
    let isAnew := mode matches .cbc | .stealing | .ofb | .cfb | .cfb8 | .cfb1
    return (if own.hasVector && isAnew then { own with vector := own.original } else own, true)

/-- The beginnings `cipher_generic_init_internal`, `tdes_init` ([`cipher_tdes_common.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_tdes_common.c)), `aes_xts_init`, `sm4_xts_init` and `aes_wrap_init`. -/
def beginPlain (own : PlainState) (mode : Mode) (about : Gen.Cipher) (key vector : Option ByteArray) (encrypts : Bool) : M (PlainState × Bool) := do
  -- The counter of CTR is the next one as soon as a byte of its block has been used.
  let own := if mode = .ctr && !own.input.isEmpty then { own with vector := (after 128 1 (Block.read own.vector 0)).bytes } else own
  let own := { own with encrypts, hasUpdated := false, input := if mode = .chacha && key.isNone && vector.isNone then own.input else .empty }
  let vector := if mode = .ecb && blocksOf about ≠ "des-ede3" && blocksOf about ≠ "des-ede" then none else vector
  let (own, isRight) ← withVector own mode vector
  if !isRight then return (own, false)
  let some key := key | return (own, true)
  if key.size ≠ own.keySize then return ← refused own invalidKeyLength
  if mode = .chacha then return ({ own with key }, true)
  if mode = .xts then
    let half := key.size / 2
    if blocksOf about == "aes" && encrypts && key.extract 0 half == key.extract half key.size then return ← refused own duplicatedKeys
    let some (data, tweaks) := Xts.withKey (underKey128 about) key true | return ← refused own invalidKeyLength
    return ({ own with cipher := some (.of128 data), tweaks := some tweaks, encryptsByKey := encrypts }, true)
  let some cipher := underKey about key | refused own invalidKeyLength
  return ({ own with cipher := some cipher, encryptsByKey := encrypts }, true)

/-- A text that a parameter gives, up to its zero, in small letters. -/
def wordOf (own : Parameter) : String := .ofList (((own.data.getD .empty).toList.takeWhile (· != 0)).map fun b => (Char.ofNat b.toNat).toLower)

/-- `ossl_cipher_generic_set_ctx_params` and, for those that have one, a function of their own. -/
def setPlain (own : PlainState) (mode : Mode) (about : Gen.Cipher) (words : List Parameter) : M (PlainState × Bool) := do
  match mode with
  | .xts =>
    if blocksOf about == "sm4" then
      let some word := named words "xts_standard" | return (own, true)
      if word.kind != typeOfText then return (own, false)
      match wordOf word with
      | "gb" => return ({ own with standard := .gb }, true)
      | "ieee" => return ({ own with standard := .ieee }, true)
      | _ => return ← refused own failedToSet
    let some size ← lengthNamed words "keylen" | return (own, false)
    return (own, size.all (· = own.keySize))
  | .wrap .. =>
    let some size ← lengthNamed words "keylen" | return (own, false)
    if size.any (· ≠ own.keySize) then return ← refused own invalidKeyLength
    return (own, true)
  | .chacha =>
    for (name, size, reason) in [("keylen", 32, invalidKeyLength), ("ivlen", 16, invalidVectorLength)] do
      let some n ← lengthNamed words name | return (own, false)
      if n.any (· ≠ size) then return ← refused own reason
    return (own, true)
  | _ =>
    let mut own := own
    if mode = .stealing then
      if let some word := named words "cts_mode" then
        let some variant := [("cs1", Cts.Variant.cs1), ("cs2", .cs2), ("cs3", .cs3)].lookup (wordOf word) | return ← refused own failedToSet
        if word.kind != typeOfText then return ← refused own failedToSet
        own := { own with stealing := variant }
    for name in ["padding", "use-bits", "tls-version", "tls-mac-size", "num"] do
      if let some word := named words name then
        let some n ← word.asNumber (if name == "tls-mac-size" then 2 ^ 64 else 2 ^ 32) | return ← refused own failedToGet
        match name with
        | "padding" => own := { own with pads := n ≠ 0 }
        | "use-bits" => own := { own with usesBits := n ≠ 0 }
        | "num" =>
          let size := about.blockBits / 8
          if size > 0 && n ≥ size then return ← refused own failedToGet
        | _ => if n ≠ 0 then unsupported "a cipher for the records of OpenSSL's own TLS"
    return (own, true)

/-- `OSSL_FUNC_cipher_update` for all of these. -/
def updatePlain (own : PlainState) (mode : Mode) (text : ByteArray) (size : Nat) (hasPlace : Bool) : M (PlainState × Given) := match mode with
  | .ecb | .cbc => updateBlocks own mode text
  | .stealing => updateStealing own text hasPlace
  | .xts => updateUnit own text hasPlace
  | .wrap pads isInverse => updateWrap own pads isInverse text hasPlace
  | .tripleWrap => updateTripleWrap own text hasPlace
  | .withCode => unsupported "a cipher for the records of OpenSSL's own TLS"
  | _ => updateStream own mode text size
/-- `OSSL_FUNC_cipher_final` -/
def endPlain (own : PlainState) (mode : Mode) : M (PlainState × Given) := match mode with
  | .ecb | .cbc => endBlocks own mode
  | .stealing | .xts | .wrap .. => return (own, nothing)
  | .withCode => unsupported "a cipher for the records of OpenSSL's own TLS"
  | _ => endStream own

/-! ## GCM: [`ciphercommon_gcm.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon_gcm.c), [`ciphercommon_gcm_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon_gcm_hw.c) -/

def beginGcm (own : GcmState) (about : Gen.Cipher) (key vector : Option ByteArray) (encrypts : Bool) : M (GcmState × Bool) := do
  let mut own := { own with encrypts }
  if let some vector := vector then
    if vector.isEmpty || vector.size > 128 then return ← refused own invalidVectorLength
    own := { own with vector, vectorSize := vector.size, state := .given }
  if let some key := key then
    if key.size ≠ own.keySize then return ← refused own invalidKeyLength
    own := { own with cipher := underKey128 about key, state := if own.state = .used then .lost else own.state }
  return (own, true)

/-- The cipher for what comes, behind a vector that a message begins with: one that nobody has given is random when it encrypts. -/
def messageGcm (own : GcmState) : M (GcmState × Option BlockCipher) := do
  let some cipher := own.cipher | return (own, none)
  if own.state = .lost then undefined "a message that goes on under another key"
  if own.state = .over then return (own, none)
  let own ← if own.state = .none then do
      if !own.encrypts || own.vectorSize < 12 then return (own, none)
      pure { own with vector := ← randomOf own.vectorSize, state := .given }
    else pure own
  if own.state = .used then return (own, some cipher)
  let counter := (Gcm.preCounter (cipher.encrypt .zero) own.vector).increment 32
  return ({ own with state := .used, aad := .empty, text := [], counter, input := .empty }, some cipher)

/-- `ossl_gcm_stream_update`: without a place it is authenticated and not encrypted, and that has to come first. -/
def updateGcm (own : GcmState) (text : ByteArray) (hasPlace : Bool) : M (GcmState × Given) := do
  if text.isEmpty then return (own, nothing)
  let (own, some cipher) ← messageGcm own | refuse own operationFailed
  if !hasPlace then
    if !own.text.isEmpty then return ← refuse own operationFailed
    return ({ own with aad := own.aad ++ text }, some (.empty, text.size))
  let (out, counter, input) := goOn cipher 32 own.counter own.input text
  return ({ own with counter, input, text := (if own.encrypts then out else text) :: own.text }, all out)

/-- `ossl_gcm_stream_final`: when it decrypts, a tag has to be there, and be the right one. -/
def endGcm (own : GcmState) : M (GcmState × Given) := do
  let (own, some cipher) ← messageGcm own | return (own, none)
  let h := cipher.encrypt .zero
  let tag := Gcm.tag cipher h (Gcm.preCounter h own.vector) own.aad (piecesOf own.text)
  if own.encrypts then return ({ own with tag, tagSize := some 16, state := .over }, nothing)
  let some n := own.tagSize | return (own, none)
  return if tag.extract 0 n == own.tag.extract 0 n then ({ own with state := .over }, nothing) else (own, none)

/-- `ossl_gcm_set_ctx_params`, each parameter in the order in which it is given. -/
def setGcm (own : GcmState) (words : List Parameter) : M (GcmState × Bool) := do
  let mut own := own
  for word in words do
    match word.name with
    | "tag" =>
      let some tag ← octetsOf word 16 | return ← refused own failedToGet
      own := { own with tag := tag ++ own.tag.extract tag.size 16 }
      if tag.isEmpty || own.encrypts then return ← refused own invalidTag
      own := { own with tagSize := some tag.size }
    | "ivlen" =>
      let some n ← word.asNumber (2 ^ 64) | return ← refused own failedToGet
      if n = 0 || n > 128 then return ← refused own invalidVectorLength
      if n ≠ own.vectorSize then own := { own with vectorSize := n, state := if own.state = .none then .none else .over }
    | "tlsaad" | "tlsivfixed" | "tlsivinv" => unsupported "a cipher for the records of OpenSSL's own TLS"
    | _ => pure ()
  return (own, true)

/-- The first bytes of the tag that was made (`ossl_gcm_get_ctx_params`). -/
def tagOfGcm (own : GcmState) (size : Nat) : M (GcmState × Option ByteArray) :=
  if size = 0 || size > 16 || !own.encrypts || own.tagSize.isNone then refuse own invalidTag else return (own, some (own.tag.extract 0 size))

/-! ## CCM: [`ciphercommon_ccm.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon_ccm.c), [`ciphercommon_ccm_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/ciphercommon_ccm_hw.c)

What it keeps of a message is its first block and its code so far (`CCM128_CONTEXT` in [`crypto/modes/ccm128.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/modes/ccm128.c)), and both go on with what comes in any order. In the order that EVP_EncryptInit(3) gives,
"CCM Mode", that is SP 800-38C. -/

/-- `CRYPTO_ccm128_init`: the flags of the first block have the two lengths that there are when the key comes. -/
def beginCcm (own : CcmState) (about : Gen.Cipher) (key vector : Option ByteArray) (encrypts : Bool) : M (CcmState × Bool) := do
  let mut own := { own with encrypts }
  if let some vector := vector then
    if vector.size ≠ 15 - own.l then return ← refused own invalidVectorLength
    own := { own with vector, hasVector := true }
  if let some key := key then
    if key.size ≠ own.keySize then return ← refused own invalidKeyLength
    own := { own with cipher := underKey128 about key, first := ByteArray.empty.push (own.l - 1 + 8 * ((own.m - 2) / 2)).toUInt8 ++ zeros 15 }
  return (own, true)

/-- How many bytes the length has in the first block, by its flags, and the nonce in front of it. -/
def lengthBytes (own : CcmState) : Nat := (own.first[0]! &&& 7).toNat + 1
def nonceOf (own : CcmState) : ByteArray := own.first.extract 1 (16 - lengthBytes own)
def hasAad (own : CcmState) : Bool := own.first[0]! &&& 0x40 != 0
def chain (cipher : BlockCipher) (text : ByteArray) (code : Block) : Block := Cmac.chain cipher (fillTo 16 text) ((text.size + 15) / 16) 0 code

/-- `ccm_set_iv`, `CRYPTO_ccm128_setiv`: the first block of a text with so many bytes. -/
def setLength (own : CcmState) (n : Nat) : CcmState :=
  let bytes := lengthBytes own
  let first := ByteArray.empty.push (own.first[0]! &&& 0xBF) ++ own.vector.extract 0 (15 - bytes) ++ ofNatBE bytes n
  { own with first, hasLength := true }

/-- `CRYPTO_ccm128_aad`: the code begins with the first block, and has the other data behind it. -/
def authenticate (own : CcmState) (cipher : BlockCipher) (aad : ByteArray) : CcmState :=
  if aad.isEmpty then own else
    let first := ByteArray.empty.push (own.first[0]! ||| 0x40) ++ own.first.extract 1 16
    { own with first, code := (chain cipher (Ccm.lengthOf aad.size ++ aad) (cipher.encrypt (Block.read first 0))).bytes }

/-- `CRYPTO_ccm128_encrypt` and `…_decrypt`: the text, when its length is the one that was set. Behind it the length in the first block is 0, and where it failed 1. -/
def crypt (own : CcmState) (cipher : BlockCipher) (text : ByteArray) : CcmState × Option ByteArray :=
  let (bytes, nonce) := (lengthBytes own, nonceOf own)
  let code := if hasAad own then Block.read own.code 0 else cipher.encrypt (Block.read own.first 0)
  if toNatBE (own.first.extract (16 - bytes) 16) ≠ text.size then
    ({ own with first := ByteArray.empty.push (own.first[0]! &&& 7) ++ nonce ++ ofNatBE bytes 1, code := code.bytes }, none)
  else
    let out := Ccm.combine cipher nonce text
    let code := chain cipher (if own.encrypts then text else out) code
    ({ own with first := ByteArray.empty.push own.first[0]! ++ nonce ++ zeros bytes, code := Ccm.mask cipher nonce code.bytes }, some out)

/-- `CRYPTO_ccm128_tag`: only of the length that the first block says. -/
def tagOf (own : CcmState) (size : Nat) : Option ByteArray := if size = (own.first[0]! >>> 3 &&& 7).toNat * 2 + 2 then some (own.code.extract 0 size) else none

/-- `ccm_cipher_internal`: without a place the other data, or only the length of the text when that isn't there either. -/
def messageCcm (own : CcmState) (text : Option ByteArray) (size : Nat) (hasPlace : Bool) : CcmState × Given := match own.cipher with
  | none => (own, none)
  | some cipher =>
    if text.isNone && hasPlace then (own, nothing)
    else if !own.hasVector then (own, none)
    else match text, hasPlace with
      | none, _ => (setLength own size, some (.empty, size))
      | some aad, false => if !own.hasLength && !aad.isEmpty then (own, none) else (authenticate own cipher aad, some (.empty, aad.size))
      | some text, true =>
        let own := if own.hasLength then own else setLength own text.size
        if own.encrypts then match crypt own cipher text with
          | (own, some out) => ({ own with hasTag := true }, all out)
          | (own, none) => (own, none)
        else if !own.hasTag then (own, none)
        else match crypt own cipher text with
          | (own, some out) => if tagOf own own.m == some (own.tag.extract 0 own.m) then ({ own with hasVector := false, hasTag := false, hasLength := false }, all out) else (own, none)
          | (own, none) => (own, none)

def updateCcm (own : CcmState) (text : Option ByteArray) (size : Nat) (hasPlace : Bool) : M (CcmState × Given) := match messageCcm own text size hasPlace with
  | (own, none) => refuse own operationFailed
  | done => return done
/-- `ossl_ccm_stream_final`: an empty text, when none has come. -/
def endCcm (own : CcmState) : CcmState × Given :=
  if own.cipher.isNone then (own, none)
  else if own.hasVector && (!own.encrypts || !own.hasTag) then match messageCcm own (some .empty) 0 true with
    | (own, none) => (own, none)
    | (own, some _) => (own, nothing)
  else (own, nothing)

/-- `ossl_ccm_set_ctx_params`: without bytes a tag is only its length. -/
def setCcm (own : CcmState) (words : List Parameter) : M (CcmState × Bool) := do
  let mut own := own
  if let some word := named words "tag" then
    if word.kind != typeOfOctets then return ← refused own failedToGet
    if word.size % 2 = 1 || word.size < 4 || word.size > 16 then return ← refused own invalidTagLength
    if let some tag := word.data then
      if own.encrypts then return ← refused own tagNotNeeded
      own := { own with tag := tag ++ own.tag.extract tag.size 16, hasTag := true }
    own := { own with m := word.size }
  let some size ← lengthNamed words "ivlen" | return (own, false)
  if let some size := size then
    if size < 7 || size > 13 then return ← refused own invalidVectorLength
    if own.l ≠ 15 - size then own := { own with l := 15 - size, hasVector := false }
  if (named words "tlsaad").isSome || (named words "tlsivfixed").isSome then unsupported "a cipher for the records of OpenSSL's own TLS"
  return (own, true)

/-- The tag that was made, once: behind it a message needs another vector (`ossl_ccm_get_ctx_params`). -/
def tagOfCcm (own : CcmState) (size : Nat) : M (CcmState × Option ByteArray) := do
  if !own.encrypts || !own.hasTag then return ← refuse own tagNotSet
  let some tag := tagOf own size | return (own, none)
  return ({ own with hasTag := false, hasVector := false, hasLength := false }, some tag)

/-! ## OCB: [`cipher_aes_ocb.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_ocb.c) -/

def beginOcb (own : OcbState) (about : Gen.Cipher) (key vector : Option ByteArray) (encrypts : Bool) : M (OcbState × Bool) := do
  let mut own := { own with encrypts, input := .empty, aadInput := .empty }
  if let some vector := vector then
    if vector.isEmpty || vector.size > 15 then return ← refused own invalidVectorLength
    own := { own with vector, vectorSize := vector.size, state := .given }
  if let some key := key then
    if key.size ≠ own.keySize then return ← refused own invalidKeyLength
    own := { own with cipher := underKey128 about key, state := if own.state = .used then .lost else own.state }
  return (own, true)

/-- `update_iv`: the cipher for what comes, behind a vector that a message begins with. -/
def messageOcb (own : OcbState) : M (OcbState × Option BlockCipher) := do
  let some cipher := own.cipher | return (own, none)
  match own.state with
  | .lost => undefined "a message that goes on under another key"
  | .over | .none => return (own, none)
  | .used => return (own, some cipher)
  | .given =>
    if own.tagSize = 0 then return (own, none)
    return ({ own with state := .used, offset := Ocb.firstOffset cipher own.tagSize own.vector, blocks := 0, text := [], aad := [] }, some cipher)

/-- Whole blocks of a text, from the number of the next one on (RFC 7253, 4.2, 4.3). -/
def cryptOcb (cipher : BlockCipher) (own : OcbState) (text : ByteArray) : OcbState × ByteArray :=
  let f := if own.encrypts then cipher.encrypt else cipher.decrypt
  let l := (Ocb.Offsets.of cipher).zero
  let (offset, out) := (List.range (text.size / 16)).foldl (init := (own.offset, ByteArray.empty)) fun (offset, out) i =>
    let offset := offset.xor (Ocb.atNtz 64 l (own.blocks + i + 1))
    (offset, ((f ((Block.read text (16 * i)).xor offset)).xor offset).push out)
  ({ own with offset, blocks := own.blocks + text.size / 16, text := (if own.encrypts then text else out) :: own.text }, out)

/-- `aes_ocb_block_update`: of each kind of data only whole blocks go on, and count. -/
def updateOcb (own : OcbState) (text : ByteArray) (hasPlace : Bool) : M (OcbState × Given) := do
  let (own, some cipher) ← messageOcb own | return (own, none)
  let whole := (if hasPlace then own.input else own.aadInput) ++ text
  let n := whole.size / 16 * 16
  let (blocks, rest) := (whole.extract 0 n, whole.extract n whole.size)
  if !hasPlace then return ({ own with aadInput := rest, aad := blocks :: own.aad }, some (.empty, n))
  let (own, out) := cryptOcb cipher own blocks
  return ({ own with input := rest }, all out)

/-- `aes_ocb_block_final`: what is left of both, and the tag. -/
def endOcb (own : OcbState) : M (OcbState × Given) := do
  let (own, some cipher) ← messageOcb own | return (own, none)
  let l := Ocb.Offsets.of cipher
  let (own, out) := if own.input.isEmpty then (own, ByteArray.empty) else
    let offset := own.offset.xor l.star
    let out := xor own.input (cipher.encrypt offset).bytes
    ({ own with offset, input := .empty, text := (if own.encrypts then own.input else out) :: own.text }, out)
  let own := { own with aad := own.aadInput :: own.aad, aadInput := .empty }
  let tag := (Ocb.tag cipher l own.offset (piecesOf own.text) (piecesOf own.aad)).extract 0 own.tagSize
  if own.encrypts then return ({ own with tag := tag ++ own.tag.extract tag.size 16, state := .over }, all out)
  return if tag == own.tag.extract 0 own.tagSize then ({ own with state := .over }, all out) else (own, none)

/-- `aes_ocb_set_ctx_params`: without bytes a tag is only its length, and with bytes it has that length. -/
def setOcb (own : OcbState) (words : List Parameter) : M (OcbState × Bool) := do
  let mut own := own
  if let some word := named words "tag" then
    if word.kind != typeOfOctets then return ← refused own failedToGet
    match word.data with
    | none =>
      if word.size > 16 then return ← refused own invalidTagLength
      own := { own with tagSize := word.size }
    | some tag =>
      if own.encrypts then return ← refused own (common 262)  -- `ERR_R_PASSED_INVALID_ARGUMENT`
      if word.size ≠ own.tagSize then return ← refused own invalidTagLength
      own := { own with tag := tag ++ own.tag.extract tag.size 16 }
  let some size ← lengthNamed words "ivlen" | return (own, false)
  if let some size := size then
    if size < 1 || size > 15 then return (own, false)
    if size ≠ own.vectorSize then own := { own with vectorSize := size, state := .none }
  let some size ← lengthNamed words "keylen" | return (own, false)
  if size.any (· ≠ own.keySize) then return ← refused own invalidKeyLength
  return (own, true)
def tagOfOcb (own : OcbState) (size : Nat) : M (OcbState × Option ByteArray) := if !own.encrypts || size ≠ own.tagSize then refuse own invalidTagLength else return (own, some (own.tag.extract 0 size))

/-! ## SIV: [`cipher_aes_siv.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_siv.c), [`cipher_aes_siv_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_siv_hw.c), [`crypto/modes/siv128.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/modes/siv128.c) -/

/-- `siv_init`: a key brings CBC, CTR and CMAC, which are fetched. -/
def beginSiv (own : SivState) (key : Option ByteArray) (encrypts : Bool) : M (SivState × Bool) := do
  let own := { own with encrypts }
  let some key := key | return (own, true)
  if key.size ≠ own.keySize then return ← refused own invalidKeyLength
  let bits := own.keySize * 4
  let found ← [(Kind.cipher, s!"AES-{bits}-CBC"), (.cipher, s!"AES-{bits}-CTR"), (.code, "CMAC")].mapM fun (kind, name) => fetch kind name none
  if found.any (·.isNone) then return ({ own with ciphers := none }, false)
  let some ciphers := Siv.withKey (Blocks128.aes.withKey) key | refused own invalidKeyLength
  return ({ own with ciphers := some ciphers, aad := [], isDone := false, left := some 1 }, true)

/-- `aes_siv_cipher`: what is authenticated are strings, one for each call, and the text comes once for a key. -/
def updateSiv (own : SivState) (text : ByteArray) (hasPlace : Bool) : M (SivState × Given) := do
  if !hasPlace then
    if own.isDone then return ← refuse own outOfOrder
    if own.ciphers.isNone then undefined "SIV without a key"
    return ({ own with aad := text :: own.aad }, some (.empty, text.size))
  let own' := { own with isDone := false }
  let some (code, stream) := own.ciphers | return (own', none)
  if own.left = some 0 then return (own', none)
  let own := { own' with left := own.left.map (· - 1) }
  let tagOf (text : ByteArray) : ByteArray := Siv.s2v code (own.aad.reverse ++ [text])
  if own.encrypts then
    let tag := tagOf text
    return ({ own with tag, isDone := true }, all (Ctr.combine stream 128 (Siv.counter tag) text))
  let out := Ctr.combine stream 128 (Siv.counter own.tag) text
  return if tagOf out == own.tag then ({ own with isDone := true }, all out) else (own, none)
def endSiv (own : SivState) : SivState × Given := (own, if own.isDone then nothing else none)

/-- `aes_siv_set_ctx_params`: when it encrypts, a tag is nothing to it. -/
def setSiv (own : SivState) (words : List Parameter) : M (SivState × Bool) := do
  let mut own := own
  if words.isEmpty then return (own, true)
  if let some word := named words "tag" then
    if own.encrypts then return (own, true)
    if word.kind != typeOfOctets || word.size ≠ 16 then return ← refused own failedToGet
    let some tag := word.data | undefined "a tag that isn't there"
    own := { own with tag }
  if let some word := named words "speed" then
    let some n ← word.asNumber (2 ^ 32) | return ← refused own failedToGet
    own := { own with left := if n = 1 then none else some 1 }
  let some size ← lengthNamed words "keylen" | return (own, false)
  if size.any (· ≠ own.keySize) then return (own, false)
  return ({ own with isDone := false }, true)
def tagOfSiv (own : SivState) (size : Nat) : M (SivState × Option ByteArray) := if !own.encrypts || size ≠ 16 then refuse own failedToSet else return (own, some own.tag)

/-! ## GCM-SIV: [`cipher_aes_gcm_siv.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_gcm_siv.c), [`cipher_aes_gcm_siv_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_aes_gcm_siv_hw.c) -/

def beginGcmSiv (own : GcmSivState) (key vector : Option ByteArray) (encrypts : Bool) : M (GcmSivState × Bool) := do
  let mut own := { own with encrypts }
  if key.isSome || vector.isSome || own.hasEncrypted || own.hasDecrypted then own := { own with aad := .empty }
  if let some key := key then
    if key.size ≠ own.keySize then return ← refused own invalidKeyLength
    own := { own with key }
  if let some vector := vector then
    if vector.size ≠ 12 then return ← refused own invalidVectorLength
    own := { own with vector }
  if (← fetch .cipher s!"AES-{own.keySize * 8}-ECB" none).isNone then return (own, false)
  return ({ own with tag := zeros 16, hasMade := false, hasEncrypted := false, hasDecrypted := false }, true)

/-- `aes_gcm_siv_encrypt` and `aes_gcm_siv_decrypt`: one text for a beginning. A wrong tag shows only at the end. -/
def cryptGcmSiv (own : GcmSivState) (text : ByteArray) : M (GcmSivState × Given) := do
  let own := { own with hasMade := false }
  if !own.takesMany && (if own.encrypts then own.hasEncrypted else own.hasDecrypted) then return (own, none)
  let some (codeKey, key) := GcmSiv.messageKeys own.key own.vector true | return (own, none)
  let some cipher := Aes.withKey key | return (own, none)
  let tagOf (text : ByteArray) : ByteArray := GcmSiv.tag (Block.read codeKey 0) cipher own.vector text own.aad
  if own.encrypts then
    let tag := tagOf text
    return ({ own with tag, hasMade := true, hasEncrypted := true }, all (GcmSiv.combine cipher tag text))
  let out := GcmSiv.combine cipher own.given text
  return ({ own with tag := tagOf out, hasMade := true, hasDecrypted := true }, all out)

def updateGcmSiv (own : GcmSivState) (text : ByteArray) (hasPlace : Bool) : M (GcmSivState × Given) :=
  if hasPlace then cryptGcmSiv own text else return ({ own with aad := own.aad ++ text }, some (.empty, text.size))
/-- `aes_gcm_siv_finish`: an empty text, when none has come. -/
def endGcmSiv (own : GcmSivState) : M (GcmSivState × Given) := do
  let (own, done) ← if own.hasMade then pure (own, nothing) else cryptGcmSiv own .empty
  if done.isNone then return (own, none)
  return (own, if own.encrypts || (own.tag == own.given && own.hasGiven) then nothing else none)

def setGcmSiv (own : GcmSivState) (words : List Parameter) : M (GcmSivState × Bool) := do
  let mut own := own
  if let some word := named words "tag" then
    if word.kind != typeOfOctets || word.size ≠ 16 then return ← refused own failedToGet
    if !own.encrypts then
      let some tag := word.data | undefined "a tag that isn't there"
      own := { own with given := tag, hasGiven := true }
  if let some word := named words "speed" then
    let some n ← word.asNumber (2 ^ 32) | return ← refused own failedToGet
    own := { own with takesMany := n ≠ 0 }
  for (name, size, reason) in [("keylen", own.keySize, invalidKeyLength), ("ivlen", 12, invalidVectorLength)] do
    let some n ← lengthNamed words name | return (own, false)
    if n.any (· ≠ size) then return ← refused own reason
  return (own, true)
def tagOfGcmSiv (own : GcmSivState) (size : Nat) : M (GcmSivState × Option ByteArray) :=
  if !own.encrypts || !own.hasMade || size ≠ 16 then refuse own failedToSet else return (own, some own.tag)

/-! ## ChaCha20 with Poly1305: [`cipher_chacha20_poly1305.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_chacha20_poly1305.c), [`cipher_chacha20_poly1305_hw.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/ciphers/cipher_chacha20_poly1305_hw.c) -/

def beginChaChaPoly (own : ChaChaPolyState) (key vector : Option ByteArray) (encrypts : Bool) : M (ChaChaPolyState × Bool) := do
  let mut own := { own with encrypts }
  if let some vector := vector then
    if vector.size ≠ 12 then return ← refused own invalidVectorLength
    own := { own with vector, hasBegun := false }
  if let some key := key then
    if key.size ≠ 32 then return ← refused own invalidKeyLength
    own := { own with key, hasBegun := false }
  return (own, true)

def messageChaChaPoly (own : ChaChaPolyState) : ChaChaPolyState := if own.hasBegun then own else { own with hasBegun := true, aad := .empty, text := [], count := 0 }

/-- `chacha20_poly1305_aead_cipher`: what is only authenticated has to come before the text. -/
def updateChaChaPoly (own : ChaChaPolyState) (text : ByteArray) (hasPlace : Bool) : ChaChaPolyState × Given :=
  if text.isEmpty then (own, nothing) else
    let own := messageChaChaPoly own
    if !hasPlace then if own.count ≠ 0 then (own, none) else ({ own with aad := own.aad ++ text }, some (.empty, text.size))
    else
      let used := own.count % 64
      let out := (chacha own.key (own.vector.extract 4 12) (1 + own.count / 64 + 2 ^ 32 * toNatLE (own.vector.extract 0 4)) (zeros used ++ text)).extract used (used + text.size)
      ({ own with text := (if own.encrypts then out else text) :: own.text, count := own.count + text.size }, all out)
def endChaChaPoly (own : ChaChaPolyState) : ChaChaPolyState × Given :=
  let own := messageChaChaPoly own
  let tag := ChaCha20Poly1305.tag own.key own.vector own.aad (piecesOf own.text)
  let own := { own with hasBegun := false }
  if own.encrypts then ({ own with tag }, nothing)
  else (own, if tag.extract 0 own.tagSize == own.tag.extract 0 own.tagSize then nothing else none)

def setChaChaPoly (own : ChaChaPolyState) (words : List Parameter) : M (ChaChaPolyState × Bool) := do
  for (name, size, reason) in [("keylen", 32, invalidKeyLength), ("ivlen", 12, invalidVectorLength)] do
    let some n ← lengthNamed words name | return (own, false)
    if n.any (· ≠ size) then return ← refused own reason
  if (named words "tlsaad").isSome || (named words "tlsivfixed").isSome then unsupported "a cipher for the records of OpenSSL's own TLS"
  let some word := named words "tag" | return (own, true)
  if word.kind != typeOfOctets then return ← refused own failedToGet
  if word.size = 0 || word.size > 16 then return ← refused own invalidTagLength
  let some tag := word.data | return ({ own with tagSize := word.size }, true)
  if own.encrypts then return ← refused own tagNotNeeded
  return ({ own with tag := tag ++ own.tag.extract tag.size 16, tagSize := word.size }, true)
def tagOfChaChaPoly (own : ChaChaPolyState) (size : Nat) : M (ChaChaPolyState × Option ByteArray) := do
  if !own.encrypts then return ← refuse own tagNotSet
  if size = 0 || size > 16 then return ← refuse own invalidTagLength
  return (own, some (own.tag.extract 0 size))

/-! ## All of them -/

/-- Whether the length of a text is in bits. -/
def takesBits (own : CipherState) (about : Gen.Cipher) : Bool := match own with
  | .plain own => own.usesBits && modeOf about = .cfb1
  | _ => false

/-- `OSSL_FUNC_cipher_newctx` -/
def new (about : Gen.Cipher) : CipherState := match modeOf about with
  | .null => .null
  | .gcm => .gcm { keySize := about.keyBits / 8 }
  | .ccm => .ccm { keySize := about.keyBits / 8 }
  | .ocb => .ocb { keySize := about.keyBits / 8 }
  | .siv => .siv { keySize := about.keyBits / 8 }
  | .gcmSiv => .gcmSiv { keySize := about.keyBits / 8, key := zeros (about.keyBits / 8) }
  | .chachaPoly => .chachaPoly {}
  | _ => .plain (newPlain about)

/-- What a function of one family gives, for all. -/
@[inline] def as_ {σ α : Type} (to_ : σ → CipherState) (own : M (σ × α)) : M (CipherState × α) := do
  let (own, done) ← own
  return (to_ own, done)

/-- `OSSL_FUNC_cipher_encrypt_init`, `…_decrypt_init` -/
def begin_ (own : CipherState) (about : Gen.Cipher) (key vector : Option ByteArray) (encrypts : Bool) : M (CipherState × Bool) := match own with
  | .null => return (own, true)
  | .plain own => as_ .plain (beginPlain own (modeOf about) about key vector encrypts)
  | .gcm own => as_ .gcm (beginGcm own about key vector encrypts)
  | .ccm own => as_ .ccm (beginCcm own about key vector encrypts)
  | .ocb own => as_ .ocb (beginOcb own about key vector encrypts)
  | .siv own => as_ .siv (beginSiv own key encrypts)
  | .gcmSiv own => as_ .gcmSiv (beginGcmSiv own key vector encrypts)
  | .chachaPoly own => as_ .chachaPoly (beginChaChaPoly own key vector encrypts)

/-- `OSSL_FUNC_cipher_update`: a text, of which only CCM takes the length alone, and whether there is a place for what comes out. -/
def update (own : CipherState) (about : Gen.Cipher) (text : Option ByteArray) (size : Nat) (hasPlace : Bool) : M (CipherState × Given) := do
  let bytes ← match own, text with
    | .ccm _, _ => pure .empty
    | _, some text => pure text
    | _, none => if size = 0 then pure .empty else undefined "a text that isn't there"
  match own with
  | .null => return (own, some (if hasPlace then bytes else .empty, size))
  | .plain own => as_ .plain (updatePlain own (modeOf about) bytes size hasPlace)
  | .gcm own => as_ .gcm (updateGcm own bytes hasPlace)
  | .ccm own => as_ .ccm (updateCcm own text size hasPlace)
  | .ocb own => as_ .ocb (updateOcb own bytes hasPlace)
  -- These two take a null pointer for the end.
  | .siv own => if text.isNone then return (.siv own, (endSiv own).2) else as_ .siv (updateSiv own bytes hasPlace)
  | .gcmSiv own => as_ .gcmSiv (if text.isNone then endGcmSiv own else updateGcmSiv own bytes hasPlace)
  | .chachaPoly own => as_ .chachaPoly (pure (updateChaChaPoly own bytes hasPlace))

/-- `OSSL_FUNC_cipher_final` -/
def final (own : CipherState) (about : Gen.Cipher) : M (CipherState × Given) := match own with
  | .null => return (own, nothing)
  | .plain own => as_ .plain (endPlain own (modeOf about))
  | .gcm own => as_ .gcm (endGcm own)
  | .ccm own => as_ .ccm (pure (endCcm own))
  | .ocb own => as_ .ocb (endOcb own)
  | .siv own => as_ .siv (pure (endSiv own))
  | .gcmSiv own => as_ .gcmSiv (endGcmSiv own)
  | .chachaPoly own => as_ .chachaPoly (pure (endChaChaPoly own))

/-- `OSSL_FUNC_cipher_set_ctx_params` -/
def set (own : CipherState) (about : Gen.Cipher) (words : List Parameter) : M (CipherState × Bool) := match own with
  | .null => return (own, true)
  | .plain own => as_ .plain (setPlain own (modeOf about) about words)
  | .gcm own => as_ .gcm (setGcm own words)
  | .ccm own => as_ .ccm (setCcm own words)
  | .ocb own => as_ .ocb (setOcb own words)
  | .siv own => as_ .siv (setSiv own words)
  | .gcmSiv own => as_ .gcmSiv (setGcmSiv own words)
  | .chachaPoly own => as_ .chachaPoly (setChaChaPoly own words)

/-- The tag, by `OSSL_FUNC_cipher_get_ctx_params`. A cipher that has none knows nothing of the question, and that isn't wrong: nothing is written then. -/
def tag (own : CipherState) (size : Nat) : M (CipherState × Option ByteArray) := match own with
  | .null | .plain _ => return (own, some .empty)
  | .gcm own => as_ .gcm (tagOfGcm own size)
  | .ccm own => as_ .ccm (tagOfCcm own size)
  | .ocb own => as_ .ocb (tagOfOcb own size)
  | .siv own => as_ .siv (tagOfSiv own size)
  | .gcmSiv own => as_ .gcmSiv (tagOfGcmSiv own size)
  | .chachaPoly own => as_ .chachaPoly (tagOfChaChaPoly own size)

/-- The length of a key and of a vector, by the same function. SIV and GCM-SIV don't say the second, and it is the cipher's then. -/
def keySize : CipherState → Nat
  | .null => 0
  | .plain own => own.keySize
  | .gcm own => own.keySize
  | .ccm own => own.keySize
  | .ocb own => own.keySize
  | .siv own => own.keySize
  | .gcmSiv own => own.keySize
  | .chachaPoly _ => 32
def vectorSize : CipherState → Option Nat
  | .null => some 0
  | .plain own => some own.vectorSize
  | .gcm own => some own.vectorSize
  | .ccm own => some (15 - own.l)
  | .ocb own => some own.vectorSize
  | .siv _ | .gcmSiv _ => none
  | .chachaPoly _ => some 12

end NodeHost.Openssl.Modes
