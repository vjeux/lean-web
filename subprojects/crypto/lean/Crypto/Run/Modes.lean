import Crypto.Cipher.Ccm
import Crypto.Cipher.Cfb
import Crypto.Cipher.Cts
import Crypto.Cipher.Ecb
import Crypto.Cipher.GcmSiv
import Crypto.Cipher.KeyWrapPadded
import Crypto.Cipher.Named
import Crypto.Cipher.Ocb
import Crypto.Cipher.Registry
import Crypto.Cipher.Ofb
import Crypto.Cipher.Siv
import Crypto.Cipher.TripleDesWrap
import Crypto.Cipher.Xts
import Crypto.Run.Ciphers

/-! # Every block cipher in every mode -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- The bits of a request's text: its first `length`, or all of its bytes. -/
def textOf (r : Json) : Except String Bits := do
  let text ← bytes r "text"
  return Bits.first (← lengthOf r text) text

def shownBits (bits : Option Bits) (why : String) : Json := value? "text" (bits.map Bits.bytes) why

/-- ECB, CBC, CFB and OFB with blocks of any size. -/
def chained {B : Type} [BlockType B] (cipher : CipherOn B) (r : Json) : Answer := do
  let (decrypts, padded) := (flag r "decrypt", flag r "padded")
  let text ← bytes r "text"
  let iv ← match r.field? "iv" with
    | some _ => do
      let iv ← bytes r "iv"
      unless iv.size = BlockType.size B do return failed "an initialization vector of another size"
      pure (BlockType.read iv 0)
    | none => pure BlockType.zero
  let whole := "not whole blocks, or wrong padding"
  match ← string r "mode" with
  | "ecb" =>
    return value? "text" (match decrypts, padded with
      | false, false => Ecb.encrypt cipher text
      | true, false => Ecb.decrypt cipher text
      | false, true => Ecb.encryptPadded cipher text
      | true, true => Ecb.decryptPadded cipher text) whole
  | "cbc" =>
    return value? "text" (match decrypts, padded with
      | false, false => Cbc.encrypt cipher iv text
      | true, false => Cbc.decrypt cipher iv text
      | false, true => some (Cbc.encryptPadded cipher iv text)
      | true, true => Cbc.decryptPadded cipher iv text) whole
  | "ofb" => return shownBits (some (Ofb.applyBits cipher iv (← textOf r))) ""
  | "cfb" =>
    let s ← nat r "segment"
    let why := "no segments of this size"
    if s % 8 = 0 then return value? "text" ((if decrypts then Cfb.decrypt else Cfb.encrypt) cipher (s / 8) iv text) why
    return shownBits ((if decrypts then Cfb.decryptBits else Cfb.encryptBits) cipher s iv (← textOf r)) why
  | "cs1" => stolen iv .cs1
  | "cs2" => stolen iv .cs2
  | "cs3" => stolen iv .cs3
  | other => throw s!"no mode `{other}`"
where
  stolen (iv : B) (variant : Cts.Variant) : Answer := do
    return shownBits ((if flag r "decrypt" then Cts.decryptBits else Cts.encryptBits) cipher variant iv (← textOf r)) "a text without a whole block"

/-- The cipher that a request names, with its key. -/
def cipherOf (r : Json) : Except String (Option AnyCipher) := do
  let (name, key) := (← string r "cipher", ← bytes r "key")
  unless ["aes", "aria", "camellia", "sm4", "des-ede", "des-ede3"].contains name do throw s!"no cipher `{name}`"
  return AnyCipher.named name key

/-- A block cipher with a mode that only chains. -/
def blockMode (r : Json) : Answer := do
  match ← cipherOf r with
  | some (.of128 cipher) => chained cipher r
  | some (.of64 cipher) => chained cipher r
  | none => return failed "no key of the cipher"

/-- The function of keys that a request names, for the modes that make their own keys or need blocks of 128 bits. -/
def keyed (r : Json) : Except String (ByteArray → Option BlockCipher) := do
  match ← string r "cipher" with
  | "aes" => return Aes.withKey
  | "aria" => return Aria.withKey
  | "camellia" => return Camellia.withKey
  | "sm4" => return Sm4.withKey
  | other => throw s!"no cipher `{other}` with blocks of 128 bits"

/-- The modes for blocks of 128 bits only, but for XTS and the two that make their own keys. -/
def wideMode (r : Json) : Answer := do
  let some cipher := (← keyed r) (← bytes r "key") | return failed "no key of the cipher"
  let size ← pure ((nat? r "tag size").getD 16)
  let cipher := if flag r "inverse" then cipher.inverse else cipher
  match ← string r "mode" with
  | "ctr" =>
    let out := Ctr.applyBits cipher (← nat r "bits") (← blockOf r "counter") (← textOf r)
    return shownBits out "a counter of no length, or more blocks than it counts"
  | "gcm" => authenticated r (Gcm.encrypt cipher · · · size) (Gcm.decrypt cipher · · · size)
  | "ccm" => authenticated r (Ccm.encrypt cipher size · · ·) (Ccm.decrypt cipher size · · ·)
  | "ocb" => authenticated r (Ocb.encrypt cipher size · · ·) (Ocb.decrypt cipher size · · ·)
  | "wrap" =>
    let initial ← if (r.field? "iv").isSome then pure (read64BE (← bytes r "iv") 0) else pure KeyWrap.initialValue
    let text ← bytes r "text"
    return if flag r "decrypt" then value? "text" (KeyWrap.unwrap cipher text initial) "not the initial value"
      else value? "text" (KeyWrap.wrap cipher text initial) "not two or more blocks of 64 bits"
  | "wrap padded" =>
    let initial ← if (r.field? "iv").isSome then pure (read32BE (← bytes r "iv") 0) else pure KeyWrapPadded.icv2
    let text ← bytes r "text"
    return if flag r "decrypt" then value? "text" (KeyWrapPadded.unwrap cipher text initial) "not the initial value, or no zeros behind the text"
      else value? "text" (KeyWrapPadded.wrap cipher text initial) "no byte, or too many"
  | other => throw s!"no mode `{other}`"

/-- XTS on data units of `unit` bits, or on one that has all: the tweak value is a block, and it counts up for the next unit. -/
def xtsMode (r : Json) : Answer := do
  let decrypts := flag r "decrypt"
  let some (data, tweak) := Xts.withKey (← keyed r) (← bytes r "key") (decrypts || flag r "takes equal halves") | return failed "no key of the cipher twice, or the same one twice"
  let standard := if flag r "gb" then Xts.Standard.gb else .ieee
  let first ← bytes r "iv"
  let text ← textOf r
  let size := (nat? r "unit").getD text.length
  let mut rest := text.toList
  let mut out : List Bool := []
  let units := if size = 0 then 1 else (text.length + size - 1) / size
  for i in [0 : units] do
    let t := tweak.encrypt (Block.read (ofNatLE 16 (toNatLE first + i)) 0)
    let own := if units = 1 then text else Bits.ofList (rest.take size)
    if units ≠ 1 then rest := rest.drop size
    match (if decrypts then Xts.decryptUnit else Xts.encryptUnit) standard data t own with
    | some done =>
      if units = 1 then return value "text" done.bytes
      out := done.toList.reverseAux out
    | none => return failed "a data unit of no size that there is"
  return value "text" (Bits.ofList out.reverse).bytes

/-- SIV (RFC 5297) with the strings of associated data that a request lists, and the synthetic vector before or behind the text. -/
def sivMode (r : Json) : Answer := do
  let some (k1, k2) := Siv.withKey (← keyed r) (← bytes r "key") | return failed "no key of the cipher twice"
  let data ← match (r.field? "strings").bind Json.arr? with
    | some all => all.mapM fun own => match own.hex? with
      | some bytes => pure bytes
      | none => throw "no string of bytes"
    | none => pure []
  let text ← bytes r "text"
  return if flag r "decrypt" then value? "text" (Siv.decrypt k1 k2 data text) "FAIL" else value? "text" (Siv.encrypt k1 k2 data text) "too many strings"

/-- AES-GCM-SIV (RFC 8452). -/
def gcmSivMode (r : Json) : Answer := do
  let key ← bytes r "key"
  let takes192 := flag r "takes 192"
  authenticated r (GcmSiv.encrypt key · · · takes192) (GcmSiv.decrypt key · · · takes192)

/-- RFC 3217's key wrap, or with `any` OpenSSL's for a text of whole blocks. -/
def tripleDesWrap (r : Json) : Answer := do
  let key ← bytes r "key"
  let some kek := TripleDes.withKey key | return failed "no key of the cipher"
  let text ← bytes r "text"
  if !flag r "any" && !flag r "decrypt" && !TripleDesWrap.mayWrap key text then return failed "a key of two keys for one of three"
  if flag r "decrypt" then return value? "text" ((if flag r "any" then TripleDesWrap.unwrapText else TripleDesWrap.unwrap) kek text) "another size, checksum or parity"
  return value? "text" ((if flag r "any" then TripleDesWrap.wrapText else TripleDesWrap.wrap) kek (read64BE (← bytes r "iv") 0) text) "no key of 24 bytes"

/-- An authenticated cipher by its `name` in the registry of RFC 5116. -/
def namedAead (r : Json) : Answer := do
  let name ← string r "name"
  let some own := namedAeads.find? (·.name = name) | throw s!"no algorithm `{name}`"
  let some cipher := own.withKey (← bytes r "key") (← bytes r "iv").size | return failed "no key of the algorithm"
  authenticated r cipher.encrypt cipher.decrypt

/-- What the texts ask of who uses a key: whether a row of SP 800-38D, C allows so many calls for messages of so many bytes, and whether three keys are a bundle of Triple DES. -/
def keyUse (r : Json) : Answer := do
  match ← string r "of" with
  | "short tags" => return .obj [("allowed", .bool (Gcm.isWithinRow (← nat r "tag size") (← nat r "most bytes") (← nat r "calls")))]
  | "triple des" => return .obj [("allowed", .bool (TripleDes.isBundle (← bytes r "key") (flag r "takes two")))]
  | other => throw s!"nothing is asked of a key for `{other}`"

/-- CMAC (SP 800-38B) with `bits` bits, of a message of any number of bits. -/
def cmac (r : Json) : Answer := do
  let message ← bytes r "message"
  let message := Bits.first (← lengthOf r message) message
  let bits ← nat r "bits"
  let code ← match ← cipherOf r with
    | some (.of128 cipher) => pure (Cmac.generate cipher message bits)
    | some (.of64 cipher) => pure (Cmac.generate cipher message bits)
    | none => return failed "no key of the cipher"
  return value? "mac" (code.map Bits.bytes) "more bits than a block has"

/-- Whether a code is the right one (SP 800-38B, 6.3). -/
def cmacVerify (r : Json) : Answer := do
  let message ← bytes r "message"
  let message := Bits.first (← lengthOf r message) message
  let mac ← bytes r "mac"
  let received := Bits.first ((nat? r "bits").getD (8 * mac.size)) mac
  match ← cipherOf r with
  | some (.of128 cipher) => return .obj [("valid", .bool (Cmac.verify cipher message received))]
  | some (.of64 cipher) => return .obj [("valid", .bool (Cmac.verify cipher message received))]
  | none => return failed "no key of the cipher"

/-- What the last of `count` encryptions or decryptions gives in NIST's tests that chain. The next text is what the first bits of the input block were before, so first the vector and then what came out. With `takes the last`, as
in the tests of Triple DES that decrypt, it is what came out last, or in CFB mode the output block. -/
def modeChain (r : Json) : Answer := do
  match ← cipherOf r with
  | some (.of128 cipher) => go cipher
  | some (.of64 cipher) => go cipher
  | none => return failed "no key of the cipher"
where
  go {B : Type} [BlockType B] (cipher : CipherOn B) : Answer := do
    let decrypts := flag r "decrypt"
    let count ← nat r "count"
    let size := 8 * BlockType.size B
    let iv := (← (r.field? "iv").elim (pure none) fun _ => some <$> bytes r "iv").getD .empty
    let text ← textOf r
    let same := flag r "takes the last"
    match ← string r "mode" with
    | "ecb" =>
      let f := if decrypts then cipher.decrypt else cipher.encrypt
      let mut input : B := BlockType.read text.bytes 0
      for _ in [0 : count] do input := f input
      return value "text" (BlockType.bytes input)
    | "cbc" =>
      let mut (input, chain, before) := (BlockType.read text.bytes 0, BlockType.read iv 0, BlockType.read (B := B) iv 0)
      for _ in [0 : count] do
        let output := if decrypts then BlockType.xor (cipher.decrypt input) chain else cipher.encrypt (BlockType.xor input chain)
        chain := if decrypts then input else output
        (input, before) := (if same then output else before, output)
      return value "text" (BlockType.bytes before)
    | "ofb" =>
      let mut (input, register, before) := (BlockType.read text.bytes 0, BlockType.read iv 0, BlockType.read (B := B) iv 0)
      for _ in [0 : count] do
        let stream := cipher.encrypt register
        let output := BlockType.xor input stream
        (input, before) := (if same then register else before, output)
        register := stream
      return value "text" (BlockType.bytes before)
    | "cfb" =>
      let s ← nat r "segment"
      -- The register holds the vector and the ciphertext so far; its first segment is what the next text is when `same` is not set.
      let mut register := Bits.toList { bytes := iv }
      let mut input := text.toList
      let mut given := register
      let mut output : List Bool := []
      for _ in [0 : count] do
        let stream := (Cfb.onBits cipher register).take s
        output := Cfb.xorBits input stream
        let c := if decrypts then input else output
        let next := if same then stream else given.take s
        given := given.drop s ++ output
        register := (register ++ c).drop s
        input := next
      return value "text" (Bits.ofList output).bytes
    | other => throw s!"no mode `{other}` with blocks of {size} bits"

end Crypto.Run
