import Crypto.Cipher.Aes
import Crypto.Cipher.Cbc
import Crypto.Cipher.ChaCha20Poly1305
import Crypto.Cipher.Gcm
import Crypto.Cipher.KeyWrap
import Crypto.Run.Request

/-! # Ciphers -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- An answer of AES under the key of a request, or with `inverse` of its inverse, which SP 800-38F, 5.1 allows as the cipher to wrap with. A key of another length gives no result (FIPS 197, 5). -/
def withAes (r : Json) (answer : BlockCipher → Answer) : Answer := do
  match Aes.withKey (← bytes r "key") with
  | some c => answer (if flag r "inverse" then c.inverse else c)
  | none => return failed "no key of AES"

def blockOf (r : Json) (name : String) : Except String Block := do
  let b ← bytes r name
  unless b.size = 16 do throw s!"`{name}` is no block"
  return Block.read b 0

/-- Whole blocks, one by one (SP 800-38A, 6.1). -/
def aesBlocks (r : Json) : Answer := withAes r fun c => do
  let key ← bytes r "key"
  -- With `equivalent`, by the equivalent inverse cipher (FIPS 197, 5.3.5).
  let f := if flag r "decrypt" then (if flag r "equivalent" then Aes.eqInvBlock key (key.size / 4 + 6) else c.decrypt) else c.encrypt
  let text ← bytes r "text"
  let mut out := ByteArray.empty
  for i in [0 : text.size / 16] do out := (f (Block.read text (16 * i))).push out
  return value "text" out

def aesCbc (r : Json) : Answer := withAes r fun c => do
  let (iv, text) := (← blockOf r "iv", ← bytes r "text")
  let out := match flag r "decrypt", flag r "padded" with
    | false, false => Cbc.encrypt c iv text
    | true, false => Cbc.decrypt c iv text
    | false, true => some (Cbc.encryptPadded c iv text)
    | true, true => Cbc.decryptPadded c iv text
  return value? "text" out "not whole blocks, or wrong padding"

/-- What the last of 1,000 encryptions or decryptions gives (AESAVS, 6.4.1 and 6.4.2): with an `iv`, in CBC mode. -/
def aesChain (r : Json) : Answer := withAes r fun c => do
  let decrypt := flag r "decrypt"
  let f := if decrypt then c.decrypt else c.encrypt
  let mut text ← blockOf r "text"
  if (r.field? "iv").isNone then
    for _ in [0 : 1000] do text := f text
    return value "text" text.bytes
  -- `chain` is what the mode combines with, the ciphertext before; `before` is the result before, which is the next text.
  let iv ← blockOf r "iv"
  let mut (chain, before) := (iv, iv)
  for _ in [0 : 1000] do
    let result := if decrypt then (f text).xor chain else f (text.xor chain)
    chain := if decrypt then text else result
    (text, before) := (before, result)
  return value "text" before.bytes

/-- Counter mode, in which the last `bits` bits of the first counter block count, on whole bytes or on the first `length` bits of
a text. -/
def aesCtr (r : Json) : Answer := withAes r fun c => do
  let (cipher, m, counter, text) := (c, ← nat r "bits", ← blockOf r "counter", ← bytes r "text")
  let length ← lengthOf r text
  let out :=
    if (nat? r "length").isSome then (Ctr.applyBits cipher m counter (Bits.first length text)).map Bits.bytes
    else Ctr.apply cipher m counter text
  return value? "text" out "a counter of no length, or more blocks than it counts"

/-- An algorithm for authenticated encryption, in the two directions. The vectors have the tag apart. -/
def authenticated (r : Json) (encrypt decrypt : (iv text aad : ByteArray) → Option ByteArray) : Answer := do
  let (iv, text, aad) := (← bytes r "iv", ← bytes r "text", ← bytes r "aad")
  if flag r "decrypt" then
    return value? "text" (decrypt iv (text ++ (← bytes r "tag")) aad) "FAIL"
  match encrypt iv text aad with
  | some sealed =>
    return .obj [("text", Json.ofHex (sealed.extract 0 text.size)), ("tag", Json.ofHex (sealed.extract text.size sealed.size))]
  | none => return failed "a length that the algorithm does not have"

/-- GCM with tags of `tag size` bytes. -/
def aesGcm (r : Json) : Answer := withAes r fun c => do
  let size ← nat r "tag size"
  authenticated r (Gcm.encrypt c · · · size) (Gcm.decrypt c · · · size)

def aesWrap (r : Json) : Answer := withAes r fun c => do
  let text ← bytes r "text"
  return if flag r "decrypt" then value? "text" (KeyWrap.unwrap c text) "not the initial value"
    else value? "text" (KeyWrap.wrap c text) "not two or more blocks of 64 bits"

def chacha20 (r : Json) : Answer := do
  let out := ChaCha20.apply (← bytes r "key") (← nat r "counter") (← bytes r "iv") (← bytes r "text")
  return value? "text" out "a length that the algorithm does not have"

def chacha20Poly1305 (r : Json) : Answer := do
  let a := ChaCha20Poly1305.aead (← bytes r "key")
  authenticated r a.encrypt a.decrypt

end Crypto.Run
