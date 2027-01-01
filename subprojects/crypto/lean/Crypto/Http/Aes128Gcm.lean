import Crypto.Cipher.Aes
import Crypto.Cipher.Gcm
import Crypto.Kdf.Hkdf

/-!
# The content coding aes128gcm

RFC 8188: a body of HTTP in records, each encrypted by itself, behind a header that says how.
-/

namespace Crypto.Aes128Gcm

/-- The header block (2.1): `salt` of 16 octets, the record size `rs`, and the name of the key. -/
structure Header where
  salt : ByteArray
  recordSize : Nat
  keyId : ByteArray
deriving DecidableEq

/-- What a header can be written as: a salt of 16 octets, a record size of 18 or more in 32 bits, and a name of up to 255 octets (2.1). -/
def Header.supported (h : Header) : Bool := h.salt.size = 16 && 18 ≤ h.recordSize && h.recordSize < 2 ^ 32 && h.keyId.size ≤ 255

def Header.bytes (h : Header) : ByteArray := h.salt ++ ofNatBE 4 h.recordSize ++ ByteArray.empty.push h.keyId.size.toUInt8 ++ h.keyId

/-- The header at the start of a body, and where its records begin; `none` when the body ends in it, and for a record size below 18, which is invalid (2.1). -/
def readHeader (body : ByteArray) : Option (Header × Nat) :=
  if 21 ≤ body.size then
    let size := body[20]!.toNat
    let h : Header := ⟨body.extract 0 16, toNatBE (body.extract 16 20), body.extract 21 (21 + size)⟩
    if 21 + size ≤ body.size ∧ 18 ≤ h.recordSize then some (h, 21 + size) else none
  else none

/-- cek_info and nonce_info (2.2, 2.3): a text and an octet 0. -/
def keyInfo : ByteArray := "Content-Encoding: aes128gcm".toUTF8.push 0
@[inherit_doc keyInfo] def nonceInfo : ByteArray := "Content-Encoding: nonce".toUTF8.push 0

/-- The content-encryption key and the nonce that the record sequence number is combined with (2.2, 2.3), from the salt and the input-keying material. -/
def keys (salt ikm : ByteArray) : Option (ByteArray × ByteArray) := do
  let prk := Hkdf.extract .sha256 salt ikm
  return (← Hkdf.expand .sha256 prk keyInfo 16, ← Hkdf.expand .sha256 prk nonceInfo 12)

/-- The nonce of a record (2.3): the record sequence number is a number of 96 bits that starts at zero. -/
def nonce (base : ByteArray) (seq : Nat) : ByteArray := xor base (ofNatBE 12 seq)

/-- The data of a record without its padding (2): "the padding delimiter is the last non-zero-valued octet of the record", 2 in the last record and 1 in all others. `none` when there is no such octet or another one. -/
def unpad (isLast : Bool) (record : ByteArray) : Option ByteArray :=
  go record.size
where
  go : Nat → Option ByteArray
    | 0 => none
    | n + 1 => if record[n]! = 0 then go n else if record[n]! = (if isLast then 2 else 1) then some (record.extract 0 n) else none

/-- The data and the padding of a record: the delimiter, and as many octets 0 as `zeros'` says. -/
def pad (isLast : Bool) (data : ByteArray) (zeros' : Nat) : ByteArray := data.push (if isLast then 2 else 1) ++ zeros zeros'

/-- The records from a place in the body on, decrypted (2): each has `rs` octets, and the last one can be shorter. `none` when one of them is not right. That there has to be a last record with its delimiter tells a body that was cut short from a whole one. -/
def decryptRecords (gcm : Aead) (base body : ByteArray) (rs : Nat) : (fuel seq start : Nat) → (output : ByteArray) → Option ByteArray
  | 0, _, _, _ => none
  | fuel + 1, seq, start, output => do
    let isLast := decide (body.size ≤ start + rs)
    let record ← gcm.decrypt (nonce base seq) (body.extract start (start + rs)) .empty
    let output := output ++ (← unpad isLast record)
    if isLast then some output else decryptRecords gcm base body rs fuel (seq + 1) (start + rs) output

/-- The content of a body with the coding `aes128gcm`, for the input-keying material that its header names. What it gives is the whole content or nothing: "A partially delivered message MUST NOT be processed as though the entire message was successfully delivered" (4.2). -/
def decode (ikm : (keyId : ByteArray) → Option ByteArray) (body : ByteArray) : Option ByteArray := do
  let (h, start) ← readHeader body
  let (key, base) ← keys h.salt (← ikm h.keyId)
  let cipher ← Aes.withKey key
  decryptRecords (Gcm.aead cipher) base body h.recordSize (body.size + 1) 0 start .empty

/-- Records of some data, each with its padding (2): what there is of data goes into the first records, and `padding` says how many octets 0 each has, for which it has room beside the delimiter. -/
def encryptRecords (gcm : Aead) (base : ByteArray) (rs : Nat) (padding : Nat → Nat) : (fuel seq : Nat) → (data output : ByteArray) → Option ByteArray
  | 0, _, _, _ => none
  | fuel + 1, seq, data, output => do
    let room := rs - 17
    let size := min data.size (room - min (padding seq) room)
    let isLast := decide (size = data.size)
    let record := pad isLast (data.extract 0 size) (min (padding seq) room)
    let output := output ++ (← gcm.encrypt (nonce base seq) record .empty)
    if isLast then some output else encryptRecords gcm base rs padding fuel (seq + 1) (data.extract size data.size) output

/-- A body with the coding `aes128gcm` of some content: its header, whose salt is drawn by who calls, and its records. -/
def encode (h : Header) (ikm content : ByteArray) (padding : Nat → Nat := fun _ => 0) : Option ByteArray := do
  if !h.supported then none
  let (key, base) ← keys h.salt ikm
  let cipher ← Aes.withKey key
  let records ← encryptRecords (Gcm.aead cipher) base h.recordSize padding (content.size + 2) 0 content .empty
  return h.bytes ++ records

end Crypto.Aes128Gcm
