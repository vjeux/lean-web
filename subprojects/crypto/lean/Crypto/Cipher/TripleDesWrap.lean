import Crypto.Cipher.Cbc
import Crypto.Cipher.Des
import Crypto.Hash.Function

/-!
# Triple DES key wrap

RFC 3217, 3: a key for Triple DES under another one, which is CMS's old key wrap and Node's `des3-wrap`.
-/

namespace Crypto.TripleDesWrap

/-- A string with its bytes in the other order (3.1, step 7). [RFC 3217: 3.1/18; 3.2/11; 3.4/3; 4.1/25; 4.2/11] -/
def reverse (bytes : ByteArray) : ByteArray := tabulate bytes.size fun i => bytes[bytes.size - 1 - i]!

/-- The initialization vector of the second encryption (3.1, step 8). [RFC 3217: 3.1/22; 4.1/29] -/
def secondIv : UInt64 := 0x4adda22c79e82105

/-- The checksum of a key (2): the first eight bytes of its SHA-1 digest. [RFC 3217: 2/4, 6; 3.4/3] -/
def checksum (key : ByteArray) : ByteArray := (Hash.sha1.digest key).extract 0 8

/-- Encryption twice, with the bytes in the other order between (3.1, steps 5 to 8), of a text in whole blocks. Node's `des3-wrap`, which is OpenSSL's, is this for a text of any number of blocks, without a look at parity. -/
def wrapText (kek : CipherOn UInt64) (iv : UInt64) (text : ByteArray) : Option ByteArray := do
  -- [RFC 3217: 3.1/6, 8, 12 to 14; 4.1/13, 15, 19 to 21]
  let temp1 ← Cbc.encrypt kek iv (text ++ checksum text)
  -- [RFC 3217: 3.1/15, 17, 19, 21; 4.1/22, 24, 26, 28]
  Cbc.encrypt kek secondIv (reverse (push64BE .empty iv ++ temp1))

/-- Its inverse (3.2, steps 2 to 7): `none` when there is no whole block between the vector and the checksum, or the checksum is another one. -/
def unwrapText (kek : CipherOn UInt64) (wrapped : ByteArray) : Option ByteArray := do
  if wrapped.size < 24 then none
  -- [RFC 3217: 3.2/6 to 8, 10, 12; 4.2/6 to 8, 10, 12]
  let temp2 := reverse (← Cbc.decrypt kek secondIv wrapped)
  -- [RFC 3217: 3.2/14, 15, 17 to 19; 4.2/14, 15, 17 to 19]
  let text ← Cbc.decrypt kek (read64BE temp2 0) (temp2.extract 8 temp2.size)
  -- [RFC 3217: 3.2/21, 22; 4.2/21 to 23]
  let (cek, icv) := (text.extract 0 (text.size - 8), text.extract (text.size - 8) text.size)
  -- [RFC 3217: 3.2/24, 25; 4.2/25, 26]
  if checksum cek = icv then some cek else none

/-- Key wrap (3.1) of a key of 24 bytes, whose bytes are given odd parity first (step 1). The vector is drawn by who calls (step 4). [RFC 3217: 3.1/10] -/
def wrap (kek : CipherOn UInt64) (iv : UInt64) (key : ByteArray) : Option ByteArray :=
  -- [RFC 3217: 3.1/4, 23; 3.4/3; RFC 3370: 4.3.1/6]
  if key.size = 24 then wrapText kek iv (tabulate 24 fun i => Des.oddParity key[i]!) else none

/-- "[A] Two-key Triple-DES key MUST NOT be used to wrap a Three-key Triple-DES key that is comprised of three unique DES keys" (3): whether a key may wrap another one. A key of two keys has 16 bytes, or 24 of which the last eight are the first. -/
def mayWrap (kek key : ByteArray) : Bool :=
  let own := fun (k : ByteArray) (i : Nat) => read64BE (tabulate 8 fun j => k[i + j]! >>> 1) 0
  let hasTwo := kek.size = 16 || own kek 0 == own kek 16
  !(hasTwo && own key 0 != own key 8 && own key 8 != own key 16 && own key 0 != own key 16)

/-- Key unwrap (3.2): `none` is an error: 40 bytes are asked (step 1), the checksum (step 7), and odd parity of each byte (step 8). -/
def unwrap (kek : CipherOn UInt64) (wrapped : ByteArray) : Option ByteArray := do
  -- [RFC 3217: 3.2/4; RFC 3370: 4.3.1/7]
  if wrapped.size ≠ 40 then none
  -- [RFC 3370: 4.3.1/7]
  let cek ← unwrapText kek wrapped
  -- [RFC 3217: 3.2/27, 28; RFC 3370: 4.3.1/7]
  if (List.range cek.size).all fun i => Des.oddParity cek[i]! == cek[i]! then some cek else none

end Crypto.TripleDesWrap
