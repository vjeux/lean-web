import Crypto.Hash.Sha3

/-!
# cSHAKE and KMAC

SP 800-185: SHAKE with a name and a customization, and a code made of it. Strings have any number of bits here; the first bit of a byte is the least significant one, as in FIPS 202, and bits of the last byte behind the string are 0.
-/

namespace Crypto.Sha3

/-- A string of bits as FIPS 202, B.1 has them in bytes. -/
structure BitString where
  bytes : ByteArray
  length : Nat

namespace BitString

/-- A string of whole bytes. -/
def ofBytes (bytes : ByteArray) : BitString := ⟨bytes, 8 * bytes.size⟩

/-- Two strings, one after the other: the second one moves by the bits that the last byte of the first one has. -/
def append (a b : BitString) : BitString :=
  let (whole, part) := (a.length / 8, a.length % 8)
  if part = 0 then ⟨a.bytes.extract 0 whole ++ b.bytes, a.length + b.length⟩
  else
    let first := a.bytes[whole]! % (1 <<< part.toUInt8)
    let size := (a.length + b.length + 7) / 8
    ⟨a.bytes.extract 0 whole ++ tabulate (size - whole) fun i =>
      (if i = 0 then first else b.bytes[i - 1]! >>> (8 - part).toUInt8) ||| (if i < b.bytes.size then b.bytes[i]! <<< part.toUInt8 else 0), a.length + b.length⟩

instance : Append BitString := ⟨append⟩

/-- The same string, with bits 0 for what its last byte has more. -/
def clear (a : BitString) : BitString :=
  let (whole, part) := (a.length / 8, a.length % 8)
  ⟨if part = 0 then a.bytes.extract 0 whole else (a.bytes.extract 0 whole).push (a.bytes[whole]! % (1 <<< part.toUInt8)), a.length⟩

end BitString

/-- How many bytes a number needs, at least 1: the smallest n for which 2^(8 n) > x (SP 800-185, 2.3.1). -/
def bytesOf (x : Nat) : Nat := Nat.log2 x / 8 + 1

/-- left_encode and right_encode (SP 800-185, 2.3.1), for x < 2^2040. -/
def leftEncode (x : Nat) : ByteArray := ByteArray.empty.push (bytesOf x).toUInt8 ++ ofNatBE (bytesOf x) x
@[inherit_doc leftEncode] def rightEncode (x : Nat) : ByteArray := (ofNatBE (bytesOf x) x).push (bytesOf x).toUInt8

/-- encode_string (SP 800-185, 2.3.2). -/
def encodeString (s : BitString) : BitString := .ofBytes (leftEncode s.length) ++ s.clear

/-- bytepad (SP 800-185, 2.3.3): whole bytes, a multiple of `w` of them. -/
def bytepad (x : BitString) (w : Nat) : ByteArray := fillTo w (BitString.ofBytes (leftEncode w) ++ x).bytes

/-- What the two security strengths differ in: the rate in bytes (SP 800-185, 3.3). -/
inductive Strength where
  | s128 | s256
deriving DecidableEq

def Strength.rate : Strength → Nat
  | .s128 => 168
  | .s256 => 136

/-- cSHAKE128 and cSHAKE256 (SP 800-185, 3.3): SHAKE when there is no name and no customization. `l` is how many bits come out. -/
def cshake (strength : Strength) (x : BitString) (l : Nat) (n s : BitString) : ByteArray :=
  if l = 0 then .empty
  else if n.length = 0 ∧ s.length = 0 then keccak strength.rate .xof x.bytes x.length l
  else
    let all := BitString.ofBytes (bytepad (encodeString n ++ encodeString s) strength.rate) ++ x
    keccak strength.rate .custom all.bytes all.length l

/-- KMAC128 and KMAC256 (SP 800-185, 4.3) with `l` bits, and with `isXof` KMACXOF128 and KMACXOF256 (4.3.1), whose output does not depend on how many bits are asked. -/
def kmac (strength : Strength) (k x : BitString) (l : Nat) (s : BitString := .ofBytes .empty) (isXof : Bool := false) : ByteArray :=
  let newX := BitString.ofBytes (bytepad (encodeString k) strength.rate) ++ x.clear ++ .ofBytes (rightEncode (if isXof then 0 else l))
  cshake strength newX l (.ofBytes "KMAC".toUTF8) s

end Crypto.Sha3
