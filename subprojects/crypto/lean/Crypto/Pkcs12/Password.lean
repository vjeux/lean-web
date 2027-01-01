import Crypto.Cms.Algorithms
import Crypto.Gen.Pieces.Rfc7292
import Crypto.Pkix.Passwords

/-!
# Keys from passwords as PKCS #12 makes them

The string that a password is (RFC 7292, B.1), the method by which a hash function makes "various types of pseudorandom bits" of it (B.2 to B.4), and the six ciphers that take their keys from it (C). The text keeps them for old files: "PBES2 should be used as encryption scheme, with PBKDF2 as the key derivation function" (B).
-/

namespace Crypto.Pkcs12

open Crypto.Asn1 Crypto.Ber Crypto.Pkix
open Crypto.Cms (ContentCipher contentCipherOf lacks withParity)

/-! ## Passwords -/

/-- "[A]ll passwords are created from BMPStrings with a NULL terminator. This means that each character in the original BMPString is encoded in 2 bytes in big-endian format (most-significant byte first). There are no Unicode byte order marks" (RFC 7292, B.1). A character beyond U+FFFF, which a BMPString doesn't have, is written as its
two surrogates, as programs do (`docs/open-points.md`). -/
def passwordOctets (own : String) : ByteArray :=
  (own.toList.foldl (fun out one => (codes one.toNat).foldl (fun out code => (out.push (code / 256).toUInt8).push (code % 256).toUInt8) out) ByteArray.empty).push 0 |>.push 0
where
  codes (code : Nat) : List Nat := if code < 0x10000 then [code] else [0xD800 + (code - 0x10000) / 1024, 0xDC00 + (code - 0x10000) % 1024]

/-- A password for both kinds of derivation: the octets of `passwordOctets` for the one of RFC 7292, B, and its text for those of PKCS #5, which leaves open which octets it is: "ASCII and UTF-8 are two possibilities" (RFC 7292, B.1). With PBMAC1 "all passwords […] MUST be created from UTF-8 encoding [RFC3629] without a NULL terminator or Byte
Order Mark (BOM)" (RFC 9879, 6). -/
structure Password where
  octets : ByteArray
  text : ByteArray
deriving DecidableEq

def Password.of (own : String) : Password := ⟨passwordOctets own, own.toUTF8⟩
/-- No password, which some programs take for no octets, and not for the two of the terminator (`docs/open-points.md`). -/
def Password.none : Password := ⟨.empty, .empty⟩

/-- The passwords that stand for what somebody has given: a text that isn't empty is itself, and for an empty one, or none at all, a program tries both forms, as Node does. -/
def Password.formsOf (own : Option String) : List Password := match own.getD "" with
  | "" => [.of "", .none]
  | own => [.of own]

/-! ## The general method -/

/-- "Concatenate copies of the salt together to create a string S of length v(ceiling(s/v)) bits (the final copy of the salt may be truncated to create S). Note that if the salt is the empty string, then so is S", and so the password to P (RFC 7292, B.2, steps 2 and 3): `v` in octets. -/
def filled (own : ByteArray) (v : Nat) : ByteArray := tabulate (v * Number.ceilDiv own.size v) fun i => own[i % own.size]!

/-- "H^r (D||I)", the hash of the hash, `r` times (RFC 7292, B.2, step 6 A, with erratum 4356). -/
def hashed (hash : Hash) (r : Nat) (own : ByteArray) : ByteArray := (List.range r).foldl (fun own _ => hash.digest own) own

/-- "Treating I as a concatenation I_0, I_1, ..., I_(k-1) of v-bit blocks, […] modify I by setting I_j=(I_j+B+1) mod 2^v for each j" (RFC 7292, B.2, step 6 C). -/
def advanced (own b : ByteArray) (v : Nat) : ByteArray :=
  let add := toNatBE b + 1
  (List.range (own.size / v)).foldl (fun out j => out ++ ofNatBE v ((toNatBE (own.extract (j * v) ((j + 1) * v)) + add) % 2 ^ (8 * v))) .empty

/-- So many octets for a purpose, which is "identified by a byte called "ID"" (RFC 7292, B.2 and B.3), from a password as `passwordOctets` has it. "Let H be a hash function built around a compression function" with a message input of `v` bits, which is the length of its block: 64 octets for MD5, SHA-1, SHA-224 and SHA-256, and 128 for the
others (step 1's table). -/
def derive (hash : Hash) (id : UInt8) (password salt : ByteArray) (iterations size : Nat) : Option ByteArray :=
  let v := hash.blockSize
  if iterations = 0 ∨ v = 0 ∨ hash.outputSize = 0 then none
  else
    let diversifier := tabulate v fun _ => id
    let start := filled salt v ++ filled password v
    let (out, _) := (List.range (Number.ceilDiv size hash.outputSize)).foldl (fun (out, own) _ =>
      let a := hashed hash iterations (diversifier ++ own)
      (out ++ a, advanced own (tabulate v fun i => a[i % a.size]!) v)) (ByteArray.empty, start)
    some (out.extract 0 size)

/-- The three purposes: "key material for performing encryption or decryption", "an IV (Initial Value) for encryption or decryption" and "an integrity key for MACing" (RFC 7292, B.3). -/
def forKey : UInt8 := 1
@[inherit_doc forKey] def forIv : UInt8 := 2
@[inherit_doc forKey] def forMac : UInt8 := 3

/-- "The MAC keys that are derived have the same length as the hash function's output" (RFC 7292, B.4). -/
def macKey (hash : Hash) (password salt : ByteArray) (iterations : Nat) : Option ByteArray := derive hash forMac password salt iterations hash.outputSize

/-! ## The six ciphers -/

/-- `pkcs-12PbeIds` with a number (RFC 7292, C). -/
def idPbe (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 12, 1, n]

/-- The schemes of RFC 7292, C by their numbers, "all of which use the procedure detailed in Appendices B.2 and B.3 to construct keys (and IVs, where needed)", with SHA-1: how many octets the key has, and the cipher with the vector: RC4 with 128 and 40 bits, for which "it is unnecessary to derive an IV", Triple DES with three keys and
with two, and RC2 with 128 and 40. -/
def schemes : List (Nat × Nat × (ByteArray → ContentCipher)) :=
  [(1, 16, fun _ => .rc4), (2, 5, fun _ => .rc4), (3, 24, .of .desEde3), (4, 16, .of .desEde3), (5, 16, .rc2 128), (6, 5, .rc2 40)]

/-- One of these schemes with its parameters: "the salt that is used to generate the key (and IV, if necessary) and the number of iterations to carry out" (RFC 7292, C). -/
structure PbeParameters where
  scheme : Nat
  salt : ByteArray
  iterations : Nat
deriving DecidableEq

/-- The module of PKCS #12 (RFC 7292, D) with those that it imports from, and that of PBMAC1 in it (RFC 9879, B). -/
def module_ : Thunk Spec := .mk fun _ => specOf ["PKCS-12", "PKCS5v2-1", "PKIX1Explicit88"]

/-- pkcs-12PbeParams, "a salt … and the number of iterations" (RFC 7292, C with erratum 5795), which stands beside the text's module. -/
def pbeModule : Thunk Spec := .mk fun _ => Spec.of (readPiece "rfc7292" Pieces.Rfc7292.section_C'1).toOption.toList

def pbeOf (own : AlgorithmIdentifier) (rules : Rules := .basic) : Option (Result PbeParameters) :=
  (schemes.find? fun (n, _) => own.algorithm = idPbe n).map fun (scheme, _) => do
    let some parameters := own.parameters | throw ⟨"RFC 7292, C", "the encryption needs its parameters"⟩
    let value ← readPbe parameters rules
    return { scheme, salt := ← octets (← part value "salt"), iterations := ← natural (← part value "iterations") }
where
  /-- pkcs-12PbeParams: a salt and a number (RFC 7292, C). Its type stands in the text and not in the module; the one of PBES1 has the same shape but for the length of its salt. -/
  readPbe (own : ByteArray) (rules : Rules) : Result Val := do read? pbeModule.get rules (← pbeModule.get.type? "Pieces" "Pkcs-12PbeParams") own

def PbeParameters.identifier (own : PbeParameters) : Result AlgorithmIdentifier := do
  return { algorithm := idPbe own.scheme, parameters := some (← writeAs pbeModule.get "Pieces" "Pkcs-12PbeParams" (.components [("salt", .octets own.salt), ("iterations", number own.iterations)])) }

/-- The cipher and its key. "[T]he key's parity bits should be set after the 64 bits have been produced", and "[s]imilar concerns hold for 2-key and 3-key triple-DES keys" (RFC 7292, B.2); two keys make a bundle whose third is the first. -/
def PbeParameters.cipher (own : PbeParameters) (password : ByteArray) : Option (ContentCipher × ByteArray) := do
  let (_, size, cipher) ← schemes.find? (·.1 = own.scheme)
  let key ← derive .sha1 forKey password own.salt own.iterations size
  let cipher := cipher (← derive .sha1 forIv password own.salt own.iterations 8)
  return (cipher, withParity cipher (if own.scheme = 4 then key ++ key.extract 0 8 else key))

/-- How octets are encrypted under a password in a file: by PBES2, whose password is UTF-8, or by one of these. -/
inductive Encryption where
  | pbes2 (own : Pbes2Parameters)
  | pbe (own : PbeParameters)
deriving DecidableEq

def encryptionOf (own : AlgorithmIdentifier) (rules : Rules := .basic) : Result Encryption := match pbeOf own rules with
  | some own => .pbe <$> own
  | none => .pbes2 <$> pbes2Of own rules

def Encryption.identifier : Encryption → Result AlgorithmIdentifier
  | .pbes2 own => own.identifier
  | .pbe own => own.identifier

/-- The message under a password. -/
def Encryption.encrypt (own : Encryption) (password : Password) (message : ByteArray) : Option ByteArray := match own with
  | .pbes2 own => own.encrypt password.text message
  | .pbe own => do
    let (cipher, key) ← own.cipher password.octets
    cipher.encrypt key message

@[inherit_doc Encryption.encrypt] def Encryption.decrypt (own : Encryption) (password : Password) (ciphertext : ByteArray) : Option ByteArray := match own with
  | .pbes2 own => own.decrypt password.text ciphertext
  | .pbe own => do
    let (cipher, key) ← own.cipher password.octets
    cipher.decrypt key ciphertext

end Crypto.Pkcs12
