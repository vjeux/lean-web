import Crypto.Cipher.Cbc
import Crypto.Cipher.Named
import Crypto.Cipher.Rc2
import Crypto.Cipher.Rc4
import Crypto.Pkix.Formats

/-!
# Ciphers for contents, by their AlgorithmIdentifiers

What encrypts a message of CMS, and a private key under a password: AES, Camellia, ARIA, SM4, DES, Triple DES and RC2 in CBC mode, and RC4, each with its parameters (RFC 3370, 5; RFC 3565, 4.1; RFC 8018, B.2).
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- The modules of PKCS #5 (RFC 8018, C) and of scrypt (RFC 7914, 7.1). -/
def passwordModule : Thunk Spec := .mk fun _ => specOf ["PKCS5v2-1", "Module-scrypt-0"]

def readPassword (type : String) (own : ByteArray) (rules : Rules := .distinguished) : Result Val := do read? passwordModule.get rules (← passwordModule.get.type? "PKCS5v2-1" type) own

/-- A value of a type of PKCS #5's module, by DER. -/
def writePassword (type : String) (own : Val) : Result ByteArray := writeAs passwordModule.get "PKCS5v2-1" type own

/-- The ciphers that have nothing but a vector for their parameters, all in CBC mode with the padding of RFC 1423: those with blocks of 128 bits with a key of so many octets, and DES-EDE3-CBC-Pad (RFC 8018, B.2.2). -/
inductive PasswordCipher where
  | of128 (cipher : Blocks128) (keyLength : Nat)
  | desEde3
deriving DecidableEq

/-- How many octets the key has. "DES-EDE3-CBC-Pad has a 24-octet encryption key and an eight-octet initialization vector." (RFC 8018, B.2.2) -/
def PasswordCipher.keyLength : PasswordCipher → Nat
  | .of128 _ n => n
  -- [RFC 3370: 5.1/5]
  | .desEde3 => 24

@[inherit_doc PasswordCipher.keyLength] def PasswordCipher.ivLength : PasswordCipher → Nat
  -- [RFC 3565: 4.1/7]
  | .of128 .. => 16
  | .desEde3 => 8

/-- SM4's identifier, below which its modes have theirs (see draft-ribose-cfrg-sm4-10, 9.1.2, items 4 and 5). -/
def idSm4 : List Nat := [1, 2, 156, 10197, 1, 104]

/-- The encryption schemes by their identifiers: AES-CBC-Pad with keys of 16, 24 and 32 octets (RFC 8018, B.2.5), DES-EDE3-CBC-Pad (RFC 8018, B.2.2), Camellia (RFC 3713, 3), ARIA (RFC 5794, B) and SM4.
PBES2's set of them is open, and OpenSSL, and so Node, has the last three in it. DES and RC2 (RFC 8018, B.2.1 and B.2.3) have a place of their own in `ContentCipher`, and the scheme with RC5 is out of scope (spec 063 DEC-3). -/
def passwordCiphers : List (List Nat × PasswordCipher) :=
  -- [RFC 3565: 4.1/5; A/6, 8]
  let aes (n : Nat) : List Nat := [2, 16, 840, 1, 101, 3, 4, 1, n]
  let camellia (n : Nat) : List Nat := [1, 2, 392, 200011, 61, 1, 1, 1, n]
  let aria (n : Nat) : List Nat := [1, 2, 410, 200046, 1, 1, n]
  -- [RFC 3211: 2.2/9; RFC 3370: 5.1/5, 7; 7/18; RFC 3565: 3/9; 4.1/3, 5; A/8]
  [(aes 2, .of128 .aes 16), (aes 22, .of128 .aes 24), (aes 42, .of128 .aes 32), ([1, 2, 840, 113549, 3, 7], .desEde3),
   (camellia 2, .of128 .camellia 16), (camellia 3, .of128 .camellia 24), (camellia 4, .of128 .camellia 32), (aria 2, .of128 .aria 16), (aria 7, .of128 .aria 24), (aria 12, .of128 .aria 32),
   (idSm4 ++ [2], .of128 .sm4 16)]

/-- CBC with padding under a key and with a vector of the sizes that the cipher has. -/
def PasswordCipher.encrypt (own : PasswordCipher) (key iv message : ByteArray) : Option ByteArray := do
  if key.size ≠ own.keyLength ∨ iv.size ≠ own.ivLength then none
  match own with
  | .of128 cipher _ => return Cbc.encryptPadded (← cipher.withKey key) (Block.read iv 0) message
  | .desEde3 => return Cbc.encryptPadded (← TripleDes.withKey key) (read64BE iv 0) message

@[inherit_doc PasswordCipher.encrypt] def PasswordCipher.decrypt (own : PasswordCipher) (key iv ciphertext : ByteArray) : Option ByteArray := do
  if key.size ≠ own.keyLength ∨ iv.size ≠ own.ivLength then none
  match own with
  | .of128 cipher _ => Cbc.decryptPadded (← cipher.withKey key) (Block.read iv 0) ciphertext
  | .desEde3 => Cbc.decryptPadded (← TripleDes.withKey key) (read64BE iv 0) ciphertext

end Crypto.Pkix

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-- What is said of an algorithm that this library doesn't have. -/
def lacks {α : Type} (what : String) (id : List Nat) : Result α := throw ⟨"spec 063 FR18", s!"unsupported: the {what} {".".intercalate (id.map toString)}"⟩

/-- An OCTET STRING by itself, as the parameters of most ciphers are. -/
def octetsIn (own : ByteArray) (rules : Rules) : Result ByteArray := do octets (← readIn "PKIX1Algorithms88" "FieldElement" own rules)

/-- RC4, whose parameters say nothing, so that any are taken. -/
def idRc4 : List Nat := [1, 2, 840, 113549, 3, 4]
/-- `rc2-cbc` (RFC 3370, 5.2; RFC 2268, 6). [RFC 3370: 5.2/3; 7/19] -/
def idRc2Cbc : List Nat := [1, 2, 840, 113549, 3, 2]
/-- "The object identifier desCBC […] identifies the DES-CBC-Pad encryption scheme" (RFC 8018, B.2.1), which ISO 32000-2, 7.6.5.3 lets an envelope have. -/
def idDesCbc : List Nat := [1, 3, 14, 3, 2, 7]

/-- A cipher for contents, as an AlgorithmIdentifier says it. All but RC4 chain blocks (CBC) from a vector, with the padding of RFC 5652, 6.3. -/
inductive ContentCipher where
  | of (cipher : PasswordCipher) (iv : ByteArray)
  | des (iv : ByteArray)
  /-- With so many effective key bits. -/
  | rc2 (bits : Nat) (iv : ByteArray)
  | rc4
deriving DecidableEq

/-- RC2's parameters: its version number, which says in how many bits the keys can differ, and the vector (RFC 3370, 5.2; RFC 8018, B.2.3). "If RC2-CBC is being performed with 32 effective key bits, the parameters should be supplied as a simple IV" (RFC 2268, 6), and "[i]f the
rc2ParameterVersion field is omitted, the "effective key bits" defaults to 32" (RFC 8018, B.2.3). -/
def rc2Of (parameters : ByteArray) (rules : Rules) : Result (Nat × ByteArray) := do
  -- [RFC 2268: 6/14]
  if let .ok iv := octetsIn parameters rules then return (32, iv)
  -- [RFC 3370: 5.2/4]
  let value ← readPassword "RC2-CBC-Parameter" parameters rules
  -- [RFC 3370: 5.2/5; 7/37]
  let bits ← match ← optional value "rc2ParameterVersion" natural with
    -- [RFC 2268: 6/14]
    | none => pure 32
    | some version => match Rc2.bitsOfVersion version with
      | some bits => pure bits
      | none => throw ⟨"RFC 2268, 6", "no number of key bits has this version number"⟩
  -- [RFC 3370: 5.2/5; 7/37]
  return (bits, ← octets (← part value "iv"))

/-- The cipher of a content with its parameters: AES (RFC 3565, 4.1), Triple DES (RFC 3370, 5.1) and RC2 (5.2), Camellia (RFC 3713, 3), ARIA and SM4, and DES and RC4 of old messages. "The AlgorithmIdentifier parameters field MUST be present" for all that have a vector, "exactly 8 octets" for Triple DES
and RC2 (RFC 3370, 5.1, 5.2 and 7). -/
def contentCipherOf (own : AlgorithmIdentifier) (rules : Rules := .basic) : Result ContentCipher := do
  let parameters : Result ByteArray := match own.parameters with
    | some parameters => .ok parameters
    | none => throw ⟨"RFC 3370, 5.1", "the cipher needs its parameters"⟩
  -- [RFC 3370: 5.1/10; 7/36]
  let vector (size : Nat) (iv : ByteArray) : Result ByteArray := if iv.size = size then return iv else throw ⟨"RFC 3370, 5.1", s!"the initialization vector has to have {size} octets"⟩
  if own.algorithm = idRc4 then return .rc4
  if own.algorithm = idRc2Cbc then
    let (bits, iv) ← rc2Of (← parameters) rules
    return .rc2 bits (← vector 8 iv)
  if own.algorithm = idDesCbc then return .des (← vector 8 (← octetsIn (← parameters) rules))
  -- [RFC 3565: 2.1/7, 8]
  match passwordCiphers.lookup own.algorithm with
  -- [RFC 3370: 5.1/9, 10; 7/35, 36; RFC 3565: 4.1/7; A/10]
  | some cipher => return .of cipher (← vector cipher.ivLength (← octetsIn (← parameters) rules))
  | none => lacks "cipher" own.algorithm

/-- The AlgorithmIdentifier of a cipher. -/
def ContentCipher.identifier (own : ContentCipher) : Result AlgorithmIdentifier := do
  let vector (iv : ByteArray) : Result (Option ByteArray) := some <$> writeAs algorithmModules.get "PKIX1Algorithms88" "FieldElement" (.octets iv)
  match own with
  | .of cipher iv => match passwordCiphers.find? (·.2 = cipher) with
    | some (algorithm, _) => return { algorithm, parameters := ← vector iv }
    | none => throw ⟨"RFC 8018, B.2.5", "the cipher has no key of this length"⟩
  | .des iv => return { algorithm := idDesCbc, parameters := ← vector iv }
  | .rc2 bits iv =>
    if bits = 32 then return { algorithm := idRc2Cbc, parameters := ← vector iv }
    let some version := Rc2.versionOfBits bits | throw ⟨"RFC 2268, 6", "no version number is for so many key bits"⟩
    return { algorithm := idRc2Cbc, parameters := some (← writePassword "RC2-CBC-Parameter" (.components [("rc2ParameterVersion", number version), ("iv", .octets iv)])) }
  -- No text here has RC4's identifier. This is the one in the messages that OpenSSL 3.5.9 makes (`openssl cms -encrypt -rc4`), with an empty string beside it, and it reads no others.
  | .rc4 => return { algorithm := idRc4, parameters := ← vector .empty }

/-- How many octets the key has, where the cipher says it: RC2's and RC4's can have any number from 1 on (RFC 8018, B.2.3). -/
def ContentCipher.keyLength? : ContentCipher → Option Nat
  | .of cipher _ => some cipher.keyLength
  | .des _ => some 8
  | .rc2 .. | .rc4 => none

/-- Whether a key of so many octets is one of the cipher. -/
def ContentCipher.takes (own : ContentCipher) (keySize : Nat) : Bool := match own with
  | .of cipher _ => keySize = cipher.keyLength
  | .des _ => keySize = 8
  | .rc2 .. => 1 ≤ keySize && keySize ≤ 128
  | .rc4 => 1 ≤ keySize && keySize ≤ 256

/-- "The data to be protected is padded as described below, then the padded data is encrypted using the content-encryption key" (RFC 5652, 6.3). [RFC 5652: 6.3/3] -/
def ContentCipher.encrypt (own : ContentCipher) (key content : ByteArray) : Option ByteArray := match own with
  | .of cipher iv => cipher.encrypt key iv content
  | .des iv => if key.size = 8 ∧ iv.size = 8 then some (Cbc.encryptPadded (Des.cipher (read64BE key 0)) (read64BE iv 0) content) else none
  | .rc2 bits iv => if iv.size = 8 then (Rc2.withKey key bits).map fun cipher => Cbc.encryptPadded cipher (read64BE iv 0) content else none
  | .rc4 => Rc4.apply key content

@[inherit_doc ContentCipher.encrypt] def ContentCipher.decrypt (own : ContentCipher) (key encrypted : ByteArray) : Option ByteArray := match own with
  | .of cipher iv => cipher.decrypt key iv encrypted
  | .des iv => if key.size = 8 ∧ iv.size = 8 then Cbc.decryptPadded (Des.cipher (read64BE key 0)) (read64BE iv 0) encrypted else none
  | .rc2 bits iv => if iv.size = 8 then (Rc2.withKey key bits).bind fun cipher => Cbc.decryptPadded cipher (read64BE iv 0) encrypted else none
  | .rc4 => Rc4.apply key encrypted

end Crypto.Cms
