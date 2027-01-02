import Crypto.Cipher.KeyWrapPadded
import Crypto.Cms.Ciphers
import Crypto.Pkix.Agreement
import Crypto.Pkix.Passwords
import Crypto.Rsa.Schemes

/-!
# The algorithms of messages

What encrypts a content, a key or a digest in CMS, by its AlgorithmIdentifier (RFC 3370; RFC 3565; RFC 3211, 2; RFC 5649, 5): the ciphers for contents, the wraps for keys, RSA's two paddings for keys, the derivation of a key from a Diffie-Hellman secret
(RFC 2631, 2.1), and the codes. One that isn't here is an error of spec 063 FR18, which says which one it is.
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-! ## Keys under keys -/

section Double
variable {B : Type} [BlockType B]

/-- A key with its length, the complement of its first three octets, and the padding that makes whole blocks of it, two at least (RFC 3211, 2.3.1): "CEK byte count || check value || CEK || padding (if required)". -/
def formatted (blockSize : Nat) (key padding : ByteArray) : Option ByteArray :=
  -- [RFC 3211: 2.3.1/6, 8, 9; 3/14, 15, 26, 27]
  let text := ByteArray.empty.push key.size.toUInt8 ++ tabulate 3 (fun i => ~~~key[i]!) ++ key ++ padding
  -- [RFC 3211: 2.3.1/11]
  if 5 ≤ key.size ∧ key.size < 256 ∧ text.size % blockSize = 0 ∧ 2 * blockSize ≤ text.size ∧ padding.size < 2 * blockSize then some text else none

/-- The key of such a text, where its length and its check value are right (RFC 3211, 2.3.2): "If the CEK byte count is less than the minimum allowed key size (usually 5 bytes for 40-bit keys) or greater than the wrapped CEK length […], the KEK was invalid", and "[i]f the
bitwise complement of the key check value doesn't match the first three bytes of the key, the KEK was invalid". -/
def unformatted (text : ByteArray) : Option ByteArray :=
  let size := text[0]!.toNat
  let key := text.extract 4 (4 + size)
  -- [RFC 3211: 2.3.2/13]
  if 5 ≤ size ∧ size + 4 ≤ text.size ∧ text.extract 1 4 = tabulate 3 (fun i => ~~~key[i]!) then some key else none

/-- "Encrypt the padded key using the KEK", and then, "[w]ithout resetting the IV (that is, using the last ciphertext block as the IV), encrypt the encrypted padded key a second time" (RFC 3211, 2.3.1). -/
def encryptTwice (kek : CipherOn B) (iv : B) (text : ByteArray) : Option ByteArray := do
  -- [RFC 3211: 3/17, 18, 29, 30]
  let once ← Cbc.encrypt kek iv text
  -- [RFC 3211: 2.3.1/20, 21; 3/18, 31]
  Cbc.encrypt kek (BlockType.read once (once.size - BlockType.size B)) once

/-- "Using the n-1'th ciphertext block as the IV, decrypt the n'th ciphertext block", which is then the vector of the outer layer; then "[d]ecrypt the inner layer of encryption using the KEK" (RFC 3211, 2.3.2). -/
def decryptTwice (kek : CipherOn B) (iv : B) (wrapped : ByteArray) : Option ByteArray := do
  let size := BlockType.size B
  guard (wrapped.size % size = 0 && 2 * size ≤ wrapped.size)
  let last ← Cbc.decrypt kek (BlockType.read wrapped (wrapped.size - 2 * size)) (wrapped.extract (wrapped.size - size) wrapped.size)
  -- [RFC 3211: 2.3.2/5, 8; 3/17, 29]
  Cbc.decrypt kek iv (← Cbc.decrypt kek (BlockType.read last 0) wrapped)

end Double

/-- What wraps a key in another one. -/
inductive KeyWrap where
  /-- AES's key wrap with a key of so many octets (RFC 3565, 2.3.2), also of keys of any length (RFC 5649), and ARIA's in the same ways (RFC 5794, B). -/
  | of (cipher : Blocks128) (keySize : Nat) (isPadded : Bool)
  /-- RFC 3217, 3, and RFC 3370, 4.3.1. -/
  | tripleDes
  /-- RFC 3217, 4, and RFC 3370, 4.3.2. -/
  | rc2
  /-- With a cipher in CBC mode and no digest, for a key that comes of a password (RFC 3211, 2.3). -/
  | twice (cipher : ContentCipher)
deriving DecidableEq

/-- `id-alg-CMS3DESwrap`, `id-alg-CMSRC2wrap` (RFC 3370, 4.3.1 and 4.3.2) and `id-alg-PWRI-KEK` (RFC 3211, 2.2). [RFC 3370: 7/16] -/
def idTripleDesWrap : List Nat := [1, 2, 840, 113549, 1, 9, 16, 3, 6]
@[inherit_doc idTripleDesWrap] def idRc2Wrap : List Nat := [1, 2, 840, 113549, 1, 9, 16, 3, 7] -- [RFC 3370: 4.3.2/5; 7/17]
@[inherit_doc idTripleDesWrap] def idPasswordWrap : List Nat := [1, 2, 840, 113549, 1, 9, 16, 3, 9] -- [RFC 3211: 2.2/5; A/14; B/7]

/-- The key wraps of AES: "[t]he OID gives the KEK key size, but does not make any statements as to the size of the wrapped AES CEK" (RFC 3565, 2.3.2); "one for each AES KEK size" with padding too (RFC 5649, 5; RFC 3394, 3); and ARIA's (RFC 5794, B). -/
def keyWraps : List (List Nat × KeyWrap) :=
  -- [RFC 3565: A/12]
  let aes (n : Nat) : List Nat := [2, 16, 840, 1, 101, 3, 4, 1, n]
  let aria (n : Nat) : List Nat := [1, 2, 410, 200046, 1, 1, n]
  -- [RFC 3565: A/12]
  [(aes 5, .of .aes 16 false), (aes 25, .of .aes 24 false), (aes 45, .of .aes 32 false), (aes 8, .of .aes 16 true), (aes 28, .of .aes 24 true), (aes 48, .of .aes 32 true),
   (aria 40, .of .aria 16 false), (aria 41, .of .aria 24 false), (aria 42, .of .aria 32 false), (aria 43, .of .aria 16 true), (aria 44, .of .aria 24 true), (aria 45, .of .aria 32 true)]

/-- RC2's version number for 128 bits: "they MUST be used with the RC2ParameterVersion parameter set to 58" (RFC 3370, 4.3 and 4.3.2). [RFC 3370: 4.3.2/7, 8; 7/33, 34] -/
def rc2WrapParameter : ByteArray := ⟨#[2, 1, 58]⟩

/-- The key wrap that an AlgorithmIdentifier names. For AES "[i]n all cases the parameters field MUST be absent" (RFC 3565, 2.3.2; RFC 5649, 5), for Triple DES it "MUST be NULL" (RFC 3370, 4.3.1; RFC 3217, 3.3), and for a password's wrap it "contains the KEK encryption algorithm"
(RFC 3211, 2.2), which "SHOULD NOT" be a stream cipher and is none here. [RFC 3211: B/11] -/
def keyWrapOf (own : AlgorithmIdentifier) (rules : Rules := .basic) : Result KeyWrap := do
  if let some wrap := keyWraps.lookup own.algorithm then
    -- [RFC 3565: 2.3.2/7; 2.4/7; 2.5/4]
    noParameters own "RFC 3565, 2.3.2"
    return wrap
  if own.algorithm = idTripleDesWrap then
    -- [RFC 3217: 3.3/4; RFC 3370: 4.3.1/5]
    if own.parameters = some nullParameters then return .tripleDes else throw ⟨"RFC 3370, 4.3.1", "the parameters have to be NULL"⟩
  if own.algorithm = idRc2Wrap then
    -- [RFC 3217: 4.3/4; RFC 3370: 4.3/2; 4.3.2/6, 13]
    if own.parameters = some rc2WrapParameter then return .rc2 else throw ⟨"RFC 3370, 4.3.2", "the parameter has to be the version number 58"⟩
  -- [RFC 3211: 2.2/8; B/12]
  if own.algorithm = idPasswordWrap then
    let some parameters := own.parameters | throw ⟨"RFC 3211, 2.2", "the cipher is missing"⟩
    -- [RFC 3211: 2.2/6; B/12, 14]
    match ← contentCipherOf (← AlgorithmIdentifier.read parameters rules) rules with
    -- [RFC 3211: 2.2/10]
    | .rc4 => lacks "key wrap with a stream cipher," idRc4
    -- [RFC 3211: 2.2/9]
    | cipher => return .twice cipher
  -- [RFC 5652: 6.2/5]
  lacks "key wrap" own.algorithm

def KeyWrap.identifier (own : KeyWrap) : Result AlgorithmIdentifier := do
  match own with
  | .tripleDes => return { algorithm := idTripleDesWrap, parameters := some nullParameters }
  | .rc2 => return { algorithm := idRc2Wrap, parameters := some rc2WrapParameter }
  | .twice cipher => return { algorithm := idPasswordWrap, parameters := some (← writeAlgorithm (← cipher.identifier)) }
  | own => match keyWraps.find? (·.2 = own) with
    -- [RFC 3565: 2.4/7; 2.5/4]
    | some (algorithm, _) => return { algorithm }
    | none => throw ⟨"RFC 3565, 2.3.2", "the cipher has no key wrap with a key of this length"⟩

/-- How many octets the key has that wraps others: "Each key encryption algorithm requires a specific size key" (RFC 2631, 2.1.3), 192 bits for Triple DES and 128 for RC2 (2.1.4). -/
def KeyWrap.keySize : KeyWrap → Nat
  -- [RFC 2631: 2.1.4/1; RFC 3565: 2.3.1.1/2; 2.3.1.2/2]
  | .of _ size _ => size
  -- [RFC 2631: 2.1.3/3; 2.1.4/1; 2.1.6/2]
  | .tripleDes => 24
  -- [RFC 3217: 4/3; RFC 2631: 2.1.3/5; 2.1.4/1; 2.1.7/2; RFC 3370: 4.1/5]
  | .rc2 => 16
  | .twice (.of cipher _) => cipher.keyLength
  | .twice (.des _) => 8
  | .twice (.rc2 bits _) => (bits + 7) / 8
  | .twice .rc4 => 0

/-- A key under another one. What a wrap draws is `random`: nothing for AES and ARIA, a vector of 8 octets for Triple DES, a vector and the padding for RC2, and the padding alone for the double encryption. -/
def KeyWrap.wrap (own : KeyWrap) (kek key random : ByteArray) : Option ByteArray := do
  -- [RFC 3565: 2.3.2/8]
  guard (kek.size = own.keySize)
  match own with
  | .of cipher _ isPadded => if isPadded then KeyWrapPadded.wrap (← cipher.withKey kek) key else Crypto.KeyWrap.wrap (← cipher.withKey kek) key
  -- [RFC 3370: 4.3/4; 4.3.1/2; 4.3.2/2]
  | .tripleDes => if random.size = 8 ∧ TripleDesWrap.mayWrap kek key then TripleDesWrap.wrap (← TripleDes.withKey kek) (read64BE random 0) key else none
  -- [RFC 3370: 4.3/3, 4; 4.3.1/1; 4.3.2/1, 3]
  | .rc2 => if 8 ≤ random.size then Rc2.wrap (← Rc2.withKey kek) (read64BE random 0) (random.extract 8 random.size) key else none
  -- [RFC 3211: 2.2/1]
  | .twice (.of cipher iv) => match cipher with
    -- [RFC 3211: 2.2/1; 2.3.1/3]
    | .of128 cipher _ => encryptTwice (← cipher.withKey kek) (Block.read iv 0) (← formatted 16 key random)
    -- [RFC 3211: 2.2/1; 2.3.1/3; 2.3.3/3, 5, 7, 9]
    | .desEde3 => encryptTwice (← TripleDes.withKey kek) (read64BE iv 0) (← formatted 8 key random)
  | .twice (.des iv) => encryptTwice (Des.cipher (read64BE kek 0)) (read64BE iv 0) (← formatted 8 key random)
  | .twice (.rc2 bits iv) => encryptTwice (← Rc2.withKey kek bits) (read64BE iv 0) (← formatted 8 key random)
  | .twice .rc4 => none

/-- The key that was wrapped, or `none` for what this key hasn't wrapped. -/
def KeyWrap.unwrap (own : KeyWrap) (kek wrapped : ByteArray) : Option ByteArray := do
  guard (kek.size = own.keySize)
  match own with
  | .of cipher _ isPadded => if isPadded then KeyWrapPadded.unwrap (← cipher.withKey kek) wrapped else Crypto.KeyWrap.unwrap (← cipher.withKey kek) wrapped
  -- [RFC 3217: 3.2/30]
  | .tripleDes => TripleDesWrap.unwrap (← TripleDes.withKey kek) wrapped
  -- [RFC 3217: 4.2/35]
  | .rc2 => Rc2.unwrap (← Rc2.withKey kek) wrapped
  | .twice (.of cipher iv) => match cipher with
    | .of128 cipher _ => unformatted (← decryptTwice (← cipher.withKey kek) (Block.read iv 0) wrapped)
    -- [RFC 3211: 2.3.3/12, 14, 16, 18]
    | .desEde3 => unformatted (← decryptTwice (← TripleDes.withKey kek) (read64BE iv 0) wrapped)
  | .twice (.des iv) => unformatted (← decryptTwice (Des.cipher (read64BE kek 0)) (read64BE iv 0) wrapped)
  | .twice (.rc2 bits iv) => unformatted (← decryptTwice (← Rc2.withKey kek bits) (read64BE iv 0) wrapped)
  | .twice .rc4 => none

/-! ## Keys to a public key -/

/-- How RSA encrypts a key. -/
inductive Transport where
  /-- "The RSA key transport algorithm is the RSA encryption scheme defined in RFC 2313 […], block type is 02" (RFC 3370, 4.2.1). -/
  | pkcs1
  /-- RSAES-OAEP (RFC 3565, 2.2) with its parameters (RFC 4055, 4.1). -/
  | oaep (parameters : OaepParameters)

/-- "The AlgorithmIdentifier parameters field MUST be present, and the parameters field MUST contain NULL" for RSA by itself (RFC 3370, 4.2.1). -/
def transportOf (own : AlgorithmIdentifier) : Result Transport := do
  if own.algorithm = rsaEncryption then
    if own.parameters = some nullParameters then return .pkcs1 else throw ⟨"RFC 3370, 4.2.1", "the parameters have to be NULL"⟩
  -- [RFC 5652: 6.2/6; RFC 3565: 2.2/10; 4.1/2]
  if own.algorithm = idRsaesOaep then
    -- [RFC 4055: 4.1/3]
    let some parameters := own.parameters | throw ⟨"RFC 4055, 4.1", "the parameters have to be there"⟩
    -- [RFC 3565: 2.2/10; 4.1/2]
    return .oaep (← oaepParametersOf parameters)
  -- [RFC 5652: 6.2/5, 6]
  lacks "key transport" own.algorithm

def Transport.identifier : Transport → Result AlgorithmIdentifier
  | .pkcs1 => return { algorithm := rsaEncryption, parameters := some nullParameters }
  | .oaep own => do return { algorithm := idRsaesOaep, parameters := some (← writeOaep own) }

/-- "When using a Triple-DES content-encryption key, CMS implementations MUST adjust the parity bits for each DES key comprising the Triple-DES key prior to RSA encryption" (RFC 3370, 4.2.1). -/
def withParity (cipher : ContentCipher) (key : ByteArray) : ByteArray := match cipher with
  | .of .desEde3 _ | .des _ => tabulate key.size fun i => Des.oddParity key[i]!
  | _ => key

/-- A key encrypted to an RSA key, with the padding or the seed that is drawn. A key for RSASSA-PSS encrypts nothing (RFC 4055, 1.2). -/
def Transport.encrypt (own : Transport) (key : PublicKey) (secret random : ByteArray) : Option ByteArray := match own, key with
  -- [RFC 3370: 4.2.1/1]
  | .pkcs1, .rsa .any key => Rsa.pkcs1Encrypt key secret random
  | .oaep parameters, key => do
    -- [RFC 3565: 2.2/7]
    let (key, parameters) ← key.forOaep? (some parameters)
    -- [RFC 3565: 2.2/8, 11]
    Rsa.oaepEncrypt key parameters.hash.hash (.mgf1 parameters.maskHash.hash) secret parameters.label random
  | _, _ => none

@[inherit_doc Transport.encrypt] def Transport.decrypt (own : Transport) (key : PrivateKey) (encrypted : ByteArray) : Option ByteArray := match own, key with
  -- [RFC 3370: 4.2.1/1]
  | .pkcs1, .rsa .any _ _ key => Rsa.pkcs1Decrypt key encrypted
  | .oaep parameters, .rsa use _ _ key => match use with
    | .pss _ => none
    | _ => Rsa.oaepDecrypt key parameters.hash.hash (.mgf1 parameters.maskHash.hash) encrypted parameters.label
  | _, _ => none

/-! ## Keys from a common secret -/

/-- `id-alg-ESDH` and `id-alg-SSDH` (RFC 3370, 4.1.1 and 4.1.2). [RFC 3370: 4.1.1/17; 7/14] -/
def idEphemeralStatic : List Nat := [1, 2, 840, 113549, 1, 9, 16, 3, 5]
@[inherit_doc idEphemeralStatic] def idStaticStatic : List Nat := [1, 2, 840, 113549, 1, 9, 16, 3, 10] -- [RFC 3370: 4.1.2/16; 7/15]

/-- The types of RFC 2631, 2.1.2: "Note that these ASN.1 definitions use EXPLICIT tagging." Its text has the size of the counter without the parentheses that X.680, 51.5 has around it. [RFC 2631: 2.1.2/11; erratum 5897] -/
def keyMaterialModule : Thunk Spec := .mk fun _ => Spec.of (readModule "
  KeyMaterial DEFINITIONS EXPLICIT TAGS ::= BEGIN
    OtherInfo ::= SEQUENCE { keyInfo KeySpecificInfo, partyAInfo [0] OCTET STRING OPTIONAL, suppPubInfo [2] OCTET STRING }
    KeySpecificInfo ::= SEQUENCE { algorithm OBJECT IDENTIFIER, counter OCTET STRING (SIZE (4..4)) }
  END").toOption.toList

/-- OtherInfo for a block (RFC 2631, 2.1.2): the key wrap that the key is for, "a 32 bit number, represented in network byte order", what the sender has added to make the key another one each time, and "the length of the generated KEK, in bits". -/
def otherInfo (wrap : List Nat) (counter : Nat) (partyA : Option ByteArray) (size : Nat) : Result ByteArray :=
  -- [RFC 2631: 2.1.2/6 to 9, 12, 15; 2.1.6/5, 9; 2.1.7/6; RFC 3565: 2.3.1.1/5; 2.3.1.2/6, 10]
  writeAs keyMaterialModule.get "KeyMaterial" "OtherInfo" (.components ([("keyInfo", .components [("algorithm", .arcs wrap), ("counter", .octets (ofNatBE 4 counter))])] ++
    -- [RFC 2631: 2.1.2/17, 18, 21; 2.1.6/3; 2.1.7/3, 4; RFC 3565: 2.3.1.1/3; 2.3.1.2/3, 4, 7, 11]
    (partyA.map fun own => ("partyAInfo", Val.octets own)).toList ++ [("suppPubInfo", .octets (ofNatBE 4 (8 * size)))]))

/-- A key of so many octets from the secret that two sides have (RFC 2631, 2.1.2 and 2.1.3): "KM = H ( ZZ || OtherInfo)" for a counter from 1 on, with SHA-1; "[t]he KM blocks are concatenated left to right", and "[t]he KEK is generated by mapping the left n-most bytes of KM onto the
key". DES doesn't read the parity bits, so that "parity adjusted" says nothing for what comes out. [RFC 2631: 2.1.6/1; 2.1.7/1; RFC 3565: 2.3.1.1/1; 2.3.1.2/1] -/
def keyMaterial (secret : ByteArray) (wrap : List Nat) (partyA : Option ByteArray) (size : Nat) : Result ByteArray := do
  -- [RFC 2631: 2.1.2/3, 4, 16, 22; 2.1.3/3; 2.1.6/5, 7, 9, 11; 2.1.7/6, 8; RFC 3565: 2.3.1/1; 2.3.1.1/5, 7; 2.3.1.2/6, 7, 9 to 11, 13]
  let blocks ← (List.range ((size + 19) / 20)).mapM fun i => do return Hash.sha1.digest (secret ++ (← otherInfo wrap (i + 1) partyA size))
  -- [RFC 2631: 2.1.2/23; 2.1.3/2, 4 to 6; 2.1.6/12; 2.1.7/9; RFC 3565: 2.3.1/1; 2.3.1.1/9; 2.3.1.2/15]
  return (blocks.foldl (· ++ ·) ByteArray.empty).extract 0 size

/-! ## Digests and codes -/

/-- `hMAC-SHA1` (RFC 3370, 6.1). [RFC 3370: 7/20] -/
def idHmacSha1 : List Nat := [1, 3, 6, 1, 5, 5, 8, 1, 2]

/-- What makes a key of a password in a message. CMS has its default function by another identifier, "prf AlgorithmIdentifier DEFAULT { algorithm hMAC-SHA1, parameters NULL }" (RFC 3370, 4.4.1), and (RFC 3211, A) "it is likely that implementors will also encounter alternative interpretations of these parameters,
usually using an alternate OID […]", this one, "with absent (rather than NULL) parameters" (RFC 3211, A). [RFC 3211: B/9] -/
def derivationOf (own : AlgorithmIdentifier) (rules : Rules := .basic) : Result Derivation :=
  -- [RFC 3211: B/10]
  if own.algorithm = idPbkdf2 then
    -- [RFC 3211: A/7]
    .pbkdf2 <$> pbkdf2Of own rules fun prf => if prf.algorithm = idHmacSha1 ∧ prf.parameters.all (· = nullParameters) then { algorithm := idHmacWithSha1, parameters := some nullParameters } else prf
  -- "Conforming implementations MUST include PBKDF2" (RFC 3211, 2.1), and can have others: this is the one of private keys.
  else if own.algorithm = idScrypt then .scrypt <$> scryptOf own rules
  else lacks "key derivation" own.algorithm

/-- The code of authenticated data: HMAC with SHA-1, whose parameters can be absent or NULL (RFC 3370, 6.1: "Implementations MUST accept HMAC with SHA-1 AlgorithmIdentifiers with absent parameters" and "with NULL parameters"), and with the other hash functions of RFC 8018, B.1. -/
def macOf (own : AlgorithmIdentifier) : Result Hash := do
  -- [RFC 5652: 9.2/17, 18]
  let hash ← if own.algorithm = idHmacSha1 then pure .sha1 else match hmacs.lookup own.algorithm with
    | some hash => pure hash
    | none => lacks "code" own.algorithm
  -- [RFC 3370: 6.1/8, 9, 11]
  if own.parameters.any (· != nullParameters) then throw ⟨"RFC 3370, 6.1", "the parameters have to be NULL or absent"⟩
  return hash

/-- SHAKE128 and SHAKE256 as hash functions, by the identifiers that NIST's register has for them (`id-shake128` and `id-shake256`), with outputs of 32 and 64 octets. Ed448 in a message comes with the second one. -/
def shakes : List Rsa.DigestAlgorithm := [⟨.shake128_256, [2, 16, 840, 1, 101, 3, 4, 2, 11]⟩, ⟨.shake256_512, [2, 16, 840, 1, 101, 3, 4, 2, 12]⟩]

/-- The hash function of a message, which can be MD5 without its parameters: "Implementations MAY accept the MD5 AlgorithmIdentifiers with absent parameters as well as NULL parameters" (RFC 3370, 2.2), and "implementations MUST also handle a SHA-1 AlgorithmIdentifier parameters field
which contains a NULL" (2.1). RIPEMD-160 is here for signatures in PDF, which can have it (see ISO 32000-2, table 260). -/
def messageDigestOf (own : AlgorithmIdentifier) : Result Rsa.DigestAlgorithm :=
  -- [RFC 3370: 2.1/9 to 12]
  if own.parameters.any (· != nullParameters) then throw ⟨"RFC 3370, 2.1", "the parameters have to be NULL or absent"⟩
  -- [RFC 3370: 3.2/9, 10]
  else match (.ripemd160 :: digests ++ shakes).find? (·.oid == own.algorithm) with
    | some digest => return digest
    | none => lacks "hash function" own.algorithm

/-- The hash function for whoever writes a message. A reader may take MD5 without its parameters, and a writer leaves them in: "The AlgorithmIdentifier parameters field MUST be present, and the parameters field MUST contain NULL" (RFC 3370, 2.2). -/
def digestToWrite (own : AlgorithmIdentifier) : Result Rsa.DigestAlgorithm := do
  let digest ← messageDigestOf own
  if digest.oid = Rsa.DigestAlgorithm.md5.oid ∧ own.parameters.isNone then throw ⟨"RFC 3370, 2.2", "MD5 is without the parameters NULL"⟩
  return digest

/-- The identifier of a hash function where nobody else gives it: "Implementations SHOULD generate SHA-1 AlgorithmIdentifiers with absent parameters" (RFC 3370, 2.1), and so the others, but for MD5 with its NULL (RFC 3370, 2.2). [RFC 3370: 2.1/13] -/
def writtenDigest (own : Rsa.DigestAlgorithm) : AlgorithmIdentifier := { algorithm := own.oid, parameters := if own.oid = Rsa.DigestAlgorithm.md5.oid then some nullParameters else none }

/-- The code of authenticated data where nobody asks for another one: "Implementations SHOULD generate HMAC with SHA-1 AlgorithmIdentifiers with absent parameters" (RFC 3370, 6.1). [RFC 3370: 6.1/12] -/
def usualCode : AlgorithmIdentifier := { algorithm := idHmacSha1 }

end Crypto.Cms
