import Crypto.Cms.Enveloped
import Crypto.Cms.Signed
import Crypto.Gen.Pieces.Rfc2315
import Crypto.Pkcs12.Password

/-!
# Files of PKCS #12

Keys and certificates in one file (RFC 7292): an AuthenticatedSafe, whose parts are open, under a password or for somebody's key, with a code of a password or a signature over all of them. The code is an HMAC under a key of PKCS #12's own derivation, or PBMAC1 (RFC 9879).
-/

namespace Crypto.Pkcs12

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute attributeOf Content
open Crypto.Cms (Message EnvelopedData EncryptedData SignedData Reader Opened ContentCipher contentCipherOf lacks idData withParity messageDigestOf)

/-! ## The syntax -/

/-- PKCS #7's module, which the one of PKCS #12 takes `ContentInfo` and `DigestInfo` from: RFC 2315 prints both types and no module (sections 7 and 9.4). -/
def pkcs7Module : Option Module :=
  (readModule ("PKCS-7 DEFINITIONS ::= BEGIN IMPORTS AlgorithmIdentifier FROM PKIX1Explicit88;\nDigestAlgorithmIdentifier ::= AlgorithmIdentifier\n" ++ Pieces.Rfc2315.section_7 ++ "\n" ++ Pieces.Rfc2315.section_9_4 ++ "\nEND") (isOld := true)).toOption

/-- "This standard has one ASN.1 export: PFX" (RFC 7292, 4): its module, which is "an ASN.1 module called PKCS-12" (RFC 7292, D), with those that it takes from: PKCS #7, PKCS #8 (RFC 5208) and PKCS #9 (RFC 2985). They name editions of X.501 and of PKCS #5 by identifiers that the newer ones don't have, so that here they take from modules by
their names. -/
def files : Thunk Spec := .mk fun _ =>
  let newer := (readModules ["PKCS5v2-1"]).map ({ · with name := "PKCS-5" })
  let all := readModules ["PKCS-12", "PKCS-8", "PKCS-9", "PKIX1Explicit88", "InformationFramework"]
  let byName (own : Module) : Module := { own with imports := own.imports.map (·.map ({ · with identifier := [] })) }
  Spec.of ((pkcs7Module.toList ++ newer ++ all).map byName) (areObjectsAlike := true)

/-- "ASN.1 and BER-encoding ensure platform independence" (RFC 7292, 4): a value of a type of the module, by BER. An open type stays the octets that stand in the file, whatever its table knows of it: what is in a bag is read by its identifier (`heldOf`), and a nickname that is none spoils no file. -/
def readType (type : String) (own : ByteArray) (rules : Rules := .basic) : Result Val := do decode files.get rules {} files.get.fuel (← files.get.type? "PKCS-12" type) (← Ber.read rules own.toList)
def writeType (type : String) (own : Val) : Result ByteArray := writeAs files.get "PKCS-12" type own

/-- A string by itself, as one of the types that X.680 has for them. -/
def writeString (type : String) (codes : List Nat) : Result ByteArray := do
  let only ← (readModule s!"Strings DEFINITIONS ::= BEGIN Own ::= {type} END").mapError fun why => ⟨"X.680, 13.1", why⟩
  writeAs (Spec.of [only]) "Strings" "Own" (.string codes)

/-! ## Attributes -/

/-- PKCS12Attribute, "compatible with the X.500 type 'Attribute'" (RFC 7292, 4.2): "friendlyName" and "localKeyId" of PKCS #9, or others. -/
structure Attribute where
  type : List Nat
  values : List ByteArray
deriving DecidableEq

def attributeOf (own : Val) : Result Attribute := do return { type := ← arcs (← part own "attrId"), values := ← each encoded (← part own "attrValues") }
def Attribute.value (own : Attribute) : Val := .components [("attrId", .arcs own.type), ("attrValues", .bag (own.values.map .encoded))]

/-- `pkcs-9-at-friendlyName` and `pkcs-9-at-localKeyId` (RFC 2985, 5.5.1 and 5.5.2). -/
def idFriendlyName : List Nat := [1, 2, 840, 113549, 1, 9, 20]
@[inherit_doc idFriendlyName] def idLocalKeyId : List Nat := [1, 2, 840, 113549, 1, 9, 21]

/-- The one value of an attribute: "friendlyName attributes must have a single attribute value" (RFC 2985, 5.5.1), and so "localKeyId attributes" (5.5.2). None for no such attribute. -/
def only (own : List Attribute) (type : List Nat) (rule : String) : Result (Option ByteArray) := match own.filter (·.type = type) with
  | [] => return none
  | [⟨_, [value]⟩] => return some value
  | _ => throw ⟨rule, "the attribute has to be there once, with one value"⟩

/-- "[A] user-friendly name of the object it belongs to" (see RFC 2985, 5.5.1). Programs write characters that a BMPString hasn't as two surrogates, which are one character here. -/
def friendlyNameIn (own : List Attribute) : Result (Option String) := do
  let some value ← only own idFriendlyName "RFC 2985, 5.5.1" | return none
  let some (.bmp, units) := (⟨idFriendlyName, value⟩ : Pkix.Attribute).string? | throw ⟨"RFC 2985, 5.5.1", "the name has to be a BMPString"⟩
  return some (String.ofList (joined units))
where
  joined : List Nat → List Char
    | a :: b :: more => if 0xD800 ≤ a ∧ a < 0xDC00 ∧ 0xDC00 ≤ b ∧ b < 0xE000 then .ofNat (0x10000 + (a - 0xD800) * 1024 + (b - 0xDC00)) :: joined more else .ofNat a :: joined (b :: more)
    | [a] => [.ofNat a]
    | [] => []

/-- "[A]n identifier for a particular key", which is "only to be used locally in applications" (see RFC 2985, 5.5.2). -/
def localKeyIdIn (own : List Attribute) : Result (Option ByteArray) := do
  let some value ← only own idLocalKeyId "RFC 2985, 5.5.2" | return none
  return some (← octets (← readIn "PKIX1Algorithms88" "FieldElement" value .basic))

/-- A name for a bag: "BMPString (SIZE(1..pkcs-9-ub-friendlyName))" (RFC 2985, 5.5.1). A BMPString has no characters beyond U+FFFF, so that a name with one isn't made. -/
def friendlyName (own : String) : Result Attribute := do
  let codes := own.toList.map (·.toNat)
  if codes.isEmpty ∨ 255 < codes.length then throw ⟨"RFC 2985, 5.5.1", "a name has from 1 to 255 characters"⟩
  return { type := idFriendlyName, values := [← writeString "BMPString" codes] }

def localKeyId (own : ByteArray) : Result Attribute := do return { type := idLocalKeyId, values := [← writeAs algorithmModules.get "PKIX1Algorithms88" "FieldElement" (.octets own)] }

/-- "For two localKeyId values to match, their octet string representation must be of equal length and corresponding octets identical" (RFC 2985, 5.5.2). -/
def localKeyIdMatches (a b : ByteArray) : Bool := a == b

/-- The rule pkcs9CaseIgnoreMatch, which "compares for equality a presented string with an attribute value of type PKCS9String, without regard to the case": "TRUE if the strings are the same length and corresponding characters are identical except possibly with regard to case"; "[w]here the strings being matched are of different ASN.1
syntax, the comparison proceeds as normal so long as the corresponding characters are in both character sets. Otherwise matching fails" (RFC 2985, 6.1). `fold` is what makes two cases one: of ASCII's letters, if nobody has Unicode's data for the others. -/
def caseIgnoreMatches (a b : Pkix.Attribute) (fold : Nat → Nat := lowerAscii) : Bool := match a.string?, b.string? with
  | some (kind, own), some (other, theirs) => isPkcs9 kind && isPkcs9 other && own.length = theirs.length && own.map fold == theirs.map fold && own.all (isIn other) && theirs.all (isIn kind)
  | _, _ => false
where
  isPkcs9 (kind : StringKind) : Bool := kind != .visible
  isIn : StringKind → Nat → Bool
    | .ia5, c | .visible, c => c < 0x80
    | .printable, c => c < 0x80 && isPrintable (Char.ofNat c)
    | .teletex, c => c < 0x100
    | .bmp, c => c < 0x10000
    | .utf8, _ | .universal, _ => true
  isPrintable (c : Char) : Bool := c.isAlphanum || " '()+,-./:=?".toList.contains c

/-! ## Bags -/

/-- What a SafeBag holds, "one piece of information -- a key, a certificate, etc." (RFC 7292, 4.2), each "identified by an object identifier". What is of a type that nobody here knows keeps it, for an application "should ignore any object identifiers that it is not familiar with", and "[a]t times, it may be appropriate to alert the user
to the presence of such object identifiers" (RFC 7292, 5.2). -/
inductive Held where
  /-- "A KeyBag is a PKCS #8 PrivateKeyInfo" (RFC 7292, 4.2.1). -/
  | key (info : ByteArray)
  /-- "[A] private key, which has been shrouded in accordance with PKCS #8" (RFC 7292, 4.2.2). -/
  | shrouded (own : EncryptedPrivateKeyInfo)
  /-- "A CertBag contains a certificate of a certain type" (RFC 7292, 4.2.3): X.509's as its octets, and one of SDSI as its text in base64. -/
  | certificate (own : ByteArray)
  | sdsi (own : String)
  /-- A list of X.509 (RFC 7292, 4.2.4). -/
  | crl (own : ByteArray)
  /-- "Each of the user's miscellaneous personal secrets" (RFC 7292, 4.2.5), by its identifier. -/
  | secret (type : List Nat) (value : ByteArray)
  /-- "[A]rbitrary nesting of multiple KeyBags, PKCS8ShroudedKeyBags, CertBags, CRLBags, and SecretBags" (RFC 7292, 4.2.6). -/
  | contents (own : List (Held × List Attribute))
  | other (type : List Nat) (value : ByteArray)

/-- A SafeBag: what it holds, with "nicknames and identifiers" (RFC 7292, 4.2). -/
abbrev Bag := Held × List Attribute

/-- `bagtypes`, and the types of certificates and of lists (RFC 7292, 4.2, 4.2.3 and 4.2.4; RFC 2985, A). -/
def idBag (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 12, 10, 1, n]
@[inherit_doc idBag] def idCertificate (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 9, 22, n]
@[inherit_doc idBag] def idCrl : List Nat := [1, 2, 840, 113549, 1, 9, 23, 1]

/-- A bag of its type, whose inside is one more `Type` of the module by the identifier in `id`: a certificate, a list or a secret. -/
def typed (own : Val) (id value : String) : Result (List Nat × Val) := do return (← arcs (← part own id), ← part own value)

mutual
/-- SafeContents, "made up of SafeBags" (RFC 7292, 4.2), which can nest as deep as `fuel`. -/
def bagsOf : (fuel : Nat) → List Val → Result (List Bag)
  | 0, _ => throw ⟨"spec 063 FR15", "the bags nest too deep"⟩
  | fuel + 1, all => all.mapM fun one => do
    return (← heldOf fuel (← arcs (← part one "bagId")) (← part one "bagValue"), (← optional one "bagAttributes" (each attributeOf)).getD [])

def heldOf : (fuel : Nat) → List Nat → Val → Result Held
  | 0, _, _ => throw ⟨"spec 063 FR15", "the bags nest too deep"⟩
  | fuel + 1, type, value => do
    let whole ← encoded value
    if type = idBag 1 then return .key whole
    if type = idBag 2 then return .shrouded (← EncryptedPrivateKeyInfo.read whole .basic)
    if type = idBag 3 then
      let (type, value) ← typed (← readType "CertBag" whole) "certId" "certValue"
      let own ← encoded value
      if type = idCertificate 1 then return .certificate (← octets (← readIn "PKIX1Algorithms88" "FieldElement" own .basic))
      if type = idCertificate 2 then match (⟨type, own⟩ : Pkix.Attribute).string? with
        | some (.ia5, all) => return .sdsi (String.ofList (all.map Char.ofNat))
        | _ => throw ⟨"RFC 7292, 4.2.3", "a certificate of SDSI has to be an IA5String"⟩
      return .other type own
    if type = idBag 4 then
      let (type, value) ← typed (← readType "CRLBag" whole) "crlId" "crlValue"
      let own ← encoded value
      if type = idCrl then return .crl (← octets (← readIn "PKIX1Algorithms88" "FieldElement" own .basic)) else return .other type own
    if type = idBag 5 then
      let (type, value) ← typed (← readType "SecretBag" whole) "secretTypeId" "secretValue"
      return .secret type (← encoded value)
    if type = idBag 6 then
      match ← readType "SafeContents" whole with
      | .list all => return .contents (← bagsOf fuel all)
      | _ => wrongShape "bags"
    return .other type whole
end

/-- SafeContents from their octets. -/
def readBags (own : ByteArray) : Result (List Bag) := do
  match ← readType "SafeContents" own with
  | .list all => bagsOf (2 * own.size + 2) all
  | _ => wrongShape "bags"

mutual
def Held.value : Held → Result (List Nat × ByteArray)
  | .key info => return (idBag 1, info)
  | .shrouded own => do return (idBag 2, ← own.write)
  | .certificate own => do return (idBag 3, ← writeType "CertBag" (.components [("certId", .arcs (idCertificate 1)), ("certValue", .encoded (← string own))]))
  | .sdsi own => do return (idBag 3, ← writeType "CertBag" (.components [("certId", .arcs (idCertificate 2)), ("certValue", .encoded (← writeString "IA5String" (own.toList.map (·.toNat))))]))
  | .crl own => do return (idBag 4, ← writeType "CRLBag" (.components [("crlId", .arcs idCrl), ("crlValue", .encoded (← string own))]))
  | .secret type value => do return (idBag 5, ← writeType "SecretBag" (.components [("secretTypeId", .arcs type), ("secretValue", .encoded value)]))
  | .contents all => do return (idBag 6, ← writeType "SafeContents" (.list (← valuesOf all)))
  | .other type value => return (type, value)
where
  string (own : ByteArray) : Result ByteArray := writeAs algorithmModules.get "PKIX1Algorithms88" "FieldElement" (.octets own)

def valuesOf : List (Held × List Attribute) → Result (List Val)
  | [] => return []
  | (own, attributes) :: more => do
    let (type, value) ← own.value
    let bag := Val.components ([("bagId", .arcs type), ("bagValue", .encoded value)] ++ if attributes.isEmpty then [] else [("bagAttributes", .bag (attributes.map Attribute.value))])
    return bag :: (← valuesOf more)
end

def writeBags (all : List Bag) : Result ByteArray := do writeType "SafeContents" (.list (← valuesOf all))

/-! ## Integrity -/

/-- MacData: "a PKCS #7 DigestInfo, which holds the MAC value, a macSalt, and an iterationCount" (RFC 7292, 4), whose default of 1 "is for historical reasons". -/
structure MacData where
  algorithm : AlgorithmIdentifier
  digest : ByteArray
  salt : ByteArray
  iterations : Nat := 1
deriving DecidableEq

/-- The hash functions of a file's HMAC: "SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224, or SHA-512/256" (RFC 7292, 5.1, step 5 B, and A). MD5 and the functions of SHA-3, which OpenSSL takes besides, are for `others`. -/
def macHashes : List Rsa.DigestAlgorithm := [.sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256]

/-- HMAC with the functions of SHA-3 by NIST's identifiers: "Implementations MAY use other hash functions, like the SHA-3 family of hash functions" (RFC 9879, 5). OpenSSL 3.5.9 has none of them there. -/
def sha3Hmacs : List (List Nat × Hash) :=
  let id (n : Nat) : List Nat := [2, 16, 840, 1, 101, 3, 4, 2, n]
  [(id 13, .sha3_224), (id 14, .sha3_256), (id 15, .sha3_384), (id 16, .sha3_512)]

/-- PBMAC1's parameters as a file may have them: "implementations MUST include the keyLength field in the encoded PBKDF2-params. Implementations MUST NOT accept PBKDF2 KDF with PBKDF2-params that omit the keyLength field", and "[i]t's RECOMMENDED to reject any KDF parameters that specify key lengths less than 20 octets" (RFC 9879, 5 and 9).
"Implementations MAY use other KDF methods, like the scrypt PBKDF" (5). -/
def pbmac1Of (own : AlgorithmIdentifier) (rules : Rules := .basic) (others : List (List Nat × Hash) := []) : Result (Hash × Derivation × Nat) := do
  -- "If the algorithm field of the DigestAlgorithmIdentifier is id-PBMAC1, then the parameters field MUST be present and have a value consistent with PBMAC1-params parameters" (RFC 9879, 4 a).
  let some parameters := own.parameters | throw ⟨"RFC 9879, 4", "PBMAC1 needs its parameters"⟩
  let value ← readPassword "PBMAC1-params" parameters rules
  let scheme ← passwordAlgorithm (← part value "messageAuthScheme")
  let hash ← match others.lookup scheme.algorithm with
    | some hash => pure hash
    | none => hmacOf scheme
  let derivation ← derivationOf (← passwordAlgorithm (← part value "keyDerivationFunc")) rules
  let some length := derivation.length? | throw ⟨"RFC 9879, 5", "nothing says how long the key is"⟩
  if length < 20 then throw ⟨"RFC 9879, 9", "the key is shorter than 20 octets"⟩
  return (hash, derivation, length)

/-- The code of some octets under a password, with the hash functions that the text has and with `others`: "the MAC is computed from the authSafe value and the MAC key via HMAC", and "the MAC key is derived from the password, the macSalt, and the iterationCount" (RFC 7292, 4). With PBMAC1 "the macSalt value MUST be
ignored" and "the iterations value MUST be ignored" (RFC 9879, 4 c and d). -/
def MacData.compute (own : MacData) (password : Password) (message : ByteArray) (others : List Rsa.DigestAlgorithm := []) : Result ByteArray := do
  if own.algorithm.algorithm = idPbmac1 then
    let (hash, derivation, length) ← pbmac1Of own.algorithm (others := if others.isEmpty then [] else sha3Hmacs)
    return hmac hash (← derivation.derive password.text length) message
  let digest ← messageDigestOf own.algorithm
  if !(macHashes ++ others).any (·.oid = digest.oid) then throw ⟨"RFC 7292, A", "a file has no code with this hash function"⟩
  let some key := macKey digest.hash password.octets own.salt own.iterations | throw ⟨"RFC 7292, B.2", "there is no key with this iteration count"⟩
  return hmac digest.hash key message

/-- A file: "a PKCS #7 ContentInfo, whose contentType is signedData in public-key integrity mode and data in password integrity mode", and "[a]n optional instance of MacData, present only in password integrity" (RFC 7292, 4). -/
structure Pfx where
  version : Nat := 3
  authSafe : Message
  mac : Option MacData := none

/-- "The version shall be v3 for this version of this document" (RFC 7292, 4). "As mentioned, the contentType field of authSafe shall be of type data or signedData" (RFC 7292, 4.1). -/
def Pfx.read (own : ByteArray) : Result Pfx := do
  let value ← readType "PFX" own
  let info ← part value "authSafe"
  let authSafe ← Cms.messageOf (← arcs (← part info "contentType")) (← encoded (← part info "content"))
  match authSafe with
  | .data _ | .signed _ => pure ()
  | _ => throw ⟨"RFC 7292, 4.1", "the file has to be data or signed data"⟩
  let version ← natural (← part value "version")
  if version ≠ 3 then throw ⟨"RFC 7292, 4", "the version has to be 3"⟩
  let mac ← optional value "macData" fun own => do
    let digest ← part own "mac"
    return ({ algorithm := ← algorithmIn (← part digest "digestAlgorithm"), digest := ← octets (← part digest "digest"), salt := ← octets (← part own "macSalt"), iterations := ← natural (← part own "iterations") } : MacData)
  return { version, authSafe, mac }
where
  algorithmIn (own : Val) : Result AlgorithmIdentifier := do return { algorithm := ← arcs (← part own "algorithm"), parameters := ← optional own "parameters" encoded }

def Pfx.write (own : Pfx) : Result ByteArray := do
  let (type, content) ← own.authSafe.content
  let mac := own.mac.map fun own => ("macData", Val.components ([("mac", .components [("digestAlgorithm", algorithmValue own.algorithm), ("digest", .octets own.digest)]), ("macSalt", .octets own.salt)] ++ if own.iterations = 1 then [] else [("iterations", number own.iterations)]))
  writeType "PFX" (.components ([("version", number own.version), ("authSafe", .components [("contentType", .arcs type), ("content", .encoded content)])] ++ mac.toList))

/-- The AuthenticatedSafe's octets: the content "either directly (data case) or indirectly (signedData case)" (RFC 7292, 4.1). -/
def Pfx.safe (own : Pfx) : Result ByteArray := match own.authSafe with
  | .data own => return own
  | .signed own => match own.content.content with
    | some own => return own
    | none => throw ⟨"RFC 7292, 4.1", "the signed data has no content"⟩
  | _ => throw ⟨"RFC 7292, 4.1", "the file has to be data or signed data"⟩

/-- Whether the file is as its maker left it, as somebody with the password knows: "an HMAC […] is computed on the contents of the Data in T (i.e., excluding the OCTET STRING tag and length bytes)" (RFC 7292, 5.1, step 5 B). -/
def Pfx.checkMac (own : Pfx) (password : Password) (others : List Rsa.DigestAlgorithm := []) : Result Unit := do
  let some mac := own.mac | throw ⟨"RFC 7292, 4", "the file has no code"⟩
  if (← mac.compute password (← own.safe) others) != mac.digest then throw ⟨"RFC 7292, 5.1", "the code is another one: the password is wrong, or the file was changed"⟩

/-- A file that is signed: whoever reads it has to trust the key, for "[j]udging whether or not a public key is trusted in this sense must ultimately be left to the user" (RFC 7292, 3.3); the certificates that come with it say whose it is. -/
def Pfx.signatures (own : Pfx) (others : List Pkix.Certificate := []) (rule : SignatureRule := {}) : Result (List Cms.Verified) := match own.authSafe with
  | .signed own => own.verify (others := others) (rule := rule)
  | _ => throw ⟨"RFC 7292, 3.1", "the file is not signed"⟩

/-! ## Privacy -/

/-- What opens the parts of a file: passwords, which are the one of the code as a rule, for "the privacy password and the integrity password may or may not be the same" (RFC 7292, 3.1), and keys for whoever gets an envelope. -/
structure Openers where
  passwords : List Password := []
  reader : Reader := {}

/-- What is encrypted in a file under a password: a shrouded key or a part. -/
def decryptWith (algorithm : AlgorithmIdentifier) (password : Password) (data : ByteArray) : Result ByteArray := do
  let some plain := (← encryptionOf algorithm).decrypt password data | throw ⟨"RFC 7292, 5.2", "it doesn't decrypt with the password"⟩
  return plain

/-- The first thing that one of the passwords gives, and if none does, what was wrong with the first. -/
def firstOf {α : Type} (own : Openers) (try_ : Password → Result α) : Result α := match own.passwords.map try_ with
  | [] => throw ⟨"RFC 7292, 5.2", "there is no password"⟩
  | first :: more => match (first :: more).findSome? (·.toOption) with
    | some own => return own
    | none => first

/-- One part of the AuthenticatedSafe: "Data if unencrypted", "EncryptedData if password-encrypted", "EnvelopedData if public key-encrypted" (RFC 7292, 4.1), whose "plaintext of the data holds the BER-encoding of an instance of SafeContents". -/
def openPart (own : Openers) : Message → Result (List Bag)
  | .data own => readBags own
  | .encrypted part => do
    let some data := part.encrypted.content | throw ⟨"RFC 7292, 5.1", "the encrypted part has no content"⟩
    firstOf own fun password => do readBags (← decryptWith part.encrypted.algorithm password data)
  | .enveloped part => match part.open own.reader with
    | .content _ plain => readBags plain
    | .notForReader => throw ⟨"RFC 7292, 3.3", "the envelope is for somebody else"⟩
    | .fault why => throw why
  | _ => throw ⟨"RFC 7292, 4.1", "a part has to be data, encrypted data or enveloped data"⟩

/-- The parts of a file, one after the other. -/
def Pfx.parts (own : Pfx) : Result (List Message) := do
  match ← readType "AuthenticatedSafe" (← own.safe) with
  | .list all => all.mapM fun one => do Cms.messageOf (← arcs (← part one "contentType")) (← encoded (← part one "content"))
  | _ => wrongShape "parts"

def Pfx.bags (own : Pfx) (openers : Openers) : Result (List Bag) := do return (← (← own.parts).mapM (openPart openers)).flatten

mutual
/-- All bags but those that hold others, in their order. -/
def flat : List (Held × List Attribute) → List Bag
  | [] => []
  | one :: more => flatOne one ++ flat more

def flatOne : Held × List Attribute → List Bag
  | (.contents all, _) => flat all
  | own => [own]
end

/-- A private key out of its bag, by the password if it has one. -/
def Held.privateKey? (own : Held) (openers : Openers) : Option (Result PrivateKey) := match own with
  | .key info => some (privateKeyOfInfo info .basic)
  | .shrouded own => some (firstOf openers fun password => do privateKeyOfInfo (← decryptWith own.algorithm password own.data) .basic)
  | _ => none

/-- What somebody wants from a file, the "keys, etc." of RFC 7292, 5.2: the private keys and the certificates, each with its name and identifier, and the lists. -/
structure Contents where
  keys : List (PrivateKey × List Attribute)
  certificates : List (Pkix.Certificate × List Attribute)
  lists : List RevocationList
  /-- The types of what nobody here knows. -/
  unknown : List (List Nat)

def contentsOf (all : List Bag) (openers : Openers) : Result Contents := do
  let all := flat all
  return {
    keys := ← (all.filterMap fun (own, attributes) => (own.privateKey? openers).map (·, attributes)).mapM fun (key, attributes) => do return (← key, attributes)
    certificates := ← all.filterMapM fun (own, attributes) => do match own with | .certificate own => return some (← Pkix.Certificate.read own, attributes) | _ => return none
    lists := ← all.filterMapM fun (own, _) => do match own with | .crl own => return some (← RevocationList.read own) | _ => return none
    unknown := all.filterMap fun (own, _) => match own with | .other type _ | .secret type _ => some type | .sdsi _ => some (idCertificate 2) | _ => none }

/-- "Importation from a PFX is accomplished essentially by reversing the procedure for creating a PFX" (RFC 7292, 5.2): first whether the file is as its maker left it, and then what is inside, by the passwords whose code is right.

In "public-key integrity mode" somebody has to trust the key, for "[j]udging whether or not a public key is trusted in this sense must ultimately be left to the user" (RFC 7292, 3.3): `trusts` says it of a signer's certificate, every signature has to be right, and without an answer no signed file opens. A file with neither a code nor a signature is
in none of the modes of the text (3.1): only `takesUnprotected` opens it, as OpenSSL does. -/
def openFile (own : ByteArray) (passwords : List Password) (reader : Reader := {}) (trusts : Pkix.Certificate → Bool := fun _ => false) (takesUnprotected : Bool := false) (others : List Rsa.DigestAlgorithm := []) : Result Contents := do
  let file ← Pfx.read own
  let passwords ← match file.authSafe, file.mac with
    | .signed _, _ =>
      let all ← file.signatures
      if all.isEmpty then throw ⟨"RFC 7292, 5.1", "nobody has signed the file"⟩
      for one in all do
        one.result
        if !one.certificate.any trusts then throw ⟨"RFC 7292, 3.3", "nobody here trusts the key that the file is signed with"⟩
      pure passwords
    | _, none => if takesUnprotected then pure passwords else throw ⟨"RFC 7292, 3.1", "the file has no code and no signature"⟩
    | _, some _ =>
      let tried := passwords.map fun one => (one, file.checkMac one others)
      match tried.filter (·.2.toOption.isSome), tried with
      | [], (_, first) :: _ => do first; pure []
      | [], [] => throw ⟨"RFC 7292, 5.2", "there is no password"⟩
      | right, _ => pure (right.map (·.1))
  let openers : Openers := { passwords, reader }
  contentsOf (← file.bags openers) openers

/-- Whether a certificate is for a key: it has the key's public half, written the same, or the same number for a key of DSA that inherits the parameters of its issuer and doesn't say them (RFC 3279, 2.3.2). None where nobody here has the public half. -/
def isItsCertificate? (key : PrivateKey) (certificate : Pkix.Certificate) : Option Bool := do
  let own ← key.publicKey?
  let info ← own.info.toOption
  return certificate.key = info || match own, publicKeyOf certificate.key with
    | .dsa _ y, some (.ok (.dsa none theirs)) => y = theirs
    | _, _ => false

/-- The first key of a file with its certificate, and the certificates besides: the one with the key's public half, as Node gives it, whatever "localKeyId" says, and that identifier only for a key whose public half nobody here has (`docs/open-points.md`). -/
def Contents.pair (own : Contents) : Option (PrivateKey × Option Pkix.Certificate) × List Pkix.Certificate := match own.keys with
  | [] => (none, own.certificates.map (·.1))
  | (key, attributes) :: _ =>
    let isIts (one : Pkix.Certificate × List Attribute) : Bool := match isItsCertificate? key one.1 with
      | some own => own
      | none => match localKeyIdIn attributes, localKeyIdIn one.2 with
        | .ok (some a), .ok (some b) => localKeyIdMatches a b
        | _, _ => false
    match own.certificates.findIdx? isIts with
    | some i => (some (key, (own.certificates[i]?).map (·.1)), (own.certificates.eraseIdx i).map (·.1))
    | none => (some (key, none), own.certificates.map (·.1))

/-! ## Making a file -/

/-- How one part is kept: open, under a password, or for somebody's key with what an envelope needs (RFC 7292, 5.1, step 2). -/
inductive Privacy where
  | open_
  | password (own : Encryption)
  | publicKey (cipher : ContentCipher) (key : ByteArray) (to : List Cms.To)

/-- "If SC_i is not to be encrypted, make a ContentInfo CI_i holding content type Data"; "[i]f SC_i is to be encrypted with a password, make a ContentInfo CI_i of type EncryptedData", whose "contentType field set to data and its encryptedContent field set to the encryption of the BER-encoding of SC_i"; "[i]f SC_i is to be encrypted with a
public key, make a ContentInfo CI_i of type EnvelopedData" (RFC 7292, 5.1, steps 2 A to C). -/
def makePart (all : List Bag) (privacy : Privacy) (password : Password) : Result Message := do
  let plain ← writeBags all
  match privacy with
  | .open_ => return .data plain
  | .password own =>
    let some data := own.encrypt password plain | throw ⟨"RFC 7292, 5.1", "nothing encrypts with these parameters"⟩
    return .encrypted { version := 0, encrypted := { type := idData, algorithm := ← own.identifier, content := some data } }
  | .publicKey cipher key to => return .enveloped (← EnvelopedData.make plain key cipher to)

/-- "A PKCS8ShroudedKeyBag holds a private key, which has been shrouded in accordance with PKCS #8" (RFC 7292, 4.2.2), under a password. -/
def shroud (key : PrivateKey) (by_ : Encryption) (password : Password) : Result Held := do
  let some data := by_.encrypt password (← key.toDer) | throw ⟨"RFC 7292, 5.1", "nothing encrypts with these parameters"⟩
  return .shrouded { algorithm := ← by_.identifier, data }

/-- "For integrity protection" (RFC 7292, 5.1, step 5): a signature by some signers, or a code with its salt, whose algorithm is a hash function or PBMAC1. -/
inductive Integrity where
  | signed (signers : List Cms.Signer) (certificates : List Pkix.Certificate)
  | mac (algorithm : AlgorithmIdentifier) (salt : ByteArray) (iterations : Nat)

/-- A file with parts of some bags each, as RFC 7292, 5.1 makes it: each part, the AuthenticatedSafe "by stringing together the CI_i's in a SEQUENCE" (step 3), "a ContentInfo T holding content type Data" (step 4), and a signature or a code over it (step 5). -/
def make (parts : List (List Bag × Privacy)) (integrity : Integrity) (password : Password) : Result Pfx := do
  let parts ← parts.mapM fun (all, privacy) => do (← makePart all privacy password).content
  let safe ← writeType "AuthenticatedSafe" (.list (parts.map fun (type, content) => .components [("contentType", .arcs type), ("content", .encoded content)]))
  match integrity with
  | .signed signers certificates =>
    -- "If the PFX PDU is to be authenticated with a digital signature, make a ContentInfo C of type SignedData. The contentInfo field of the SignedData in C has T in it" (step 5 A).
    return { authSafe := .signed (← SignedData.make safe signers (material := { certificates := some (certificates.map fun one => (.certificate, one.encoded)) })) }
  | .mac algorithm salt iterations =>
    -- "For backwards compatibility, it SHOULD NOT be empty", and the iterations "SHOULD have a non-zero positive value" (RFC 9879, 4 c and d).
    if salt.isEmpty ∨ iterations = 0 then throw ⟨"RFC 9879, 4", "a code needs a salt and iterations"⟩
    let own : MacData := { algorithm, digest := .empty, salt, iterations }
    return { authSafe := .data safe, mac := some { own with digest := ← own.compute password safe } }

end Crypto.Pkcs12
