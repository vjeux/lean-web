import Crypto.Pkix.Bundle
import Crypto.Pkix.RevocationList
import Crypto.Pkix.WriteKeys
import Crypto.Pkix.WriteNames

/-!
# Messages of CMS

The content types of RFC 5652 as structures, read by BER and written by DER with the module of its appendix (12.1), and the version that each of them has to have. What a signature is over, and what opens an envelope, is in `Crypto.Cms.Signed` and `Crypto.Cms.Enveloped`.
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-- The identifiers of the content types (RFC 5652, 4, 5.1, 6.1, 7, 8 and 9.1; 3 for the wrapping itself). [EN 319 122-1: 4.2/1, 3] -/
def pkcs7 (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 7, n]
@[inherit_doc pkcs7] def idData : List Nat := pkcs7 1
@[inherit_doc pkcs7] def idEnvelopedData : List Nat := pkcs7 3
@[inherit_doc pkcs7] def idDigestedData : List Nat := pkcs7 5
@[inherit_doc pkcs7] def idEncryptedData : List Nat := pkcs7 6
@[inherit_doc pkcs7] def idAuthenticatedData : List Nat := [1, 2, 840, 113549, 1, 9, 16, 1, 2]
@[inherit_doc pkcs7] def idContentInfo : List Nat := [1, 2, 840, 113549, 1, 9, 16, 1, 6]

/-- A type of the module of CMS from its octets, by BER, or by DER for what is signed (RFC 5652, 5.3 and 9.1). -/
def readType (type : String) (own : ByteArray) (rules : Rules := .basic) : Result Val := do read? messages.get rules (← messages.get.type? "CryptographicMessageSyntax2004" type) own
def writeType (type : String) (own : Val) : Result ByteArray := writeAs messages.get "CryptographicMessageSyntax2004" type own

/-! ## Attributes -/

/-- An attribute of a message: "attrType indicates the type of attribute", and "attrValues is a set of values that comprise the attribute" (RFC 5652, 5.3), each as its octets. -/
structure Attribute where
  type : List Nat
  values : List ByteArray
deriving DecidableEq

def attributeOf (own : Val) : Result Attribute := do return { type := ← arcs (← part own "attrType"), values := ← each encoded (← part own "attrValues") }
def Attribute.value (own : Attribute) : Val := .components [("attrType", .arcs own.type), ("attrValues", .bag (own.values.map .encoded))]

/-- Attributes as what a digest is computed of: "the DER encoding of the EXPLICIT SET OF tag, rather than of the IMPLICIT [0] tag, MUST be included in the message digest calculation along with the length and content octets of the SignedAttributes value" (RFC 5652, 5.4), and so for
authenticated ones (9.2). Their order in DER is that of their octets (X.690, 11.6), whatever order the message has. [EN 319 122-1: 4.9/7] -/
def attributesEncoded (own : List Attribute) : Result ByteArray := writeType "SignedAttributes" (.bag (own.map Attribute.value))

/-- The identifiers of the attributes that RFC 5652, 11 defines. -/
def pkcs9 (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 9, n]
@[inherit_doc pkcs9] def idContentType : List Nat := pkcs9 3
@[inherit_doc pkcs9] def idMessageDigest : List Nat := pkcs9 4
@[inherit_doc pkcs9] def idSigningTime : List Nat := pkcs9 5
@[inherit_doc pkcs9] def idCountersignature : List Nat := pkcs9 6

/-- The one value of the one attribute of a type: "a content-type attribute MUST have a single attribute value; zero or multiple instances of AttributeValue are not permitted", and the attributes "MUST NOT include multiple instances of the content-type attribute"; and so for the message digest and for the
time (RFC 5652, 11.1 to 11.3). -/
def single (own : List Attribute) (type : List Nat) (rule : String) : Result (Option ByteArray) := match own.filter (·.type = type) with
  | [] => return none
  | [one] => match one.values with
    | [value] => return some value
    | _ => throw ⟨rule, "the attribute has to have one value"⟩
  | _ => throw ⟨rule, "the attribute is there more than once"⟩

/-- The content type among the attributes (RFC 5652, 11.1). [EN 319 122-1: 5.1.1/3, 5; RFC 2985: 5.3.1/1, 5] -/
def contentTypeIn (own : List Attribute) : Result (Option (List Nat)) := do
  let some value ← single own idContentType "RFC 5652, 11.1" | return none
  return some (← arcs (← readType "ContentType" value .distinguished))

/-- The digest among them (RFC 5652, 11.2). [EN 319 122-1: 5.1.2/3, 5; RFC 2985: 5.3.2/5] -/
def digestIn (own : List Attribute) : Result (Option ByteArray) := do
  let some value ← single own idMessageDigest "RFC 5652, 11.2" | return none
  return some (← octets (← readType "MessageDigest" value .distinguished))

/-- "The signing-time attribute type specifies the time at which the signer (purportedly) performed the signing process" (RFC 5652, 11.3), with whether it is a UTCTime: "Dates between 1 January 1950 and 31 December 2049 (inclusive) MUST be encoded as UTCTime", others as GeneralizedTime. [EN 319 122-1: 5.2.1/3, 5; RFC 2985: 5.3.3/2, 5, 7 to 15] -/
def signingTimeIn (own : List Attribute) : Result (Option Moment) := do
  let some value ← single own idSigningTime "RFC 5652, 11.3" | return none
  let (isUtc, moment) ← match ← readType "SigningTime" value .distinguished with
    | .choice "utcTime" own => pure (true, ← timeOf true own)
    -- The module's name for it (RFC 5652, 12.1); 11.3 has another one.
    | .choice "generalTime" own => pure (false, ← timeOf false own)
    | _ => wrongShape "a time"
  if !isUtc && momentAt 1950 1 1 0 0 0 ≤ moment && moment < momentAt 2050 1 1 0 0 0 then throw ⟨"RFC 5652, 11.3", "a time between 1950 and 2049 has to be a UTCTime"⟩
  return some moment

/-! ## Who signs and who reads -/

/-- "IssuerAndSerialNumber […] identifies a certificate, and thereby an entity and a public key, by the distinguished name of the certificate issuer and an issuer-specific certificate serial number" (RFC 5652, 10.2.4), or a certificate or a key by its identifier (5.3, 6.2.1). -/
inductive Identifier where
  | issuerAndSerial (issuer : Name) (serial : Int)
  | subjectKey (own : ByteArray)
deriving DecidableEq

def issuerAndSerialOf (own : Val) : Result Identifier := do return .issuerAndSerial (← nameOf (← part own "issuer")) (← integer (← part own "serialNumber"))

def identifierOf : Val → Result Identifier
  | .choice "issuerAndSerialNumber" own => issuerAndSerialOf own
  | .choice "subjectKeyIdentifier" own => do return .subjectKey (← octets own)
  | _ => wrongShape "an identifier"

def Identifier.value : Identifier → Val
  | .issuerAndSerial issuer serial => .choice "issuerAndSerialNumber" (.components [("issuer", nameValue issuer), ("serialNumber", .integer serial)])
  | .subjectKey own => .choice "subjectKeyIdentifier" (.octets own)

/-- Whether a certificate is the one that is meant: by its issuer and its number, or "the key identifier matches the X.509 subjectKeyIdentifier extension value" (RFC 5652, 5.3, 6.2.1 and 6.2.2). Names are compared as RFC 5280, 7.1 says. -/
def Identifier.isOf (own : Identifier) (certificate : Pkix.Certificate) (prepare : Preparation := asciiOnly) : Bool := match own with
  | .issuerAndSerial issuer serial => certificate.serial = serial && certificate.issuer.matches prepare issuer
  | .subjectKey key => certificate.subjectKeyIdentifier = some key

/-! ## Certificates and lists -/

/-- What a message can bring of certificates (RFC 5652, 10.2.2), each as its octets, with the kind by which the version of the message is chosen. -/
inductive CertificateKind where
  | certificate | extended | attributeV1 | attributeV2 | other
deriving DecidableEq, Repr

/-- And of what tells whether they are revoked (RFC 5652, 10.2.1): lists, or something else. -/
structure Material where
  certificates : Option (List (CertificateKind × ByteArray)) := none
  lists : Option (List (Bool × ByteArray)) := none
deriving DecidableEq

def certificateKinds : List (String × CertificateKind) :=
  [("certificate", .certificate), ("extendedCertificate", .extended), ("v1AttrCert", .attributeV1), ("v2AttrCert", .attributeV2), ("other", .other)]

/-- The certificates and lists of a structure by the names that it gives them. Their octets are of DER again, which signatures are over. [EN 319 122-1: 5.4.3/1] -/
def materialOf (own : Val) (certificates : String) : Result Material := do
  let typeOf : CertificateKind → String × String
    | .certificate => ("PKIX1Explicit88", "Certificate")
    | .extended => ("CryptographicMessageSyntax2004", "ExtendedCertificate")
    | .attributeV1 => ("AttributeCertificateVersion1", "AttributeCertificateV1")
    | .attributeV2 => ("PKIXAttributeCertificate", "AttributeCertificate")
    | .other => ("CryptographicMessageSyntax2004", "OtherCertificateFormat")
  let one : Val → Result (CertificateKind × ByteArray)
    | .choice name own => do
      let some kind := certificateKinds.lookup name | wrongShape "a certificate"
      let (module, type) := typeOf kind
      return (kind, ← writeAs messages.get module type own)
    | _ => wrongShape "a certificate"
  let list : Val → Result (Bool × ByteArray)
    | .choice "crl" own => do return (true, ← writeAs messages.get "PKIX1Explicit88" "CertificateList" own)
    | .choice "other" own => do return (false, ← writeType "OtherRevocationInfoFormat" own)
    | _ => wrongShape "a list"
  return { certificates := ← optional own certificates (each one), lists := ← optional own "crls" (each list) }

/-- The certificates of X.509 among them, and the lists. -/
def Material.x509 (own : Material) : Result (List Pkix.Certificate) := ((own.certificates.getD []).filter (·.1 = .certificate)).mapM fun (_, one) => Pkix.Certificate.read one
@[inherit_doc Material.x509] def Material.crls (own : Material) : Result (List RevocationList) := ((own.lists.getD []).filter (·.1)).mapM fun (_, one) => RevocationList.read one

def Material.hasOther (own : Material) : Bool := (own.certificates.getD []).any (·.1 = .other) || (own.lists.getD []).any (!·.1)
def Material.has (own : Material) (kind : CertificateKind) : Bool := (own.certificates.getD []).any (·.1 = kind)

def Material.components (own : Material) (certificates : String) : Result (List (String × Val)) := do
  let read (module type : String) (one : ByteArray) : Result Val := do read? messages.get .distinguished (← messages.get.type? module type) one
  let certificate : CertificateKind × ByteArray → Result Val
    | (.certificate, one) => .choice "certificate" <$> read "PKIX1Explicit88" "Certificate" one
    | (.extended, one) => .choice "extendedCertificate" <$> readType "ExtendedCertificate" one .distinguished
    | (.attributeV1, one) => .choice "v1AttrCert" <$> read "AttributeCertificateVersion1" "AttributeCertificateV1" one
    | (.attributeV2, one) => .choice "v2AttrCert" <$> read "PKIXAttributeCertificate" "AttributeCertificate" one
    | (.other, one) => .choice "other" <$> readType "OtherCertificateFormat" one .distinguished
  let list : Bool × ByteArray → Result Val
    | (true, one) => .choice "crl" <$> read "PKIX1Explicit88" "CertificateList" one
    | (false, one) => .choice "other" <$> readType "OtherRevocationInfoFormat" one .distinguished
  return (← own.certificates.toList.mapM fun all => do return (certificates, Val.bag (← all.mapM certificate))) ++ (← own.lists.toList.mapM fun all => do return ("crls", Val.bag (← all.mapM list)))

/-! ## Signed data -/

/-- "Per-signer information is represented in the type SignerInfo" (RFC 5652, 5.3). [EN 319 122-1: 4.6/1, 2; 4.9/6] -/
structure SignerInfo where
  version : Nat
  signer : Identifier
  digestAlgorithm : AlgorithmIdentifier
  signedAttributes : Option (List Attribute) := none
  signatureAlgorithm : AlgorithmIdentifier
  signature : ByteArray
  unsignedAttributes : Option (List Attribute) := none
deriving DecidableEq

/-- "If the SignerIdentifier is the CHOICE issuerAndSerialNumber, then the version MUST be 1. If the SignerIdentifier is subjectKeyIdentifier, then the version MUST be 3" (RFC 5652, 5.3). -/
def Identifier.signerVersion : Identifier → Nat
  | .issuerAndSerial .. => 1
  | .subjectKey _ => 3

def signerInfoOf (own : Val) : Result SignerInfo := do
  return { version := ← natural (← part own "version"), signer := ← identifierOf (← part own "sid"), digestAlgorithm := ← algorithmOf (← part own "digestAlgorithm")
           signedAttributes := ← optional own "signedAttrs" (each attributeOf), signatureAlgorithm := ← algorithmOf (← part own "signatureAlgorithm"), signature := ← octets (← part own "signature")
           unsignedAttributes := ← optional own "unsignedAttrs" (each attributeOf) }

def attributeComponents (name : String) (own : Option (List Attribute)) : List (String × Val) := (own.map fun all => (name, Val.bag (all.map Attribute.value))).toList

def SignerInfo.value (own : SignerInfo) : Val := .components ([("version", number own.version), ("sid", own.signer.value), ("digestAlgorithm", algorithmValue own.digestAlgorithm)] ++
  attributeComponents "signedAttrs" own.signedAttributes ++ [("signatureAlgorithm", algorithmValue own.signatureAlgorithm), ("signature", .octets own.signature)] ++ attributeComponents "unsignedAttrs" own.unsignedAttributes)

/-- What stands for an OCTET STRING in a message of PKCS #7: the tag of another type, and whether it is made of other elements. -/
abbrev Element := Tag × Bool

/-- A content with its type: `eContentType`, an object identifier that "uniquely specifies the content type", and "eContent is the content itself, carried as an octet string", or is absent: "external signatures" (RFC 5652, 5.2). [EN 319 122-1: 4.5/1] -/
structure Content where
  type : List Nat := idData
  content : Option ByteArray := none
  /-- PKCS #7 has "content [0] EXPLICIT ANY DEFINED BY contentType OPTIONAL" (RFC 5652, 5.2.1): where that is no OCTET STRING, `content` is what is inside of it. -/
  element : Option Element := none
deriving DecidableEq

def contentOf (own : Val) : Result Content := do return { type := ← arcs (← part own "eContentType"), content := ← optional own "eContent" octets }
def Content.value (own : Content) : Val := .components ([("eContentType", .arcs own.type)] ++ (own.content.map fun own => ("eContent", Val.octets own)).toList)

/-- SignedData (RFC 5652, 5.1). [EN 319 122-1: 4.1/2; 4.3/1; 4.4/1] -/
structure SignedData where
  version : Nat
  digestAlgorithms : List AlgorithmIdentifier := []
  content : Content
  material : Material := {}
  signers : List SignerInfo := []
deriving DecidableEq

/-- The version that it has to have (RFC 5652, 5.1), and 1 for one of PKCS #7, which is older than the others. [EN 319 122-1: 4.4/2] -/
def SignedData.versionFor (own : SignedData) : Nat :=
  if own.content.element.isSome then 1
  else if own.material.hasOther then 5
  else if own.material.has .attributeV2 then 4
  else if own.material.has .attributeV1 || own.signers.any (·.version = 3) || own.content.type ≠ idData then 3
  else 1

def signedDataOf (own : Val) : Result SignedData := do
  return { version := ← natural (← part own "version"), digestAlgorithms := ← each algorithmOf (← part own "digestAlgorithms"), content := ← contentOf (← part own "encapContentInfo")
           material := ← materialOf own "certificates", signers := ← each signerInfoOf (← part own "signerInfos") }

def SignedData.value (own : SignedData) : Result Val := do
  return .components ([("version", number own.version), ("digestAlgorithms", .bag (own.digestAlgorithms.map algorithmValue)), ("encapContentInfo", own.content.value)] ++ (← own.material.components "certificates") ++
    [("signerInfos", .bag (own.signers.map SignerInfo.value))])

/-! ### Contents as PKCS #7 has them -/

mutual
/-- An element whose lengths are there, and as short as they can be (X.690, 10.1). -/
def definite : Tlv → Tlv
  | .primitive tag _ contents => .primitive tag (.fewest contents.length) contents
  | .constructed tag _ parts =>
    let parts := definites parts
    .constructed tag (.fewest (Tlv.writeAll parts).length) parts

def definites : List Tlv → List Tlv
  | [] => []
  | own :: more => definite own :: definites more
end

def octetString : Tag := ⟨.universal, 4⟩

/-- What is inside of an element, and what it is: "the message digest is computed using only the value octets of the Receipt SEQUENCE encoding" (RFC 5652, 5.2.1), and so of any. -/
def inElement (own : Tlv) : Octets × Element := match definite own with
  | .primitive tag _ contents => (contents, tag, false)
  | .constructed tag _ parts => (Tlv.writeAll parts, tag, true)

@[inherit_doc inElement] def elementOf (own : ByteArray) : Result (ByteArray × Element) := do
  let (octets, element) := inElement (← readTree own.toList)
  return (⟨octets.toArray⟩, element)

/-- The element again. -/
def ofElement (octets : Octets) : Element → Result Tlv
  | (tag, false) => return .primitive tag (.fewest octets.length) octets
  | (tag, true) => return .constructed tag (.fewest octets.length) (← readTlvs (octets.length + 1) octets)

/-- SignedData with something else in the place of its content: the one element in `[0]` behind the type (RFC 5652, 5.1 and 5.2). -/
def withContent {α : Type} (own : ByteArray) (change : Tlv → Result (Tlv × α)) : Result (ByteArray × α) := do
  let .constructed whole _ (version :: digests :: .constructed info _ [type, .constructed zero _ [content]] :: rest) ← readTree own.toList | throw ⟨"RFC 5652, 5.2", "there is no content"⟩
  let (content, more) ← change content
  return (⟨(definite (.constructed whole .indefinite (version :: digests :: .constructed info .indefinite [type, .constructed zero .indefinite [content]] :: rest))).write.toArray⟩, more)

/-- SignedData from its octets. "If the implementation is unable to ASN.1 decode the SignedData type using the CMS SignedData encapContentInfo eContent OCTET STRING syntax, then the implementation MAY attempt to decode the SignedData type using the PKCS #7 SignedData contentInfo content ANY syntax and compute
the message digest accordingly" (RFC 5652, 5.2.1): an OCTET STRING then stands for the element, with what is inside of it. -/
def readSigned (own : ByteArray) : Result SignedData := match readType "SignedData" own with
  | .ok own => signedDataOf own
  | .error why =>
    let other := withContent own fun content => if content.tag = octetString then throw why else
      let (octets, element) := inElement content
      return (.primitive octetString (.fewest octets.length) octets, element)
    match other with
    | .error _ => throw why
    | .ok (octets, element) => do
      let signed ← signedDataOf (← readType "SignedData" octets)
      return { signed with content := { signed.content with element := some element } }

def SignedData.write (own : SignedData) : Result ByteArray := do
  let octets ← writeType "SignedData" (← own.value)
  match own.content.element, own.content.content with
  | some element, some content => (·.1) <$> withContent octets fun _ => do return (← ofElement content.toList element, ())
  | _, _ => return octets

/-! ## Enveloped, encrypted, digested and authenticated data -/

/-- A date or something else beside an identifier, which "contains additional information used by the recipient" (RFC 5652, 6.2.2 and 6.2.3; 10.2.7 for its shape). -/
structure KeyHint where
  date : Option Val := none
  other : Option (List Nat × Option ByteArray) := none

def hintOf (own : Val) : Result KeyHint := do
  return { date := ← optional own "date" .ok, other := ← optional own "other" fun own => do return (← arcs (← part own "keyAttrId"), ← optional own "keyAttr" encoded) }

def KeyHint.components (own : KeyHint) : List (String × Val) := (own.date.map fun own => ("date", own)).toList ++
  (own.other.map fun (id, value) => ("other", Val.components ([("keyAttrId", .arcs id)] ++ (value.map fun own => ("keyAttr", Val.encoded own)).toList))).toList

/-- "[O]riginator is a CHOICE with three alternatives specifying the sender's key agreement public key" (RFC 5652, 6.2.2). -/
inductive Originator where
  | identified (own : Identifier)
  | key (own : SubjectPublicKeyInfo)

/-- For whom a key is, and how: "RecipientInfo has a different format for each of the supported key management techniques" (RFC 5652, 6.2). -/
inductive Recipient where
  /-- KeyTransRecipientInfo (RFC 5652, 6.2.1). -/
  | transport (version : Nat) (recipient : Identifier) (algorithm : AlgorithmIdentifier) (key : ByteArray)
  /-- KeyAgreeRecipientInfo (RFC 5652, 6.2.2): the same agreement for several readers, each with the key for them. -/
  | agreement (version : Nat) (originator : Originator) (ukm : Option ByteArray) (algorithm : AlgorithmIdentifier) (keys : List (Identifier × KeyHint × ByteArray))
  /-- KEKRecipientInfo (RFC 5652, 6.2.3). -/
  | symmetric (version : Nat) (identifier : ByteArray) (hint : KeyHint) (algorithm : AlgorithmIdentifier) (key : ByteArray)
  /-- PasswordRecipientInfo (RFC 5652, 6.2.4; RFC 3211, 1.2.1). -/
  | password (version : Nat) (derivation : Option AlgorithmIdentifier) (algorithm : AlgorithmIdentifier) (key : ByteArray)
  /-- OtherRecipientInfo (RFC 5652, 6.2.5). -/
  | other (type : List Nat) (value : ByteArray)
  /-- An alternative that is newer than the text: "all implementations MUST gracefully handle unimplemented alternatives within the RecipientInfo CHOICE" (RFC 5652, 6.2). -/
  | unknown

/-- The version that it has to have: 0 or 2 by the identifier (RFC 5652, 6.2.1), 3 (6.2.2), 4 (6.2.3) and 0 (6.2.4). -/
def Recipient.versionFor : Recipient → Option Nat
  | .transport _ (.issuerAndSerial ..) _ _ => some 0
  | .transport _ (.subjectKey _) _ _ => some 2
  | .agreement .. => some 3
  | .symmetric .. => some 4
  | .password .. => some 0
  | .other .. | .unknown => none

def Recipient.version? : Recipient → Option Nat
  | .transport version .. | .agreement version .. | .symmetric version .. | .password version .. => some version
  | .other .. | .unknown => none

def recipientOf : Val → Result Recipient
  | .choice "ktri" own => do
    return .transport (← natural (← part own "version")) (← identifierOf (← part own "rid")) (← algorithmOf (← part own "keyEncryptionAlgorithm")) (← octets (← part own "encryptedKey"))
  | .choice "kari" own => do
    let originator ← match ← part own "originator" with
      | .choice "originatorKey" own => pure (.key { algorithm := ← algorithmOf (← part own "algorithm"), key := ← bits (← part own "publicKey") })
      | own => .identified <$> identifierOf own
    let one (own : Val) : Result (Identifier × KeyHint × ByteArray) := do
      let (identifier, hint) ← match ← part own "rid" with
        | .choice "rKeyId" own => do pure (.subjectKey (← octets (← part own "subjectKeyIdentifier")), ← hintOf own)
        | own => do pure (← identifierOf own, {})
      return (identifier, hint, ← octets (← part own "encryptedKey"))
    return .agreement (← natural (← part own "version")) originator (← optional own "ukm" octets) (← algorithmOf (← part own "keyEncryptionAlgorithm")) (← each one (← part own "recipientEncryptedKeys"))
  | .choice "kekri" own => do
    let id ← part own "kekid"
    return .symmetric (← natural (← part own "version")) (← octets (← part id "keyIdentifier")) (← hintOf id) (← algorithmOf (← part own "keyEncryptionAlgorithm")) (← octets (← part own "encryptedKey"))
  | .choice "pwri" own => do
    return .password (← natural (← part own "version")) (← optional own "keyDerivationAlgorithm" algorithmOf) (← algorithmOf (← part own "keyEncryptionAlgorithm")) (← octets (← part own "encryptedKey"))
  | .choice "ori" own => do return .other (← arcs (← part own "oriType")) (← encoded (← part own "oriValue"))
  | .unknown _ => return .unknown
  | _ => wrongShape "a recipient"

def Recipient.value : Recipient → Result Val
  | .transport version recipient algorithm key => return .choice "ktri" (.components [("version", number version), ("rid", recipient.value), ("keyEncryptionAlgorithm", algorithmValue algorithm), ("encryptedKey", .octets key)])
  | .agreement version originator ukm algorithm keys =>
    let sender : Val := match originator with
      | .identified own => own.value
      | .key own => .choice "originatorKey" (.components [("algorithm", algorithmValue own.algorithm), ("publicKey", .bits own.key)])
    let one : Identifier × KeyHint × ByteArray → Val := fun (identifier, hint, key) =>
      let rid : Val := match identifier with
        | .subjectKey own => .choice "rKeyId" (.components ([("subjectKeyIdentifier", .octets own)] ++ hint.components))
        | own => own.value
      .components [("rid", rid), ("encryptedKey", .octets key)]
    return .choice "kari" (.components ([("version", number version), ("originator", sender)] ++ (ukm.map fun own => ("ukm", Val.octets own)).toList ++ [("keyEncryptionAlgorithm", algorithmValue algorithm), ("recipientEncryptedKeys", .list (keys.map one))]))
  | .symmetric version identifier hint algorithm key =>
    return .choice "kekri" (.components [("version", number version), ("kekid", .components ([("keyIdentifier", .octets identifier)] ++ hint.components)), ("keyEncryptionAlgorithm", algorithmValue algorithm), ("encryptedKey", .octets key)])
  | .password version derivation algorithm key =>
    return .choice "pwri" (.components ([("version", number version)] ++ (derivation.map fun own => ("keyDerivationAlgorithm", algorithmValue own)).toList ++ [("keyEncryptionAlgorithm", algorithmValue algorithm), ("encryptedKey", .octets key)]))
  | .other type value => return .choice "ori" (.components [("oriType", .arcs type), ("oriValue", .encoded value)])
  | .unknown => throw ⟨"RFC 5652, 6.2", "nobody knows what this recipient is"⟩

/-- EncryptedContentInfo (RFC 5652, 6.1): "The field is optional, and if the field is not present, its intended value must be supplied by other means." -/
structure Encrypted where
  type : List Nat := idData
  algorithm : AlgorithmIdentifier
  content : Option ByteArray := none
deriving DecidableEq

def encryptedOf (own : Val) : Result Encrypted := do
  return { type := ← arcs (← part own "contentType"), algorithm := ← algorithmOf (← part own "contentEncryptionAlgorithm"), content := ← optional own "encryptedContent" octets }

def Encrypted.value (own : Encrypted) : Val := .components ([("contentType", .arcs own.type), ("contentEncryptionAlgorithm", algorithmValue own.algorithm)] ++ (own.content.map fun own => ("encryptedContent", Val.octets own)).toList)

/-- EnvelopedData (RFC 5652, 6.1). -/
structure EnvelopedData where
  version : Nat
  originator : Option Material := none
  /-- "There MUST be at least one element in the collection." -/
  recipients : List Recipient
  encrypted : Encrypted
  unprotectedAttributes : Option (List Attribute) := none

/-- The version that it has to have (RFC 5652, 6.1). -/
def EnvelopedData.versionFor (own : EnvelopedData) : Nat :=
  let isNew : Recipient → Bool
    | .password .. | .other .. | .unknown => true
    | _ => false
  if own.originator.any (·.hasOther) then 4
  else if own.originator.any (·.has .attributeV2) || own.recipients.any isNew then 3
  else if own.originator.isNone && own.unprotectedAttributes.isNone && own.recipients.all (·.version? = some 0) then 0
  else 2

def envelopedDataOf (own : Val) : Result EnvelopedData := do
  return { version := ← natural (← part own "version"), originator := ← optional own "originatorInfo" (materialOf · "certs"), recipients := ← each recipientOf (← part own "recipientInfos")
           encrypted := ← encryptedOf (← part own "encryptedContentInfo"), unprotectedAttributes := ← optional own "unprotectedAttrs" (each attributeOf) }

def originatorComponents (own : Option Material) : Result (List (String × Val)) := own.toList.mapM fun own => do return ("originatorInfo", Val.components (← own.components "certs"))

def EnvelopedData.value (own : EnvelopedData) : Result Val := do
  return .components ([("version", number own.version)] ++ (← originatorComponents own.originator) ++ [("recipientInfos", .bag (← own.recipients.mapM Recipient.value)), ("encryptedContentInfo", own.encrypted.value)] ++
    attributeComponents "unprotectedAttrs" own.unprotectedAttributes)

/-- EncryptedData (RFC 5652, 8): it "has neither recipients nor encrypted content-encryption keys. Keys MUST be managed by other means". -/
structure EncryptedData where
  version : Nat
  encrypted : Encrypted
  unprotectedAttributes : Option (List Attribute) := none
deriving DecidableEq

/-- "If unprotectedAttrs is present, then the version MUST be 2. If unprotectedAttrs is absent, then version MUST be 0" (RFC 5652, 8). -/
def EncryptedData.versionFor (own : EncryptedData) : Nat := if own.unprotectedAttributes.isSome then 2 else 0

/-- DigestedData (RFC 5652, 7). -/
structure DigestedData where
  version : Nat
  digestAlgorithm : AlgorithmIdentifier
  content : Content
  digest : ByteArray
deriving DecidableEq

/-- "If the encapsulated content type is id-data, then the value of version MUST be 0; however, if the encapsulated content type is other than id-data, then the value of version MUST be 2" (RFC 5652, 7). -/
def DigestedData.versionFor (own : DigestedData) : Nat := if own.content.type = idData then 0 else 2

/-- AuthenticatedData (RFC 5652, 9.1). -/
structure AuthenticatedData where
  version : Nat
  originator : Option Material := none
  recipients : List Recipient
  macAlgorithm : AlgorithmIdentifier
  digestAlgorithm : Option AlgorithmIdentifier := none
  content : Content
  authenticatedAttributes : Option (List Attribute) := none
  mac : ByteArray
  unauthenticatedAttributes : Option (List Attribute) := none

/-- The version that it has to have (RFC 5652, 9.1). -/
def AuthenticatedData.versionFor (own : AuthenticatedData) : Nat :=
  if own.originator.any (·.hasOther) then 3 else if own.originator.any (·.has .attributeV2) then 1 else 0

/-! ## Any of them -/

/-- A message: "ContentInfo encapsulates a single identified content type" (RFC 5652, 2 and 3): the six of the text, or another one by its identifier and its octets. -/
inductive Message where
  | data (own : ByteArray)
  | signed (own : SignedData)
  | enveloped (own : EnvelopedData)
  | digested (own : DigestedData)
  | encrypted (own : EncryptedData)
  | authenticated (own : AuthenticatedData)
  | other (type : List Nat) (content : ByteArray)

/-- A content by its type, as the octets that `content` in a ContentInfo has. -/
def messageOf (type : List Nat) (own : ByteArray) : Result Message := do
  if type = idData then return .data (← octets (← readIn "PKIX1Algorithms88" "FieldElement" own .basic))
  if type = idSignedData then return .signed (← readSigned own)
  if type = idEnvelopedData then return .enveloped (← envelopedDataOf (← readType "EnvelopedData" own))
  if type = idDigestedData then
    let own ← readType "DigestedData" own
    return .digested { version := ← natural (← part own "version"), digestAlgorithm := ← algorithmOf (← part own "digestAlgorithm"), content := ← contentOf (← part own "encapContentInfo"), digest := ← octets (← part own "digest") }
  if type = idEncryptedData then
    let own ← readType "EncryptedData" own
    return .encrypted { version := ← natural (← part own "version"), encrypted := ← encryptedOf (← part own "encryptedContentInfo"), unprotectedAttributes := ← optional own "unprotectedAttrs" (each attributeOf) }
  if type = idAuthenticatedData then
    let own ← readType "AuthenticatedData" own
    return .authenticated {
      version := ← natural (← part own "version"), originator := ← optional own "originatorInfo" (materialOf · "certs"), recipients := ← each recipientOf (← part own "recipientInfos"), macAlgorithm := ← algorithmOf (← part own "macAlgorithm")
      digestAlgorithm := ← optional own "digestAlgorithm" algorithmOf, content := ← contentOf (← part own "encapContentInfo"), authenticatedAttributes := ← optional own "authAttrs" (each attributeOf), mac := ← octets (← part own "mac")
      unauthenticatedAttributes := ← optional own "unauthAttrs" (each attributeOf) }
  return .other type own

/-- "The syntax MUST have ASN.1 type ContentInfo" (RFC 5652, 3). -/
def Message.read (own : ByteArray) : Result Message := do
  let info ← readType "ContentInfo" own
  messageOf (← arcs (← part info "contentType")) (← encoded (← part info "content"))

/-- The type of a content and its octets. -/
def Message.content : Message → Result (List Nat × ByteArray)
  | .data own => do return (idData, ← writeAs algorithmModules.get "PKIX1Algorithms88" "FieldElement" (.octets own))
  | .signed own => do return (idSignedData, ← own.write)
  | .enveloped own => do return (idEnvelopedData, ← writeType "EnvelopedData" (← own.value))
  | .digested own => do return (idDigestedData, ← writeType "DigestedData" (.components [("version", number own.version), ("digestAlgorithm", algorithmValue own.digestAlgorithm), ("encapContentInfo", own.content.value), ("digest", .octets own.digest)]))
  | .encrypted own => do return (idEncryptedData, ← writeType "EncryptedData" (.components ([("version", number own.version), ("encryptedContentInfo", own.encrypted.value)] ++ attributeComponents "unprotectedAttrs" own.unprotectedAttributes)))
  | .authenticated own => do
    return (idAuthenticatedData, ← writeType "AuthenticatedData" (.components ([("version", number own.version)] ++ (← originatorComponents own.originator) ++ [("recipientInfos", .bag (← own.recipients.mapM Recipient.value)), ("macAlgorithm", algorithmValue own.macAlgorithm)] ++
      (own.digestAlgorithm.map fun own => ("digestAlgorithm", algorithmValue own)).toList ++ [("encapContentInfo", own.content.value)] ++ attributeComponents "authAttrs" own.authenticatedAttributes ++ [("mac", .octets own.mac)] ++
      attributeComponents "unauthAttrs" own.unauthenticatedAttributes)))
  | .other type own => return (type, own)

/-- A message by DER, which is BER that leaves no choice. -/
def Message.write (own : Message) : Result ByteArray := do
  let (type, content) ← own.content
  writeType "ContentInfo" (.components [("contentType", .arcs type), ("content", .encoded content)])

/-- What is wrong with the version of a message and of its parts, where it isn't the one that the text asks for. Every reader that is known takes any version, and "all implementations MUST gracefully handle unimplemented versions" (RFC 5652, 5.1 and 6.2). -/
def Message.wrongVersions (own : Message) : List Fault :=
  let whole (rule : String) (has wants : Nat) : List Fault := if has = wants then [] else [⟨rule, s!"the version is {has}, and has to be {wants}"⟩]
  let recipients (all : List Recipient) : List Fault := all.flatMap fun one => match one.version?, one.versionFor with
    | some has, some wants => whole "RFC 5652, 6.2" has wants
    | _, _ => []
  match own with
  | .signed own => whole "RFC 5652, 5.1" own.version own.versionFor ++ own.signers.flatMap fun one => whole "RFC 5652, 5.3" one.version one.signer.signerVersion
  | .enveloped own => whole "RFC 5652, 6.1" own.version own.versionFor ++ recipients own.recipients
  | .digested own => whole "RFC 5652, 7" own.version own.versionFor
  | .encrypted own => whole "RFC 5652, 8" own.version own.versionFor
  | .authenticated own => whole "RFC 5652, 9.1" own.version own.versionFor ++ recipients own.recipients
  | .data _ | .other .. => []

end Crypto.Cms
