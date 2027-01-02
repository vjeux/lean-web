import Crypto.Pkix.Names

/-!
# Certificates and their extensions

What a certificate of X.509 has (RFC 5280, 4), read by DER with the modules of the text: every field of 4.1, and every extension of 4.2 by its own type. One that nobody here knows keeps its
identifier, its critical flag and its octets. Whether a certificate keeps to the profile is asked in `Crypto.Pkix.Profile`, and whether it is valid in a path in `Crypto.Pkix.Path`.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-! ## Times -/

/-- A moment, in seconds from the beginning of 1970 on, in "Greenwich Mean Time" (RFC 5280, 4.1.2.5.1). -/
abbrev Moment := Int

/-- The seconds up to a day and a time of day in the Gregorian calendar. -/
def momentAt (year month day hour minute second : Nat) : Moment :=
  let before : Nat := year - 1
  let days := 365 * before + before / 4 - before / 100 + before / 400 + ((List.range (month - 1)).map fun m => daysOf year (m + 1)).sum + (day - 1)
  ((86400 * days + 3600 * hour + 60 * minute + second : Nat) : Int) - 86400 * 719162

/-- What a UTCTime or a GeneralizedTime says. "Where YY is greater than or equal to 50, the year SHALL be interpreted as 19YY; and Where YY is less than 50, the year SHALL be interpreted as 20YY"
(RFC 5280, 4.1.2.5.1). Both "MUST be expressed in Greenwich Mean Time (Zulu) and MUST include seconds […], even where the number of seconds is zero", and a GeneralizedTime "MUST NOT include
fractional seconds" (RFC 5280, 4.1.2.5.1 and 4.1.2.5.2). -/
def timeOf (isUtc : Bool) (own : Val) : Result Moment := do
  let wrong {α : Type} : Result α := throw ⟨if isUtc then "RFC 5280, 4.1.2.5.1" else "RFC 5280, 4.1.2.5.2", "this is no time in UTC with its seconds"⟩
  let .string codes := own | wrongShape "a time"
  -- [RFC 5652: 11.3/13]
  let some time := GeneralTime.read isUtc (codes.map Char.ofNat) | wrong
  let (some minute, some second) := (time.clock.minute, time.clock.second) | wrong
  if time.clock.zone != .utc || !time.clock.fraction.isEmpty then wrong
  -- [RFC 5652: 11.3/11, 14 to 16]
  let year := if !isUtc then time.year else if 50 ≤ time.year then 1900 + time.year else 2000 + time.year
  return momentAt year time.month time.day time.clock.hour minute second

/-- `Time`, with whether it is a UTCTime: "Conforming applications MUST be able to process validity dates that are encoded in either UTCTime or GeneralizedTime" (RFC 5280, 4.1.2.5). -/
def choiceOfTime : Val → Result (Bool × Moment)
  | .choice "utcTime" own => do return (true, ← timeOf true own)
  | .choice "generalTime" own => do return (false, ← timeOf false own)
  | _ => wrongShape "a time"

/-! ## Extensions -/

/-- An extension as it stands in a certificate: "Each extension includes an OID and an ASN.1 structure. When an extension appears in a certificate, the OID appears as the field extnID and the
corresponding ASN.1 DER encoded structure is the value of the octet string extnValue" (RFC 5280, 4.2). -/
structure Extension where
  id : List Nat
  /-- "An extension includes the boolean critical, with a default value of FALSE" (RFC 5280, 4.2). -/
  isCritical : Bool := false
  value : ByteArray
deriving DecidableEq

def extensionOf (own : Val) : Result Extension := do
  return { id := ← arcs (← part own "extnID"), isCritical := ← boolean (← part own "critical"), value := ← octets (← part own "extnValue") }

/-- What a key is for, by the number of its bit (RFC 5280, 4.2.1.3). -/
inductive KeyUse where
  /-- "for verifying digital signatures, other than signatures on certificates (bit 5) and CRLs (bit 6)" -/
  | digitalSignature
  /-- the same for "a non-repudiation service that protects against the signing entity falsely denying some action" -/
  | nonRepudiation
  /-- "for enciphering private or secret keys, i.e., for key transport" -/
  | keyEncipherment
  /-- "for directly enciphering raw user data without the use of an intermediate symmetric cipher" -/
  | dataEncipherment
  /-- "for key agreement" -/
  | keyAgreement
  /-- "for verifying signatures on public key certificates" -/
  | keyCertSign
  /-- "for verifying signatures on certificate revocation lists (e.g., CRLs, delta CRLs, or ARLs)" -/
  | cRLSign
  /-- With `keyAgreement`, "only for enciphering data while performing key agreement"; it "is undefined in the absence of the keyAgreement bit". -/
  | encipherOnly
  /-- The same for deciphering. -/
  | decipherOnly
deriving DecidableEq, Repr

def KeyUse.all : List KeyUse :=
  [.digitalSignature, .nonRepudiation, .keyEncipherment, .dataEncipherment, .keyAgreement, .keyCertSign, .cRLSign, .encipherOnly, .decipherOnly]

/-- Those whose bits are set; a bit behind the last one of `all` has no name here: "ignore all unknown bit name assignments within a bit string" (RFC 5280, B). -/
def namedBits {α : Type} (all : List α) (own : List Bool) : List α := (all.zip own).filterMap fun (one, isSet) => if isSet then some one else none

/-- "The authority key identifier extension provides a means of identifying the public key corresponding to the private key used to sign a certificate", by the key itself or by "the issuer name
and serial number" of the certificate that has it (RFC 5280, 4.2.1.1). -/
structure AuthorityKeyIdentifier where
  key : Option ByteArray := none
  issuer : Option (List GeneralName) := none
  serial : Option Int := none

/-- "The CPS Pointer qualifier contains a pointer to a Certification Practice Statement (CPS) published by the CA. The pointer is in the form of a URI." A user notice "is intended for display to a
relying party when a certificate is used" (RFC 5280, 4.2.1.4). -/
inductive Qualifier where
  | cps (uri : String)
  /-- An organization with the numbers of its statements, and a text; both "optional fields". -/
  | notice (reference : Option (List Nat × List Int)) (text : Option (StringKind × List Nat))
  /-- One that is not identified in the text, with its octets. -/
  | other (id : List Nat) (value : ByteArray)
deriving DecidableEq

/-- "[P]olicy information terms, each of which consists of an object identifier (OID) and optional qualifiers" (RFC 5280, 4.2.1.4). -/
structure PolicyInformation where
  policy : List Nat
  qualifiers : List Qualifier := []
deriving DecidableEq

/-- "[T]he special policy anyPolicy, with a value of { 2 5 29 32 0 }" (RFC 5280, 4.2.1.4). -/
def anyPolicy : List Nat := [2, 5, 29, 32, 0]

/-- "The basic constraints extension identifies whether the subject of the certificate is a CA and the maximum depth of valid certification paths that include this certificate" (RFC 5280, 4.2.1.9). -/
structure BasicConstraints where
  isCa : Bool := false
  /-- "Where pathLenConstraint does not appear, no limit is imposed." -/
  pathLength : Option Nat := none
deriving DecidableEq, Repr

/-- A subtree of names: "Within this profile, the minimum and maximum fields are not used with any name forms, thus, the minimum MUST be zero, and maximum MUST be absent" (RFC 5280, 4.2.1.10). -/
structure Subtree where
  base : GeneralName
  minimum : Nat := 0
  maximum : Option Nat := none

/-- "Restrictions are defined in terms of permitted or excluded name subtrees" (RFC 5280, 4.2.1.10). -/
structure NameConstraints where
  permitted : Option (List Subtree) := none
  excluded : Option (List Subtree) := none

/-- "It can be used to prohibit policy mapping or require that each certificate in a path contain an acceptable policy identifier", after so many certificates more (RFC 5280, 4.2.1.11). -/
structure PolicyConstraints where
  requireExplicitPolicy : Option Nat := none
  inhibitPolicyMapping : Option Nat := none
deriving DecidableEq, Repr

/-- Why something was revoked: a reason by its number in `CRLReason` (RFC 5280, 5.3.1), and all but `unspecified` and `removeFromCRL` as a flag of a distribution point (RFC 5280, 4.2.1.13). -/
inductive Reason where
  | unspecified | keyCompromise | cACompromise | affiliationChanged | superseded | cessationOfOperation | certificateHold | removeFromCRL | privilegeWithdrawn | aACompromise
deriving DecidableEq, Repr

/-- The reasons by the names that the module gives them, those of `ReasonFlags` in the order of their bits. -/
def Reason.names : List (String × Reason) := [
  ("unspecified", .unspecified), ("keyCompromise", .keyCompromise), ("cACompromise", .cACompromise), ("affiliationChanged", .affiliationChanged), ("superseded", .superseded),
  ("cessationOfOperation", .cessationOfOperation), ("certificateHold", .certificateHold), ("removeFromCRL", .removeFromCRL), ("privilegeWithdrawn", .privilegeWithdrawn),
  ("aACompromise", .aACompromise)]

/-- "The legal members of the set are the possible revocation reason values minus unspecified" (RFC 5280, 6.3.2): what `all-reasons` denotes, in the order of the bits behind the unused one. -/
def Reason.flags : List Reason :=
  [.keyCompromise, .cACompromise, .affiliationChanged, .superseded, .cessationOfOperation, .certificateHold, .privilegeWithdrawn, .aACompromise]

/-- "When the distributionPoint field is present, it contains either a SEQUENCE of general names or a single value, nameRelativeToCRLIssuer" (RFC 5280, 4.2.1.13). -/
inductive PointName where
  | full (own : List GeneralName)
  | relative (own : List Attribute)

/-- "A DistributionPoint consists of three fields, each of which is optional: distributionPoint, reasons, and cRLIssuer" (RFC 5280, 4.2.1.13). -/
structure DistributionPoint where
  name : Option PointName := none
  reasons : Option (List Reason) := none
  crlIssuer : Option (List GeneralName) := none

/-- "Each entry in the sequence […] describes the format and location of additional information": "The type and format of the information are specified by the accessMethod field; the accessLocation
field specifies the location of the information" (RFC 5280, 4.2.2.1 and 4.2.2.2). -/
structure AccessDescription where
  method : List Nat
  location : GeneralName

/-- The identifiers of the methods, which all are below `id-ad`: OCSP by 1, where certificates of the issuer are by 2, timestamps by 3, and where a CA keeps its certificates by 5 (RFC 5280, 4.2.2.1 and 4.2.2.2). -/
def accessMethod (n : Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7, 48] ++ [n]

/-- "The issuing distribution point is a critical CRL extension that identifies the CRL distribution point and scope for a particular CRL" (RFC 5280, 5.2.5). -/
structure IssuingDistributionPoint where
  name : Option PointName := none
  onlyUserCerts : Bool := false
  onlyCaCerts : Bool := false
  someReasons : Option (List Reason) := none
  isIndirect : Bool := false
  onlyAttributeCerts : Bool := false

/-- What an extension says. -/
inductive Content where
  | authorityKeyIdentifier (own : AuthorityKeyIdentifier)
  | subjectKeyIdentifier (own : ByteArray)
  | keyUsage (own : List KeyUse)
  | certificatePolicies (own : List PolicyInformation)
  /-- "[E]ach pair includes an issuerDomainPolicy and a subjectDomainPolicy" (RFC 5280, 4.2.1.5). -/
  | policyMappings (own : List (List Nat × List Nat))
  | subjectAltName (own : List GeneralName)
  | issuerAltName (own : List GeneralName)
  /-- "[A] sequence of one or more attributes" (RFC 5280, 4.2.1.8). -/
  | subjectDirectoryAttributes (own : List (List Nat × List ByteArray))
  | basicConstraints (own : BasicConstraints)
  | nameConstraints (own : NameConstraints)
  | policyConstraints (own : PolicyConstraints)
  | extKeyUsage (own : List (List Nat))
  | crlDistributionPoints (own : List DistributionPoint)
  | inhibitAnyPolicy (own : Nat)
  | freshestCrl (own : List DistributionPoint)
  | authorityInfoAccess (own : List AccessDescription)
  | subjectInfoAccess (own : List AccessDescription)
  -- Those of revocation lists (RFC 5280, 5.2) and of their entries (5.3).
  | crlNumber (own : Nat)
  | deltaCrlIndicator (base : Nat)
  | issuingDistributionPoint (own : IssuingDistributionPoint)
  | crlReason (own : Reason)
  | invalidityDate (own : Moment)
  | certificateIssuer (own : List GeneralName)
  /-- `noRevAvail`: nothing says of the certificate whether it was revoked (RFC 9608, 2). -/
  | noRevAvail

/-- What a qualifier says. One that is not what its text asks for stays as its octets: "certificate users SHOULD gracefully handle explicitText with more than 200 characters" (RFC 5280, 4.2.1.4), and
the module's sizes are of octets, for its UTF8String and BMPString are strings of these. -/
def qualifierOf (own : Val) : Result Qualifier := do
  let (id, value) := (← arcs (← part own "policyQualifierId"), ← encoded (← part own "qualifier"))
  if id = [1, 3, 6, 1, 5, 5, 7, 2, 1] then return .cps (← ascii (← readAs "CPSuri" value))
  else if id = [1, 3, 6, 1, 5, 5, 7, 2, 2] then
    -- A text is written as an attribute of a name is: its tag says which kind of string it is.
    let text (own : Val) : Option (StringKind × List Nat) := match own with
      | .choice "ia5String" (.string own) => some (.ia5, own)
      | .choice "visibleString" (.string own) => some (.visible, own)
      | .choice "utf8String" (.octets own) => (String.fromUTF8? own).map fun own => (.utf8, own.toList.map (·.toNat))
      | .choice "bmpString" (.octets own) => if own.size % 2 = 0 then some (.bmp, (List.range (own.size / 2)).map fun i => 256 * own[2 * i]!.toNat + own[2 * i + 1]!.toNat) else none
      | _ => none
    let notice : Option Qualifier := do
      let type ← (certificates.get.type? "PKIX1Implicit88" "UserNotice").toOption
      let notice ← (read? certificates.get .distinguished type value).toOption
      let reference ← match notice.component? "noticeRef" with
        | none => some none
        | some one => do some (some ((← text (← one.component? "organization")).2, ← ((part one "noticeNumbers") >>= each integer).toOption))
      let own ← match notice.component? "explicitText" with
        | none => some none
        | some one => some <$> text one
      return .notice reference own
    return notice.getD (.other id value)
  else return .other id value

def policyOf (own : Val) : Result PolicyInformation := do
  return { policy := ← arcs (← part own "policyIdentifier"), qualifiers := (← optional own "policyQualifiers" (each qualifierOf)).getD [] }

def subtreeOf (own : Val) : Result Subtree := do
  return { base := ← generalNameOf (← part own "base"), minimum := ← natural (← part own "minimum"), maximum := ← optional own "maximum" natural }

/-- The reasons whose bits are set, without the one that is not used. -/
def reasonsOf (own : Val) : Result (List Reason) := do return namedBits Reason.flags ((← bits own).drop 1)

def pointNameOf : Val → Result PointName
  | .choice "fullName" own => .full <$> each generalNameOf own
  | .choice "nameRelativeToCRLIssuer" own => .relative <$> each attributeOf own
  | _ => wrongShape "the name of a distribution point"

def distributionPointOf (own : Val) : Result DistributionPoint := do
  return { name := ← optional own "distributionPoint" pointNameOf, reasons := ← optional own "reasons" reasonsOf, crlIssuer := ← optional own "cRLIssuer" (each generalNameOf) }

def accessOf (own : Val) : Result AccessDescription := do
  return { method := ← arcs (← part own "accessMethod"), location := ← generalNameOf (← part own "accessLocation") }

/-- The extensions of this text and of RFC 9608 by their identifiers, each with the name of its type in the modules and with what is made of a value of that. -/
def contents : List (List Nat × String × (Val → Result Content)) :=
  let ce (n : Nat) : List Nat := [2, 5, 29, n]
  let pe (n : Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7, 1, n]
  [(ce 35, "AuthorityKeyIdentifier", fun own => do
      return .authorityKeyIdentifier { key := ← optional own "keyIdentifier" octets, issuer := ← optional own "authorityCertIssuer" (each generalNameOf),
                                       serial := ← optional own "authorityCertSerialNumber" integer }),
   (ce 14, "SubjectKeyIdentifier", fun own => .subjectKeyIdentifier <$> octets own),
   (ce 15, "KeyUsage", fun own => do return .keyUsage (namedBits KeyUse.all (← bits own))),
   (ce 32, "CertificatePolicies", fun own => .certificatePolicies <$> each policyOf own),
   (ce 33, "PolicyMappings", fun own => .policyMappings <$> each (fun one => do return (← arcs (← part one "issuerDomainPolicy"), ← arcs (← part one "subjectDomainPolicy"))) own),
   (ce 17, "SubjectAltName", fun own => .subjectAltName <$> each generalNameOf own),
   (ce 18, "IssuerAltName", fun own => .issuerAltName <$> each generalNameOf own),
   (ce 9, "SubjectDirectoryAttributes", fun own => .subjectDirectoryAttributes <$> each (fun one => do return (← arcs (← part one "type"), ← each encoded (← part one "values"))) own),
   (ce 19, "BasicConstraints", fun own => do return .basicConstraints { isCa := ← boolean (← part own "cA"), pathLength := ← optional own "pathLenConstraint" natural }),
   (ce 30, "NameConstraints", fun own => do
      return .nameConstraints { permitted := ← optional own "permittedSubtrees" (each subtreeOf), excluded := ← optional own "excludedSubtrees" (each subtreeOf) }),
   (ce 36, "PolicyConstraints", fun own => do
      return .policyConstraints { requireExplicitPolicy := ← optional own "requireExplicitPolicy" natural, inhibitPolicyMapping := ← optional own "inhibitPolicyMapping" natural }),
   (ce 37, "ExtKeyUsageSyntax", fun own => .extKeyUsage <$> each arcs own),
   (ce 31, "CRLDistributionPoints", fun own => .crlDistributionPoints <$> each distributionPointOf own),
   (ce 54, "InhibitAnyPolicy", fun own => .inhibitAnyPolicy <$> natural own),
   (ce 46, "FreshestCRL", fun own => .freshestCrl <$> each distributionPointOf own),
   (pe 1, "AuthorityInfoAccessSyntax", fun own => .authorityInfoAccess <$> each accessOf own),
   (pe 11, "SubjectInfoAccessSyntax", fun own => .subjectInfoAccess <$> each accessOf own),
   (ce 20, "CRLNumber", fun own => .crlNumber <$> natural own),
   (ce 27, "BaseCRLNumber", fun own => .deltaCrlIndicator <$> natural own),
   (ce 28, "IssuingDistributionPoint", fun own => do
      return .issuingDistributionPoint {
        name := ← optional own "distributionPoint" pointNameOf, onlyUserCerts := ← boolean (← part own "onlyContainsUserCerts"), onlyCaCerts := ← boolean (← part own "onlyContainsCACerts"),
        someReasons := ← optional own "onlySomeReasons" reasonsOf, isIndirect := ← boolean (← part own "indirectCRL"),
        onlyAttributeCerts := ← boolean (← part own "onlyContainsAttributeCerts") }),
   (ce 21, "CRLReason", fun
      | .enumerated name => match Reason.names.lookup name with
        | some own => return .crlReason own
        | none => wrongShape "a reason"
      | _ => wrongShape "a reason"),
   (ce 24, "InvalidityDate", fun own => .invalidityDate <$> timeOf false own),
   (ce 29, "CertificateIssuer", fun own => .certificateIssuer <$> each generalNameOf own),
   (ce 56, "NULL", fun _ => return .noRevAvail)]

/-- What an extension says: `none` for one that nobody here knows, and an error for one whose octets are no value of its type. "If unknown elements appear within an extension, and the extension is not marked as critical, those
unknown elements ought to be ignored", such as "all unknown elements in SETs, at the end of SEQUENCEs" (RFC 5280, B): what `extendedCertificates` reads is without them, for who takes a value apart asks for components by
their names. "If an extension containing unexpected values is marked as critical, the implementation MUST reject the certificate or CRL containing the unrecognized extension" (RFC 5280, B), so there the error stays. -/
def Extension.content? (own : Extension) : Option (Result Content) :=
  (contents.lookup own.id).map fun (type, make) =>
    if type = "NULL" then if own.value == nullParameters then make .null else .error ⟨"RFC 9608, 2", "the extension has something in it"⟩
    else match readAs type own.value >>= make with
      | .ok content => .ok content
      | .error why => if own.isCritical then .error why else (readAs type own.value (spec := extendedCertificates.get) >>= make).mapError fun _ => why

/-! ## Certificates -/

/-- "This field is used to carry the public key and identify the algorithm with which the key is used (e.g., RSA, DSA, or Diffie-Hellman)" (RFC 5280, 4.1.2.7). -/
structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  key : List Bool
deriving DecidableEq

/-- A certificate (RFC 5280, 4.1). -/
structure Certificate where
  /-- The octets that it was read from. -/
  encoded : ByteArray
  /-- Those of `tbsCertificate`, over which its signature is: "The ASN.1 DER encoded tbsCertificate is used as the input to the signature function" (RFC 5280, 4.1.1.3). -/
  signed : ByteArray
  /-- 1, 2 or 3, which is one more than the number in it (RFC 5280, 4.1.2.1). -/
  version : Nat
  serial : Int
  /-- "This field contains the algorithm identifier for the algorithm used by the CA to sign the certificate" (RFC 5280, 4.1.2.3), and so does `outerAlgorithm` (4.1.1.2). -/
  innerAlgorithm : AlgorithmIdentifier
  outerAlgorithm : AlgorithmIdentifier
  issuer : Name
  /-- "The validity period for a certificate is the period of time from notBefore through notAfter, inclusive" (RFC 5280, 4.1.2.5), each with whether it is a UTCTime. -/
  notBefore : Bool × Moment
  notAfter : Bool × Moment
  subject : Name
  key : SubjectPublicKeyInfo
  issuerUniqueId : Option (List Bool) := none
  subjectUniqueId : Option (List Bool) := none
  /-- "If present, this field is a SEQUENCE of one or more certificate extensions" (RFC 5280, 4.1.2.9). -/
  extensions : Option (List Extension) := none
  /-- [RFC 3279: 2.2/10] -/
  signature : List Bool

/-- The first element inside of some octets that are one element of DER. -/
def firstInside (own : ByteArray) : Option ByteArray := do
  let (_, _, rest) ← (readTag own.toList).toOption
  let (_, _, inside) ← (readLength rest).toOption
  let (_, _, rest) ← (readTag inside).toOption
  let (_, size, contents) ← (readLength rest).toOption
  return ⟨(inside.take (inside.length - contents.length + size)).toArray⟩

def keyInfoOf (own : Val) : Result SubjectPublicKeyInfo := do
  return { algorithm := ← algorithmOf (← part own "algorithm"), key := ← bits (← part own "subjectPublicKey") }

/-- A certificate from its octets. `rules` are DER; a program that takes other encodings of X.690, too, says so here. -/
def Certificate.read (own : ByteArray) (rules : Rules := .distinguished) : Result Certificate := do
  let whole ← readAs "Certificate" own rules
  let inside ← part whole "tbsCertificate"
  let validity ← part inside "validity"
  let some signed := firstInside own | wrongShape "a certificate"
  return {
    encoded := own, signed, version := (← natural (← part inside "version")) + 1, serial := ← integer (← part inside "serialNumber")
    innerAlgorithm := ← algorithmOf (← part inside "signature"), outerAlgorithm := ← algorithmOf (← part whole "signatureAlgorithm")
    issuer := ← nameOf (← part inside "issuer"), notBefore := ← choiceOfTime (← part validity "notBefore"), notAfter := ← choiceOfTime (← part validity "notAfter")
    subject := ← nameOf (← part inside "subject"), key := ← keyInfoOf (← part inside "subjectPublicKeyInfo")
    issuerUniqueId := ← optional inside "issuerUniqueID" bits, subjectUniqueId := ← optional inside "subjectUniqueID" bits
    extensions := ← optional inside "extensions" (each extensionOf), signature := ← bits (← part whole "signature") }

/-- All of a certificate's extensions, none where it has no such field. -/
def Certificate.all (own : Certificate) : List Extension := own.extensions.getD []

/-- What the first extension says for which `pick` has an answer; one that can't be read says nothing here, and is an error where it counts (`Certificate.wrongExtension?`). -/
def pickContent {α : Type} (own : List Extension) (pick : Content → Option α) : Option α :=
  own.findSome? fun one => match one.content? with
    | some (.ok content) => pick content
    | _ => none

def Certificate.pick {α : Type} (own : Certificate) (pick : Content → Option α) : Option α := pickContent own.all pick

def Certificate.basicConstraints (own : Certificate) : Option BasicConstraints := own.pick fun | .basicConstraints one => some one | _ => none
def Certificate.keyUsage (own : Certificate) : Option (List KeyUse) := own.pick fun | .keyUsage one => some one | _ => none
def Certificate.extKeyUsage (own : Certificate) : Option (List (List Nat)) := own.pick fun | .extKeyUsage one => some one | _ => none
def Certificate.policies (own : Certificate) : Option (List PolicyInformation) := own.pick fun | .certificatePolicies one => some one | _ => none
def Certificate.policyMappings (own : Certificate) : Option (List (List Nat × List Nat)) := own.pick fun | .policyMappings one => some one | _ => none
def Certificate.policyConstraints (own : Certificate) : Option PolicyConstraints := own.pick fun | .policyConstraints one => some one | _ => none
def Certificate.inhibitAnyPolicy (own : Certificate) : Option Nat := own.pick fun | .inhibitAnyPolicy one => some one | _ => none
def Certificate.nameConstraints (own : Certificate) : Option NameConstraints := own.pick fun | .nameConstraints one => some one | _ => none
def Certificate.subjectAltName (own : Certificate) : Option (List GeneralName) := own.pick fun | .subjectAltName one => some one | _ => none
def Certificate.issuerAltName (own : Certificate) : Option (List GeneralName) := own.pick fun | .issuerAltName one => some one | _ => none
def Certificate.subjectKeyIdentifier (own : Certificate) : Option ByteArray := own.pick fun | .subjectKeyIdentifier one => some one | _ => none
def Certificate.authorityKeyIdentifier (own : Certificate) : Option AuthorityKeyIdentifier := own.pick fun | .authorityKeyIdentifier one => some one | _ => none
def Certificate.crlDistributionPoints (own : Certificate) : Option (List DistributionPoint) := own.pick fun | .crlDistributionPoints one => some one | _ => none
def Certificate.freshestCrl (own : Certificate) : Option (List DistributionPoint) := own.pick fun | .freshestCrl one => some one | _ => none
def Certificate.authorityInfoAccess (own : Certificate) : Option (List AccessDescription) := own.pick fun | .authorityInfoAccess one => some one | _ => none

/-- Whether its subject is a CA by its basic constraints. -/
def Certificate.isCa (own : Certificate) : Bool := own.basicConstraints.any (·.isCa)

/-- Whether a certificate says that nobody can tell whether it was revoked, and yet that it is one of a CA, or where to ask: "If the noRevAvail extension is present in a certificate", it "MUST NOT also include the basic constraints
certificate extension with the cA BOOLEAN set to TRUE", nor the CRL distribution points and freshest CRL extensions, and its authority information access "MUST NOT include an id-ad-ocsp accessMethod" (RFC 9608, 3). -/
def Certificate.contradictsNoRevAvail (own : Certificate) : Bool :=
  (own.pick fun | .noRevAvail => some () | _ => none).isSome &&
    (own.isCa || own.crlDistributionPoints.isSome || own.freshestCrl.isSome || own.authorityInfoAccess.any (·.any (·.method = accessMethod 1)))

/-- Of a certificate that nobody has signed: "the sender MUST set the Certificate's signatureAlgorithm and TBSCertificate's signature fields each to an AlgorithmIdentifier with algorithm id-alg-unsigned" (RFC 9925,
3.1). -/
def idAlgUnsigned : List Nat := [1, 3, 6, 1, 5, 5, 7, 6, 36]

/-- "[S]elf-issued certificates are CA certificates in which the issuer and subject are the same entity" (RFC 5280, 3.2): "A certificate is self-issued if the same DN appears in the subject and issuer
fields (the two DNs are the same if they match according to the rules specified in Section 7.1)" (RFC 5280, 6.1). "The unsigned certificate is not considered self-signed or self-issued" (RFC 9925, 3.2). -/
def Certificate.isSelfIssued (prepare : Preparation) (own : Certificate) : Bool :=
  own.outerAlgorithm.algorithm != idAlgUnsigned && Name.matches prepare own.issuer own.subject

end Crypto.Pkix
