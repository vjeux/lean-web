import Crypto.Cms.Algorithms
import Crypto.Cms.Message

/-!
# Messages of OCSP

What a program asks of a responder about certificates, and what comes back (RFC 6960, 4.1 and 4.2), with the extensions of both (4.4; the nonce as RFC 9654, 2.1 has it): each message read and written by DER with the module of RFC 9654, A.1, which
"replaces the module in Appendix B.1 of [RFC6960]" (RFC 9654, A). What a response is worth is in `Crypto.Ocsp.Accept`, and how the messages go over HTTP in `Crypto.Ocsp.Http`.
-/

namespace Crypto.Ocsp

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-- The module (RFC 9654, A.1) with those that it imports from. -/
def modules : Thunk Spec := .mk fun _ => specOf ["OCSP-2024-88", "PKIX1Explicit88", "PKIX1Implicit88"]

def readType (type : String) (own : ByteArray) (rules : Rules := .distinguished) : Result Val := do read? modules.get rules (← modules.get.type? "OCSP-2024-88" type) own
def writeType (type : String) (own : Val) : Result ByteArray := writeAs modules.get "OCSP-2024-88" type own

/-- `id-pkix-ocsp` with a number: 1 for the basic response (RFC 6960, 4.2.1), and 2 to 9 for extensions (4.4; 4.2.2.2.1 for 5). -/
def idOcsp (n : Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7, 48, 1, n]
@[inherit_doc idOcsp] def idBasic : List Nat := idOcsp 1
@[inherit_doc idOcsp] def idNonce : List Nat := idOcsp 2
@[inherit_doc idOcsp] def idCrl : List Nat := idOcsp 3
@[inherit_doc idOcsp] def idAcceptable : List Nat := idOcsp 4
@[inherit_doc idOcsp] def idArchiveCutoff : List Nat := idOcsp 6
@[inherit_doc idOcsp] def idServiceLocator : List Nat := idOcsp 7
@[inherit_doc idOcsp] def idPreferred : List Nat := idOcsp 8
@[inherit_doc idOcsp] def idExtendedRevoke : List Nat := idOcsp 9

/-! ## Values that several types share -/

/-- A moment as a GeneralizedTime: "times are YYYYMMDDHHMMSSZ", with the seconds "even where the number of seconds is zero", and "MUST NOT include fractional seconds" (RFC 9919, 3.2.4; RFC 5280, 4.1.2.5.2). -/
def timeValue (own : Moment) : Val := .string ((momentText own).toList.map Char.toNat)
where
  /-- The digits of a moment of the Gregorian calendar, from the days since March 1 of the year 0: every year ends then with the day that leap years have more. -/
  momentText (own : Moment) : String :=
    let days := own / 86400
    let second := (own % 86400).toNat
    let shifted := (days + 719468).toNat
    let (era, day) := (shifted / 146097, shifted % 146097)
    let year := (day - day / 1460 + day / 36524 - day / 146096) / 365
    let ofYear := day - (365 * year + year / 4 - year / 100)
    let month := (5 * ofYear + 2) / 153
    let digits (n count : Nat) : String := String.ofList (('0' :: '0' :: '0' :: '0' :: (toString n).toList).reverse.take count).reverse
    let (ofMonth, month) := (ofYear - (153 * month + 2) / 5 + 1, if month < 10 then month + 3 else month - 9)
    digits (year + 400 * era + if month ≤ 2 then 1 else 0) 4 ++ digits month 2 ++ digits ofMonth 2 ++ digits (second / 3600) 2 ++ digits (second / 60 % 60) 2 ++ digits (second % 60) 2 ++ "Z"

def extensionValue (own : Extension) : Val :=
  -- DER leaves out what is the default (X.690, 11.5).
  .components ([("extnID", .arcs own.id)] ++ (if own.isCritical then [("critical", .boolean true)] else []) ++ [("extnValue", .octets own.value)])

def extensionsPart (name : String) (own : Option (List Extension)) : List (String × Val) := (own.map fun all => (name, Val.list (all.map extensionValue))).toList

def generalNameValue : GeneralName → Val
  | .other type value => .choice "otherName" (.components [("type-id", .arcs type), ("value", .encoded value)])
  | .rfc822 own => .choice "rfc822Name" (.string (own.toList.map Char.toNat))
  | .dns own => .choice "dNSName" (.string (own.toList.map Char.toNat))
  | .x400 own => .choice "x400Address" own
  | .directory own => .choice "directoryName" (Cms.nameValue own)
  | .ediParty own => .choice "ediPartyName" own
  | .uri own => .choice "uniformResourceIdentifier" (.string (own.toList.map Char.toNat))
  | .ip own => .choice "iPAddress" (.octets own)
  | .registered own => .choice "registeredID" (.arcs own)

/-- A certificate as a value, from its octets. -/
def certificateValue (own : Pkix.Certificate) : Result Val := do read? modules.get .distinguished (← modules.get.type? "PKIX1Explicit88" "Certificate") own.encoded

/-- The certificates that help to check a signature. Each is read from the octets that it has here. -/
def certificatesOf (own : Val) : Result (Option (List Pkix.Certificate)) := Pkix.optional own "certs" (each fun one => do Pkix.Certificate.read (← writeAs modules.get "PKIX1Explicit88" "Certificate" one))

def certificatesPart (own : Option (List Pkix.Certificate)) : Result (List (String × Val)) := own.toList.mapM fun all => do return ("certs", Val.list (← all.mapM certificateValue))

/-! ## Which certificate -/

/-- CertID (RFC 6960, 4.1.1): "hashAlgorithm is the hash algorithm used to generate the issuerNameHash and issuerKeyHash values", "issuerNameHash is the hash of the issuer's distinguished name", "issuerKeyHash is the hash of the issuer's public key" and "serialNumber is the serial number of
the certificate for which status is being requested". -/
structure CertId where
  hashAlgorithm : AlgorithmIdentifier
  nameHash : ByteArray
  keyHash : ByteArray
  serial : Int
deriving DecidableEq

/-- A name as DER has it. -/
def nameOctets (own : Name) : Result ByteArray := writeAs modules.get "PKIX1Explicit88" "Name" (Cms.nameValue own)

/-- The octets of a public key without tag, length and the number of bits that are not used: "The hash shall be calculated over the value (excluding tag and length) of the subject public key field in the issuer's certificate" (RFC 6960, 4.1.1), which erratum 6165 makes more exact. -/
def keyOctets (own : Pkix.Certificate) : ByteArray := bytesOfBits own.key.key

/-- The identifier of a certificate by the one of its issuer: "The hash shall be calculated over the DER encoding of the issuer's name field in the certificate being checked" (RFC 6960, 4.1.1). -/
def CertId.of (hash : Rsa.DigestAlgorithm) (certificate issuer : Pkix.Certificate) : Result CertId := do
  return { hashAlgorithm := digestIdentifier hash, nameHash := hash.hash.digest (← nameOctets certificate.issuer), keyHash := hash.hash.digest (keyOctets issuer), serial := certificate.serial }

/-- Whether an identifier names a certificate, whichever hash function it has. One that isn't here is an error (spec 063 FR18). -/
def CertId.isOf (own : CertId) (certificate issuer : Pkix.Certificate) : Result Bool := do
  let other ← CertId.of (← Cms.messageDigestOf own.hashAlgorithm) certificate issuer
  return own.nameHash = other.nameHash && own.keyHash = other.keyHash && own.serial = other.serial

def certIdOf (own : Val) : Result CertId := do
  return { hashAlgorithm := ← algorithmOf (← part own "hashAlgorithm"), nameHash := ← octets (← part own "issuerNameHash"), keyHash := ← octets (← part own "issuerKeyHash"), serial := ← integer (← part own "serialNumber") }

def CertId.value (own : CertId) : Val := .components [("hashAlgorithm", algorithmValue own.hashAlgorithm), ("issuerNameHash", .octets own.nameHash), ("issuerKeyHash", .octets own.keyHash), ("serialNumber", .integer own.serial)]

/-! ## Requests -/

/-- "reqCert contains the identifier of a target certificate", and "singleRequestExtensions is OPTIONAL and includes extensions applicable to this single certificate status request" (RFC 6960, 4.1.1). -/
structure Asked where
  id : CertId
  extensions : Option (List Extension) := none

/-- "The requestor MAY choose to sign the OCSP request" (RFC 6960, 4.1.2): the algorithm with the signature, "and, optionally, certificates the server needs to verify the signed response" (4.1.1; the signed request, as erratum 5730 has it). -/
structure Signature where
  algorithm : AlgorithmIdentifier
  signature : List Bool
  certificates : Option (List Pkix.Certificate) := none

/-- OCSPRequest (RFC 6960, 4.1.1), of version 1: "requestorName is OPTIONAL and indicates the name of the OCSP requestor", and "requestList contains one or more single certificate status requests". -/
structure Request where
  requestor : Option GeneralName := none
  asked : List Asked
  extensions : Option (List Extension) := none
  signature : Option Signature := none

def signatureOf (own : Val) : Result Signature := do
  return { algorithm := ← algorithmOf (← part own "signatureAlgorithm"), signature := ← bits (← part own "signature"), certificates := ← certificatesOf own }

def Signature.value (own : Signature) : Result Val := do
  return .components ([("signatureAlgorithm", algorithmValue own.algorithm), ("signature", .bits own.signature)] ++ (← certificatesPart own.certificates))

/-- "[V]ersion indicates the version of the protocol, which for this document is v1(0)" (RFC 6960, 4.1.1; 4.2.2.3 for responses). -/
def checkVersion (own : Val) (rule : String) : Result Unit := do
  if (← natural (← part own "version")) ≠ 0 then throw ⟨rule, "the message has another version than 1"⟩

def Request.read (own : ByteArray) : Result Request := do
  let whole ← readType "OCSPRequest" own
  let inside ← part whole "tbsRequest"
  checkVersion inside "RFC 6960, 4.1.1"
  let asked ← each (fun one => do return ({ id := ← certIdOf (← part one "reqCert"), extensions := ← optional one "singleRequestExtensions" (each extensionOf) } : Asked)) (← part inside "requestList")
  if asked.isEmpty then throw ⟨"RFC 6960, 4.1.1", "the request asks for no certificate"⟩
  return { requestor := ← optional inside "requestorName" generalNameOf, asked, extensions := ← optional inside "requestExtensions" (each extensionOf), signature := ← optional whole "optionalSignature" signatureOf }

/-- `tbsRequest`, over which the signature is: "the signature is computed over the tbsRequest structure" (RFC 6960, 4.1.2). -/
def Request.inside (own : Request) : Val :=
  .components ((own.requestor.map fun own => ("requestorName", generalNameValue own)).toList ++ [("requestList", .list (own.asked.map fun one => .components ([("reqCert", one.id.value)] ++ extensionsPart "singleRequestExtensions" one.extensions)))] ++
    extensionsPart "requestExtensions" own.extensions)

def Request.write (own : Request) : Result ByteArray := do writeType "OCSPRequest" (.components ([("tbsRequest", own.inside)] ++ (← own.signature.toList.mapM fun own => do return ("optionalSignature", ← own.value))))

/-- What is signed of a request. -/
def Request.signedOctets (own : Request) : Result ByteArray := writeType "TBSRequest" own.inside

/-! ## Responses -/

/-- OCSPResponseStatus (RFC 6960, 4.2.1): "Response has valid confirmations", "Illegal confirmation request", "Internal error in issuer", "Try again later", "Must sign the request" and "Request unauthorized". -/
inductive ResponseStatus where
  | successful | malformedRequest | internalError | tryLater | sigRequired | unauthorized
deriving DecidableEq, Repr

def ResponseStatus.names : List (String × ResponseStatus) :=
  [("successful", .successful), ("malformedRequest", .malformedRequest), ("internalError", .internalError), ("tryLater", .tryLater), ("sigRequired", .sigRequired), ("unauthorized", .unauthorized)]

/-- What a responder says of a certificate (RFC 6960, 2.2): "good", "revoked" with the time and "optionally, the reason why it was revoked" (4.2.2.3), or "unknown", which "indicates that the responder doesn't know about the certificate being requested". -/
inductive CertStatus where
  | good
  | revoked (at_ : Moment) (reason : Option Reason)
  | unknown
deriving DecidableEq

/-- "The response for each of the certificates in a request consists of" the identifier of the certificate, its status, "the validity interval of the response" and optional extensions (RFC 6960, 4.2.2.3). "thisUpdate" is "[t]he most recent time at which the status being indicated is known by the responder
to have been correct", and "nextUpdate" "[t]he time at or before which newer information will be available about the status of the certificate" (2.4). -/
structure SingleResponse where
  id : CertId
  status : CertStatus
  thisUpdate : Moment
  nextUpdate : Option Moment := none
  extensions : Option (List Extension) := none

/-- "[E]ither the name of the responder or a hash of the responder's public key as the ResponderID" (RFC 6960, 4.2.2.3), SHA-1's (4.2.1). -/
inductive ResponderId where
  | name (own : Name)
  | key (hash : ByteArray)
deriving DecidableEq

/-- "The purpose of the ResponderID information is to allow clients to find the certificate used to sign a signed OCSP response. Therefore, the information MUST correspond to the certificate that was used to sign the response" (RFC 6960, 4.2.2.3). -/
def ResponderId.isOf (own : ResponderId) (certificate : Pkix.Certificate) (prepare : Preparation := asciiOnly) : Bool := match own with
  | .name own => own.matches prepare certificate.subject
  | .key hash => hash = Hash.sha1.digest (keyOctets certificate)

/-- BasicOCSPResponse (RFC 6960, 4.2.1), with the octets of its `tbsResponseData`. "producedAt" is "[t]he time at which the OCSP responder signed this response" (2.4). -/
structure BasicResponse where
  responder : ResponderId
  producedAt : Moment
  responses : List SingleResponse
  extensions : Option (List Extension) := none
  algorithm : AlgorithmIdentifier
  signature : List Bool
  certificates : Option (List Pkix.Certificate) := none
  signed : ByteArray

/-- OCSPResponse: "If the value of responseStatus is one of the error conditions, the responseBytes field is not set" (RFC 6960, 4.2.1). "For a basic OCSP responder, responseType will be id-pkix-ocsp-basic"; another type stands here with its octets. -/
inductive Response where
  | error (status : ResponseStatus)
  | basic (own : BasicResponse)
  | other (type : List Nat) (own : ByteArray)

def reasonOf : Val → Result Reason
  | .enumerated name => match Reason.names.lookup name with
    | some own => return own
    | none => wrongShape "a reason"
  | _ => wrongShape "a reason"

def statusOf : Val → Result CertStatus
  | .choice "good" _ => return .good
  | .choice "revoked" own => do return .revoked (← timeOf false (← part own "revocationTime")) (← optional own "revocationReason" reasonOf)
  | .choice "unknown" _ => return .unknown
  | _ => wrongShape "a status"

def CertStatus.value : CertStatus → Val
  | .good => .choice "good" .null
  | .revoked at_ reason => .choice "revoked" (.components ([("revocationTime", timeValue at_)] ++ (reason.bind fun own => (Reason.names.find? (·.2 = own)).map fun (name, _) => ("revocationReason", Val.enumerated name)).toList))
  | .unknown => .choice "unknown" .null

def singleOf (own : Val) : Result SingleResponse := do
  return { id := ← certIdOf (← part own "certID"), status := ← statusOf (← part own "certStatus"), thisUpdate := ← timeOf false (← part own "thisUpdate"), nextUpdate := ← optional own "nextUpdate" (timeOf false ·), extensions := ← optional own "singleExtensions" (each extensionOf) }

def SingleResponse.value (own : SingleResponse) : Val :=
  .components ([("certID", own.id.value), ("certStatus", own.status.value), ("thisUpdate", timeValue own.thisUpdate)] ++ (own.nextUpdate.map fun own => ("nextUpdate", timeValue own)).toList ++ extensionsPart "singleExtensions" own.extensions)

def responderOf : Val → Result ResponderId
  | .choice "byName" own => .name <$> nameOf own
  | .choice "byKey" own => .key <$> octets own
  | _ => wrongShape "a responder"

/-- "The value for response SHALL be the DER encoding of BasicOCSPResponse" (RFC 6960, 4.2.1). A program that takes other encodings of X.690, too, says so by `rules`. -/
def BasicResponse.read (own : ByteArray) (rules : Rules := .distinguished) : Result BasicResponse := do
  let whole ← readType "BasicOCSPResponse" own rules
  let inside ← part whole "tbsResponseData"
  checkVersion inside "RFC 6960, 4.2.2.3"
  let some signed := firstInside own | wrongShape "a response"
  return {
    responder := ← responderOf (← part inside "responderID"), producedAt := ← timeOf false (← part inside "producedAt"), responses := ← each singleOf (← part inside "responses"), extensions := ← optional inside "responseExtensions" (each extensionOf)
    algorithm := ← algorithmOf (← part whole "signatureAlgorithm"), signature := ← bits (← part whole "signature"), certificates := ← certificatesOf whole, signed }

@[inherit_doc BasicResponse.read] def Response.read (own : ByteArray) (rules : Rules := .distinguished) : Result Response := do
  let whole ← readType "OCSPResponse" own rules
  let .enumerated name ← part whole "responseStatus" | wrongShape "a status"
  let some status := ResponseStatus.names.lookup name | wrongShape "a status"
  let inside ← optional whole "responseBytes" fun own => do return (← arcs (← part own "responseType"), ← octets (← part own "response"))
  match status, inside with
  | .successful, some (type, own) => if type = idBasic then .basic <$> BasicResponse.read own rules else return .other type own
  | .successful, none => throw ⟨"RFC 6960, 4.2.1", "the response has no answer"⟩
  | wrong, none => return .error wrong
  | _, some _ => throw ⟨"RFC 6960, 4.2.1", "an error comes with an answer"⟩

/-- ResponseData as a value, over whose octets the signature is: "The value for signature SHALL be computed on the hash of the DER encoding of ResponseData" (RFC 6960, 4.2.1). -/
def dataValue (responder : ResponderId) (producedAt : Moment) (responses : List SingleResponse) (extensions : Option (List Extension)) : Val :=
  let who : Val := match responder with
    | .name own => .choice "byName" (Cms.nameValue own)
    | .key hash => .choice "byKey" (.octets hash)
  .components ([("responderID", who), ("producedAt", timeValue producedAt), ("responses", .list (responses.map SingleResponse.value))] ++ extensionsPart "responseExtensions" extensions)

def writeResponse (status : ResponseStatus) (inside : Option (List Nat × ByteArray)) : Result ByteArray := do
  let some (name, _) := ResponseStatus.names.find? (·.2 = status) | wrongShape "a status"
  writeType "OCSPResponse" (.components ([("responseStatus", .enumerated name)] ++ (inside.map fun (type, own) => ("responseBytes", Val.components [("responseType", .arcs type), ("response", .octets own)])).toList))

def Response.write : Response → Result ByteArray
  | .error status => writeResponse status none
  | .other type own => writeResponse .successful (some (type, own))
  | .basic own => do
    let inside ← writeType "BasicOCSPResponse" (.components ([("tbsResponseData", dataValue own.responder own.producedAt own.responses own.extensions), ("signatureAlgorithm", algorithmValue own.algorithm), ("signature", .bits own.signature)] ++ (← certificatesPart own.certificates)))
    writeResponse .successful (some (idBasic, inside))

/-! ## Extensions -/

/-- What the extensions of OCSP say (RFC 6960, 4.4). -/
inductive Content where
  /-- "The nonce cryptographically binds a request and a response to prevent replay attacks" (RFC 9654, 2.1). -/
  | nonce (own : ByteArray)
  /-- "[T]he CRL on which a revoked or onHold certificate is found", by "the URL at which the CRL is available", its number or "the time at which the relevant CRL was created" (RFC 6960, 4.4.2). -/
  | crl (url : Option String) (number : Option Int) (time : Option Moment)
  /-- "The OIDs included in AcceptableResponses are the OIDs of the various response types this client can accept" (RFC 6960, 4.4.3). -/
  | acceptable (types : List (List Nat))
  /-- "The date obtained by subtracting this retention interval value from the producedAt time in a response is defined as the certificate's "archive cutoff" date" (RFC 6960, 4.4.4). -/
  | archiveCutoff (own : Moment)
  /-- "Values for these fields are obtained from the corresponding fields in the subject certificate" (RFC 6960, 4.4.6): its issuer, and where its responder is. -/
  | serviceLocator (issuer : Name) (locator : Option (List AccessDescription))
  /-- "[T]he client MUST specify the algorithms in the order of preference, from the most preferred to the least preferred" (RFC 6960, 4.4.7.1), each with the algorithm of the responder's key, where it says one. -/
  | preferred (own : List (AlgorithmIdentifier × Option AlgorithmIdentifier))
  /-- "This extension indicates that the responder supports the extended definition of the "revoked" status to also include non-issued certificates" (RFC 6960, 4.4.8). -/
  | extendedRevoke
  /-- "All the extensions specified as CRL entry extensions -- in Section 5.3 of [RFC5280] -- are also supported as singleExtensions" (RFC 6960, 4.4.5), and nobody here reads other ones. -/
  | entry (own : Pkix.Content)

/-- The length of a nonce: "the length of the Nonce MUST be at least 1 octet and can be up to 128 octets" (RFC 9654, 2.1). Its type is an OCTET STRING inside of the one that every extension has. Its size is asked here, for an encoding says nothing of it (X.690, 8.1.1.4). -/
def nonceOf (own : ByteArray) : Result ByteArray := do
  let own ← octets (← readType "Nonce" own)
  if 1 ≤ own.size ∧ own.size ≤ 128 then return own else throw ⟨"RFC 9654, 2.1", "the nonce has no octet, or more than 128"⟩

/-- "The value of the extension SHALL be NULL" (RFC 6960, 4.4.8, and 4.2.2.2.1 for `id-pkix-ocsp-nocheck`). -/
def isNull (own : ByteArray) (rule : String) : Result Unit := if own = nullParameters then return else throw ⟨rule, "the extension has to have NULL"⟩

/-- ServiceLocator, whose `locator` is "AuthorityInfoAccessSyntax OPTIONAL" (RFC 6960, 4.4.6); the module doesn't say that it can be left out. -/
def locatorOf (own : ByteArray) : Result Content := do
  let .constructed tag _ parts ← Ber.read .distinguished own.toList | wrongShape "a service locator"
  let octets (part : Tlv) : ByteArray := ⟨part.write.toArray⟩
  if tag ≠ ⟨.universal, 16⟩ then wrongShape "a service locator"
  match parts with
  | [issuer] => return .serviceLocator (← nameOf (← readAs "Name" (octets issuer))) none
  | [issuer, locator] => return .serviceLocator (← nameOf (← readAs "Name" (octets issuer))) (some (← each accessOf (← readAs "AuthorityInfoAccessSyntax" (octets locator))))
  | _ => wrongShape "a service locator"

/-- What an extension says: `none` for one that nobody here knows. -/
def content? (own : Extension) : Option (Result Content) :=
  let read {α : Type} (type : String) (make : Val → Result α) : Result α := readType type own.value >>= make
  let text (own : Val) : Result String := match own with
    | .string codes => return String.ofList (codes.map Char.ofNat)
    | _ => wrongShape "a string"
  if own.id = idNonce then some (.nonce <$> nonceOf own.value)
  else if own.id = idCrl then some (read "CrlID" fun own => do return .crl (← optional own "crlUrl" text) (← optional own "crlNum" integer) (← optional own "crlTime" (timeOf false ·)))
  else if own.id = idAcceptable then some (read "AcceptableResponses" fun own => .acceptable <$> each arcs own)
  else if own.id = idArchiveCutoff then some (read "ArchiveCutoff" fun own => .archiveCutoff <$> timeOf false own)
  else if own.id = idServiceLocator then some (locatorOf own.value)
  else if own.id = idPreferred then some (read "PreferredSignatureAlgorithms" fun own => .preferred <$> each (fun one => do return (← algorithmOf (← part one "sigIdentifier"), ← optional one "certIdentifier" algorithmOf)) own)
  else if own.id = idExtendedRevoke then some ((isNull own.value "RFC 6960, 4.4.8").map fun _ => .extendedRevoke)
  else if processedInEntries.contains own.id then own.content?.map (·.map .entry)
  else none

end Crypto.Ocsp
