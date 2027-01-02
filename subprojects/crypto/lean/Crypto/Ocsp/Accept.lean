import Crypto.Cms.Signed
import Crypto.Ocsp.Message
import Crypto.Pkix.RevocationList

/-!
# What a response of OCSP is worth, and how one is made

A client's side: who may sign for a certificate (RFC 6960, 4.2.2.2), and whether a response counts as an answer for it at a time (3.2; RFC 9919, 5). And a responder's: what it says to a request with a list of revoked certificates (2.1 to 2.3, 4.4), by which algorithm it signs (4.4.7.2), and the signature. What RFC 9919, the profile
"for High-Volume Environments", asks besides is a rule here (`ClientRule.lightweight`).
-/

namespace Crypto.Ocsp

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Content

/-! ## Who may sign -/

/-- Whether a certificate is for signing responses: "id-kp-OCSPSigning in an extended key usage certificate extension included in the OCSP response signer's certificate" (RFC 6960, 4.2.2.2). -/
def isForSigning (own : Pkix.Certificate) : Bool := own.extKeyUsage.any (·.contains [1, 3, 6, 1, 5, 5, 7, 3, 9])

/-- How a client decides what it takes; whoever asks says what the text leaves open. -/
structure ClientRule extends Hindsight where
  prepare : Preparation := asciiOnly
  signatures : SignatureRule := {}
  recognizes : List Nat → Bool := fun _ => false
  /-- Keys that somebody has set up for the certificates of an issuer: "a local configuration of OCSP signing authority for the certificate in question" (RFC 6960, 4.2.2.2), by the certificate of who signs and that of the issuer. -/
  isTrusted : Pkix.Certificate → Pkix.Certificate → Bool := fun _ _ => false
  /-- How long ago a status may have been known to be correct at last: "[t]he time at which the status being indicated is known to be correct (thisUpdate) is sufficiently recent" (RFC 6960, 3.2), in seconds; and how long ago where the response doesn't say when there is a newer one. -/
  mostAge : Option Nat := none
  mostAgeWithoutNext : Option Nat := none
  /-- "Clients MAY allow configuration of a small tolerance period for acceptance of responses after nextUpdate to handle minor clock differences relative to responders and caches" (RFC 9919, 5), in seconds. -/
  tolerance : Nat := 0
  /-- "If the nextUpdate field is absent, the client MUST reject the response" (RFC 9919, 5). -/
  needsNextUpdate : Bool := false
  /-- Whether a response without a nonce counts although the request had one: "Clients that opt to include a nonce in the request SHOULD NOT reject a corresponding OCSPResponse solely on the basis of the nonexistent expected nonce but MUST fall back to validating the OCSPResponse based on time" (RFC 9919, 5), for a
  responder "may choose not to send the Nonce extension in the OCSP response even if the requester has sent the Nonce extension" (RFC 9654, 3.1). -/
  takesWithoutNonce : Bool := true
  /-- Which algorithms of signatures count: "the client can reject OCSP responses that do not meet its own criteria for acceptable cryptographic security no matter what mechanism is used to determine the signing algorithm of the response" (RFC 6960, 5.1.2). -/
  takesAlgorithm : SignatureAlgorithm → Bool := fun _ => true
  /-- Whether the certificate of a responder was revoked, where it doesn't have `id-pkix-ocsp-nocheck`: "it would be up to the OCSP client's local security policy to decide whether that certificate should be checked for revocation or not" (RFC 6960, 4.2.2.2.1). -/
  isRevoked : Pkix.Certificate → Bool := fun _ => false

/-- A client by RFC 9919: a response has to say when there is a newer one. -/
def ClientRule.lightweight : ClientRule := { needsNextUpdate := true }

/-- Whether a certificate is one by which its issuer lets somebody else sign for the certificates that the same key has signed: "Systems relying on OCSP responses MUST recognize a delegation certificate as being issued by the CA that issued the certificate in question only if the delegation certificate and the certificate
being checked for revocation were signed by the same key" (RFC 6960, 4.2.2.2). It has to hold at the time as every certificate does: its signature, its dates, and no critical extension that nobody knows. -/
def isDelegate (rule : ClientRule) (own issuer : Pkix.Certificate) (issuerKey : PublicKey) (now : Moment) : Result Unit := do
  if !own.issuer.matches rule.prepare issuer.subject then throw ⟨"RFC 6960, 4.2.2.2", "the responder's certificate is of another issuer"⟩
  if !isForSigning own then throw ⟨"RFC 6960, 4.2.2.2", "the responder's certificate isn't for signing responses"⟩
  let some algorithm := signatureAlgorithmOf own.outerAlgorithm | Cms.lacks "signature" own.outerAlgorithm.algorithm
  if !verifies rule.signatures issuerKey (← algorithm) own.signed own.signature then throw ⟨"RFC 6960, 4.2.2.2", "the issuer hasn't signed the responder's certificate"⟩
  if now < own.notBefore.2 || own.notAfter.2 < now then throw ⟨"RFC 5280, 6.1.3 a 2", "the responder's certificate doesn't hold at this time"⟩
  if let some fault := wrongExtensions? (fun id => rule.recognizes id || id = ocspNoCheck) own.all then throw fault
  let isUnchecked := own.all.any (·.id = ocspNoCheck)
  if let some one := own.all.find? (·.id = ocspNoCheck) then isNull one.value "RFC 6960, 4.2.2.2.1"
  if !isUnchecked && rule.isRevoked own then throw ⟨"RFC 6960, 4.2.2.2.1", "the responder's certificate was revoked"⟩

/-- The certificates that a responder's name or key can mean, and the key of each: that of the issuer itself, one that somebody has set up, and one that the issuer has made for it. "They MUST reject the response if the certificate required to validate the signature on the response does not meet at least one of the
following criteria" (RFC 6960, 4.2.2.2); each that doesn't is here with why. -/
def signerKeys (rule : ClientRule) (own : BasicResponse) (issuer : Pkix.Certificate) (issuerKey : PublicKey) (others : List Pkix.Certificate) (now : Moment) : List (Result PublicKey) :=
  let meant := (issuer :: (own.certificates.getD [] ++ others)).filter (own.responder.isOf · rule.prepare)
  meant.map fun one => do
    if one.encoded = issuer.encoded then return issuerKey
    let some key := publicKeyOf one.key | Cms.lacks "key" one.key.algorithm.algorithm
    let key := (← key).inherit issuerKey
    if rule.isTrusted one issuer then return key
    isDelegate rule one issuer issuerKey now
    return key

/-- The signature of a response, by whoever may sign for the issuer of a certificate. "Clients MUST validate the signature on the OCSPResponse" (RFC 9919, 3.2.2). -/
def checkSignature (rule : ClientRule) (own : BasicResponse) (issuer : Pkix.Certificate) (issuerKey : PublicKey) (others : List Pkix.Certificate) (now : Moment) : Result Unit := do
  let some algorithm := signatureAlgorithmOf own.algorithm | Cms.lacks "signature" own.algorithm.algorithm
  let algorithm ← algorithm
  if !rule.takesAlgorithm algorithm then throw ⟨"RFC 6960, 5.1.2", "the client doesn't take this algorithm"⟩
  let keys := signerKeys rule own issuer issuerKey others now
  if keys.isEmpty then throw ⟨"RFC 6960, 4.2.2.3", "nobody has the certificate of who has signed the response"⟩
  if (keys.filterMap (·.toOption)).any fun key => verifies rule.signatures key algorithm own.signed own.signature then return
  match keys.findSome? fun | .error why => some why | .ok _ => none with
  | some why => throw why
  | none => throw ⟨"RFC 6960, 3.2", "the key has signed something else"⟩

/-! ## Whether an answer counts -/

/-- What is wrong with an extension that is critical and that nobody knows: "Unrecognized extensions MUST be ignored (unless they have the critical flag set and are not understood)" (RFC 6960, 4.1.2). One that is known has to be what its type says, where it is critical, and NULL where that is asked (4.4.8). -/
def wrongExtensionsOf? (rule : ClientRule) (all : Option (List Extension)) : Option Fault := (all.getD []).findSome? fun one => match content? one with
  | none => if one.isCritical && !rule.recognizes one.id then some ⟨"RFC 6960, 4.1.2", s!"nobody knows the critical extension {".".intercalate (one.id.map toString)}"⟩ else none
  | some (.error why) => if one.isCritical then some why else none
  | some (.ok _) => none

/-- Whether an answer holds at a time: "Responses whose nextUpdate value is earlier than the local system time value SHOULD be considered unreliable. Responses whose thisUpdate time is later than the local system time SHOULD be considered unreliable" (RFC 6960, 4.2.2.1), and without `nextUpdate` its age counts. -/
def SingleResponse.isFresh (own : SingleResponse) (rule : ClientRule) (now : Moment) : Result Unit := do
  if now + rule.tolerance < own.thisUpdate then throw ⟨"RFC 6960, 4.2.2.1", "the answer is of a later time"⟩
  match own.nextUpdate with
  | some next =>
    if next < own.thisUpdate then throw ⟨"RFC 6960, 2.4", "the answer ends before it begins"⟩
    if next + rule.tolerance < now then throw ⟨"RFC 6960, 3.2", "there is a newer answer by now"⟩
  | none =>
    if rule.needsNextUpdate then throw ⟨"RFC 9919, 5", "the answer doesn't say when there is a newer one"⟩
    if rule.mostAgeWithoutNext.any fun most => own.thisUpdate + most < now then throw ⟨"RFC 6960, 3.2", "the answer is too old, and doesn't say when there is a newer one"⟩
  if rule.mostAge.any fun most => own.thisUpdate + most < now then throw ⟨"RFC 6960, 3.2", "the answer is too old"⟩

/-- The nonce of a message. -/
def nonceIn (all : Option (List Extension)) : Option ByteArray := (all.getD []).findSome? fun one => match content? one with
  | some (.ok (.nonce own)) => some own
  | _ => none

/-- "Clients that do not include a nonce in the request MUST ignore any nonce that may be present in the response" (RFC 9919, 5); otherwise it has to be the same one (RFC 9654, 2.1). -/
def checkNonce (rule : ClientRule) (asked : Option ByteArray) (own : BasicResponse) : Result Unit := match asked, nonceIn own.extensions with
  | none, _ => return
  | some asked, some answered => if asked = answered then return else throw ⟨"RFC 9654, 2.1", "the response has another nonce than the request"⟩
  | some _, none => if rule.takesWithoutNonce then return else throw ⟨"RFC 9654, 2.1", "the response has no nonce"⟩

/-- Which of two answers for one certificate counts: the one whose status was known last, and of two of the same time the one that says more against the certificate (`docs/open-points.md`). -/
def SingleResponse.counts (own other : SingleResponse) : Bool :=
  let weight : CertStatus → Nat
    | .revoked .. => 2
    | .unknown => 1
    | .good => 0
  own.thisUpdate > other.thisUpdate || own.thisUpdate = other.thisUpdate && weight own.status > weight other.status

/-- What a response says of a certificate at a time, by the six conditions of RFC 6960, 3.2: an answer is for this certificate (1), the signature is right (2), by somebody whom the response names (3) and who may sign for the certificate's issuer (4), and the answer is recent enough (5) and not out of date (6). Of several answers for
the certificate that hold, `counts` takes one. `others` are certificates that a responder's name can mean beside those of the response. -/
def BasicResponse.status (own : BasicResponse) (certificate issuer : Pkix.Certificate) (issuerKey : PublicKey) (now : Moment) (nonce : Option ByteArray := none) (others : List Pkix.Certificate := []) (rule : ClientRule := {}) : Result SingleResponse := do
  if let some fault := wrongExtensionsOf? rule own.extensions then throw fault
  if rule.takesLater && (own.producedAt ≤ now && !rule.takesEarlier || rule.madeBy.getD certificate.notAfter.2 < own.producedAt) then throw ⟨"RFC 5280, 6.1", "the response is from before the time in question, or from after the certificate's own"⟩
  -- A response of after the time in question is looked at as of when it was made.
  let at_ := if rule.takesLater then max now own.producedAt else now
  checkSignature rule own issuer issuerKey others at_
  checkNonce rule nonce own
  let mine ← own.responses.filterM (·.id.isOf certificate issuer)
  let checked := mine.map fun one => do
    if let some fault := wrongExtensionsOf? rule one.extensions then throw fault
    one.isFresh rule at_
    return one
  let newest := (checked.filterMap (·.toOption)).foldl (fun best (one : SingleResponse) => if best.any (!one.counts ·) then best else some one) none
  match newest, checked.findSome? fun | .error why => some why | .ok _ => none with
  | some one, _ => return one
  | none, some why => throw why
  | none, none => throw ⟨"RFC 6960, 3.2", "the response has no answer for this certificate"⟩

/-- What the answer means for a path: "The "unknown" state indicates that the responder doesn't know about the certificate being requested", which allows "the client to decide whether it wants to try another source of status information" (RFC 6960, 2.2). -/
def SingleResponse.forPath (own : SingleResponse) (rule : ClientRule := {}) : RevocationStatus := match own.status with
  | .good => .notRevoked
  | .revoked at_ reason =>
    let invalid := (own.extensions.getD []).findSome? fun one => match content? one with | some (.ok (.entry (.invalidityDate since))) => some since | _ => none
    if rule.counts (if rule.regardsInvalidity then invalid.elim at_ (min at_) else at_) reason then .revoked (reason.getD .unspecified) else .notRevoked
  | .unknown => .undetermined

/-- The answer for a certificate among responses that somebody has: of all that count and aren't "unknown" the one whose status was known last (`SingleResponse.counts`), wherever it stands, so that an older "good" doesn't hide a newer "revoked". -/
def answerFrom (responses : List BasicResponse) (now : Moment) (issuers : List Pkix.Certificate) (rule : ClientRule := {}) (issuer : ListIssuer) (certificate : Pkix.Certificate) : Option SingleResponse :=
  let found := responses.filterMap fun response => issuers.findSome? fun one =>
    if !one.subject.matches rule.prepare issuer.name then none
    else match response.status certificate one issuer.key now none issuers rule with
      | .ok one => if one.status = .unknown then none else some one
      | .error _ => none
  found.foldl (fun best one => if best.any (!one.counts ·) then best else some one) none

/-- The status of a certificate from responses, as path validation asks for it (`PathInputs.status`). -/
def statusFrom (responses : List BasicResponse) (now : Moment) (issuers : List Pkix.Certificate) (rule : ClientRule := {}) (issuer : ListIssuer) (certificate : Pkix.Certificate) : RevocationStatus :=
  (answerFrom responses now issuers rule issuer certificate).elim .undetermined (·.forPath rule)

/-- Two sources one after the other: "In the case where a client is checking the status of a certificate that contains both an AIA extension pointing to an OCSP responder and a CRLDP extension pointing to a CRL, the client SHOULD attempt to contact the OCSP responder first", and "MAY attempt to retrieve the CRL if no OCSPResponse is
received" (RFC 9919, 4.1). -/
def orElse (first : RevocationStatus) (second : Unit → RevocationStatus) : RevocationStatus := match first with
  | .undetermined => second ()
  | own => own

/-! ## What a client keeps -/

/-- An answer that a client has checked, with the certificate that it is for, and the time from which on there can be a newer one. -/
structure Kept where
  certificate : ByteArray
  answer : SingleResponse
  refresh : Moment

/-- "To minimize bandwidth usage, clients MUST locally cache authoritative OCSP responses (i.e., a response with a signature that has been successfully validated and that indicates an OCSPResponseStatus of "successful")" (RFC 9919, 7.1): what `status` has given, until `nextUpdate`. "[R]esponders MAY indicate when the client should fetch an
updated OCSP response by using the cache-control:max-age directive", which is `maxAge`, in seconds from now on. An answer without `nextUpdate` isn't kept. -/
def keep (all : List Kept) (certificate : Pkix.Certificate) (answer : SingleResponse) (now : Moment) (maxAge : Option Nat := none) : List Kept := match answer.nextUpdate with
  | none => all
  | some next => { certificate := certificate.encoded, answer, refresh := min next (match maxAge with | some seconds => now + seconds | none => next) } :: all.filter (·.certificate ≠ certificate.encoded)

/-- The answer that is kept for a certificate, and whether to ask again: "Clients SHOULD NOT rely on cached responses beyond the nextUpdate time" (RFC 9919, 8.5), and "SHOULD fetch the updated OCSP response on or after the max-age time" (7.1). -/
def kept (all : List Kept) (certificate : Pkix.Certificate) (now : Moment) : Option SingleResponse × Bool := match all.find? (·.certificate = certificate.encoded) with
  | none => (none, true)
  | some own => (if own.answer.nextUpdate.any (now ≤ ·) then some own.answer else none, own.refresh ≤ now)

/-! ## Asking -/

/-- Whether there is something to ask about a certificate: "an application MUST validate the signature on certificates in a chain before asking an OCSP client to check the status of the certificate. If the certificate signature is invalid or the application is not able to verify it, an OCSP check MUST NOT be requested. Clients SHOULD NOT make a
request to check the status of expired certificates" (RFC 9919, 4.2). -/
def mayAsk (certificate : Pkix.Certificate) (issuerKey : PublicKey) (now : Moment) (rule : SignatureRule := {}) : Bool :=
  now ≤ certificate.notAfter.2 && match signatureAlgorithmOf certificate.outerAlgorithm with
    | some (.ok algorithm) => verifies rule issuerKey algorithm certificate.signed certificate.signature
    | _ => false

/-- A request for some certificates, each with that of its issuer, "a minimum length of 32 octets for Nonce" where there is one (RFC 9654, 2.1). SHA-256 is the hash function that "OCSP clients that conform with this profile MUST use" (RFC 9919, 3.1.1). -/
def Request.make (certificates : List (Pkix.Certificate × Pkix.Certificate)) (hash : Rsa.DigestAlgorithm := .sha256) (nonce : Option ByteArray := none) : Result Request := do
  if certificates.isEmpty then throw ⟨"RFC 6960, 4.1.1", "the request asks for no certificate"⟩
  if nonce.any (·.size < 32) then throw ⟨"RFC 9654, 2.1", "the nonce has fewer than 32 octets"⟩
  let asked ← certificates.mapM fun (certificate, issuer) => do return ({ id := ← CertId.of hash certificate issuer } : Asked)
  let extensions ← nonce.mapM fun own => do return [({ id := idNonce, value := ← writeType "Nonce" (.octets own) } : Extension)]
  return { asked, extensions }

/-- What RFC 9919, 3.1 asks of a request: one certificate by SHA-256, no extensions of it, and of the request none but a nonce; no signature, and no name without one. -/
def Request.wrongForLightweight (own : Request) : List Fault :=
  let fault (is : Bool) (rule what : String) : List Fault := if is then [⟨rule, what⟩] else []
  fault (own.asked.length ≠ 1) "RFC 9919, 3.1.1" "the request asks for more than one certificate" ++
  fault (own.asked.any fun one => one.id.hashAlgorithm.algorithm ≠ Rsa.DigestAlgorithm.sha256.oid) "RFC 9919, 3.1.1" "a certificate isn't named by SHA-256" ++
  fault (own.asked.any (·.extensions.isSome)) "RFC 9919, 3.1.1" "a certificate has extensions of its own" ++
  fault ((own.extensions.getD []).any (·.id ≠ idNonce)) "RFC 9919, 3.1.1" "the request has another extension than a nonce" ++
  fault own.signature.isSome "RFC 9919, 3.1.2" "the request is signed" ++
  fault (own.requestor.isSome && own.signature.isNone) "RFC 9919, 3.1.2" "the request names who asks, and isn't signed"

/-- "If the request is signed, the requestor SHALL specify its name in the requestorName field", and "the requestor MAY include certificates that help the OCSP responder verify the requestor's signature" (RFC 6960, 4.1.2). -/
def Request.sign (own : Request) (requestor : GeneralName) (key : PrivateKey) (algorithm : AlgorithmIdentifier) (certificates : Option (List Pkix.Certificate) := none) (random : ByteArray := .empty) : Result Request := do
  let own := { own with requestor := some requestor }
  let some by_ := signatureAlgorithmToWrite algorithm | Cms.lacks "signature" algorithm.algorithm
  let some signature := Cms.signWith (← by_) key (← own.signedOctets) random | throw ⟨"RFC 6960, 4.1.2", "the key signs nothing with this algorithm"⟩
  return { own with signature := some { algorithm, signature := bitsOfOctets signature, certificates } }

/-- Whether a request is signed by a key, with the name of who asks. -/
def Request.isSignedBy (own : Request) (key : PublicKey) (rule : SignatureRule := {}) : Result Bool := do
  let some signature := own.signature | return false
  if own.requestor.isNone then throw ⟨"RFC 6960, 4.1.2", "the request is signed by nobody who has a name in it"⟩
  let some algorithm := signatureAlgorithmOf signature.algorithm | Cms.lacks "signature" signature.algorithm.algorithm
  return verifies rule key (← algorithm) (← own.signedOctets) signature.signature

/-! ## Answering -/

/-- What a responder knows: for which certificates it answers, what it signs with, and the lists of revoked certificates and the serial numbers that it goes by. -/
structure Responder where
  /-- The issuer whose certificates these are. -/
  issuer : Pkix.Certificate
  /-- Whose key signs: the issuer's own certificate or one that the issuer has made for the responder. -/
  signer : Pkix.Certificate
  key : PrivateKey
  /-- The algorithms that the key can sign with and that the responder holds for good enough, the one that it takes for itself first: "the responder MUST NOT generate a signature using a signing mechanism that is not considered acceptably secure" (RFC 6960, 5.1.1). -/
  algorithms : List AlgorithmIdentifier
  /-- "If an OCSP responder knows that a particular CA's private key has been compromised, it MAY return the "revoked" state for all certificates issued by that CA" (RFC 6960, 2.7): when that was. -/
  compromised : Option Moment := none
  /-- The certificates that were revoked, by their serial numbers, with when and why. -/
  revoked : List (Int × Moment × Option Reason) := []
  /-- The serial numbers of all certificates that the issuer has made, where the responder knows them. One that isn't among them was never issued: "The "revoked" state […] MAY also be returned if the associated CA has no record of ever having issued a certificate with the certificate serial number in the request" (RFC 6960, 2.2). -/
  issued : Option (List Int) := none
  /-- When the status was known to be correct, and when there is a newer one. "If nextUpdate is not set, the responder is indicating that newer revocation information is available all the time" (RFC 6960, 4.2.2.1). -/
  thisUpdate : Moment
  nextUpdate : Option Moment := none
  /-- The algorithm by which the issuer signs its lists, which is the second choice for the responder's own signature (RFC 6960, 4.4.7.2.1). -/
  listAlgorithm : Option AlgorithmIdentifier := none
  /-- Whether only signed requests get an answer: "The response "sigRequired" is returned in cases where the server requires that the client sign the request in order to construct a response" (RFC 6960, 2.3), with the key of each client. -/
  clients : Option (List PublicKey) := none
  /-- How long the responder keeps what it knows of a certificate behind its end, in seconds (RFC 6960, 4.4.4). -/
  retention : Option Nat := none
  /-- Whether the responder is one by RFC 9919: "When access to authoritative records for a particular certificate is not available, the responder MUST return an OCSPResponseStatus of "unauthorized"" (RFC 9919, 3.2.3), also for an expired certificate whose record it has removed, in place of a signed "unknown"; and `nextUpdate` "MUST be included"
  (3.2.4). -/
  isLightweight : Bool := false
  /-- Whether the certificate of who signs goes with the response, which "help the OCSP client verify the responder's signature" (RFC 6960, 4.2.1). -/
  includesSigner : Bool := true

/-- An extension of a response that has NULL: "This extension MUST NOT be marked critical" (RFC 6960, 4.4.8). -/
def extendedRevoke : Extension := { id := idExtendedRevoke, value := nullParameters }

/-- What is said of a certificate that was never issued: the response "MUST specify the revocation reason certificateHold (6)", "MUST specify the revocationTime January 1, 1970", and "MUST NOT include a CRL references extension (Section 4.4.2) or any CRL entry extensions" (RFC 6960, 2.2). -/
def nonIssued : CertStatus := .revoked 0 (some .certificateHold)

/-- The status of one certificate, and whether it was never issued: one of another issuer is "unknown", "usually because the request indicates an unrecognized issuer that is not served by this responder" (RFC 6960, 2.2). -/
def Responder.statusOf (own : Responder) (id : CertId) : Result (CertStatus × Bool) := do
  let hash ← Cms.messageDigestOf id.hashAlgorithm
  if id.nameHash ≠ hash.hash.digest (← nameOctets own.issuer.subject) || id.keyHash ≠ hash.hash.digest (keyOctets own.issuer) then return (.unknown, false)
  if let some (_, at_, reason) := own.revoked.find? (·.1 = id.serial) then return (.revoked at_ reason, false)
  if let some at_ := own.compromised then return (.revoked at_ (some .cACompromise), false)
  if own.issued.any (!·.contains id.serial) then return (nonIssued, true)
  return (.good, false)

/-- "Select an algorithm specified as a preferred signature algorithm in the client request"; then "the signature algorithm used to sign a certificate revocation list (CRL) issued by the certificate issuer"; then the one "used to sign the OCSPRequest"; then one "that has been advertised as being the default signature algorithm
for the signing service"; "a mandatory or recommended signature algorithm specified for the version of OCSP in use" is among those that a responder has (RFC 6960, 4.4.7.2.1): "A responder SHOULD always apply the lowest-numbered selection mechanism that results in the selection of a known and supported algorithm". -/
def Responder.algorithmFor (own : Responder) (request : Request) : Option AlgorithmIdentifier :=
  let preferred := (request.extensions.getD []).findSome? fun one => match content? one with
    | some (.ok (.preferred all)) => some (all.map (·.1))
    | _ => none
  let choices := preferred.getD [] ++ own.listAlgorithm.toList ++ (request.signature.map (·.algorithm)).toList ++ own.algorithms
  choices.findSome? fun one => own.algorithms.find? (·.algorithm = one.algorithm)

/-- A response over some answers, signed. "Newer responders that conform to this profile MUST use the byKey field to represent the ResponderID" (RFC 9919, 3.2.2). -/
def Responder.sign (own : Responder) (responses : List SingleResponse) (extensions : List Extension) (algorithm : AlgorithmIdentifier) (now : Moment) (random : ByteArray := .empty) (byName : Bool := false) : Result BasicResponse := do
  let responder : ResponderId := if byName then .name own.signer.subject else .key (Hash.sha1.digest (keyOctets own.signer))
  -- "The responder SHOULD NOT include responseExtensions" that it has none of (RFC 9919, 3.2.1).
  let extensions := if extensions.isEmpty then none else some extensions
  let signed ← writeType "ResponseData" (dataValue responder now responses extensions)
  let some by_ := signatureAlgorithmToWrite algorithm | Cms.lacks "signature" algorithm.algorithm
  let some signature := Cms.signWith (← by_) own.key signed random | throw ⟨"RFC 6960, 4.2.1", "the key signs nothing with this algorithm"⟩
  return { responder, producedAt := now, responses, extensions, algorithm, signature := bitsOfOctets signature, certificates := if own.includesSigner then some [own.signer] else none, signed }

/-- The answer to a request (RFC 6960, 2.1 to 2.3): an error, or a signed response with "a SingleResponse for each certificate in the request" (4.2.2.3), the nonce of the request, and `extendedRevoke` where a certificate was never issued (2.2).
- "Responders that implement the extension in this document MUST reject any OCSP request that has a Nonce with a length of either 0 octets or greater than 128 octets, with the malformedRequest OCSPResponseStatus", and so what "does not conform to the OCSP syntax" (RFC 9654, 2.1; RFC 6960, 2.3).
- A nonce of "at least 16 octets and up to and including 32 octets" comes back; a responder "MAY choose to respond without the Nonce extension" for others (RFC 9654, 2.1), and this one gives them back as well.
- "OCSP responders MUST handle unsigned OCSP requests that contain the requestorName field, as if the requestorName field were absent" (RFC 9919, 3.1.2). -/
def Responder.answer (own : Responder) (request : ByteArray) (now : Moment) (random : ByteArray := .empty) (rule : ClientRule := {}) : Response :=
  match Request.read request with
  | .error _ => .error .malformedRequest
  | .ok request =>
    let nonce := (request.extensions.getD []).find? (·.id = idNonce)
    if nonce.any fun one => (nonceOf one.value).toOption.isNone then .error .malformedRequest
    else if (wrongExtensionsOf? rule request.extensions).isSome || request.asked.any fun one => (wrongExtensionsOf? rule one.extensions).isSome then .error .malformedRequest
    -- "An OCSP client MAY wish to specify the kinds of response types it understands" (RFC 6960, 4.4.3): this responder has one.
    else if (request.extensions.getD []).any fun one => match content? one with | some (.ok (.acceptable types)) => !types.contains idBasic | _ => false then .error .unauthorized
    else match own.clients, request.signature with
      | some _, none => .error .sigRequired
      | some keys, some _ => if keys.any fun key => (request.isSignedBy key rule.signatures).toOption.getD false then answered request nonce else .error .unauthorized
      | none, _ => answered request nonce
where
  answered (request : Request) (nonce : Option Extension) : Response :=
    let made : Result BasicResponse := do
      let some algorithm := own.algorithmFor request | throw ⟨"RFC 6960, 4.4.7.2.1", "there is no algorithm to sign with"⟩
      let answers ← request.asked.mapM fun one => do
        let (status, isNonIssued) ← own.statusOf one.id
        let cutoff ← own.retention.toList.mapM fun (seconds : Nat) => do return ({ id := idArchiveCutoff, value := ← writeType "ArchiveCutoff" (timeValue (now - (seconds : Int))) } : Extension)
        return (({ id := one.id, status, thisUpdate := own.thisUpdate, nextUpdate := own.nextUpdate, extensions := if cutoff.isEmpty then none else some cutoff } : SingleResponse), isNonIssued)
      own.sign (answers.map (·.1)) (nonce.toList ++ if answers.any (·.2) then [extendedRevoke] else []) algorithm now random
    match made with
    | .error _ => .error .internalError
    | .ok answer =>
      if !own.isLightweight then .basic answer
      else if answer.responses.any (·.status = .unknown) then .error .unauthorized
      else if own.nextUpdate.isNone then .error .internalError
      else .basic answer

end Crypto.Ocsp
