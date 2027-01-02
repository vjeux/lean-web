import Crypto.Cms.RevocationInformation
import Crypto.Tsp.Message

/-!
# What a time stamp is worth, and who gives one

What whoever asked for a stamp checks (RFC 3161, 2.2), whom it is from (2.3, with RFC 5816), whether that one's certificate was good (4, items 1 and 2), and what stamps on a signature say of its time (A and B); and a Time Stamping Authority, which answers by the requirements of 2.1. The source of time, the serial numbers and the key are its arguments.
-/

namespace Crypto.Tsp

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute attributeOf Content
open Crypto.Cms (SignedData SignerInfo Message signingCertificates signerIn signingCertificateAttribute)

/-! ## Whom a token is from -/

/-- `id-kp-timeStamping`, which "identifies the KeyPurposeID having value id-kp-timeStamping" (RFC 3161, 2.3). [RFC 3161: 2.3/4] -/
def idKpTimeStamping : List Nat := [1, 3, 6, 1, 5, 5, 7, 3, 8]

/-- Whether a certificate is one of an authority: "The corresponding certificate MUST contain only one instance of the extended key usage field extension […] with KeyPurposeID having value: id-kp-timeStamping. This extension MUST be critical" (RFC 3161, 2.3), for the key is "reserved specifically for that purpose". -/
def isForStamping (own : Pkix.Certificate) : Result Unit := do
  -- [RFC 3161: 2.1/11]
  if own.extKeyUsage ≠ some [idKpTimeStamping] then throw ⟨"RFC 3161, 2.3", "the certificate isn't for time stamps alone"⟩
  if !own.all.any fun one => one.id = [2, 5, 29, 37] && one.isCritical then throw ⟨"RFC 3161, 2.3", "what the certificate is for isn't critical"⟩

/-- The signer of a token and its certificate, where the signature is right. "The time-stamp token MUST NOT contain any signatures other than the signature of the TSA. The certificate identifier (either ESSCertID [ESS] or ESSCertIDv2 [ESSV2]) of the TSA certificate MUST be included as a signerInfo attribute inside a SigningCertificate attribute" (RFC 5816, 2.2.1), and
"[t]he requester SHALL verify that the TimeStampToken contains the correct certificate identifier of the TSA" (RFC 3161, 2.2). `others` are certificates beside those of the token. If "the tsa field" is there, "it MUST correspond to one of the subject names included in the certificate that is to be used to verify the token" (RFC 5816, 2.2.2). -/
def Token.signer (own : Token) (others : List Pkix.Certificate := []) (rule : SignatureRule := {}) (prepare : Preparation := asciiOnly) : Result Pkix.Certificate := do
  let [signer] := own.signed.signers | throw ⟨"RFC 5816, 2.2.1", "a token has one signature, that of its authority"⟩
  -- [RFC 3161: 2.4.2/39]
  if (← signingCertificates signer).isEmpty then throw ⟨"RFC 5816, 2.2.1", "the token doesn't say by which certificate it is signed"⟩
  let all := (← own.signed.material.x509) ++ others
  -- [RFC 3161: 2.2/5; 2.4.2/87; RFC 5816: 2.2.2/9]
  let certificate ← signerIn signer all prepare
  isForStamping certificate
  signer.verify (some own.signed.content.type) own.content (← Cms.keyOf certificate all prepare) rule
  if let some name := own.info.authority then
    let names := .directory certificate.subject :: certificate.subjectAltName.getD []
    if !names.any (name.matches prepare) then throw ⟨"RFC 5816, 2.2.2", "the token names another authority than its certificate"⟩
  return certificate

/-! ## What a client checks -/

structure ClientRule where
  prepare : Preparation := asciiOnly
  signatures : SignatureRule := {}
  /-- Policies under which a stamp counts, for "the client application SHOULD check the policy field to determine whether or not the policy under which the token was issued is acceptable for the application" (RFC 3161, 2.2), or any. -/
  policies : Option (List (List Nat)) := none
  /-- How far the time may be from the client's own, in seconds, if it has a clock: "verifying either the time included in the response against a local trusted time reference, if one is available, or the value of the nonce" (RFC 3161, 2.2). -/
  clock : Option (Moment × Nat) := none
  /-- Extensions that the client knows. Nobody has to "understand the semantics of any extension" (RFC 3161, 2.4.2), and one that is critical and unknown is refused, as in a certificate (RFC 5280, 4.2). -/
  recognizes : List Nat → Bool := fun _ => false

/-- What is wrong with a token by itself: "Conforming time-stamping requesters MUST be able to recognize version 1 time-stamp tokens with all the optional fields present" (RFC 3161, 2.4.2). -/
def Token.wrong? (own : Token) (rule : ClientRule := {}) : Option Fault :=
  if own.info.version ≠ 1 then some ⟨"RFC 3161, 2.4.2", "the token is of another version"⟩
  else if let some one := (own.info.extensions.getD []).find? fun one => one.isCritical && !rule.recognizes one.id then some ⟨"RFC 5280, 4.2", s!"nobody knows the critical extension {".".intercalate (one.id.map toString)}"⟩
  else if rule.policies.any fun all => !all.contains own.info.policy then some ⟨"RFC 3161, 2.2", "the stamp is of a policy that doesn't count here"⟩
  else none

/-- Whether a token is a stamp of some data: "it SHALL verify that what was time-stamped corresponds to what was requested to be time-stamped" (RFC 3161, 2.2), by the hash function that the token names. -/
def Token.covers (own : Token) (data : ByteArray) : Result Unit := do
  let hash ← own.info.imprint.hash
  if hash.hash.digest data ≠ own.info.imprint.digest then throw ⟨"RFC 3161, 2.2", "the stamp is of other data"⟩

/-- What the answer to a request gives (RFC 3161, 2.2): "the requesting entity SHALL verify the status error returned in the response and if no error is present it SHALL verify the various fields contained in the TimeStampToken and the validity of the digital signature of the TimeStampToken". The imprint and the policy are those of the request; "the same nonce value MUST be
included in the response, otherwise the response shall be rejected", and where the certificate was asked for, it "MUST be provided", and otherwise "the certificates field from the SignedData structure MUST not be present in the response" (2.4.1). "If any of the verifications above fails, the TimeStampToken SHALL be rejected." The token comes back with its signer's certificate, which is
still to be judged (`Token.time?`). -/
def Response.accept (own : Response) (request : Request) (others : List Pkix.Certificate := []) (rule : ClientRule := {}) : Result (Token × Pkix.Certificate) := do
  let some token := own.token | throw ⟨"RFC 3161, 2.4.2", s!"there is no stamp: {" ".intercalate (own.failures.map fun one => (reprStr one).splitOn "." |>.getLast!)}"⟩
  let token ← Token.read token
  if let some fault := token.wrong? rule then throw fault
  -- [RFC 3161: 2.2/5; 2.4.2/41; C/39]
  if !token.info.imprint.same request.imprint then throw ⟨"RFC 3161, 2.2", "the stamp is of other data"⟩
  let _ ← token.info.imprint.hash
  -- [RFC 3161: 2.4.2/49]
  if request.policy.any (· ≠ token.info.policy) then throw ⟨"RFC 3161, 2.4.2", "the stamp is of another policy than the one that was asked for"⟩
  -- [RFC 3161: 2.4.1/15; 2.4.2/43, 83, 84; 4/33; C/41]
  if request.nonce.isSome && token.info.nonce ≠ request.nonce then throw ⟨"RFC 3161, 2.4.1", "the answer has another nonce than the request"⟩
  if let some (now, most) := rule.clock then
    if (token.info.time.second - now).natAbs > most then throw ⟨"RFC 3161, 2.2", "the stamp is of another time than now"⟩
  let has := token.signed.material.certificates.isSome
  if request.wantsCertificate && !has then throw ⟨"RFC 3161, 2.4.1", "the certificate that was asked for isn't there"⟩
  if !request.wantsCertificate && has then throw ⟨"RFC 3161, 2.4.1", "the token has certificates that nobody asked for"⟩
  -- [RFC 3161: B/12]
  let certificate ← token.signer others rule.signatures rule.prepare
  -- "[T]he TSA's public key certificate that is referenced by the ESSCertID identifier inside a SigningCertificate attribute in the response MUST be provided by the TSA in the certificates field" (2.4.1).
  -- [RFC 3161: 2.4.1/18, 19; RFC 5816: 2.1/6]
  if request.wantsCertificate && !(← token.signed.material.x509).any (·.encoded = certificate.encoded) then throw ⟨"RFC 3161, 2.4.1", "the token has other certificates than the one that was asked for"⟩
  return (token, certificate)

/-! ## What time a stamp proves -/

/-- When the certificate of an authority has to be good for a stamp of a time to count at `at_`, and how it counts that it was revoked (RFC 3161, 4). Revoked for `unspecified`, `affiliationChanged`, `superseded` or `cessationOfOperation`, "tokens generated before the revocation time will remain valid"; "[w]hen the reasonCode extension […] is not present in the CRL entry extensions,
then all the tokens that have been signed with the corresponding key SHALL be considered as invalid" (item 1); and after `keyCompromise` "[a]ny token signed by the TSA using that private key cannot be trusted anymore" (item 2), nor one below a CA whose key is compromised. What comes after `at_` doesn't count. -/
def whenFor (stamp : Moment) (at_ : When) : When :=
  { at_ with counts := fun since reason => at_.counts since reason && match reason with
      -- [RFC 3161: 4/13]
      | none | some .keyCompromise | some .cACompromise => true
      | some _ => since ≤ stamp }

/-- The time of a token that is a stamp of whatever somebody has held it against, if it proves it: it is signed by an authority, and that one's certificate is good at `at_`, which is now, or the time of a later stamp that covers this one: "any token signed by the TSA SHOULD be time-stamped again" before the key gets weak (RFC 3161, 4, item 3). -/
def Token.provenTime (own : Token) (evidence : Evidence) (at_ : When) (rule : ClientRule := {}) : Result Moment := do
  if let some fault := own.wrong? rule then throw fault
  let evidence := evidence.withMaterial own.signed.material
  let certificate ← own.signer evidence.certificates rule.signatures rule.prepare
  if at_.time < own.info.time.second then throw ⟨"RFC 3161, 2.2", "the stamp is of a later time"⟩
  let named ← own.signed.signers.flatMapM signingCertificates
  let _ ← evidence.path (whenFor own.info.time.second at_) certificate { purpose := some idKpTimeStamping, needsPurpose := true, takesAnyPurpose := false, lacks? := Cms.missingIn named evidence.certificates evidence.attributeCertificates rule.prepare } (Cms.policiesOf named)
  return own.info.time.second

/-- The time that a token proves for some data, if it does: the token covers them, and it is worth something (`provenTime`). -/
def Token.time (own : Token) (data : ByteArray) (evidence : Evidence) (at_ : When) (rule : ClientRule := {}) : Result Moment := do
  own.covers data
  -- [RFC 3161: 2.2/9]
  own.provenTime evidence at_ rule

/-- The stamps on a signature, in its unsigned attributes `id-aa-timeStampToken`, each of which has one TimeStampToken: "A sensible place to store a time-stamp is in a [CMS] structure as an unsigned attribute" (RFC 3161, A). A signature can have several. [EN 319 122-1: 5.3/6] -/
def stampsOn (own : SignerInfo) : List (Result Token) :=
  -- [RFC 3161: A/7]
  ((own.unsignedAttributes.getD []).filter (·.type = idTimeStampToken)).flatMap fun one => one.values.map Token.read

/-- The earliest time that the stamps on a signature prove for it: "The value of messageImprint field within TimeStampToken shall be a hash of the value of signature field within SignerInfo for the signedData being time-stamped" (RFC 3161, A). None where none of them counts. [EN 319 122-1: 5.3/3, 11] -/
def provenTime? (own : SignerInfo) (evidence : Evidence) (at_ : When) (rule : ClientRule := {}) : Option Moment :=
  -- [RFC 3161: B/10]
  let times := (stampsOn own).filterMap fun one => (one >>= fun token => token.time own.signature evidence at_ rule).toOption
  times.foldl (fun best one => some (best.elim one (min one))) none

/-- A signature that counts: by whom, when that is known to have been, and by which certificates. -/
structure Valid where
  certificate : Pkix.Certificate
  /-- The time at which the certificate had to be good, and whether a stamp proves it, or it is the present. -/
  time : Moment
  isStamped : Bool
  path : List Pkix.Certificate

/-- Whether a signature of CMS counts at a time of its own, by the technique of RFC 3161, B: its stamps are verified and apply to it (steps B 1 and 2), its signer's certificate is found (3), by the attributes that name it if there are any, the signature is right by that one's key, and the certificate held at the time of the stamp and wasn't revoked by then (4 to 6): "If all these conditions are
successful, then the digital signature shall be declared as valid." Without a stamp that counts the time is `at_`. A stamp counts that proves an earlier time than `at_`, which is itself one that is proven where something later has been stamped. `type` is the content's. -/
def validate (own : SignerInfo) (type : Option (List Nat)) (content : ByteArray) (evidence : Evidence) (at_ : When) (rule : ClientRule := {}) (path : PathRule := {}) : Result Valid := do
  -- [RFC 5035: 2/12, 21; RFC 3161: B/16]
  let certificate ← signerIn own evidence.certificates rule.prepare
  -- [RFC 5035: 2/12, 18, 21]
  own.verify type content (← Cms.keyOf certificate evidence.certificates rule.prepare) rule.signatures
  let named ← signingCertificates own
  let path := { path with lacks? := fun all => (path.lacks? all).orElse fun _ => Cms.missingIn named evidence.certificates evidence.attributeCertificates rule.prepare false all }
  -- [RFC 3161: B/14, 15]
  let proven := provenTime? own evidence at_ rule
  -- [RFC 3161: B/2, 15, 17 to 19]
  let path ← evidence.path (proven.elim at_ fun time => { When.stamped time with regardsInvalidity := at_.regardsInvalidity }) certificate path (Cms.policiesOf named)
  return { certificate, time := proven.getD at_.time, isStamped := proven.isSome, path }

/-- A signature with one more stamp on it. -/
def stamped (own : SignerInfo) (token : ByteArray) : SignerInfo :=
  -- [RFC 3161: B/11]
  { own with unsignedAttributes := some (own.unsignedAttributes.getD [] ++ [{ type := idTimeStampToken, values := [token] }]) }

/-- Between which times a token was made, in microseconds: "By adding the accuracy value to the GeneralizedTime, an upper limit of the time at which the time-stamp token has been created by the TSA can be obtained. In the same way, by subtracting the accuracy to the GeneralizedTime, a lower limit" (RFC 3161, 2.4.2). An accuracy that is not there "may be available through other means,
e.g., the TSAPolicyId", which is `other`. -/
def TstInfo.bounds? (own : TstInfo) (other : TstInfo → Option Accuracy := fun _ => none) : Option (Int × Int) :=
  -- [RFC 3161: 2.4.2/77]
  (own.accuracy.or (other own)).map fun accuracy => (own.time.micros - accuracy, own.time.micros + accuracy)

/-- Which of two stamps is earlier, where that can be said. Of one authority, and where "the ordering field is present and set to true", they "can always be ordered based on the genTime field"; otherwise "only […] when the difference between the genTime of the first time-stamp token and the genTime of the second time-stamp token is greater than the sum of the accuracies"
(RFC 3161, 2.4.2). -/
def TstInfo.isBefore? (own second : TstInfo) (isSameAuthority : Bool) (other : TstInfo → Option Accuracy := fun _ => none) : Option Bool :=
  let (a, b) := (own.time.micros, second.time.micros)
  -- [RFC 3161: 2.4.2/80]
  if isSameAuthority && own.isOrdered && second.isOrdered && a ≠ b then some (a < b)
  else do
    let (first, last) := (← own.bounds? other, ← second.bounds? other)
    if first.2 < last.1 then some true else if last.2 < first.1 then some false else none

/-- What somebody remembers who has a clock and doesn't use nonces: "a moving time window during which the requester remembers all the hashes sent during that time window" (RFC 3161, 4, item 6), with how long it is, in seconds. -/
structure Window where
  length : Nat
  sent : List (Moment × Imprint) := []

/-- The hashes that are still in the window. -/
def Window.at_ (own : Window) (now : Moment) : List (Moment × Imprint) := own.sent.filter fun (time, _) => now ≤ time + own.length

/-- Something more to be sent, or none for the same hash again: "If the same hash value is present more than once within a time window, the requester may either use a nonce, or wait until the time window has moved" (RFC 3161, 4, item 6). -/
def Window.add (own : Window) (now : Moment) (imprint : Imprint) : Option Window :=
  -- [RFC 3161: 4/36]
  if (own.at_ now).any (·.2.same imprint) then none else some { own with sent := (now, imprint) :: own.at_ now }

/-- Whether a token is an answer to what is in the window: "the requester ensures both that the time of the response is within the time window and that there is only one occurrence of the hash value in that time window" (RFC 3161, 4, item 6). -/
def Window.takes (own : Window) (now : Moment) (token : Token) : Bool :=
  let time := token.info.time.second
  -- [RFC 3161: 4/35]
  now ≤ time + own.length && time ≤ now && ((own.at_ now).filter (·.2.same token.info.imprint)).length = 1

/-! ## An authority -/

/-- A Time Stamping Authority (RFC 3161, 2.1). -/
structure Authority where
  /-- "REQUIRED: […] to sign each time-stamp token using a key generated exclusively for this purpose and have this property of the key indicated on the corresponding certificate." [RFC 3161: 2.3/1] -/
  certificate : Pkix.Certificate
  /-- [RFC 3161: 2.3/1] -/
  key : PrivateKey
  digestAlgorithm : AlgorithmIdentifier
  signatureAlgorithm : AlgorithmIdentifier
  /-- "[A]n identifier to uniquely indicate the security policy under which the token was created": the first is the one of a request that names none. [RFC 3161: 2.1/6] -/
  policies : List (List Nat)
  /-- The hash functions that it takes: "If the TSA does not recognize the hash algorithm or knows that the hash algorithm is weak […], then the TSA SHOULD refuse" (2.4.1). [RFC 3161: 2.4.1/8 to 10] -/
  hashes : List Rsa.DigestAlgorithm := [.sha256, .sha384, .sha512, .sha512_256, .sha3_256, .sha3_384, .sha3_512]
  accuracy : Option Accuracy := none
  isOrdered : Bool := false
  /-- Whether its tokens have its name in `tsa`. -/
  namesItself : Bool := false
  /-- Certificates above its own, for a request that wants them: "That field may also contain other certificates" (RFC 5816, 2.1). -/
  others : List Pkix.Certificate := []
  /-- "[A]dditional information in the time-stamp token, if asked by the requester using the extensions field, only for the extensions that are supported by the TSA": what it says to an extension that it knows. -/
  extension? : Extension → Option Extension := fun _ => none

def refuse (why : Failure) (text : String) : Response := { status := .rejection, texts := [text], failures := [why] }

/-- A token for a request that the authority takes: it is "to only time-stamp a hash representation of the datum", "not to examine the imprint being time-stamped in any way (other than to check its length […])" and "not to include any identification of the requesting entity" (RFC 3161, 2.1). `serial` is "a unique integer for each newly generated time-stamp token". -/
def Authority.token (own : Authority) (request : Request) (policy : List Nat) (extensions : List Extension) (time : StampTime) (serial : Int) (random : ByteArray := .empty) : Result ByteArray := do
  isForStamping own.certificate
  let info : TstInfo := {
    -- [RFC 3161: 2.4.2/41, 53; C/39]
    policy, imprint := request.imprint, serial, time, accuracy := own.accuracy, isOrdered := own.isOrdered, nonce := request.nonce
    authority := if own.namesItself then some (.directory own.certificate.subject) else none, extensions := if extensions.isEmpty then none else some extensions }
  let hash ← Cms.messageDigestOf own.digestAlgorithm
  let signer : Cms.Signer := {
    identifier := .issuerAndSerial own.certificate.issuer own.certificate.serial, key := own.key, digestAlgorithm := own.digestAlgorithm, signatureAlgorithm := own.signatureAlgorithm, random
    attributes := some [← signingCertificateAttribute own.certificate hash] }
  let material : Cms.Material := if request.wantsCertificate then { certificates := some ((own.certificate :: own.others).map fun one => (.certificate, one.encoded)) } else {}
  (Message.signed (← SignedData.make (← info.write) [signer] idTstInfo (material := material))).write

/-- The answer to a request (RFC 3161, 2.1, 2.4.1 and 2.4.2): "to produce a time-stamp token upon receiving a valid request from the requester, when it is possible", and otherwise the reason why not. A request that can't be decoded has the wrong format; one whose digest has another length than its hash function has it as well; an unknown or weak hash function is `badAlg`; a policy that
the authority hasn't is `unacceptedPolicy`; and "[i]f an extension, whether it is marked critical or not critical, is used by a requester but is not recognized by a time-stamping server, the server SHALL not issue a token and SHALL return a failure (unacceptedExtension)". Without a time there is none (`timeNotAvailable`). [RFC 3161: 2/2] -/
def Authority.answer (own : Authority) (request : ByteArray) (time : Option StampTime) (serial : Int) (random : ByteArray := .empty) : Response := match Request.read request with
  -- [RFC 3161: 2/2; 2.4.2/26]
  | .error _ => refuse .badDataFormat "the request can't be read"
  | .ok request =>
    -- [RFC 3161: 2.4.2/26]
    if request.version ≠ 1 then refuse .badRequest "the request is of another version"
    -- [RFC 3161: 2.1/8; 2.4.2/26]
    else if !own.hashes.any (·.oid = request.imprint.algorithm.algorithm) then refuse .badAlg "the hash function doesn't count here"
    -- [RFC 3161: 2.1/8; 2.4.2/26]
    else if request.imprint.hash.toOption.isNone then refuse .badDataFormat "messageImprint field is not correctly formatted"
    -- [RFC 3161: 2.4.2/49]
    else match (match request.policy with | some one => own.policies.find? (· = one) | none => own.policies.head?) with
      -- [RFC 3161: 2.4.2/26, 49]
      | none => refuse .unacceptedPolicy "the policy is none of this authority's"
      -- [RFC 3161: 2.1/12; 2.4.1/23]
      | some policy => match (request.extensions.getD []).mapM own.extension? with
        -- [RFC 3161: 2.1/12, 13; 2.4.1/23; 2.4.2/26]
        | none => refuse .unacceptedExtension "nobody here knows an extension of the request"
        -- [RFC 3161: 2.1/2]
        | some extensions => match time with
          -- [RFC 3161: 2.4.2/26]
          | none => refuse .timeNotAvailable "there is no time"
          -- [RFC 3161: 2.1/2, 3; 2.4.2/55]
          | some time => match own.token request policy extensions time serial random with
            -- [RFC 3161: 2.2/2; 2.4.2/13]
            | .ok token => { status := .granted, token := some token }
            -- [RFC 3161: 2.2/2; 2.4.2/13, 26]
            | .error _ => refuse .systemFailure "the token can't be signed"

end Crypto.Tsp
