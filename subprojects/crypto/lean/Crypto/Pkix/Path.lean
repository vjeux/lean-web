import Crypto.Pkix.Constraints
import Crypto.Pkix.Policies
import Crypto.Pkix.Signatures

/-!
# Whether a path is valid

RFC 5280, 6.1, with what RFC 6818, 9549, 9598, 9608, 9618 and 9925 change in it: whether a sequence of certificates leads from a trust anchor to the last one of them. The procedure answers with the
outputs of 6.1.6, or with the first check that fails and the certificate that it fails for. What else a program asks of a path, such as which algorithms it takes, is not in it: "an application MAY augment
this algorithm to further limit the set of valid paths" (RFC 5280, 6.1).
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-- "[T]rust anchor information, describing a CA that serves as a trust anchor for the certification path": "the trusted issuer name", "the trusted public key algorithm", "the trusted public key", and
"optionally, the trusted public key parameters associated with the public key" (RFC 5280, 6.1.1 d). -/
structure TrustAnchor where
  name : Name
  key : PublicKey

/-- "When the trust anchor information is provided in the form of a certificate, the name in the subject field is used as the trusted issuer name and the contents of the subjectPublicKeyInfo field is used
as the source of the trusted public key algorithm and the trusted public key" (RFC 5280, 6.1.1). -/
def TrustAnchor.ofCertificate (own : Certificate) : Option TrustAnchor := do
  let .ok key ← publicKeyOf own.key | none
  return { name := own.subject, key }

/-- What is known of the revocation of a certificate at the time of the check (RFC 5280, 6.1.3 a 3; `Crypto.Pkix.Revocation` finds it). -/
inductive RevocationStatus where
  | notRevoked | revoked (reason : Reason) | undetermined

/-- Who has issued a certificate of a path, and with it maybe a list: the name and the key of the one before, and whether that one may sign lists. -/
structure ListIssuer where
  name : Name
  key : PublicKey
  signsLists : Bool

/-- Whether a certificate's key may sign lists: "If the version of the CRL issuer's certificate is version 3 (v3), then verify that the key usage extension is present and verify that the cRLSign bit is set"
(RFC 10007, 4, in RFC 5280, 6.3.3 f). -/
def Certificate.signsLists (own : Certificate) : Bool := own.version != 3 || own.keyUsage.any (·.contains .cRLSign)

/-- The inputs of the procedure but the path (RFC 5280, 6.1.1). -/
structure PathInputs where
  /-- "(b) the current date/time" (RFC 5280, 6.1.1): "A conforming implementation MAY also support validation with respect to some point in the past" (RFC 5280, 6.1). -/
  now : Moment
  anchor : TrustAnchor
  /-- "(c) user-initial-policy-set: A set of certificate policy identifiers naming the policies that are acceptable to the certificate user", which "contains the special value any-policy if the user is
  not concerned about certificate policy". -/
  policies : List (List Nat) := [anyPolicy]
  /-- "(e) initial-policy-mapping-inhibit, which indicates if policy mapping is allowed in the certification path". -/
  inhibitsMapping : Bool := false
  /-- "(f) initial-explicit-policy, which indicates if the path must be valid for at least one of the certificate policies in the user-initial-policy-set". -/
  needsPolicy : Bool := false
  /-- "(g) initial-any-policy-inhibit, which indicates whether the anyPolicy OID should be processed if it is included in a certificate". -/
  inhibitsAnyPolicy : Bool := false
  /-- Whether policies are looked at, for "[a]n X.509 validator can mitigate this attack by disabling policy validation entirely. This may be viable for applications that do not require policy validation. In this case, critical
  policy-related extensions, notably the policy constraints extension […], MUST be treated as unrecognized extensions" (RFC 9618, 6.5). -/
  processesPolicies : Bool := true
  /-- "(h) initial-permitted-subtrees" and "(i) initial-excluded-subtrees". -/
  subtrees : Subtrees := {}
  /-- How strings of names are compared (RFC 5280, 7.1). -/
  prepare : Preparation := asciiOnly
  signatures : SignatureRule := {}
  /-- "At the current time, the certificate is not revoked. This may be determined by obtaining the appropriate CRL (Section 6.3), by status information, or by out-of-band mechanisms"
  (RFC 5280, 6.1.3 a 3), and nobody asks for a certificate with `noRevAvail` or `id-pkix-ocsp-nocheck`: "If the noRevAvail certificate extension […] is present or the ocsp-nocheck certificate extension
  […] is present, then Step (a)(3) is skipped" (RFC 9608, 4). -/
  status : ListIssuer → Certificate → RevocationStatus := fun _ _ => .notRevoked
  /-- Which identifiers of extensions the application knows besides those of this library: "clients MUST reject the certificate if it contains an unsupported critical extension" (RFC 5280, 6.1). -/
  recognizes : List Nat → Bool := fun _ => false
  /-- "If certificate i is a version 1 or version 2 certificate, then the application MUST either verify that certificate i is a CA certificate through out-of-band means or reject the certificate"
  (RFC 5280, 6.1.4 k). -/
  isKnownCa : Certificate → Bool := fun _ => false
  /-- How many certificates that are not self-issued can be between the anchor and the last one, if the anchor has a limit: "an implementation MAY modify the algorithm to apply a path length constraint to a
  specific trust anchor during the initialization phase" (RFC 5280, 6.2). -/
  mostBetween : Option Nat := none
  /-- Whether the anchor may sign lists of revoked certificates, as its own certificate says it (RFC 10007, 4). -/
  signsLists : Bool := true
  /-- How many pairs of a name and a constraint are looked at for a certificate, where a profile has a limit (spec 063 FR16). -/
  mostPairs : Option Nat := none

/-- The state variables (RFC 5280, 6.1.2, with the graph of RFC 9618, 5.2). -/
structure PathState where
  graph : Option PolicyGraph := some .initial
  subtrees : Subtrees
  explicitPolicy : Nat
  inhibitAnyPolicy : Nat
  policyMapping : Nat
  key : PublicKey
  issuer : Name
  maxPathLength : Nat
  /-- Whether the certificate before may sign lists; an anchor may (RFC 10007, 4). -/
  signsLists : Bool := true

/-- "If initial-explicit-policy is set, then the initial value is 0, otherwise the initial value is n+1", so for the other two, and `max_path_length` "is initialized to n" (RFC 5280, 6.1.2). -/
def PathState.initial (own : PathInputs) (n : Nat) : PathState :=
  { subtrees := own.subtrees, explicitPolicy := if own.needsPolicy then 0 else n + 1, inhibitAnyPolicy := if own.inhibitsAnyPolicy then 0 else n + 1
    policyMapping := if own.inhibitsMapping then 0 else n + 1, key := own.anchor.key, issuer := own.anchor.name, maxPathLength := min n (own.mostBetween.getD n), signsLists := own.signsLists }

/-- A key with the parameters of the one that has signed its certificate, where its own are absent and both are of the same algorithm: "If the subjectPublicKeyInfo field of the certificate contains an
algorithm field with null parameters or parameters are omitted, compare the certificate subjectPublicKey algorithm to the working_public_key_algorithm. If [they] are different, set the
working_public_key_parameters to null" (RFC 5280, 6.1.4 e), so if they are the same the parameters stay. That is so for DSA, where "the certificate issuer's DSA parameters apply to the subject's DSA
key" (RFC 3279, 2.3.2), and for a curve that is inherited (2.3.5). -/
def PublicKey.inherit (own issuer : PublicKey) : PublicKey :=
  match own, issuer with
  | .dsa none y, .dsa (some domain) _ => .dsa (some domain) y
  -- [RFC 3279: 2.3.5/48]
  | .ec use .inherited point, .ec _ curve _ => .ec use curve point
  | _, _ => own

/-- The same, where a key has to have got its parameters: "If the subjectPublicKeyInfo AlgorithmIdentifier field omits the parameters component, the CA signed the subject with a signature algorithm other than DSA, and the
subject's DSA parameters are not available through other means, then clients MUST reject the certificate" (RFC 3279, 2.3.2). -/
def PublicKey.inheritOrReject (own issuer : PublicKey) : Result PublicKey :=
  match own.inherit issuer with
  -- [RFC 3279: 2.3.2/11]
  | .dsa none _ => throw ⟨"RFC 3279, 2.3.2", "a DSA key has no parameters, and its issuer's key has none for it"⟩
  | key => return key

/-- `id-pkix-ocsp-nocheck` (RFC 6960, 4.2.2.2.1). -/
def ocspNoCheck : List Nat := [1, 3, 6, 1, 5, 5, 7, 48, 1, 5]

/-- The extensions that path validation processes, by their identifiers. "At a minimum, applications conforming to this profile MUST recognize the following extensions: key usage […], certificate policies
[…], subject alternative name […], basic constraints […], name constraints […], policy constraints […], extended key usage […], and inhibit anyPolicy", and it "SHOULD recognize the authority and subject key
identifier […] and policy mappings […] extensions" (RFC 5280, 4.2). -/
def processed : List (List Nat) := [15, 32, 17, 19, 30, 36, 37, 54, 35, 14, 33].map ([2, 5, 29, ·])

/-- Those of them that are about policies. -/
def ofPolicies : List (List Nat) := [32, 33, 36, 54].map ([2, 5, 29, ·])

/-- What is wrong with the extensions of a certificate wherever it is in a path: one that is there twice (RFC 5280, 4.2), one that is critical and unknown, or one whose octets are no value of its type. "A
certificate-using system MUST reject the certificate if it encounters a critical extension it does not recognize or a critical extension that contains information that it cannot process", and one that is not
critical "MAY be ignored if it is not recognized, but MUST be processed if it is recognized" (RFC 5280, 4.2; 6.1.4 o and 6.1.5 f): so one that can't be read is a fault for all that this library knows. -/
def wrongExtensions? (recognizes : List Nat → Bool) (all : List Extension) (processesPolicies : Bool := true) : Option Fault :=
  let ids := all.map (·.id)
  if ids.eraseDups.length != ids.length then some ⟨"RFC 5280, 4.2", "an extension is there twice"⟩
  else all.findSome? fun one =>
    if one.isCritical && !(processed.contains one.id && (processesPolicies || !ofPolicies.contains one.id)) && !recognizes one.id then some ⟨"RFC 5280, 4.2", s!"the critical extension {one.id} is not recognized"⟩
    else match one.content? with
      | some (.error why) => some why
      -- "If this extension is critical, the path validation software MUST be able to interpret this extension (including the optional qualifier), or MUST reject the certificate" (RFC 5280, 4.2.1.4).
      | some (.ok (.certificatePolicies all)) => if one.isCritical && all.any (·.qualifiers.any fun | .other .. => true | _ => false) then
          some ⟨"RFC 5280, 4.2.1.4", "a critical extension has a policy with a qualifier that is not here"⟩ else none
      | _ => none

/-- "Verify the basic certificate information" and the rest of what is done for every certificate (RFC 5280, 6.1.3). -/
def basicProcessing (own : PathInputs) (n i : Nat) (certificate : Certificate) (state : PathState) : Result PathState := do
  let isSelfIssued := certificate.isSelfIssued own.prepare
  if let some why := wrongExtensions? own.recognizes certificate.all own.processesPolicies then throw why
  -- "If any of the above are violated in a certificate, then the relying party MUST consider the certificate invalid" (RFC 9608, 3).
  if certificate.contradictsNoRevAvail then throw ⟨"RFC 9608, 3", "a certificate without revocation says where to ask for it, or is one of a CA"⟩
  -- (a)(1): "The signature on the certificate can be verified using working_public_key_algorithm, the working_public_key, and the working_public_key_parameters." The two fields that name its algorithm
  -- "MUST contain the same algorithm identifier" (RFC 5280, 4.1.1.2).
  if certificate.innerAlgorithm != certificate.outerAlgorithm then throw ⟨"RFC 5280, 4.1.1.2", "the two algorithms of the signature are not the same"⟩
  match signatureAlgorithmOf certificate.outerAlgorithm with
  | none => throw ⟨"spec 063 FR18", s!"unsupported: the signature {".".intercalate (certificate.outerAlgorithm.algorithm.map toString)}"⟩
  | some (.error why) => throw why
  | some (.ok algorithm) =>
    if !verifies own.signatures state.key algorithm certificate.signed certificate.signature then throw ⟨"RFC 5280, 6.1.3 a 1", "the signature is none of the issuer's key"⟩
  -- (a)(2): "The certificate validity period includes the current time", which is "from notBefore through notAfter, inclusive" (RFC 5280, 4.1.2.5).
  if own.now < certificate.notBefore.2 then throw ⟨"RFC 5280, 6.1.3 a 2", "the certificate is not valid yet"⟩
  if certificate.notAfter.2 < own.now then throw ⟨"RFC 5280, 6.1.3 a 2", "the certificate is not valid any more"⟩
  -- (a)(3)
  if !certificate.all.any (fun one => one.id = [2, 5, 29, 56] || one.id = ocspNoCheck) then match own.status ⟨state.issuer, state.key, state.signsLists⟩ certificate with
    | .notRevoked => pure ()
    | .revoked _ => throw ⟨"RFC 5280, 6.1.3 a 3", "the certificate was revoked"⟩
    | .undetermined => throw ⟨"RFC 5280, 6.1.3 a 3", "nobody knows whether the certificate was revoked"⟩
  -- (a)(4): "The certificate issuer name is the working_issuer_name."
  if !Name.matches own.prepare certificate.issuer state.issuer then throw ⟨"RFC 5280, 6.1.3 a 4", "the issuer is not the one before"⟩
  -- (b) and (c): "If certificate i is self-issued and it is not the final certificate in the path, skip this step for certificate i."
  if !(isSelfIssued && i < n) then
    let names := certificate.constrainedNames
    if own.mostPairs.any (· < names.length * state.subtrees.size) then throw ⟨"spec 063 FR16", "there are more names and constraints than this program compares"⟩
    if let some why := names.findSome? (state.subtrees.wrong? own.prepare) then throw why
  -- (d) and (e) (RFC 9618, 5.3)
  let graph := match if own.processesPolicies then state.graph else none, certificate.policies with
    | some graph, some policies => withPolicies graph policies (0 < state.inhibitAnyPolicy || i < n && isSelfIssued)
    | _, _ => none
  -- (f): "Verify that either explicit_policy is greater than 0 or the valid_policy_graph is not equal to NULL."
  if own.processesPolicies && state.explicitPolicy = 0 && graph.isNone then throw ⟨"RFC 5280, 6.1.3 f", "no policy holds, and the path needs one"⟩
  return { state with graph }

/-- "[P]repare for processing of certificate i+1" (RFC 5280, 6.1.4). -/
def prepareNext (own : PathInputs) (certificate : Certificate) (state : PathState) : Result PathState := do
  let isSelfIssued := certificate.isSelfIssued own.prepare
  -- (a): "[V]erify that the special value anyPolicy does not appear as an issuerDomainPolicy or a subjectDomainPolicy."
  let mappings := certificate.policyMappings.getD []
  if mappings.any fun (issuer, subject) => issuer == anyPolicy || subject == anyPolicy then throw ⟨"RFC 5280, 6.1.4 a", "anyPolicy is mapped"⟩
  -- (b) (RFC 9618, 5.4)
  let anyQualifiers := ((certificate.policies.getD []).find? (·.policy == anyPolicy)).elim [] (·.qualifiers)
  let graph := if mappings.isEmpty then state.graph else state.graph.bind (withMappings · mappings (0 < state.policyMapping) anyQualifiers)
  -- (c) to (f)
  let key ← match publicKeyOf certificate.key with
    | some (.ok key) => key.inheritOrReject state.key
    | some (.error why) => throw why
    | none => throw ⟨"spec 063 FR18", s!"unsupported: the key {".".intercalate (certificate.key.algorithm.algorithm.map toString)}"⟩
  -- (g)
  let subtrees := certificate.nameConstraints.elim state.subtrees state.subtrees.and
  -- (h): "If certificate i is not self-issued: […] If explicit_policy is not 0, decrement explicit_policy by 1", and so the other two.
  let less (n : Nat) : Nat := if isSelfIssued then n else n - 1
  -- (i) and (j): what the extensions say, where it "is less than" the state variable.
  let constraints := certificate.policyConstraints.getD {}
  let explicitPolicy := min (less state.explicitPolicy) (constraints.requireExplicitPolicy.getD (less state.explicitPolicy))
  let policyMapping := min (less state.policyMapping) (constraints.inhibitPolicyMapping.getD (less state.policyMapping))
  let inhibitAnyPolicy := min (less state.inhibitAnyPolicy) (certificate.inhibitAnyPolicy.getD (less state.inhibitAnyPolicy))
  -- (k): "If certificate i is a version 3 certificate, verify that the basicConstraints extension is present and that cA is set to TRUE."
  if certificate.version = 3 then
    if !certificate.isCa then throw ⟨"RFC 5280, 6.1.4 k", "the certificate is not one of a CA"⟩
  else if !own.isKnownCa certificate then throw ⟨"RFC 5280, 6.1.4 k", "nobody says that the certificate, which is not of version 3, is one of a CA"⟩
  -- (l) and (m)
  if !isSelfIssued && state.maxPathLength = 0 then throw ⟨"RFC 5280, 6.1.4 l", "the path is longer than a certificate allows"⟩
  let maxPathLength := min (less state.maxPathLength) ((certificate.basicConstraints.bind (·.pathLength)).getD (less state.maxPathLength))
  -- (n): "If a key usage extension is present, verify that the keyCertSign bit is set."
  if certificate.keyUsage.any (!·.contains .keyCertSign) then throw ⟨"RFC 5280, 6.1.4 n", "the key is not one for signing certificates"⟩
  return { graph, subtrees, explicitPolicy, inhibitAnyPolicy, policyMapping, key, issuer := certificate.subject, maxPathLength, signsLists := certificate.signsLists }

/-- The outputs (RFC 5280, 6.1.6 with RFC 9618, 5.6): "the final value of the user_constrained_policy_set, the working_public_key, the working_public_key_algorithm, and the working_public_key_parameters".
The key is `none` for the algorithm of a last certificate that is not here, which has to verify no signature. -/
structure PathOutput where
  policies : PathPolicies
  key : Option PublicKey

/-- "To complete the processing of the target certificate" (RFC 5280, 6.1.5, with step g of RFC 9618, 5.5). -/
def wrapUp (own : PathInputs) (certificate : Certificate) (state : PathState) : Result PathOutput := do
  -- (a) and (b)
  let explicitPolicy := if (certificate.policyConstraints.bind (·.requireExplicitPolicy)) = some 0 then 0 else state.explicitPolicy - 1
  -- (c) to (e)
  let key ← match publicKeyOf certificate.key with
    | some (.ok key) => some <$> key.inheritOrReject state.key
    | some (.error why) => throw why
    | none => pure none
  -- (g)
  let policies := constrainedPolicies state.graph own.policies
  -- "If either (1) the value of explicit_policy is greater than zero, or (2) the user_constrained_policy_set is not empty, then path processing has succeeded" (RFC 9618, 5.5).
  if own.processesPolicies && explicitPolicy = 0 && policies.isEmpty then throw ⟨"RFC 5280, 6.1.5 g", "none of the policies holds that are asked for"⟩
  return { policies, key }

/-- The certificates from the i-th on (RFC 5280, 6.1: "Steps (1) and (4) are performed exactly once. Step (2) is performed for all certificates in the path. Step (3) is performed for all certificates in
the path except the final certificate"). A fault comes with the number of the certificate that has it, from 1 on. -/
def validateFrom (own : PathInputs) (n : Nat) : (i : Nat) → List Certificate → PathState → Except (Nat × Fault) PathOutput
  | i, [], _ => .error (i, ⟨"RFC 5280, 6.1", "a path has a certificate"⟩)
  | i, [last], state => ((basicProcessing own n i last state) >>= wrapUp own last).mapError (i, ·)
  | i, certificate :: more, state => do
    let state ← ((basicProcessing own n i certificate state) >>= prepareNext own certificate).mapError (i, ·)
    validateFrom own n (i + 1) more state

/-- Whether certificates are a valid path from the anchor of the inputs, whose own certificate "is not included as part of the prospective certification path", to the last of them; and "A certificate MUST NOT
appear more than once in a prospective certification path" (RFC 5280, 6.1). -/
def validate (own : PathInputs) (path : List Certificate) : Except (Nat × Fault) PathOutput :=
  match (List.range path.length).find? fun i => (path.drop (i + 1)).any fun other => (path[i]?).any (·.encoded == other.encoded) with
  | some i => .error (i + 1, ⟨"RFC 5280, 6.1", "a certificate is there twice"⟩)
  -- [RFC 3279: 1/4]
  | none => validateFrom own path.length 1 path (.initial own path.length)

end Crypto.Pkix
