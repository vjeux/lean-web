import Crypto.Pkix.Path
import Crypto.Pkix.RevocationList

/-!
# Whether a certificate was revoked

RFC 5280, 6.3, with the amendment of RFC 10007 to its step f: from the lists that are there, whether a certificate is on one of them, or whether they do not cover all reasons for which it could be. Nobody here gets
lists from anywhere: "Update the local CRL cache by obtaining a complete CRL, a delta CRL, or both, as required" (RFC 5280, 6.3.3, step a) is for whoever asks, and the lists that are given are the cache.
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-- The two inputs of revocation processing are the certificate and `useDeltas` (RFC 5280, 6.3.1); the others are the time, how names are compared and how signatures are verified. -/
structure RevocationInputs where
  now : Moment
  useDeltas : Bool := false
  prepare : Preparation := asciiOnly
  signatures : SignatureRule := {}
  recognizes : List Nat → Bool := fun _ => false
  /-- Whether lists count that were made after `now`, for somebody who looks at a time in the past: "[a] conforming implementation MAY also support validation with respect to some point in the past" (RFC 5280, 6.1). Then a list counts that had to be replaced after that time, and that was made before the certificate ended, for a later one doesn't have it any more: "[a]n entry
MUST NOT be removed from the CRL until it appears on one regularly scheduled CRL issued beyond the revoked certificate's validity period" (RFC 5280, 3.3). -/
  takesLater : Bool := false
  /-- Whether a revocation counts, by its time and the reason that stands there. One that came after something was signed doesn't always take that back (RFC 3161, 4 and B). -/
  counts : Moment → Option Reason → Bool := fun _ _ => true
  regardsInvalidity : Bool := false

/-- Whether a list was made in time. "A delta CRL is considered to be the current one if the current time is between the times contained in the thisUpdate and nextUpdate fields" (RFC 5280, 5.2.4), and so for a complete list (6.3.3 a). One without `nextUpdate` says no time by which there is another. -/
def RevocationInputs.isInTime (own : RevocationInputs) (certificate : Certificate) (list : RevocationList) : Bool :=
  if own.takesLater then list.thisUpdate.2 ≤ certificate.notAfter.2 else list.thisUpdate.2 ≤ own.now

/-- Whether a list is the one that says something of the time in question: no newer one had to be there by then. -/
def RevocationInputs.isReplaced (own : RevocationInputs) (list : RevocationList) : Bool := list.nextUpdate.any (·.2 < own.now)

/-- Whether a list's signature is one of its issuer's key (RFC 5280, 6.3.3 g and h). -/
def RevocationList.isSignedBy (own : RevocationList) (rule : SignatureRule) (key : PublicKey) : Bool :=
  match signatureAlgorithmOf own.outerAlgorithm with
  | some (.ok algorithm) => verifies rule key algorithm own.signed own.signature
  | _ => false

/-- The full names of a distribution point: a fragment "is appended to the X.500 distinguished name of the CRL issuer to obtain the distribution point name. If the cRLIssuer field in the DistributionPoint is present,
then the name fragment is appended to the distinguished name that it contains; otherwise, the name fragment is appended to the certificate issuer distinguished name" (RFC 5280, 4.2.1.13). -/
def PointName.names (own : PointName) (crlIssuer : Option (List GeneralName)) (issuer : Name) : List GeneralName :=
  match own with
  | .full names => names
  | .relative fragment =>
    let base := (crlIssuer.getD []).findSome? fun | .directory name => some name | _ => none
    [.directory (base.getD issuer ++ [fragment])]

/-- Whether two issuing distribution points are the same: "the values for each of the fields in the extensions are the same in both CRLs" (RFC 5280, 5.2.4 b 2). -/
def IssuingDistributionPoint.same (prepare : Preparation) (issuer : Name) (own other : IssuingDistributionPoint) : Bool :=
  let names (one : IssuingDistributionPoint) := one.name.map (·.names none issuer)
  own.onlyUserCerts == other.onlyUserCerts && own.onlyCaCerts == other.onlyCaCerts && own.someReasons == other.someReasons && own.isIndirect == other.isIndirect
    && own.onlyAttributeCerts == other.onlyAttributeCerts && match names own, names other with
      | none, none => true
      | some all, some others => all.length = others.length && all.all fun one => others.any (one.matches prepare)
      | _, _ => false

/-- Whether a delta list can be combined with a complete one: "(a) The complete CRL and delta CRL have the same issuer. (b) The complete CRL and delta CRL have the same scope. […] (c) The CRL number of the complete CRL
is equal to or greater than the BaseCRLNumber specified in the delta CRL. […] (d) The CRL number of the complete CRL is less than the CRL number of the delta CRL" (RFC 5280, 5.2.4), and "Verify that the delta CRL
authority key identifier extension matches the complete CRL authority key identifier extension" (6.3.3 c 3). -/
def isDeltaOf (prepare : Preparation) (complete : CompleteList) (delta : RevocationList) : Bool :=
  let sameScope := match complete.point, delta.point with
    | none, none => true
    | some own, some other => own.same prepare complete.issuer other
    | _, _ => false
  let sameKey := match complete.authorityKeyIdentifier, delta.authorityKeyIdentifier with
    | none, none => true
    | some own, some other => own.key == other.key && own.serial == other.serial
    | _, _ => false
  Name.matches prepare complete.issuer delta.issuer && sameScope && sameKey && match complete.number, delta.number, delta.baseNumber with
    | some number, some newer, some base => base ≤ number && number < newer
    | _, _, _ => false

/-- What a distribution point and a list have to have in common so that the list is one for the certificate (RFC 5280, 6.3.3 b): the first fault, if there is one. -/
def wrongScope? (prepare : Preparation) (certificate : Certificate) (point : DistributionPoint) (list : RevocationList) : Option Fault :=
  let own := list.point.getD {}
  -- (1): "If the DP includes cRLIssuer, then verify that the issuer field in the complete CRL matches cRLIssuer in the DP and that the complete CRL contains an issuing distribution point extension with the indirectCRL
  -- boolean asserted. Otherwise, verify that the CRL issuer matches the certificate issuer."
  let isIssuer := match point.crlIssuer with
    | some names => own.isIndirect && names.any (GeneralName.matches prepare (.directory list.issuer))
    | none => Name.matches prepare list.issuer certificate.issuer
  -- (2)(i): "If the distribution point name is present in the IDP CRL extension and the distribution field is present in the DP, then verify that one of the names in the IDP matches one of the names in the DP", and
  -- where the field is omitted "one of the names in the cRLIssuer field of the DP".
  let isPoint := match own.name with
    | none => true
    | some name =>
      let names := match point.name with
        | some of => of.names point.crlIssuer certificate.issuer
        | none => point.crlIssuer.getD []
      (name.names none list.issuer).any fun one => names.any (one.matches prepare)
  if !isIssuer then some ⟨"RFC 5280, 6.3.3 b 1", "the list is of another issuer"⟩
  else if !isPoint then some ⟨"RFC 5280, 6.3.3 b 2 i", "the list is for another distribution point"⟩
  else if own.onlyUserCerts && certificate.isCa then some ⟨"RFC 5280, 6.3.3 b 2 ii", "the list has no certificates of CAs"⟩
  else if own.onlyCaCerts && !certificate.isCa then some ⟨"RFC 5280, 6.3.3 b 2 iii", "the list has only certificates of CAs"⟩
  else if own.onlyAttributeCerts then some ⟨"RFC 5280, 6.3.3 b 2 iv", "the list has only attribute certificates"⟩
  else none

/-- The state variables: `reasons_mask`, "the set of revocation reasons supported by the CRLs and delta CRLs processed so far", and `cert_status`, where `none` is UNREVOKED (RFC 5280, 6.3.2). -/
structure RevocationState where
  reasons : List Reason := []
  status : Option Reason := none

/-- `all-reasons`. -/
def RevocationState.isAll (own : RevocationState) : Bool := Reason.flags.all own.reasons.contains

/-- One list for one distribution point (RFC 5280, 6.3.3, steps b to l), with the delta lists that are among `deltas`. A list that a check refuses changes nothing. `keyOf` is steps f and g: the key that verifies a list, of whoever
issued it and has a valid path from the same anchor. It is asked only for a list that all of the steps before let through. -/
def processList (own : RevocationInputs) (keyOf : RevocationList → Option PublicKey) (certificate : Certificate) (point : DistributionPoint) (deltas : List RevocationList) (state : RevocationState) (list : RevocationList) :
    RevocationState :=
  let scope := list.point.getD {}
  -- (d): the reasons of the point and those of the list, each of which can be left out.
  let interim := match scope.someReasons, point.reasons with
    | some of, some wanted => wanted.filter of.contains
    | some of, none => of
    | none, some wanted => wanted
    | none, none => Reason.flags
  let isUseful := interim.any (!state.reasons.contains ·)
  if list.baseNumber.isSome || !own.isInTime certificate list || (list.wrong? own.recognizes).isSome || (wrongScope? own.prepare certificate point list).isSome || !isUseful then state
  else match keyOf list with
  | none => state
  | some key =>
    -- (c), (h) and (i): "If use-deltas is set, then search for the certificate on the delta CRL", the one "with the latest value in thisUpdate" of those that are current (5.2.4).
    -- It is looked for when "use-deltas is set and either the certificate or the CRL contains the freshest CRL extension" (a).
    let fresh := if !own.useDeltas || (certificate.freshestCrl.isNone && list.freshestCrl.isNone) then [] else deltas.filter fun one => own.isInTime certificate one && !own.isReplaced one && isDeltaOf own.prepare list.complete one && (one.wrong? own.recognizes).isNone && one.isSignedBy own.signatures key
    let delta := fresh.foldl (fun best one => if best.any fun (of : RevocationList) => one.thisUpdate.2 ≤ of.thisUpdate.2 then best else some one) none
    -- (a)(1): "If the current time is after the value of the CRL next update field", a list counts only with "a delta CRL with a next update value that is after the current time" that brings it up to date.
    if own.isReplaced list && delta.isNone then state else
    let counted (one : RevokedEntry) : Bool := own.counts (one.since own.regardsInvalidity) one.reason?
    let onDelta := ((delta.bind fun one => one.entryFor own.prepare certificate).filter counted).map (·.reason)
    -- (j): "If (cert_status is UNREVOKED), then search for the certificate on the complete CRL."
    let status := onDelta.orElse fun _ => ((list.entryFor own.prepare certificate).filter counted).map (·.reason)
    -- (k): "If (cert_status is removeFromCRL), then set cert_status to UNREVOKED."
    { reasons := state.reasons ++ interim, status := if status = some .removeFromCRL then none else status }

/-- The answer (RFC 5280, 6.3.3): every distribution point of the certificate with every list, "while ((reasons_mask is not all-reasons) and (cert_status is UNREVOKED))", and then those lists that are "not specified in a
distribution point but issued by the certificate issuer": "assume a DP with both the reasons and the cRLIssuer fields omitted and a distribution point name of the certificate issuer", which "is generated from the
certificate issuer field as well as the certificate issuerAltName extension". "If ((reasons_mask is all-reasons) OR (cert_status is not UNREVOKED)), then the revocation status has been determined", otherwise it is
UNDETERMINED. -/
def revocationStatus (own : RevocationInputs) (keyOf : RevocationList → Option PublicKey) (certificate : Certificate) (lists : List RevocationList) : RevocationStatus :=
  let last : DistributionPoint := { name := some (.full (.directory certificate.issuer :: certificate.issuerAltName.getD [])) }
  let points := certificate.crlDistributionPoints.getD [] ++ [last]
  -- Of a time in the past the newest list knows most, so that it is asked first.
  let lists := if own.takesLater then lists.mergeSort fun a b => b.thisUpdate.2 ≤ a.thisUpdate.2 else lists
  let state := points.foldl (fun state point => lists.foldl (fun state list =>
    if state.isAll || state.status.isSome then state else processList own keyOf certificate point lists state list) state) {}
  match state.status with
  | some reason => .revoked reason
  | none => if state.isAll then .notRevoked else .undetermined

end Crypto.Pkix
