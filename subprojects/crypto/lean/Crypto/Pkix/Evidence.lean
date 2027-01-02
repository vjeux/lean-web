import Crypto.Ocsp.Accept
import Crypto.Pkix.Search

/-!
# Whether a certificate was good at a time

A signature counts when its signer's certificate was good: now, or at the time at which somebody has seen the signature. "A conforming implementation MAY also support validation with respect to some point in the past" (RFC 5280, 6.1). What somebody knows for that are certificates, lists and responses of OCSP, and some of them can be newer than that time.
-/

namespace Crypto.Pkix

open Crypto.Asn1 (Fault)

/-- What somebody judges certificates by: whom they trust, and what came with a signature or from elsewhere. -/
structure Evidence where
  anchors : List Anchored := []
  certificates : List Certificate := []
  lists : List RevocationList := []
  responses : List Ocsp.BasicResponse := []
  prepare : Preparation := asciiOnly
  signatures : SignatureRule := {}
  /-- Extensions that somebody knows besides those of this library. -/
  recognizes : List Nat → Bool := fun _ => false
  /-- Whether a certificate counts of which nobody can tell whether it was revoked, which is for the one who asks to say: that "may be determined by obtaining the appropriate CRL (Section 6.3), by status information, or by out-of-band mechanisms" (RFC 5280, 6.1.3 a 3). -/
  takesUnknown : Bool := false

/-- The time at which a certificate has to be good, and how a later revocation counts. -/
structure When where
  time : Moment
  /-- Whether the time is in the past of whoever asks, so that lists and responses of after it say something of it. -/
  isPast : Bool := false
  counts : Moment → Option Reason → Bool := fun _ _ => true
  /-- Whether a certificate counts as revoked from the date on that its entry names as the one on which it "became invalid", if that is earlier (`RevokedEntry.since`). -/
  regardsInvalidity : Bool := false

def When.now (time : Moment) : When := { time }

/-- At the time of a stamp: "The date/time indicated by the TSA MUST be within the validity period of the signer's certificate", and "[s]hould the certificate be revoked, then the date/time of revocation shall be later than the date/time indicated by the TSA" (RFC 3161, B, steps 4 to 6). -/
def When.stamped (time : Moment) : When := { time, isPast := true, counts := fun at_ _ => at_ ≤ time }

/-- What is known of the revocation of a certificate, by responses first and then by lists (RFC 9919, 4.1). -/
def Evidence.status (own : Evidence) (at_ : When) (anchor : Anchored) (issuer : ListIssuer) (certificate : Certificate) : RevocationStatus :=
  let all := own.certificates ++ anchor.certificate.toList
  let rule : Ocsp.ClientRule := { prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes, takesLater := at_.isPast, counts := at_.counts, regardsInvalidity := at_.regardsInvalidity }
  let inputs : RevocationInputs := { now := at_.time, useDeltas := true, prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes, takesLater := at_.isPast, counts := at_.counts, regardsInvalidity := at_.regardsInvalidity }
  let found := Ocsp.orElse (Ocsp.statusFrom own.responses at_.time all rule issuer certificate) fun _ => statusBy inputs own.lists all anchor mostListIssuers [] issuer certificate
  match found with
  | .undetermined => if own.takesUnknown then .notRevoked else .undetermined
  | own => own

/-- Whether a certificate was good at a time: there is a path to it from somebody who is trusted, all of whose certificates hold at that time, have no revocation that counts, and are for the purpose that is asked for, if one is, and under one of some policies, if there are any. The path comes back, from below the anchor to the certificate. -/
def Evidence.path (own : Evidence) (at_ : When) (certificate : Certificate) (rule : PathRule := {}) (policies : Option (List (List Nat)) := none) : Except Fault (List Certificate) := do
  let inputs (anchor : Anchored) : PathInputs :=
    { now := at_.time, anchor := anchor.anchor, prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes, status := own.status at_ anchor
      policies := policies.getD [anyPolicy], needsPolicy := policies.isSome }
  return (← findPath inputs rule own.anchors own.certificates certificate own.prepare).1

end Crypto.Pkix
