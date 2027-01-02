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
  /-- Certificates of attributes by their octets, which nobody here reads: a signature can name one. -/
  attributeCertificates : List ByteArray := []
  lists : List RevocationList := []
  responses : List Ocsp.BasicResponse := []
  prepare : Preparation := asciiOnly
  signatures : SignatureRule := {}
  /-- Extensions that somebody knows besides those of this library. -/
  recognizes : List Nat → Bool := fun _ => false
  /-- Whether a certificate counts of which nobody can tell whether it was revoked, which is for the one who asks to say: that "may be determined by obtaining the appropriate CRL (Section 6.3), by status information, or by out-of-band mechanisms" (RFC 5280, 6.1.3 a 3). -/
  takesUnknown : Bool := false
  /-- How old an answer of OCSP may be that doesn't say when there is a newer one, in seconds: "sufficiently recent" (RFC 6960, 3.2) is for whoever asks to say. -/
  mostAgeWithoutNext : Option Nat := none

/-- The time at which a certificate has to be good, and how a later revocation counts. -/
structure When extends Hindsight where
  time : Moment

def When.now (time : Moment) : When := { time }

/-- At the time of a stamp: "The date/time indicated by the TSA MUST be within the validity period of the signer's certificate", and "[s]hould the certificate be revoked, then the date/time of revocation shall be later than the date/time indicated by the TSA" (RFC 3161, B, steps 4 to 6). -/
def When.stamped (time : Moment) : When := { time, takesLater := true, counts := fun at_ _ => at_ ≤ time }

/-- What is known of the revocation of a certificate: by responses first and then by lists (RFC 9919, 4.1). Lists that are newer than the best response are asked as well, for a certificate can have been revoked since. -/
def Evidence.status (own : Evidence) (at_ : When) (anchor : Anchored) (issuer : ListIssuer) (certificate : Certificate) : RevocationStatus :=
  let all := own.certificates ++ anchor.certificate.toList
  let rule : Ocsp.ClientRule := { prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes, mostAgeWithoutNext := own.mostAgeWithoutNext, toHindsight := at_.toHindsight }
  let inputs : RevocationInputs := { now := at_.time, useDeltas := true, prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes, toHindsight := at_.toHindsight }
  let by_ (lists : List RevocationList) : RevocationStatus := statusBy inputs lists all anchor mostListIssuers [] issuer certificate
  let found := match Ocsp.answerFrom own.responses at_.time all rule issuer certificate with
    | none => by_ own.lists
    | some answer =>
      let isNewer (one : RevocationList) : Bool := answer.thisUpdate < one.thisUpdate.2
      -- A complete list is as new as what says how it has changed.
      let newer := own.lists.filter fun one => isNewer one || own.lists.any fun delta => isNewer delta && isDeltaOf own.prepare one.complete delta
      if newer.isEmpty then answer.forPath rule else Ocsp.orElse (by_ newer) fun _ => answer.forPath rule
  match found with
  | .undetermined => if own.takesUnknown then .notRevoked else .undetermined
  | own => own

/-- Whether a certificate was good at a time: there is a path to it from somebody who is trusted, all of whose certificates hold at that time, have no revocation that counts, and are for the purpose that is asked for, if one is, and under one of some policies, if there are any. The path comes back, from below the anchor to the certificate. -/
def Evidence.path (own : Evidence) (at_ : When) (certificate : Certificate) (rule : PathRule := {}) (policies : Option (List (List Nat)) := none) : Except Fault (List Certificate) := do
  let inputs (anchor : Anchored) : PathInputs :=
    { now := at_.time, anchor := anchor.anchor, prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes, status := own.status at_ anchor
      policies := policies.getD [anyPolicy], needsPolicy := policies.isSome }
  return (← findPath inputs rule own.anchors own.certificates certificate own.prepare).1

/-- What comes of a check of something signed: it is good, it is bad, or nobody can say, for something is missing (`isLack`). -/
inductive Judgment (α : Type) where
  | good (own : α)
  | bad (why : Fault)
  | unknown (why : Fault)
deriving Repr

def Judgment.ofResult {α : Type} : Except Fault α → Judgment α
  | .ok own => .good own
  | .error why => if isLack why then .unknown why else .bad why

def Judgment.toResult {α : Type} : Judgment α → Except Fault α
  | .good own => .ok own
  | .bad why | .unknown why => .error why

/-- The answer of `f`, which gets what somebody judges by, in three ways: where it holds only as long as a certificate counts of which nobody can tell whether it was revoked, nobody can say. -/
def Evidence.judge {α : Type} (own : Evidence) (f : Evidence → Except Fault α) : Judgment α := match f own with
  | .ok found => .good found
  | .error why => match f { own with takesUnknown := true } with
    | .ok _ => .unknown ⟨"RFC 5280, 6.1.3 a 3", "nobody knows whether a certificate of the path was revoked"⟩
    | .error other => if isLack why then .unknown why else .ofResult (.error other)

end Crypto.Pkix
