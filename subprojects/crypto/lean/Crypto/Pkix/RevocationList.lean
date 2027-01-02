import Crypto.Pkix.Certificate

/-!
# Lists of revoked certificates

What a certificate revocation list has (RFC 5280, 5), read by DER with the modules of the text, and the issuers that its entries are for.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- An entry: "each entry on the revoked certificate list is defined by a sequence of user certificate serial number, revocation date, and optional CRL entry extensions" (RFC 5280, 5.1.1.1). -/
structure RevokedEntry where
  serial : Int
  date : Bool × Moment
  extensions : Option (List Extension) := none

/-- A certificate revocation list (RFC 5280, 5.1). -/
structure RevocationList where
  encoded : ByteArray
  /-- "The ASN.1 DER encoded tbsCertList is used as the input to the signature function" (RFC 5280, 5.1.1.3). -/
  signed : ByteArray
  /-- 1 or 2: "This optional field describes the version of the encoded CRL. When extensions are used, as required by this profile, this field MUST be present and MUST specify version 2 (the integer value
  is 1)" (RFC 5280, 5.1.2.1). -/
  version : Nat
  innerAlgorithm : AlgorithmIdentifier
  outerAlgorithm : AlgorithmIdentifier
  /-- "The issuer name identifies the entity that has signed and issued the CRL" (RFC 5280, 5.1.2.3). -/
  issuer : Name
  /-- "This field indicates the issue date of this CRL" (RFC 5280, 5.1.2.4), with whether it is a UTCTime. -/
  thisUpdate : Bool × Moment
  /-- "This field indicates the date by which the next CRL will be issued" (RFC 5280, 5.1.2.5). -/
  nextUpdate : Option (Bool × Moment) := none
  /-- "When there are no revoked certificates, the revoked certificates list MUST be absent. Otherwise, revoked certificates are listed by their serial numbers" (RFC 5280, 5.1.2.6). -/
  revoked : Option (List RevokedEntry) := none
  /-- "If present, this field is a sequence of one or more CRL extensions" (RFC 5280, 5.1.2.7). -/
  extensions : Option (List Extension) := none
  signature : List Bool

/-- A list from its octets. -/
def RevocationList.read (own : ByteArray) (rules : Rules := .distinguished) : Result RevocationList := do
  let whole ← readAs "CertificateList" own rules
  let inside ← part whole "tbsCertList"
  let some signed := firstInside own | wrongShape "a list"
  let entry (one : Val) : Result RevokedEntry := do
    return { serial := ← integer (← part one "userCertificate"), date := ← choiceOfTime (← part one "revocationDate"), extensions := ← optional one "crlEntryExtensions" (each extensionOf) }
  return {
    encoded := own, signed, version := ((← optional inside "version" natural).getD 0) + 1
    innerAlgorithm := ← algorithmOf (← part inside "signature"), outerAlgorithm := ← algorithmOf (← part whole "signatureAlgorithm")
    issuer := ← nameOf (← part inside "issuer"), thisUpdate := ← choiceOfTime (← part inside "thisUpdate"), nextUpdate := ← optional inside "nextUpdate" choiceOfTime
    revoked := ← optional inside "revokedCertificates" (each entry), extensions := ← optional inside "crlExtensions" (each extensionOf), signature := ← bits (← part whole "signature") }

def RevocationList.all (own : RevocationList) : List Extension := own.extensions.getD []
def RevocationList.pick {α : Type} (own : RevocationList) (pick : Content → Option α) : Option α := pickContent own.all pick
def RevokedEntry.all (own : RevokedEntry) : List Extension := own.extensions.getD []
def RevokedEntry.pick {α : Type} (own : RevokedEntry) (pick : Content → Option α) : Option α := pickContent own.all pick

/-- "[A] monotonically increasing sequence number for a given CRL scope and CRL issuer" (RFC 5280, 5.2.3). -/
def RevocationList.number (own : RevocationList) : Option Nat := own.pick fun | .crlNumber one => some one | _ => none

/-- "The delta CRL indicator is a critical CRL extension that identifies a CRL as being a delta CRL", where "[t]he CRL number identifies the CRL, complete for a given scope, that was used as the starting
point in the generation of this delta CRL" (RFC 5280, 5.2.4). -/
def RevocationList.baseNumber (own : RevocationList) : Option Nat := own.pick fun | .deltaCrlIndicator one => some one | _ => none

def RevocationList.point (own : RevocationList) : Option IssuingDistributionPoint := own.pick fun | .issuingDistributionPoint one => some one | _ => none
def RevocationList.freshestCrl (own : RevocationList) : Option (List DistributionPoint) := own.pick fun | .freshestCrl one => some one | _ => none
def RevocationList.authorityKeyIdentifier (own : RevocationList) : Option AuthorityKeyIdentifier := own.pick fun | .authorityKeyIdentifier one => some one | _ => none

/-- The reason that stands in an entry, if one does. -/
def RevokedEntry.reason? (own : RevokedEntry) : Option Reason := own.pick fun | .crlReason one => some one | _ => none

/-- "The reasonCode is a non-critical CRL entry extension that identifies the reason for the certificate revocation" (RFC 5280, 5.3.1), and without it nothing is known: "If the reason code CRL entry
extension is not present, set the cert_status variable to the value unspecified" (RFC 5280, 6.3.3 i 2). -/
def RevokedEntry.reason (own : RevokedEntry) : Reason := own.reason?.getD .unspecified

/-- "[T]he date on which it is known or suspected that the private key was compromised or that the certificate otherwise became invalid" (RFC 5280, 5.3.2). -/
def RevokedEntry.invalidityDate (own : RevokedEntry) : Option Moment := own.pick fun | .invalidityDate one => some one | _ => none

/-- From when on the certificate was no good: when it was revoked. That it "became invalid" before, by the other date, "may be earlier than the revocation date in the CRL entry, which is the date at which the CA processed the revocation" (RFC 5280, 5.3.2), and it counts for whoever wants it to (`docs/open-points.md`). -/
def RevokedEntry.since (own : RevokedEntry) (regardsInvalidity : Bool := false) : Moment := if regardsInvalidity then own.invalidityDate.elim own.date.2 (min own.date.2) else own.date.2

/-- What lists and responses say of a time in the past, for somebody who looks at one: "[a] conforming implementation MAY also support validation with respect to some point in the past" (RFC 5280, 6.1). -/
structure Hindsight where
  /-- Whether lists and responses count that were made after the time in question. Then a list counts that had to be replaced after that time, and that was made before the certificate ended, for a later one doesn't have it any more: "[a]n entry MUST NOT be removed from the CRL until it appears on one regularly scheduled CRL issued beyond the revoked certificate's
  validity period" (RFC 5280, 3.3); and a response that was made after that time and before the certificate ended. -/
  takesLater : Bool := false
  /-- Whether, for a time in the past, a response counts as well that was made before it and that held then, as a list of before does that nothing had to replace yet. Somebody who keeps all that a check needs beside a document and then has the whole stamped got the responses before the stamp (see ISO 32000-2, 12.8.5.3). -/
  takesEarlier : Bool := false
  /-- Whether a revocation counts, by its time and the reason that stands there. One that came after something was signed doesn't always take that back (RFC 3161, 4 and B). -/
  counts : Moment → Option Reason → Bool := fun _ _ => true
  /-- Whether a certificate counts as revoked from the date on that its entry names as the one on which it "became invalid", if that is earlier (`RevokedEntry.since`). -/
  regardsInvalidity : Bool := false
  /-- By when such a list or response has to have been made, where that isn't the end of the certificate itself (see ISO 32000-2, 12.8.3.4.8: the end of the signer's). -/
  madeBy : Option Moment := none
  /-- Whether a list says nothing that doesn't say when there is a newer one: "Conforming CRL issuers MUST include the nextUpdate field in all CRLs", and "[t]he behavior of clients processing CRLs that omit nextUpdate is not specified by this profile" (RFC 5280, 5.1.2.5). -/
  listsNeedAnEnd : Bool := false

/-- The entries with the names of whoever issued their certificates: "If this extension is not present on the first entry in an indirect CRL, the certificate issuer defaults to the CRL issuer", and later
"if this extension is not present, the certificate issuer for the entry is the same as that for the preceding entry" (RFC 5280, 5.3.3). In a list that isn't indirect all are the
issuer's own. -/
def RevocationList.entries (own : RevocationList) : List (RevokedEntry × List GeneralName) :=
  let isIndirect := own.point.any (·.isIndirect)
  let rec go : List RevokedEntry → (issuer : List GeneralName) → List (RevokedEntry × List GeneralName)
    | [], _ => []
    | one :: more, issuer =>
      let issuer := if isIndirect then (one.pick fun | .certificateIssuer names => some names | _ => none).getD issuer else issuer
      (one, issuer) :: go more issuer
  go (own.revoked.getD []) [.directory own.issuer]

/-- What a complete list says, whether its issuer has signed it as it is or somebody has made it of one and its changes (RFC 5280, 5.2.4). Each entry has the names of its certificate's issuer beside it. -/
structure CompleteList where
  issuer : Name
  number : Option Nat
  thisUpdate : Bool × Moment
  nextUpdate : Option (Bool × Moment)
  point : Option IssuingDistributionPoint
  authorityKeyIdentifier : Option AuthorityKeyIdentifier
  entries : List (RevokedEntry × List GeneralName)

def RevocationList.complete (own : RevocationList) : CompleteList :=
  { issuer := own.issuer, number := own.number, thisUpdate := own.thisUpdate, nextUpdate := own.nextUpdate, point := own.point, authorityKeyIdentifier := own.authorityKeyIdentifier, entries := own.entries }

/-- The entry for a certificate: one with its serial number and with its issuer among the names, which "includes one or more names from the issuer field and/or issuer alternative name extension of the
certificate that corresponds to the CRL entry" (RFC 5280, 5.3.3). -/
def RevocationList.entryFor (prepare : Preparation) (own : RevocationList) (certificate : Certificate) : Option RevokedEntry :=
  let names := GeneralName.directory certificate.issuer :: certificate.issuerAltName.getD []
  (own.entries.find? fun (one, issuer) => one.serial = certificate.serial && issuer.any fun name => names.any (name.matches prepare)).map (·.1)

/-- The extensions of lists and entries that can be processed here (RFC 5280, 5.2 and 5.3). -/
def processedInLists : List (List Nat) := [35, 20, 27, 28, 46, 18].map ([2, 5, 29, ·]) ++ [[1, 3, 6, 1, 5, 5, 7, 1, 1]]
def processedInEntries : List (List Nat) := [21, 24, 29].map ([2, 5, 29, ·])

/-- Whether a list can say anything: "If a CRL contains a critical extension that the application cannot process, then the application MUST NOT use that CRL to determine the status of certificates. However,
applications may ignore unrecognized non-critical extensions" (RFC 5280, 5.2), and so for a critical extension of an entry (5.3); and its `signatureAlgorithm` "MUST contain the same algorithm identifier as the
signature field in the sequence tbsCertList" (5.1.1.2). An extension that is known and can't be read is one that can't be processed. -/
def RevocationList.wrong? (own : RevocationList) (recognizes : List Nat → Bool := fun _ => false) : Option Fault :=
  let wrong (known : List (List Nat)) (section_ : String) (all : List Extension) : Option Fault :=
    let ids := all.map (·.id)
    if ids.eraseDups.length != ids.length then some ⟨section_, "an extension is there twice"⟩
    else all.findSome? fun one =>
      if known.contains one.id then match one.content? with
        | some (.error why) => some why
        | _ => none
      else if one.isCritical && !recognizes one.id then some ⟨section_, s!"the critical extension {one.id} is not recognized"⟩ else none
  if own.innerAlgorithm != own.outerAlgorithm then some ⟨"RFC 5280, 5.1.1.2", "the two algorithms of the signature are not the same"⟩
  else if own.extensions.isSome && own.version != 2 then some ⟨"RFC 5280, 5.1.2.7", "a list of version 1 has extensions"⟩
  else (wrong processedInLists "RFC 5280, 5.2" own.all).orElse fun _ => (own.revoked.getD []).findSome? fun one => wrong processedInEntries "RFC 5280, 5.3" one.all

end Crypto.Pkix
