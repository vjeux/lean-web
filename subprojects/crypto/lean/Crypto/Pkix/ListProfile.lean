import Crypto.Pkix.Profile
import Crypto.Pkix.Revocation

/-!
# Where a list of revoked certificates departs from the profile

What RFC 5280, 5 asks of whoever makes lists, as far as a list shows it, alone and beside another one. Which certificates are revoked is found without that (`Crypto.Pkix.Revocation`).
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-- What is wrong with an issuing distribution point (RFC 5280, 5.2.5): "Conforming CRLs issuers MUST set the onlyContainsAttributeCerts boolean to FALSE", and "MUST NOT issue CRLs where the DER encoding of the issuing
distribution point extension is an empty sequence. That is, if onlyContainsUserCerts, onlyContainsCACerts, indirectCRL, and onlyContainsAttributeCerts are all FALSE, then either the distributionPoint field or the
onlySomeReasons field MUST be present"; and by A.2 "at most one of onlyContainsUserCerts, onlyContainsCACerts, and onlyContainsAttributeCerts may be set to TRUE". -/
def wrongIssuingPoint (own : IssuingDistributionPoint) : List Departure :=
  when own.onlyAttributeCerts "5.2.5" "the list is for attribute certificates"
    ++ when (!own.onlyUserCerts && !own.onlyCaCerts && !own.isIndirect && !own.onlyAttributeCerts && own.name.isNone && own.someReasons.isNone) "5.2.5" "the issuing distribution point says nothing"
    ++ when (1 < ([own.onlyUserCerts, own.onlyCaCerts, own.onlyAttributeCerts].filter id).length) "A.2" "the list is for two kinds of certificates alone"

/-- What is wrong with an entry of a list. `isDelta` is whether the list is a delta CRL. -/
def RevokedEntry.departures (own : RevokedEntry) (isDelta : Bool) : List Departure :=
  let reason := own.pick fun | .crlReason one => some one | _ => none
  -- "[T]he reason code CRL entry extension SHOULD be absent instead of using the unspecified (0) reasonCode value. The removeFromCRL (8) reasonCode value may only appear in delta CRLs" (5.3.1).
  recommended (reason == some .unspecified) "5.3.1" "an entry says that its reason is not specified" ++ when (reason == some .removeFromCRL && !isDelta) "5.3.1" "an entry is removed from a complete list"
    -- "CRL issuers MUST mark this extension as critical since an implementation that ignored this extension could not correctly attribute CRL entries to certificates" (5.3.3); the other two are "non-critical" (5.3.1
    -- and 5.3.2). "Conforming CRL issuers MUST include in this extension the distinguished name (DN) from the issuer field of the certificate" (5.3.3).
    ++ own.all.flatMap fun one => match one.content? with
      | some (.ok (.crlReason _)) => when one.isCritical "5.3.1" "a reason is critical"
      | some (.ok (.invalidityDate _)) => when one.isCritical "5.3.2" "an invalidity date is critical"
      | some (.ok (.certificateIssuer names)) => when (!one.isCritical) "5.3.3" "the issuer of an entry's certificate is not critical" ++
          when (!names.any fun | .directory _ => true | _ => false) "5.3.3" "the issuer of an entry's certificate has no distinguished name"
      | _ => []

/-- Where a list departs from the profile. -/
def RevocationList.departures (own : RevocationList) : List Departure :=
  let isUtcWrong (time : Bool × Moment) : Bool := time.1 != decide (time.2 < momentAt 2050 1 1 0 0 0)
  let entries := own.revoked.getD []
  let point := own.point
  let isDelta := own.baseNumber.isSome
  -- "When CRLs are issued, the CRLs MUST be version 2 CRLs, include the date by which the next CRL will be issued in the nextUpdate field […], include the CRL number extension […], and include the authority key identifier
  -- extension" (RFC 5280, 5; 5.1.2.1, 5.1.2.5, 5.2, 5.2.1 and 5.2.3).
  when (own.version != 2) "5.1.2.1" "the list is not of version 2" ++ when own.nextUpdate.isNone "5.1.2.5" "the list doesn't say when the next one comes" ++ when own.number.isNone "5.2.3" "the list has no number"
    -- "Conforming CRL issuers MUST use the key identifier method, and MUST include this extension in all CRLs issued" (5.2.1).
    ++ when (own.authorityKeyIdentifier.bind (·.key)).isNone "5.2.1" "the list has no key identifier"
    ++ when (own.innerAlgorithm != own.outerAlgorithm) "5.1.1.2" "the two algorithms of the signature are not the same" ++ when own.issuer.isEmpty "5.1.2.3" "the issuer has no name"
    ++ wrongAlgorithm own.outerAlgorithm own.signature ++ own.issuer.flatten.flatMap wrongAttribute
    ++ recommended (hasOtherStrings own.issuer) "5.1.2.3" "a string of the issuer's name is no PrintableString and no UTF8String"
    -- "CRL issuers conforming to this profile MUST encode thisUpdate as UTCTime for dates through the year 2049" and "as GeneralizedTime for dates in the year 2050 or later" (5.1.2.4), and so for the others (5.1.2.5
    -- and 5.1.2.6).
    ++ when (isUtcWrong own.thisUpdate || own.nextUpdate.any isUtcWrong || entries.any (isUtcWrong ·.date)) "5.1.2.4" "a date is in the wrong one of the two types"
    -- "When there are no revoked certificates, the revoked certificates list MUST be absent" (5.1.2.6).
    ++ when (own.revoked.any (·.isEmpty)) "5.1.2.6" "a list without entries is there and empty"
    ++ when (own.number.any (2 ^ 159 ≤ ·)) "5.2.3" "the number has more than 20 octets"
    -- "If a CRL includes an issuingDistributionPoint extension with onlySomeReasons present, then every certificate in the scope of the CRL that is revoked MUST be assigned a revocation reason other than unspecified", though
    -- "there is no requirement to include the reasonCode CRL entry extension" (5.2.5).
    ++ when (point.any (·.someReasons.isSome) && entries.any fun one => (one.pick fun | .crlReason own => some own | _ => none) == some .unspecified) "5.2.5" "an entry of a list for some reasons has none"
    ++ own.all.flatMap (fun one => match one.content? with
      -- What has to be critical and what must not be (5.2.1 to 5.2.7): "CRL issuers conforming to this profile […] MUST mark this extension as non-critical" (5.2.3).
      | some (.ok (.crlNumber _)) => when one.isCritical "5.2.3" "the number is critical"
      | some (.ok (.authorityKeyIdentifier _)) => when one.isCritical "5.2.1" "the authority key identifier is critical"
      | some (.ok (.deltaCrlIndicator _)) => when (!one.isCritical) "5.2.4" "the delta CRL indicator is not critical"
      | some (.ok (.issuingDistributionPoint own)) => when (!one.isCritical) "5.2.5" "the issuing distribution point is not critical" ++ wrongIssuingPoint own
      | some (.ok (.issuerAltName _)) => recommended one.isCritical "5.2.2" "the issuer alternative name is critical"
      -- "Conforming CRL issuers MUST mark this extension as non-critical. This extension MUST NOT appear in delta CRLs. […] The reasons and cRLIssuer fields MUST be omitted from this CRL extension" (5.2.6).
      | some (.ok (.freshestCrl points)) => when one.isCritical "5.2.6" "the freshest CRL extension is critical" ++ when isDelta "5.2.6" "a delta list says where there is a fresher one"
          ++ when (points.any fun point => point.reasons.isSome || point.crlIssuer.isSome) "5.2.6" "the freshest CRL extension has reasons or an issuer"
      -- "This CRL extension MUST be marked as non-critical. When present in a CRL, this extension MUST include at least one AccessDescription specifying id-ad-caIssuers as the accessMethod. […] Access method types other
      -- than id-ad-caIssuers MUST NOT be included. At least one instance of AccessDescription SHOULD specify an accessLocation that is an HTTP [RFC2616] or LDAP [RFC4516] URI" (5.2.7).
      | some (.ok (.authorityInfoAccess all)) => when one.isCritical "5.2.7" "the authority information access extension is critical"
          ++ when (all.any (·.method != accessMethod 2)) "5.2.7" "the list says something else than where its issuer's certificates are"
          ++ recommended (wrongContent.noneByUri all (accessMethod 2)) "5.2.7" "nothing says where the issuer's certificates are by HTTP or LDAP"
      | _ => [])
    ++ entries.flatMap (·.departures isDelta)

/-- What two lists of one issuer have to have in common (RFC 5280, 5.2.3 and 5.2.4): "if the this update field (Section 5.1.2.4) in the two CRLs are not identical, the CRL numbers MUST be different"; one of a time that is
later has the greater number, for it is "a monotonically increasing sequence number"; and "The referenced base CRL and the delta CRL MUST omit the issuing distribution point extension or contain identical issuing
distribution point extensions", with the same key: "the CRL issuer MUST use the same private key to sign the delta CRL and any complete CRL that it can be used to update", which their key identifiers show. And "the revocation date
SHOULD NOT precede the date of issue of earlier CRLs" (5.3.2), for an entry that the earlier list has not. -/
def listDeparturesBetween (prepare : Preparation) (complete other : RevocationList) : List Departure :=
  let sameScope := match complete.point, other.point with
    | none, none => true
    | some own, some of => own.same prepare complete.issuer of
    | _, _ => false
  when (sameScope && complete.thisUpdate.2 != other.thisUpdate.2 && complete.number.isSome && complete.number == other.number) "5.2.3" "two lists of different times have the same number"
    ++ when (sameScope && complete.thisUpdate.2 < other.thisUpdate.2 && (match complete.number, other.number with | some n, some m => m < n | _, _ => false)) "5.2.3" "a later list has a smaller number"
    ++ when (other.baseNumber.isSome && other.baseNumber == complete.number && !sameScope) "5.2.4" "a delta list has another scope than its base"
    ++ when (other.baseNumber.isSome && other.baseNumber == complete.number && complete.authorityKeyIdentifier.bind (·.key) != other.authorityKeyIdentifier.bind (·.key)) "5.2.4" "a delta list is signed with another key than its base"
    ++ recommended (sameScope && complete.thisUpdate.2 < other.thisUpdate.2 && other.entries.any fun (one, names) => one.date.2 < complete.thisUpdate.2 &&
      !complete.entries.any fun (older, its) => older.serial = one.serial && its.any fun name => names.any (name.matches prepare)) "5.3.2" "a later list has an entry from before the earlier one, which hasn't got it"

/-- What the certificate of a list's issuer and the list have to have in common: "When the subject of the certificate is a CRL issuer, the subject field MUST be encoded in the same way as it is encoded in the issuer field (Section 5.1.2.3) in all
CRLs issued by the subject CRL issuer" (RFC 5280, 4.1.2.6), and the key identifier is that of "the CRL signer's certificate" (5.2.1). -/
def listDeparturesFrom (issuer : Certificate) (list : RevocationList) : List Departure :=
  when (issuer.subject != list.issuer) "4.1.2.6" "the issuer's name is not written as in its certificate"
    ++ when (match issuer.subjectKeyIdentifier, list.authorityKeyIdentifier.bind (·.key) with | some own, some of => own != of | _, _ => false) "5.2.1" "the key identifier is not the one that the issuer has"

/-- What a certificate and a list for it have to have in common (RFC 5280, 4.2.1.13 and 5.2.5). `point` is the distribution point of the certificate that leads to the list: "The encoding of the name in the cRLIssuer field MUST be exactly the same as the
encoding in issuer field of the CRL"; "If the DistributionPoint omits the reasons field, the CRL MUST include revocation information for all reasons"; the list's point "MUST include at least one of names from the corresponding distributionPoint
field […] of every certificate that is within the scope of this CRL. The identical encoding MUST be used"; and for a list of one kind of certificates "the scope of the CRL MUST NOT include any version 1 or version 2 certificates". -/
def listDeparturesFor (certificate : Certificate) (point : DistributionPoint) (list : RevocationList) : List Departure :=
  let own := list.point.getD {}
  when (point.crlIssuer.any fun names => !names.any (GeneralName.isIdentical (.directory list.issuer))) "4.2.1.13" "the list's issuer is not written as in the distribution point"
    ++ when (point.reasons.isNone && own.someReasons.isSome) "4.2.1.13" "the list is for some reasons, and the distribution point for all"
    ++ when (match own.name, point.name with
      | some its, some of =>
        let names := of.names point.crlIssuer certificate.issuer
        !(its.names none list.issuer).any fun one => names.any one.isIdentical
      | _, _ => false) "5.2.5" "no name of the list's distribution point is written as in the certificate"
    ++ when ((own.onlyUserCerts || own.onlyCaCerts) && certificate.version != 3) "5.2.5" "a list for one kind of certificates is for one of version 1 or 2"

/-- The complete list that a delta list makes of another one: "An application that supports delta CRLs MUST be able to construct a current complete CRL by combining a previously issued complete CRL and the most current delta
CRL" (RFC 5280, 5.2.4). An entry of the delta list takes the place of one for the same certificate, and with `removeFromCRL` there is none any more. "[T]he resulting locally constructed CRL has the CRL number specified in
the CRL number extension found in the delta CRL", "the thisUpdate and nextUpdate times specified in the corresponding fields of the delta CRL", and "inherits the issuing distribution point from the delta CRL". `none` where the
two can't be combined (`isDeltaOf`). Nobody has signed the whole, and it can be combined again: an application "MAY also be able to construct a current complete CRL by combining a previously locally constructed complete CRL and the
current delta CRL". -/
def combined (prepare : Preparation) (complete : CompleteList) (delta : RevocationList) : Option CompleteList :=
  if !isDeltaOf prepare complete delta then none
  else
    let isSame (a b : RevokedEntry × List GeneralName) : Bool := a.1.serial = b.1.serial && a.2.any fun name => b.2.any (name.matches prepare)
    let kept := complete.entries.filter fun one => !delta.entries.any (isSame one)
    some { complete with number := delta.number, thisUpdate := delta.thisUpdate, nextUpdate := delta.nextUpdate, point := delta.point, entries := kept ++ delta.entries.filter (·.1.reason != .removeFromCRL) }

end Crypto.Pkix
