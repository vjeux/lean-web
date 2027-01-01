import Crypto.Ocsp.Accept
import Crypto.Pkix.Bundle
import Crypto.Pkix.Profile
import Crypto.Pkix.Search
import Crypto.Pkix.WriteKeys
import Crypto.Run.AllCurves
import Crypto.Run.Request

/-! # Certificates and paths, asked by a request -/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Pkix

/-- The certificates of a request, each as the octets of its DER. One that can't be read is none: whoever has one like that can't go on with it. -/
def certificatesOf (r : Json) (name : String) : Except String (List Pkix.Certificate) := do
  return (← r.getD name Json.arr? []).filterMap fun own => own.hex?.bind fun octets => (Pkix.Certificate.read octets).toOption

/-- An object identifier from its numbers with points between them. -/
def identifier? (own : Json) : Option (List Nat) := do ((← own.str?).splitOn ".").mapM String.toNat?

def fault (own : Asn1.Fault) : Json := .obj [("error", .str s!"{own.rule}: {own.what}")]

/-- How many issuers of lists can stand behind each other in a request (spec 063 FR16): PKITS has two. -/
def mostListIssuers : Nat := 4

/-- Whether there is a path from an anchor to a certificate: `certificate`, `anchors`, `others`, a time, `now`, in seconds from 1970 on, and if somebody asks for them the policies, the purpose and the name, the address or the address for mail that is wanted; with `needs the purpose` the last certificate has to have it by its own name, and no wildcard counts right below one of the names in `registries`.
`between` is how many certificates that are not self-issued can be between the two; `lists` are revocation lists, and with them every certificate has to be known not to be revoked, with `deltas` also by those that say what changed.
`strict` is for all that RFC 5280 demands of whoever makes certificates, `browser` for the algorithms and keys that one of the two takes, and `anchor` for what the anchor's own certificate says. The answer has the path, the policies that hold for it, and the notices and statements that come with these. -/
def certificatePath (r : Json) : Answer := do
  let now ← r.get "now" Json.int?
  match Pkix.Certificate.read (← bytes r "certificate") with
  | .error why => return fault why
  | .ok own =>
    let anchors := (← certificatesOf r "anchors").filterMap fun one => (TrustAnchor.ofCertificate one).map fun anchor => ({ anchor, certificate := some one } : Anchored)
    let policies ← match r.field? "policies" with
      | some all => (((all.arr?).getD []).mapM identifier?).elim (throw "a policy is an object identifier") pure
      | none => pure [anyPolicy]
    let purpose := (r.field? "purpose").bind identifier?
    let read := (← r.getD "lists" Json.arr? []).filterMap Json.hex?
    let lists := read.filterMap fun octets => (RevocationList.read octets).toOption
    -- Whoever asks for the profile wants lists that keep to it, too.
    let lists := if flag r "strict" then lists.filter fun list => !list.departures.any (·.isDemanded) else lists
    let responses := ((← r.getD "responses" Json.arr? []).filterMap Json.hex?).filterMap fun octets => match Ocsp.Response.read octets with
      | .ok (.basic own) => some own
      | _ => none
    let others ← certificatesOf r "others"
    let inputs (anchor : Anchored) : PathInputs :=
      let ofLists := if read.isEmpty then fun _ _ => if responses.isEmpty then .notRevoked else .undetermined else statusBy { now, useDeltas := flag r "deltas" } lists others anchor mostListIssuers []
      -- Responses of OCSP are asked first, and then the lists (RFC 9919, 4.1).
      let status := if responses.isEmpty then ofLists else fun issuer one => Ocsp.orElse (Ocsp.statusFrom responses now (others ++ anchor.certificate.toList) {} issuer one) fun _ => ofLists issuer one
      { now, anchor := anchor.anchor, policies, mostPairs := nat? r "pairs", inhibitsMapping := flag r "inhibits mapping", needsPolicy := flag r "needs a policy", inhibitsAnyPolicy := flag r "inhibits any policy", processesPolicies := !flag r "without policies", status, mostBetween := nat? r "between" }
    let wanted : Option Reference := (((r.field? "name").bind Json.str?).map .dns).orElse fun _ => (((r.field? "address").bind Json.hex?).map .ip).orElse fun _ => ((r.field? "mail").bind Json.str?).map .mail
    let registries := (← r.getD "registries" Json.arr? []).filterMap Json.str?
    if wanted.any (!own.isFor · (isRegistry := registries.contains)) then return fault ⟨"RFC 9525, 6", "the certificate is not for this name"⟩
    let rule : PathRule := { purpose, needsPurpose := flag r "needs the purpose", takesAnyPurpose := !flag r "needs the purpose", isStrict := flag r "strict", checksAnchor := flag r "anchor", usesAnchorsLimits := flag r "anchor" }
    let browser ← match (r.field? "browser").bind Json.str? with
      | none => pure {}
      | some "chromium" => pure (PathRule.chromium [])
      | some "firefox" => pure (PathRule.firefox [])
      | some other => throw s!"a browser {other}"
    let rule := { rule with takesSignature := browser.takesSignature, takesKey := browser.takesKey }
    match findPath inputs rule anchors others own with
    | .error why => return fault why
    | .ok (path, output) =>
      let qualifiers := (output.policies.flatMap (·.2)).eraseDups
      let notices := qualifiers.filterMap fun | .notice _ (some (_, text)) => some (.str (String.ofList (text.map Char.ofNat))) | _ => none
      let statements := qualifiers.filterMap fun | .cps uri => some (.str uri) | _ => none
      return .obj [("path", .arr (path.map fun one => Json.ofHex one.encoded)), ("policies", .arr (output.policies.map fun (one, _) => .str (".".intercalate (one.map toString)))),
        ("notices", .arr notices), ("statements", .arr statements)]

/-- Whether `signature` is one of `message` by a key, which is a SubjectPublicKeyInfo in DER, `spki`. The algorithm is the key's own, with the hash function of `hash` where it has none; the signature has the form that certificates have, or with `fixed`
two numbers of one length each, as IEEE 1363 writes them. -/
def keyVerify (r : Json) : Answer := do
  match publicKeyOfInfo (← bytes r "spki") with
  | .error why => return fault why
  | .ok key =>
    let (message, own) := (← bytes r "message", ← bytes r "signature")
    let hash ← if (r.field? "hash").isSome then some <$> signatureHash r else pure none
    let pair (n : Nat) : Option (Nat × Nat) := let size := Number.ceilDiv (Number.len n) 8; if own.size = 2 * size then some (toNatBE (own.extract 0 size), toNatBE (own.extract size (2 * size))) else none
    if flag r "fixed" then return .obj [("valid", .bool (match key, hash with
      | .ec .., some hash => key.point?.any fun (domain, point) => (pair domain.n).any fun (a, b) => Pkix.ecdsaVerify domain point hash message a b
      | .dsa (some domain) y, some hash => (pair domain.q).any (Dsa.verify domain hash y message)
      | _, _ => false))]
    let algorithm : Option SignatureAlgorithm := match key, hash with
      | .rsa (.pss (some parameters)) _, _ => some (.pss parameters)
      | .rsa _ _, some hash => (digests.find? fun one => one.hash.digest .empty == hash.digest .empty).map .pkcs1
      | .dsa _ _, some hash => some (.dsa hash)
      | .ec .., some hash => some (.ecdsa hash)
      | .ed25519 _, _ => some .ed25519
      | .ed448 _, _ => some .ed448
      | .mlDsa set _, _ => some (.mlDsa set)
      | .slhDsa set _, _ => some (.slhDsa set)
      | _, _ => none
    match algorithm with
    | none => return failed "no algorithm"
    | some algorithm => return .obj [("valid", .bool (verifies {} key algorithm message (bitsOfOctets own)))]

/-- `message` encrypted with RSAES-OAEP for a key, `spki`, with the parameters that the key says or the default ones, and with `seed` as what is drawn. -/
def keyEncrypt (r : Json) : Answer := do
  match publicKeyOfInfo (← bytes r "spki") with
  | .error why => return fault why
  | .ok key => match key.forOaep? with
    | none => return failed "not a key for RSAES-OAEP"
    | some (key, own) => return value? "ciphertext" (Rsa.oaepEncrypt key own.hash.hash (.mgf1 own.maskHash.hash) (← bytes r "message") own.label (← bytes r "seed")) "the message is too long, or the seed has another length than a hash"

/-- The signature of DSA with a number k that is given, and the public key of the private one (FIPS 186-4, 4.6 and 4.1). -/
def dsaSignature (r : Json) : Answer := do
  let domain : Dsa.Domain := ⟨← number r "p", ← number r "q", ← number r "g"⟩
  let x ← number r "x"
  match Dsa.sign domain (← signatureHash r) x (← number r "k") (← bytes r "message"), Dsa.publicKey domain x with
  | some (a, b), some y => return .obj [("r", ofNumber a), ("s", ofNumber b), ("y", ofNumber y)]
  | _, _ => return failed "no signature with these numbers"

def departuresAs (all : List Departure) : Json := .arr (all.map fun one => .obj [("section", .str one.section_), ("what", .str one.what), ("is demanded", .bool one.isDemanded)])

/-- Where a certificate departs from the profile of RFC 5280, 4, and with `issued` what it and one that it has signed don't have in common. -/
def certificateDepartures (r : Json) : Answer := do
  match Pkix.Certificate.read (← bytes r "certificate") with
  | .error why => return fault why
  | .ok own => return .obj [("departures", departuresAs (own.departures ++ (← certificatesOf r "issued").flatMap (departuresBetween own)))]

/-- The certificates of some octets, one or those of a message: each with its serial number. -/
def certificatesFrom (r : Json) : Answer := do
  match certificatesIn (← bytes r "octets") with
  | .error why => return fault why
  | .ok all => return .obj [("certificates", .arr (all.map fun one => .obj [("serial", .str (toString one.serial)), ("self-signed", .bool one.isSelfSigned), ("key identifier", .ofHex (one.key.identifier (flag r "short")))]))]

/-- Where a list departs from the profile of RFC 5280, 5: alone, beside a later one of the same issuer, `later`, for its issuer's certificate, `issuer`, and for certificates with a distribution point that leads to it, `certificates`. With
`later` as a delta list the answer also has the serial numbers that the two together revoke. -/
def listDepartures (r : Json) : Answer := do
  match RevocationList.read (← bytes r "list") with
  | .error why => return fault why
  | .ok own =>
    let later := (← r.getD "later" Json.arr? []).filterMap fun one => one.hex?.bind fun octets => (RevocationList.read octets).toOption
    let between := later.flatMap (listDeparturesBetween asciiOnly own)
    let issuers := (← certificatesOf r "issuer").flatMap (listDeparturesFrom · own)
    let ofCertificates := (← certificatesOf r "certificates").flatMap fun one => (one.crlDistributionPoints.getD []).flatMap (listDeparturesFor one · own)
    let together := later.foldl (fun all one => all.bind (combined asciiOnly · one)) (some own.complete)
    return .obj [("departures", departuresAs (own.departures ++ between ++ issuers ++ ofCertificates)),
      ("revoked", (together.map fun all => Json.arr (all.entries.map fun (one, _) => .obj ([("serial", .str (toString one.serial)), ("reason", .str ((Reason.names.find? (·.2 == one.reason)).elim "" (·.1))), ("on", .num one.date.2)] ++
        (one.invalidityDate.map fun own => ("invalid from", Json.num own)).toList))).getD .null)]

end Crypto.Run
