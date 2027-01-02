import Crypto.Cms.Advanced
import Crypto.Run.Certificates

/-!
# What a signature says beside who made it, asked by a request

The attributes of EN 319 122-1 and of PKCS #9 in each signature of a message of CMS, what a message brings about revocation (RFC 5940), and a message that brings an answer of a responder.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Cms (Message SignedData AdvancedFacts Specification PolicyQualifier SignaturePolicy PolicyStore Kinded SignerAttributes OtherInformation)

private def dottedOf (own : List Nat) : Json := .str (".".intercalate (own.map toString))

private def optionalBytes (r : Json) (name : String) : Except String (Option ByteArray) := if (r.field? name).isSome then some <$> bytes r name else return none

/-- The characters of a text by their numbers, or what isn't a character of Unicode as U+FFFD. -/
private def textOf (own : List Nat) : Json := .str (String.ofList (own.map fun c => if h : c.isValidChar then Char.ofNatAux c h else '\uFFFD'))

private def shown {α : Type} (own : Option α) (show_ : α → Json) : Json := own.elim .null show_

/-- An identifier with the octets of its value. -/
private def kinded (own : Kinded) : Json := .obj [("id", dottedOf own.1), ("value", shown own.2 .ofHex)]

private def specification : Specification → Json
  | .id own => dottedOf own
  | .uri own => .obj [("uri", .str own)]

/-- The numbers of an organization's notices, and a text. -/
private def notice (reference : Option (List Nat × List Int)) (text : Option (List Nat)) : List (String × Json) :=
  [("organization", shown reference (textOf ·.1)), ("numbers", shown reference fun own => .arr (own.2.map .num)), ("text", shown text textOf)]

private def qualifier : PolicyQualifier → Json
  | .uri own => .obj [("uri", .str own)]
  | .notice reference text => .obj [("notice", .obj (notice reference text))]
  | .specification own => .obj [("specification", specification own)]

/-- The policy, and whether a `document` in the request is that of it (EN 319 122-1, 5.2.9.1). -/
private def policy (document : Option ByteArray) (own : SignaturePolicy) : Json :=
  .obj ([("id", dottedOf own.id), ("algorithm", dottedOf own.algorithm.algorithm), ("digest", shown own.digest .ofHex), ("qualifiers", .arr (own.qualifiers.map qualifier))] ++ (document.map fun one => ("is the document", Json.bool (own.isOf one).toBool)).toList)

private def store (own : PolicyStore) : Json := .obj [("specification", specification own.specification), ("document", match own.document with | .ok own => .ofHex own | .error uri => .obj [("uri", .str uri)])]

private def attributes (own : SignerAttributes) : Json := .obj [
  ("claimed", .arr (own.claimed.map fun one => .obj [("type", dottedOf one.type), ("values", .arr (one.values.map .ofHex))])), ("certificates", .arr (own.certificates.map .ofHex)), ("other certificates", .arr (own.otherCertificates.map kinded)),
  ("assertions", .arr (own.assertions.map kinded))]

/-- What is there of them, by the names of the attributes. -/
private def facts (document : Option ByteArray) (own : AdvancedFacts) : List (String × Json) :=
  let all : List (String × Option Json) := [
    ("commitment", own.commitment.map fun one => .obj [("id", dottedOf one.id), ("qualifiers", .arr (one.qualifiers.map kinded))]), ("type of the content", own.mimeType.map .str),
    ("location", own.location.map fun one => .obj [("country", shown one.country textOf), ("locality", shown one.locality textOf), ("address", shown one.address fun all => .arr (all.map textOf))]), ("signer", own.signer.map attributes),
    ("stamp of the content", own.contentStamp.map fun one => .num one.info.time.second), ("policy", own.policy.map (policy document)), ("stored policy", own.policyStore.map store),
    ("notices", if own.notices.isEmpty then none else some (.arr (own.notices.map fun (reference, text) => .obj (notice reference text)))),
    ("hints", own.hints.map fun one => .obj [("type", dottedOf one.type), ("description", shown one.description textOf)]), ("refers to", own.reference.map fun one => .obj [("type", dottedOf one.type), ("identifier", .ofHex one.identifier), ("signature", .ofHex one.signature)]),
    ("identifier", own.identifier.map .ofHex)]
  all.filterMap fun (name, one) => one.map (name, ·)

/-- What the attributes of each signature of a message say, and those of the signatures on it, or what is wrong with them (EN 319 122-1, 5; RFC 2985, 5.3 and 5.6). `content` is given where the message has none, and `document` is that of a policy. With a `refers to`, which is another message, whether each signature there is the one that a reference in
this message means (EN 319 122-1, 5.2.11). -/
def cmsAttributes (r : Json) : Answer := do
  let document ← optionalBytes r "document"
  let other := (← optionalBytes r "refers to").bind fun own => match (Message.read own).toOption with | some (.signed own) => some own | _ => none
  match Message.read (← bytes r "message") with
  | .error why => return fault why
  | .ok (.signed own) => match own.advancedFacts (← optionalBytes r "content") with
    | .error why => return fault why
    | .ok all => return .obj [("signatures", .arr (all.map fun (one, on) =>
        let means := (do let (link, other) := (← one.reference, ← other); return other.signers.map fun signer => Json.bool ((link.isOf other.content.type signer).toOption.getD false) : Option (List Json))
        .obj (facts document one ++ (if on.isEmpty then [] else [("countersignatures", .arr (on.map fun one => .obj (facts document one)))]) ++ (means.map fun all => ("means", Json.arr all)).toList)))]
  | .ok _ => return failed "the message isn't signed"

/-- What a message brings about revocation beside lists (RFC 5940): answers of responders, each by its octets and time, exchanges of SCVP, and other formats by their identifiers. With an `answer`, a message of certificates and lists that brings it. -/
def cmsRevocation (r : Json) : Answer := do
  if let some own ← optionalBytes r "answer" then
    return match (do let one ← Cms.ocspForMessage (← Ocsp.Response.read own); (Message.signed (SignedData.ofMaterial { lists := some [one] })).write : Asn1.Result ByteArray) with
      | .ok own => .obj [("message", .ofHex own)]
      | .error why => fault why
  match Message.read (← bytes r "message") with
  | .error why => return fault why
  | .ok (.signed own) =>
    let evidence := ({} : Pkix.Evidence).withMaterial own.material
    return .obj [("certificates", .num evidence.certificates.length), ("lists", .num evidence.lists.length), ("answers", .num evidence.responses.length),
      ("others", match own.material.otherInformation with
        | .error why => fault why
        | .ok all => .arr (all.map fun
          | .response own => .obj [("made", .num own.producedAt), ("about", .num own.responses.length)]
          | .exchange own => .obj [("request", .bool own.request.isSome), ("signers", .num own.response.signers.length)]
          | .other format => dottedOf format))]
  | .ok _ => return failed "the message isn't signed"

def ofAttributes : List (String × (Json → Answer)) := [("cms attributes", cmsAttributes), ("cms revocation", cmsRevocation)]

end Crypto.Run
