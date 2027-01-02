import Pdf.Interactive.Verdict
import Pdf.Interactive.Verifier
import Pdf.Run.Files

/-!
# Forms and what is signed (spec 070 FR16)

What a document says of its signatures, which bytes each is about, what was changed since, and what its author asks of the next signer.
Whether a signature is that of its signer is for the standards that it is made by. With `"trust"` a request says whom they trust who ask (`trustOf`), and the library verifies each signature by these.
Without it the answers come with the request, as `"signed"`: a
list with `{"holds", "time", "certificates"}` for the signatures in their order, where `"certificates"` can be the last moment at which they were good.
Without both nobody knows it, and the verdict says so.
-/

namespace Pdf.Run.Signed

open Protocol (Json)
open Pdf.Signature

/-! ## Who answers for a signature -/

/-- What a request says of a signature: whether it is that of the signer for its bytes, the time of a stamp in it, and whether its
certificates are good, or until when they were. -/
structure Known where
  holds : Option Bool := none
  time : Option Int := none
  certificates : Option Bool := none
  lastly : Option Int := none

def Known.read (json : Json) : Known :=
  let bool (name : String) : Option Bool := (json.field? name).bind Json.bool?
  let number (name : String) : Option Int := (json.field? name).bind Json.int?
  { holds := bool "holds", time := number "time", certificates := bool "certificates", lastly := number "certificates" }

def verdictOf (what : String) : Option Bool → Verdict
  | some true => .valid
  | some false => .invalid what
  | none => .unknown what

/-- Whether its certificates are good at a time. -/
def Known.isGood? (known : Known) (time : ValidationTime) : Option Bool :=
  let moment := match time with | .now moment | .stamped moment => moment
  known.certificates <|> known.lastly.map fun last => decide (moment ≤ last)

/-- Who answers for the signatures of a document, each of which is known by its bytes. A stamp holds if the certificates of its signature do. -/
def verifier (all : List (ByteArray × Known)) : Verifier :=
  let of (contents : ByteArray) : Known := ((all.find? (·.1 == contents)).map (·.2)).getD {}
  { signature := fun _ contents _ _ => verdictOf "the signature" (of contents).holds
    stampedTime? := fun _ contents _ _ _ time => if (of contents).isGood? time = some true then (of contents).time else none
    certificates := fun _ contents _ _ _ time => verdictOf "the certificates" ((of contents).isGood? time) }

/-- Whom somebody trusts, from a request: certificates of `"anchors"` and of `"stamp anchors"` (those of stamps, if they are others), and the `"certificates"`, `"lists"` and `"answers"` that they have beside those of the document, all by their octets; `"unknown"` takes
certificates of which nobody can tell whether they were revoked. `"policies"` are those for signatures that they know, each with its `"document"` and with whether a signature `"holds"` by it, and `"stamps of"` the policies for stamps that count. -/
def trustOf (json : Json) : Trust :=
  let bytes (name : String) : List ByteArray := (((json.field? name).bind Json.arr?).getD []).filterMap Json.hex?
  let certificates (name : String) := (bytes name).filterMap fun own => (Crypto.Pkix.Certificate.read own).toOption
  let anchors (name : String) : List Crypto.Pkix.Anchored := (certificates name).filterMap fun one => (Crypto.Pkix.TrustAnchor.ofCertificate one).map fun anchor => { anchor, certificate := some one }
  let numbers (own : Json) : Option (List Nat) := do ((← own.str?).splitOn ".").mapM String.toNat?
  let policies : List KnownPolicy := (((json.field? "policies").bind Json.arr?).getD []).filterMap fun own => do
    return { id := ← (own.field? "policy").bind numbers, document := (own.field? "document").bind Json.hex?, allows := fun _ => ((own.field? "holds").bind Json.bool?).getD true }
  { anchors := anchors "anchors", stampAnchors := (json.field? "stamp anchors").map fun _ => anchors "stamp anchors", certificates := certificates "certificates"
    lists := (bytes "lists").filterMap fun own => (Crypto.Pkix.RevocationList.read own .basic).toOption
    answers := (bytes "answers").filterMap fun own => match Crypto.Ocsp.Response.read own .basic with | .ok (.basic own) => some own | _ => none
    takesUnknown := ((json.field? "unknown").bind Json.bool?).getD false, policies
    stamps := { policies := ((json.field? "stamps of").bind Json.arr?).map (·.filterMap numbers) } }

def ofVerdict : Verdict → Json
  | .valid => .str "valid"
  | .invalid reason => .arr [.str "invalid", .str reason]
  | .unknown reason => .arr [.str "unknown", .str reason]

/-! ## A signature -/

def ofChange : Change → Json
  | .fieldValue name => .arr [.str "field", .str name]
  | .fieldAdded name => .arr [.str "fieldAdded", .str name]
  | .fieldGone name => .arr [.str "fieldGone", .str name]
  | .signing name place => .arr [.str "signing", .str name, .str (wordOf place)]
  | .clearing name => .arr [.str "clearing", .str name]
  | .annotation doing => .arr [.str "annotation", .str doing.name]
  | .embeddedFile doing => .arr [.str "embeddedFile", .str doing.name]
  | change => .str (wordOf change)

/-- What a signature allows: `P` of its author, the fields that are locked, or the rights of a user. -/
def ofRule : ChangeRule → Json
  | .document permission => .arr [.str "document", .num permission]
  | .fields action names => .arr [.str "fields", .str action, words names]
  | .rights names => .arr [.str "rights", words names]

def ofTime : ValidationTime → Json
  | .now time => .arr [.str "now", .num time]
  | .stamped time => .arr [.str "stamped", .num time]

/-- What was used once to verify a signature, by how many there are of each kind. -/
def ofData (data : ValidationData) : Json :=
  .arr (([data.certificates, data.lists, data.answers].map fun all => .num all.length) ++ [orNull ofDate data.made,
    orNull (fun bytes => .num bytes.size) data.stamp])

def ofWish {α : Type} (of : α → Json) : Option (Wish α) → Json := orNull fun wish => .arr [of wish.value, .bool wish.isRequired]

/-- What the author of a field asks of its signer (tables 237 and 238), who can sign in some formats. -/
def ofSeeds (place : Place) (entries : Dictionary) (known : List String) : Json :=
  let own := SeedValues.read place entries
  .obj [("handler", ofWish .str own.handler), ("formats", ofWish words own.formats), ("takes", orNull .str (own.format known)),
    ("digests", ofWish words own.digests), ("version", ofWish (fun x => .str (near x)) own.version),
    ("reasons", ofWish (orNull words) own.reasons),
    ("permission", orNull (fun (n : Nat) => .num n) own.permission), ("stamp", ofWish .str own.timeStamp),
    ("attestations", ofWish words own.attestations),
    ("revocation", ofWish .bool own.revocation), ("locks", ofWish .str own.locksDocument), ("appearance", ofWish .str own.appearance),
    ("enrollment", orNull (fun (type, url) => .arr [.str type, .str url]) (enrollment? place own.certificate)),
    ("policy", orNull (fun (policy : SignaturePolicy) => .obj [("identifier", .str (digits policy.identifier)),
      ("digest", orNull (fun bytes => .str (digits bytes)) policy.digest), ("function", orNull .str policy.function),
      ("commitments", orNull words policy.commitments)]) (policy? place own.certificate))]

/-- A certificate that somebody could sign with, as a request has it. -/
def certificateOf (json : Json) : CertificateFacts :=
  let list (name : String) : List Json := ((json.field? name).bind Json.arr?).getD []
  let bytes (json : Json) : ByteArray := json.hex?.getD .empty
  { bytes := ((json.field? "bytes").map bytes).getD .empty, keyUsage := (list "keyUsage").map (· == .bool true)
    issuers := (list "issuers").map bytes
    policies := (list "policies").filterMap Json.str?
    subject := match json.field? "subject" with
      | some (.obj fields) => fields.filterMap fun (name, value) => value.str?.map (name, ·)
      | _ => [] }

/-- The formats that a signer can do whom nothing else is said of: those of table 260. -/
def allFormats : List String := ["ETSI.CAdES.detached", "adbe.pkcs7.detached", "adbe.pkcs7.sha1", "adbe.x509.rsa_sha1", "ETSI.RFC3161"]

/-- All signatures of a document in the order in which they were made, each with what the next revisions have changed since (12.8.1 to
12.8.4). -/
def signatures (request : Json) (file : File) : Json := orStop id do
  let known : List Known := (((request.field? "signed").bind Json.arr?).getD []).map Known.read
  let now := ((request.field? "now").bind Json.int?).getD 0
  let password := (request.field? "password").bind Json.str?
  let all ← file.signatures limits
  let known := (all.zipIdx).map fun ((_, _, signature), i) => (signature.contents, (known[i]?).getD {})
  let verifier := match request.field? "trust" with
    | some trust => (trustOf trust).verifier
    | none => verifier known
  let judged ← file.judge verifier now (File.read · limits password) limits
  let shown := judged.map fun { field, role, signature, signed, data, time, verdict } =>
    -- All that it says stands in the document as it was when somebody signed it.
    let place := match signed with | .ok (some signed) => signed.before.place | _ => file.place
    let said := signature.statement place
    let isSeen := field.map fun (field : Field) => field.widgets.any fun (identifier, widget) =>
      match (file.place.find? widget "Rect").bind file.place.rectangle? with
      | some area => isSignatureShown file.place { identifier, type := "Widget", entries := widget, area }
      | none => false
    let (rules, changes) : Json × Json := match signed with
      | .ok (some signed) => (.arr (signed.rules.map ofRule), .arr (signed.changes.map ofChange))
      | .ok none => (.null, .null)
      | .error stop => (.null, ofStop stop)
    Json.obj [("field", orNull (fun field => .str field.name) field), ("role", .str (wordOf role)),
      ("format", orNull (fun format => .str (wordOf format)) signature.format),
      ("deprecated", orNull ofVersion (signature.format.bind (·.deprecated?))),
      ("digests", .arr ((signature.format.map (·.digests)).getD [] |>.map fun (name, since, last) => .arr [.str name, ofVersion since,
        orNull ofVersion last])),
      ("keys", .arr ((signature.format.map (·.keys)).getD [] |>.map fun (name, most, since) => .arr [.str name,
        orNull (fun n => .num n) most, ofVersion since])),
      ("covers", .bool (signature.coversRevision file.bytes)), ("end", .num signature.revisionEnd),
      ("sum", orNull (fun bytes => .str (digits bytes)) (signature.digest? file.bytes .sha256)),
      ("handler", .str said.handler), ("version", orNull .num said.version),
      ("references", .arr ((signature.references place).map fun one =>
        .arr [.str one.method, orNull (fun (number, _) => .num number) one.data, orNull .str one.digest])), ("terms", orNull (fun (text, isStrict) => .arr [orNull .str text, .bool isStrict])
        (signature.usageTerms? place)),
      ("name", orNull .str said.name), ("time", orNull ofDate said.time), ("location", orNull .str said.location),
      ("reason", orNull .str said.reason),
      ("contact", orNull .str said.contact), ("rules", rules),
      ("unknownRule", .bool (signature.hasUnknownRule place)), ("changes", changes), ("at", ofTime time), ("seen", orNull .bool isSeen),
      ("key", .str signature.validationKey), ("data", .arr (data.map ofData)), ("verdict", ofVerdict verdict)]
  -- What whoever has the document open may do to it, by the signatures that hold.
  let holds (signature : Signature) : Bool := judged.any fun one => one.signature.contents == signature.contents && one.verdict = .valid
  let may (change : Change) : Json := .arr [ofChange change, .bool (file.permitsChange holds change)]
  let (counts, said) := file.attestation
  return .obj [("all", .arr shown),
    ("may", .arr ([.fieldValue "", .signing "" .there, .annotation .create, .pageFromTemplate, .other].map may)),
    ("uses", .arr (((["Copy", "Export", "Online", "SummaryView"].map ("Annots." ++ ·))
      ++ ["Import", "Export", "SubmitStandalone", "BarcodePlaintext", "Online"].map ("Form." ++ ·)).map fun name => .arr [.str name, .bool (file.permitsUse holds name)])),
    ("attested", .obj [("text", orNull .str said), ("counts", .obj (counts.filterMap fun (key, value) => match file.place.follow value with
      | .integer n => some (key, .num n)
      | _ => none))])]

/-! ## Forms (12.7) -/

/-- What a signature field asks for: the fields that are locked with it, what may be done to the document then, and the wishes of its
author. -/
def ofSigning (place : Place) (form : Form) (field : Field) (known : List String)
    (certificates : List CertificateFacts) : List (String × Json) :=
  if field.type place != "Sig" then []
  else
    let (lock, seeds) := field.signing place
    let locked := lock.map (lockedBy form place · none)
    [("locks", orNull (fun (fields, _) => words (fields.map (·.name))) locked),
      ("leaves", orNull (fun (n : Nat) => .num n) (locked.bind (·.2))), ("seeds", orNull (ofSeeds place · known) seeds),
      ("fit", .arr (certificates.map fun one => .bool (seeds.all fun seeds =>
        isAcceptable place (SeedValues.read place seeds).certificate one)))]

def form (request : Json) (file : File) : Json := match file.form? limits with
  | .error stop => ofStop stop
  | .ok none => .null
  | .ok (some form) =>
    let place := file.place
    let list (name : String) : Option (List Json) := (request.field? name).bind Json.arr?
    let known := ((list "formats").map (·.filterMap Json.str?)).getD allFormats
    let certificates := ((list "certificates").getD []).map certificateOf
    let (hasSignatures, isAppended) := form.signatures place
    .obj [("signed", .bool hasSignatures), ("appendOnly", .bool isAppended), ("fields", .arr (form.fields.map fun field => .obj ([
      ("name", .str field.name), ("type", .str (field.type place)), ("exported", .str (field.mappingName place)),
      ("value", orNull ofObject (field.value? place)), ("shown", .str (field.shownName place)),
      ("rich", orStop (orNull fun (text, style) => .arr [.str text, .str style]) (field.richValue? place limits)),
      ("options", .arr ((field.options place).map fun (value, text) => .arr [.str value, .str text])),
      ("selected", .arr ((field.selected place).map fun (i : Nat) => .num i)),
      ("widgets", .num field.widgets.length)] ++ ofSigning place form field known certificates))),
      ("xfa", orStop (fun packets => .arr (packets.map fun (name, bytes) => .arr [.str name, .num bytes.size])) (file.xfaPackets limits))]

end Pdf.Run.Signed
