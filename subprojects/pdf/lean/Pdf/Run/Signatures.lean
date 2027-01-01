import Pdf.Interactive.Signature
import Pdf.Run.Files

/-!
# Forms and what is signed (spec 070 FR16)

What a document says of its signatures, which bytes each is about, what was changed since, and what its author asks of the next signer.
Whether a signature is that of its signer is for the standards that it is made by, whose answers come with the request, as `"signed"`: a
list with `{"holds", "time", "certificates"}` for the signatures in their order. Without them nobody knows it, and the verdict says so.
-/

namespace Pdf.Run.Signed

open Protocol (Json)
open Pdf.Signature

/-! ## Who answers for a signature -/

/-- What a request says of a signature: whether it is that of the signer for its bytes, the time of a stamp in it, and whether its
certificates were good then. -/
structure Known where
  holds : Option Bool := none
  time : Option Int := none
  certificates : Option Bool := none

def Known.read (json : Json) : Known :=
  let bool (name : String) : Option Bool := (json.field? name).bind Json.bool?
  { holds := bool "holds", time := (json.field? "time").bind Json.int?, certificates := bool "certificates" }

def verdictOf (what : String) : Option Bool → Verdict
  | some true => .valid
  | some false => .invalid what
  | none => .unknown what

def Known.verifier (known : Known) : Verifier where
  signature := fun _ _ _ _ => verdictOf "the signature" known.holds
  stampedTime? := fun _ => known.time
  certificates := fun _ _ _ _ _ => verdictOf "the certificates" known.certificates

def ofVerdict : Verdict → Json
  | .valid => .str "valid"
  | .invalid reason => .arr [.str "invalid", .str reason]
  | .unknown reason => .arr [.str "unknown", .str reason]

/-! ## A signature -/

def ofChange : Change → Json
  | .fieldValue name => .arr [.str "field", .str name]
  | .signing name => .arr [.str "signing", .str name]
  | change => .str (wordOf change)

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
  let place := file.place
  let known : List Known := (((request.field? "signed").bind Json.arr?).getD []).map Known.read
  let now := ((request.field? "now").bind Json.int?).getD 0
  let all ← file.signatures limits
  let shown ← (all.zipIdx).mapM fun ((field, role, signature), i) => do
    let said := signature.statement place
    -- The document as it was when somebody signed it.
    let before := (File.read (file.bytes.extract 0 signature.revisionEnd)).toOption
    let changes ← match before with | some before => changes before file limits | none => pure []
    let data ← validationData file signature limits
    let verdict := signature.verify place file.bytes ((known[i]?).getD {}).verifier (data.flatMap (·.certificates)) (data.flatMap (·.lists))
      (data.flatMap (·.answers)) now changes
    let isSeen := field.map fun (field : Field) => field.widgets.any fun (identifier, widget) =>
      match (place.find? widget "Rect").bind place.rectangle? with
      | some area => isSignatureShown place { identifier, type := "Widget", entries := widget, area }
      | none => false
    return Json.obj [("field", orNull (fun field => .str field.name) field), ("role", .str (wordOf role)),
      ("format", orNull (fun format => .str (wordOf format)) signature.format),
      ("deprecated", orNull ofVersion (signature.format.bind (·.deprecated?))),
      ("digests", .arr ((signature.format.map (·.digests)).getD [] |>.map fun (name, since, last) => .arr [.str name, ofVersion since,
        orNull ofVersion last])),
      ("keys", .arr ((signature.format.map (·.keys)).getD [] |>.map fun (name, most, since) => .arr [.str name,
        orNull (fun n => .num n) most, ofVersion since])),
      ("covers", .bool (signature.coversRevision file.bytes)), ("end", .num signature.revisionEnd),
      ("sum", orNull (fun bytes => .str (digits bytes)) (signature.digest? file.bytes .sha256)),
      ("handler", .str said.handler), ("terms", orNull (fun (text, isStrict) => .arr [orNull .str text, .bool isStrict])
        (signature.usageTerms? place)),
      ("name", orNull .str said.name), ("time", orNull ofDate said.time), ("location", orNull .str said.location),
      ("reason", orNull .str said.reason),
      ("contact", orNull .str said.contact), ("rules", .arr ((signature.rules place).map fun rule => .str (nameOf rule))),
      ("unknownRule", .bool (signature.hasUnknownRule place)), ("changes", .arr (changes.map ofChange)), ("seen", orNull .bool isSeen),
      ("key", .str signature.validationKey), ("data", .arr (data.map ofData)), ("verdict", ofVerdict verdict)]
  -- What whoever has the document open may do to it, if the signatures that hold are those of the request.
  let holds (signature : Signature) : Bool := (all.zipIdx).any fun ((_, _, one), i) =>
    one.contents == signature.contents && ((known[i]?).bind (·.holds)) == some true
  let may (change : Change) : Json := .arr [ofChange change, .bool (file.permitsChange holds change)]
  let (counts, said) := file.attestation
  return .obj [("all", .arr shown), ("may", .arr ([.fieldValue "", .signing "", .annotation, .pageFromTemplate, .other].map may)),
    ("attested", .obj [("text", orNull .str said), ("counts", .obj (counts.filterMap fun (key, value) => match place.follow value with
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
