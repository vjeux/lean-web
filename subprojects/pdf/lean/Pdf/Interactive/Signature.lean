import Crypto.Der.Write
import Crypto.Hash.Function
import Crypto.Ocsp.Message
import Crypto.Pkix.RevocationList
import Pdf.Interactive.Form

/-!
# Signatures of documents (ISO 32000-2, 12.8)

A signature says that a document is as it was when somebody signed it. What PDF has to do with it is here: which bytes are signed, what may
be changed afterwards, and which certificates come with it. The signature itself is for the standards that it is made by (RFC 5652, RFC
8017, RFC 3161, ETSI EN 319 122): `Verifier` stands for them (12.8.1: 0x43feb012, 0x9989c985, 0xf1d918cd, 0x7f5eb1c4, 0x1beb845d,
0x019e5075; 12.8.3.3.1, 0x9e59da9d; 12.8.3.4.3: 0x07e4c755, 0xc2841456, 0x4644ef5d; 12.8.3.4.4, 0x80c63125).

Told to whoever signs or writes files: 12.8.1: 0xdd953cb4, 0x7786ff42, 0xc175bdaf, 0xc01270ad, 0xe02e0398, 0x902396ac, 0xa01deadb,
0x10c49492; 12.8.2.2.1, 0x4fa35bcd; 12.8.2.3, 0x5b350987; 12.8.2.4: 0x2c0283f3, 0x06a8b700, 0x9e62ff98, 0xb1075bf1, 0xa4ecf879, 0x8f40a7c9,
0x8b7f5937; 12.8.3.1: 0xbb3d18f0, 0x01f783ff; 12.8.3.3.1: 0x4f3bad91, 0xf5def355, 0xc7968d6c, 0xa5eba2f9, 0x5f2f1975, 0xd9bc1284,
0xd0a6913e; 12.8.3.4.3, 0x147fc328; 12.8.3.4.4, 0x1a32c10c; 12.8.4.2: 0x93dc8b5b, 0xe6fac5e9, 0x4326b53d, 0x411a1d38; 12.8.4.3: 0x99ac9758,
0x6b609e3f; 12.8.4.4: 0xfb3182ce, 0x53d25ff9; 12.8.5.2, 0xdb95ec42; 12.8.5.3: 0x1ffcc4f9, 0x5e3be186; 12.8.7: 0x4b7b0a8a, 0x5dd4fe02,
0x2bbd141a; table 255: 0x9efecfb6, 0x43ed0f8b, 0x588f3b81, 0x3cb8622d, 0xb23613f0, 0x54bb677c, 0xcc986de4, 0x2e19c6a6, 0xc2e8ac6a,
0x371564c4, 0x906d713e, 0x6dbadea2, 0x7d317624.
-/

namespace Pdf

/-- A part of a file, by where it begins and how long it is. -/
structure ByteSpan where
  start : Nat
  length : Nat
deriving Repr, DecidableEq, Inhabited

/-- How a signature is written (table 260; 12.8.3.1, 0x4f59f00d; 12.8.3.3.1: 0x20b7ae77, 0xca442bf2, 0x3a844adc, 0x3a33e45f, 0x6c67e36e,
0x09a20174). The signature dictionary has nothing for these that the signature itself says (12.8.3.4.2: 0x68684fda, 0xd725951a; 12.8.3.4.3:
0x8706f094, 0xca1b426b; 12.8.3.4.4, 0x69b0a871; table 255: 0x3bf683a7, 0xeba99577). -/
inductive SignatureFormat where
  /-- `adbe.x509.rsa_sha1`: PKCS #1 over a SHA-1 digest, with the certificates in `Cert` (12.8.3.2: 0xd639a2a3, 0x0f06daad; 12.8.3.3.1,
  0xc5d3949a). -/
  | rsaSha1
  /-- `adbe.pkcs7.detached`: CMS over the bytes themselves, which it does not have in it. -/
  | cmsDetached
  /-- `adbe.pkcs7.sha1`: CMS over the SHA-1 digest of the bytes, which it has in it. -/
  | cmsSha1
  /-- `ETSI.CAdES.detached` (12.8.3.4). -/
  | cades
  /-- `ETSI.RFC3161`: a time stamp for the whole document (12.8.5). -/
  | timestamp
deriving Repr, DecidableEq, Inhabited

def SignatureFormat.of? : String → Option SignatureFormat
  | "adbe.x509.rsa_sha1" => some rsaSha1
  | "adbe.pkcs7.detached" => some cmsDetached
  | "adbe.pkcs7.sha1" => some cmsSha1
  | "ETSI.CAdES.detached" => some cades
  | "ETSI.RFC3161" => some timestamp
  | _ => none

/-- The hash functions that a format can have, each with the version that it came with and, for SHA-1, the one since which nobody ought to
use it (table 260, note d): for PKCS #1 the object itself says which one it is, whatever the name of the format says, and the format with a
digest inside always has SHA-1 there. -/
def SignatureFormat.digests : SignatureFormat → List (String × Version × Option Version)
  | cmsSha1 => [("SHA1", ⟨1, 3⟩, none)]
  | rsaSha1 => ("SHA1", ⟨1, 3⟩, none) :: others
  | _ => ("SHA1", ⟨1, 3⟩, some ⟨2, 0⟩) :: others
where
  others : List (String × Version × Option Version) :=
    [("SHA256", ⟨1, 6⟩, none), ("SHA384", ⟨1, 7⟩, none), ("SHA512", ⟨1, 7⟩, none), ("RIPEMD160", ⟨1, 7⟩, none)]

/-- Since when nobody ought to write a format (table 260, note c). Files that have it are read as before (3, 0xa0df8dd8). -/
def SignatureFormat.deprecated? : SignatureFormat → Option Version
  | rsaSha1 | cmsSha1 => some ⟨2, 0⟩
  | _ => none

/-- spec 070 FR16: since 2.0 nobody ought to use SHA-1, be it by its own name or in the format, and no other hash function ends (table 260). -/
theorem sha1_ends_with_two : ∀ format ∈ [SignatureFormat.rsaSha1, .cmsDetached, .cmsSha1, .cades, .timestamp],
    (format.deprecated? = some ⟨2, 0⟩ ∨ format.digests.lookup "SHA1" = some (⟨1, 3⟩, some ⟨2, 0⟩))
      ∧ ∀ digest ∈ format.digests, digest.1 ≠ "SHA1" → digest.2.2 = none := by decide +kernel

/-- The kinds of keys that a format can have, each with its greatest size in bits and since when (table 260). An elliptic curve has none. -/
def SignatureFormat.keys : SignatureFormat → List (String × Option Nat × Version)
  | cmsSha1 => [("RSA", some 1024, ⟨1, 3⟩), ("RSA", some 4096, ⟨1, 5⟩), ("DSA", some 4096, ⟨1, 6⟩)]
  | rsaSha1 => [("RSA", some 1024, ⟨1, 3⟩), ("RSA", some 4096, ⟨1, 5⟩)]
  | _ => [("RSA", some 1024, ⟨1, 3⟩), ("RSA", some 4096, ⟨1, 5⟩), ("DSA", some 4096, ⟨1, 6⟩), ("ECDSA", none, ⟨2, 0⟩)]

/-- A signature dictionary (12.8.1, 0xf386b069; table 255). What is in it is by RFC 2315, FIPS 186-4, FIPS 180-4, EN 319 122 and EN 319 142
(4.2: 0xea360b6a, 0xfa1accc8, 0x464dbf9d, 0xc3e4b148, 0x24107f08). -/
structure Signature where
  entries : Dictionary
  format : Option SignatureFormat
  /-- `Contents` (0x01ce05d6, 0x8d6e6c64, 0x49183204 in 12.8.3.3.1, 0x2276cd11 in 12.8.3.4.2). -/
  contents : ByteArray
  /-- `ByteRange` (0x98bec316, 0x7eafb744). -/
  ranges : List ByteSpan
  /-- The certificates in `Cert`, the signer's own first (0xeb8e97a2, 0xaa69c209). -/
  certificates : List ByteArray

namespace Signature

def read (place : Place) (entries : Dictionary) : Signature :=
  let get := Gen.Signature.get place entries
  let string (object : Object) : Option ByteArray := match place.follow object with | .string bytes => some bytes | _ => none
  let rec spans : List Object → Option (List ByteSpan)
    | [] => some []
    | start :: length :: rest => match place.follow start, place.follow length with
      | .integer start, .integer length =>
        if 0 ≤ start && 0 ≤ length then (spans rest).map (⟨start.toNat, length.toNat⟩ :: ·) else none
      | _, _ => none
    | _ => none
  let format := SignatureFormat.of? (nameIn (get Gen.Signature.SubFilter))
  { entries, format
    contents := ((get Gen.Signature.Contents).bind string).getD .empty
    ranges := match get Gen.Signature.ByteRange with | some (.array items) => (spans items).getD [] | _ => []
    -- All other formats that are known have the certificates in themselves, and nothing here counts (0x88e5aa99, 0x6da341e8).
    certificates := match format, get Gen.Signature.Cert with
      | some .cmsDetached, _ | some .cmsSha1, _ | some .cades, _ | some .timestamp, _ => []
      | _, some (.array items) => items.filterMap string
      | _, some one => (string one).toList
      | _, none => [] }

/-! ## Which bytes are signed (12.8.1) -/

/-- The bytes that a signature is about (0x83e0efb6), one part after the other. -/
def signedBytes? (signature : Signature) (file : ByteArray) : Option ByteArray :=
  if signature.ranges.isEmpty || signature.ranges.any fun span => file.size < span.start + span.length then none
  else some (signature.ranges.foldl (init := .empty) fun all span => all ++ file.extract span.start (span.start + span.length))

/-- Whether a file could end at a place: behind `%%EOF`, with or without one end of a line behind it (0xd635af99). -/
def isEndOfFile (file : ByteArray) (place : Nat) : Bool :=
  let is (stop : Nat) (text : String) : Bool := text.utf8ByteSize ≤ stop && file.extract (stop - text.utf8ByteSize) stop == text.toUTF8
  place ≤ file.size && ["", "\n", "\r", "\r\n"].any fun line => is place line && is (place - line.utf8ByteSize) "%%EOF"

/-- Whether they are all of a file as it was once, but for the signature itself (0xa1aff134, 0xd635af99; 12.8.3.3.1, 0x86acf8e8; 12.8.3.4.2,
0x8cca374a; 12.8.5.2, 0x87f5ab93; table 255: 0x8742f7d7, 0x1fcdcd5d): two parts, the first from the beginning on and the second to the end
of the update that the signature came with, and between them the string of `Contents` with its angle brackets, and not one byte more.
`Contents` has to be hexadecimal for that (12.8.3.3.1, 0xae9f10d3). -/
def coversRevision (signature : Signature) (file : ByteArray) : Bool :=
  match signature.ranges with
  | [first, second] =>
    let isContents := file[first.length]? == some '<'.toUInt8 && match hexadecimal file (file.size + 1) (first.length + 1) none .empty with
      | .ok (bytes, stop) => stop = second.start && bytes == signature.contents
      | .error _ => false
    first.start = 0 && isContents && isEndOfFile file (second.start + second.length)
  | _ => false

mutual

/-- Whether an object has all in it itself, but for what `Data` leads to (table 256, 0xaabd93c5). -/
def isWhole : Object → Bool
  | .reference .. => false
  | .array items => areWhole items
  | .dictionary entries | .stream entries _ => haveWhole entries
  | _ => true

def areWhole : List Object → Bool
  | [] => true
  | item :: rest => isWhole item && areWhole rest

def haveWhole : Dictionary → Bool
  | [] => true
  | (key, value) :: rest => (key == "Data" || isWhole value) && haveWhole rest

end

/-- Whether its values stand in the signature dictionary themselves, as they have to where bytes are signed (0x2d0de409). -/
def hasOwnValues (signature : Signature) : Bool := haveWhole signature.entries

/-- Where the revision that is signed ends. What is behind it was appended later. -/
def revisionEnd (signature : Signature) : Nat := (signature.ranges.map fun span => span.start + span.length).foldl max 0

/-- The digest of what is signed (0xee596bc1; table 256, 0xb05e0248). -/
def digest? (signature : Signature) (file : ByteArray) (hash : Crypto.Hash) : Option ByteArray :=
  (signature.signedBytes? file).map hash.digest

/-- Another digest than the one that was signed, so the document isn't what was signed (0x079867e1, 0x8f453ee7). -/
inductive Verdict where
  | valid
  | invalid (reason : String)
  /-- Nothing can be said, for a certificate or an answer is missing, or nobody knows the format. -/
  | unknown (reason : String)
deriving Repr, DecidableEq, Inhabited

/-- When a signature is to hold (12.8.3.4.5: 0x58b07324, 0x7759ef50; 12.8.3.4.7, 0x017ad80a; 12.8.3.4.8, 0xf63ead6a): now, or at a time that
a stamp of somebody else says. -/
inductive ValidationTime where
  | now (time : Int)
  | stamped (time : Int)
deriving Repr, DecidableEq, Inhabited

/-- What the standards for signatures and certificates answer. A signature is a structure of ASN.1, and its certificates lead to one that
somebody trusts. -/
structure Verifier where
  /-- Whether the signature is that of the signer for these bytes: over the digest that it names, with the key of the certificate that it
  names (12.8.1, 0x6f186ad3; 12.8.3.3.1: 0xdfbb5a53, 0x6c4d5add; 12.8.3.4.3: 0x12424a2c, 0xbd484251, 0x163af896, 0x95a3983a, 0x827934bd,
  0xed94467b; 12.8.3.4.4: 0xfed8a25e, 0xa227b376, 0xf531edbc; 12.8.3.4.5: 0xd873cf93, 0xe7ce7229). -/
  signature : SignatureFormat → (contents : ByteArray) → (certificates : List ByteArray) → (signed : ByteArray) → Verdict
  /-- The time of a stamp in it, if it has one that holds (12.8.3.3.1, 0xb5226a7c; 12.8.3.4.3, 0x6937bff7; 12.8.4.2, 0x8047767f; 12.8.5.2,
  0x59aed78d). Its own certificates have to be good at the given time for that, by the same data as those of a signature. -/
  stampedTime? : SignatureFormat → (contents : ByteArray) → (chain lists answers : List ByteArray) → ValidationTime → Option Int
  /-- Whether its certificates were good at a time: each leads to the next and none was taken back, by the lists and the answers that are
  given (12.8.3.4.5: 0xe92fc196, 0x899018fa, 0xa8fb6fd2; 12.8.3.4.6: 0x1ef82b29, 0x56bcdc8c; 12.8.3.4.7, 0xc088f925; 12.8.3.4.8: 0xba6e0952,
  0xdff480e4, 0x415a0112, 0xad66f987, 0x5a5064e3; 12.8.3.3.2: 0x664c21c5, 0xa33d59ba). -/
  certificates : SignatureFormat → (contents : ByteArray) → (chain lists answers : List ByteArray) → ValidationTime → Verdict

/-! ## What may be changed afterwards (12.8.2) -/

/-- What a signature says about changes (12.8.1: 0x079867e1, 0xb93b0fda; 12.8.2.1: 0xb29e400f, 0x68cf4664; table 256: 0x1862ac90,
0xaabd93c5). -/
inductive ChangeRule where
  /-- `DocMDP`: the author allows nothing, filling in, or annotations as well (12.8.2.2.1: 0xb5505f31, 0x5baf1088, 0xf13545dd, 0xc4a6eeae,
  0x3c008ac4; table 257: 0xbcd07542, 0xa253ed51, 0xfde0291e). -/
  | document (permission : Nat)
  /-- `FieldMDP`: some fields stay as they are (12.8.2.4, 0x9b4ebcfa; table 259). -/
  | fields (action : String) (names : List String)
  /-- `UR`: rights of a user by their names (12.8.2.3: 0x682a50a2, 0xe38065ca; table 258). -/
  | rights (names : List String)
deriving Repr, DecidableEq, Inhabited

/-- One way to find what was changed (table 256: 0x1862ac90, 0x0c3345be): the method with its parameters, the object that it looks at where
the method does not say that itself (0xaabd93c5, 0x2263ccd8), and the hash function for a signature that names none (0xb05e0248), which is
MD5 in a file before 2.0 that does not say it (0x9268e2a5). -/
structure Reference where
  method : String
  parameters : Dictionary
  data : Option (Nat × Nat)
  digest : Option String

/-- Those of a signature (table 255, 0x58b9c5d5). A time stamp has none, whatever stands there (0x6cd8908c). -/
def references (place : Place) (signature : Signature) : List Reference :=
  match signature.format, Gen.Signature.get place signature.entries Gen.Signature.Reference with
  | some .timestamp, _ => []
  | _, some (.array items) => items.map fun item =>
    let entries := (place.follow item).entries
    let get := Gen.SignatureReference.get place entries
    { method := nameIn (get Gen.SignatureReference.TransformMethod)
      parameters := ((get Gen.SignatureReference.TransformParams).map Object.entries).getD []
      data := (place.find? entries "Data").bind place.identifier?
      digest := match get Gen.SignatureReference.DigestMethod with
        | some (.name name) => some name
        | _ => if (compare place.version ⟨2, 0⟩).isLT then some "MD5" else none }
  | _, _ => []

/-- Whether it is known here what a reference says: its method, and the version of its parameters (tables 257 and 259: 0x494fc0b1,
0xfc21fdb3). Rights of another version are none (table 258, 0xe7bb9caf), which is known. -/
def Reference.isKnown (place : Place) (reference : Reference) : Bool := match reference.method with
  | "DocMDP" => nameIn (Gen.DocMdpParameters.get place reference.parameters Gen.DocMdpParameters.V) == "1.2"
  | "FieldMDP" => nameIn (Gen.FieldMdpParameters.get place reference.parameters Gen.FieldMdpParameters.V) == "1.2"
  | "UR" | "UR3" => true
  | _ => false

/-- The rule of a reference that is known. -/
def Reference.rule? (place : Place) (reference : Reference) : Option ChangeRule :=
  let parameters := reference.parameters
  let names (object : Option Object) : List String := match object with
    | some (.array items) => items.filterMap fun item => match place.follow item with
      | .name name => some name
      | .string text => some (textOf text)
      | _ => none
    | _ => []
  if !reference.isKnown place then none
  else match reference.method with
    | "DocMDP" => match Gen.DocMdpParameters.get place parameters Gen.DocMdpParameters.P with
      -- Another number says nothing (`docs/open-points.md`), and then the value without one counts.
      | some (.integer n) => some (.document (if 1 ≤ n && n ≤ 3 then n.toNat else 2))
      | _ => some (.document 2)
    | "FieldMDP" => some (.fields (nameIn (Gen.FieldMdpParameters.get place parameters Gen.FieldMdpParameters.Action))
          (names (Gen.FieldMdpParameters.get place parameters Gen.FieldMdpParameters.Fields)))
    | "UR" | "UR3" =>
      -- Table 258: 0x02e77f2e, 0xe7bb9caf.
      let get := Gen.UsageRightsParameters.get place parameters
      if nameIn (get Gen.UsageRightsParameters.V) "2.2" != "2.2" then some (.rights [])
      else
        let of (kind : String) (entry : Entry) := (names (get entry)).map fun name => s!"{kind}.{name}"
        some (.rights (of "Document" Gen.UsageRightsParameters.Document ++ of "Annots" Gen.UsageRightsParameters.Annots
          ++ of "Form" Gen.UsageRightsParameters.Form ++ of "Signature" Gen.UsageRightsParameters.Signature ++ of "EF" Gen.UsageRightsParameters.EF))
    | _ => none

/-- The rules in `Reference` that are known (12.8.1, 0xe462dfb3; table 263, 0x8ed6a5be). Table 259, 0x55d72327. -/
def rules (place : Place) (signature : Signature) : List ChangeRule := (signature.references place).filterMap (Reference.rule? place)

/-- What is done to an annotation or to an embedded file. -/
inductive Doing where
  | create | delete | modify
deriving Repr, DecidableEq, Inhabited

/-- Its name among the rights of a user (table 258: 0x2ad53747, 0x5d0d187e). -/
def Doing.name : Doing → String
  | create => "Create"
  | delete => "Delete"
  | modify => "Modify"

/-- Where somebody signs: in a field that was there, or in one that came with the signature, which is seen on a page or isn't. -/
inductive SigningPlace where
  | there | unseen | seen
deriving Repr, DecidableEq, Inhabited

/-- What somebody has done to a document since it was signed. -/
inductive Change where
  /-- Data for validation (`DSS`) or a time stamp for the document, which are no changes (table 257, 0xa7033334; 12.8.5.3, 0x0e02a1e4). -/
  | validationData
  /-- Another value of a field, or what its value looks like. -/
  | fieldValue (name : String)
  /-- The looks of all fields were made, which the form had left to whoever shows it, or it got resources for other looks. -/
  | looksMade
  | fieldAdded (name : String)
  /-- A field that isn't there any more, also under its name. -/
  | fieldGone (name : String)
  | pageFromTemplate
  /-- A signature in a field that had none. -/
  | signing (name : String) (place : SigningPlace)
  /-- A signature that was taken out of its field. -/
  | clearing (name : String)
  /-- An annotation that belongs to no field. -/
  | annotation (doing : Doing)
  | embeddedFile (doing : Doing)
  | other
deriving Repr, DecidableEq, Inhabited

/-- The field that a change is about, where the field was there before. -/
def Change.field? : Change → Option String
  | fieldValue name | fieldGone name | signing name .there | clearing name => some name
  | _ => none

/-- Whether a rule allows a change in a document that is saved (12.8.2.2.2, 0x9c2e8883; 12.8.2.3, 0xd41df934; 12.8.2.4: 0x9b4ebcfa, 0x1f766544). The right to save
is for all that is done to fields and to annotations (table 258, 0x92efba81). Who may change annotations may save them, too (table 258: 0x879385e8, 0xb8fc00dd), and
so may who signs (table 258, 0x1e61f8e9); all others need that right as well (table 258, 0x7ad3416b): to add fields (table 258, 0xd6f4be92), to take them away (table
258, 0x3100d5d8), to make pages from templates (table 258, 0x20ff13c4), and for embedded files. To fill in a form is a right to save it as well (table 258,
0x70e1e94f). What changes nothing is for `File.permitsUse`. -/
def ChangeRule.allows (rule : ChangeRule) (change : Change) : Bool :=
  match rule with
  | .document p => match change with
    | .validationData => true
    | .fieldValue _ | .looksMade | .pageFromTemplate | .signing _ .there | .signing _ .unseen => 2 ≤ p
    -- A new field on a page is an annotation that somebody makes, too (`docs/open-points.md`).
    | .annotation _ | .signing _ .seen => 3 ≤ p
    | _ => false
  | .fields action names => match change.field? with
    | some name =>
      let isNamed := names.any fun one => one == name || name.startsWith (one ++ ".")
      match action with
      | "All" => false
      | "Include" => !isNamed
      | "Exclude" => isNamed
      | _ => true
    | none => true
  | .rights names =>
    let has := names.contains
    let saves := has "Document.FullSave" || ["Annots.Create", "Annots.Delete", "Annots.Modify", "Annots.Import"].any has
    match change with
    | .validationData => true
    | .fieldValue _ | .looksMade => has "Form.FillIn" || saves
    | .fieldAdded _ => has "Form.Add" && saves
    | .fieldGone _ => has "Form.Delete" && saves
    | .pageFromTemplate => has "Form.SpawnTemplate" && saves
    -- It lets somebody sign a field that is there (0x5e3f1a1b).
    | .signing _ place => has "Signature.Modify" && (place = .there || has "Form.Add")
    | .clearing _ => has "Signature.Modify"
    | .annotation doing => has "Document.FullSave" || has ("Annots." ++ doing.name) || doing = .create && has "Annots.Import"
    | .embeddedFile doing => saves && (has ("EF." ++ doing.name) || doing = .create && has "EF.Import")
    | .other => false

/-- spec 070 FR16: which changes each value of `P` in table 257 allows. -/
theorem permissions_of_the_author :
    [1, 2, 3].map (fun p => [.validationData, .fieldValue "a", .signing "b" .there, .annotation .create, .signing "b" .seen, .fieldAdded "c", .other].map (ChangeRule.document p).allows)
      = [[true, false, false, false, false, false, false], [true, true, true, false, false, false, false], [true, true, true, true, true, false, false]] := by decide +kernel

/-- spec 070 FR16: negative `ByteRange` entries are rejected as a whole (table 255), and out-of-range `DocMDP` `/P` values fall back to
the default `2` (table 257). -/
def negative_byterange_and_out_of_range_docmdp : Bool :=
  let place : Place := { version := ⟨2, 0⟩ }
  let badRange := Signature.read place [("ByteRange", .array [.integer 0, .integer 4, .integer (-1), .integer 4])]
  let oddRange := Signature.read place [("ByteRange", .array [.integer 0, .integer 4, .integer 8])]
  let docMdp (p : Int) : Signature := Signature.read place [("Reference", .array [.dictionary [
    ("TransformMethod", .name "DocMDP"), ("TransformParams", .dictionary [("P", .integer p)])]])]
  let allowsField (p : Int) : Bool := (Signature.rules place (docMdp p)).all (·.allows (.fieldValue "x"))
  badRange.ranges.isEmpty && oddRange.ranges.isEmpty
    && (badRange.signedBytes? "0123456789".toUTF8).isNone
    && allowsField (-1) && allowsField 0 && allowsField 4 && !allowsField 1

#guard negative_byterange_and_out_of_range_docmdp

/-- Whether a rule stands there that nobody knows, by its method or its version, and that has to be known for a verdict: with 1 for `V`
(table 255: 0x480abd2a, 0x19b8ecd4). -/
def hasUnknownRule (signature : Signature) (place : Place) : Bool :=
  Gen.Signature.get place signature.entries Gen.Signature.V == some (.integer 1)
    && (signature.references place).any fun one => !one.isKnown place

/-- What goes with rights that a signature gives: a text, such as why it does so, and whether nothing but these rights may be done with the
document, whatever else allows more (table 258: 0x46620a31, 0x568a35aa). -/
def usageTerms? (signature : Signature) (place : Place) : Option (Option String × Bool) :=
  ((signature.references place).find? fun one => ["UR", "UR3"].contains one.method).map fun one =>
    let get := Gen.UsageRightsParameters.get place one.parameters
    (textOf? (get Gen.UsageRightsParameters.Msg), flagOf (get Gen.UsageRightsParameters.P))

/-- What whoever signed says beside the signature (table 255: 0x1e4b10d9, 0x3c5aa086, 0xb7d5207c, 0x06da6b05, 0x768ea517, 0x0199b505,
0xee9858d8, 0xe7132dbb, 0xe4819f39). Nobody has verified it, and a name or a time in the signature itself comes before these. A time stamp
says nothing of it, whatever stands there (0xeba99577, 0x6cd8908c). -/
structure Statement where
  name : Option String := none
  time : Option Date := none
  location : Option String := none
  reason : Option String := none
  contact : Option String := none
  /-- How many pages and how many fields were changed since the signature before, and how many fields were filled in. -/
  changes : List Int := []
  /-- How the signer was asked who they are, and how many seconds before that was. -/
  asked : Option String := none
  secondsSince : Option Int := none
  /-- What the program that signed says of itself (0x8ea8d16d). -/
  program : Dictionary := []
  /-- The version of the handler that made it, which newer files say in `program` (0xdbbf1a5f, 0x371564c4). -/
  version : Option Int := none
  /-- The handler that whoever signed would like to have for it, and that has made it where nothing else says so (table 255: 0x80c5294d,
  0x3bf683a7, 0x6c84dff9). Any other one that knows the format can verify it as well (0x362089dd). -/
  handler : String := ""

def statement (signature : Signature) (place : Place) : Statement :=
  let get := Gen.Signature.get place signature.entries
  let text (entry : Entry) : Option String := textOf? (get entry)
  let program := ((get Gen.Signature.Prop_Build).map Object.entries).getD []
  let handler := nameIn (get Gen.Signature.Filter)
  if signature.format = some .timestamp then { program, handler }
  else {
    program, handler, name := text Gen.Signature.Name, time := (text Gen.Signature.M).bind date?, location := text Gen.Signature.Location
    reason := text Gen.Signature.Reason, contact := text Gen.Signature.ContactInfo
    changes := match get Gen.Signature.Changes with
      | some (.array items) => items.filterMap fun item => match place.follow item with | .integer n => some n | _ => none
      | _ => []
    version := match get Gen.Signature.R with | some (.integer n) => some n | _ => none
    asked := (get Gen.Signature.Prop_AuthType).map fun object => nameIn (some object)
    secondsSince := match get Gen.Signature.Prop_AuthTime with | some (.integer n) => some n | _ => none }

/-! ## Data for later (12.8.4) -/

/-- What was used once to verify the signatures of a document (12.8.4.3: 0x2274820c, 0x96c4397e, 0x256b640d; tables 261 and 262):
certificates, lists of those that were taken back, and answers about them, for all of them and for one signature (12.8.4.4: 0x418500fd,
0xa991b9cf; table 262: 0xac873f0d, 0x76151955, 0xa39a5d78). -/
structure ValidationData where
  certificates : List ByteArray
  lists : List ByteArray
  answers : List ByteArray
  /-- When the data of one signature were put together: by a date, or by a time stamp of RFC 3161, which somebody has signed (table 262:
  0x902e6a68, 0x3ba3cdd5). -/
  made : Option Date := none
  stamp : Option ByteArray := none
deriving Inhabited

def ValidationData.read (place : Place) (entries : Dictionary) (certificates lists answers : String) (limits : Limits)
    : Except Stop ValidationData := do
  let streams (key : String) : Except Stop (List ByteArray) := match (place.find? entries key).map place.follow with
    | some (.array items) => items.filterMapM fun item => match place.follow item with
      | .stream entries data => (decoded place entries data limits).map some
      | _ => .ok none
    | _ => .ok []
  let stamp ← match (place.find? entries "TS").map place.follow with
    | some (.stream own data) => (decoded place own data limits).map some
    | _ => .ok none
  return { certificates := ← streams certificates, lists := ← streams lists, answers := ← streams answers, stamp
           made := (textOf? ((place.find? entries "TU").map place.follow)).bind date? }

/-- The key of a signature in `VRI`: the SHA-1 digest of its bytes in capital hexadecimal digits. -/
def keyOf (bytes : ByteArray) : String :=
  String.join ((Crypto.Hash.sha1.digest bytes).toList.map fun c =>
    String.ofList [(Nat.digitChar (c.toNat / 16)).toUpper, (Nat.digitChar (c.toNat % 16)).toUpper])

/-- That of a signature in the document, whose bytes are all of its `Contents`. -/
def validationKey (signature : Signature) : String := keyOf signature.contents

/-- That of the signature on a list of certificates or on an answer about them, whose bytes are those of an OCTET STRING of ASN.1 (12.8.4.3, 0xca0d8345), or nothing
where the data are neither. -/
def keyOfAnswer? (data : ByteArray) : Option String :=
  let signature : Option (List Bool) := match Crypto.Pkix.RevocationList.read data, Crypto.Ocsp.Response.read data with
    | .ok list, _ => some list.signature
    | _, .ok (.basic own) => some own.signature
    | _, _ => none
  signature.map fun bits => keyOf (Crypto.Der.octetString (Crypto.Asn1.octetsOfBits bits))

/-- The data for a signature in the order in which they are looked for (12.8.4.5, 0x7572430d): its own in `VRI`, those of the whole
document, and then those in the signature itself, which the verifier has. Behind its own stand those for the signatures of the lists and the answers that it has, by
their keys. -/
def validationData (file : File) (signature : Signature) (limits : Limits := {}) : Except Stop (List ValidationData) := do
  let place := file.place
  let some (.dictionary store) := Gen.Catalog.get place file.catalog Gen.Catalog.DSS | return []
  let related := ((Gen.DocumentSecurityStore.get place store Gen.DocumentSecurityStore.VRI).map Object.entries).getD []
  let of (key : String) : Except Stop (Option ValidationData) :=
    (place.find? related key).mapM fun object => ValidationData.read place (place.follow object).entries "Cert" "CRL" "OCSP" limits
  let own ← of signature.validationKey
  let answers := (own.toList.flatMap fun one => one.lists ++ one.answers).filterMap keyOfAnswer?
  return own.toList ++ (← answers.eraseDups.filterMapM of) ++ [← ValidationData.read place store "Certs" "CRLs" "OCSPs" limits]

/-! ## All signatures of a document -/

/-- What a signature is for (12.8.1). -/
inductive Role where
  /-- Of the author: at most one, with a rule about the document (0xfe504f1a). Whoever trusts only documents that their author has signed asks for this one
  (12.8.7, 0x38f1b584). -/
  | certification
  /-- Of somebody who approves. -/
  | approval
  /-- A time stamp of the document (12.8.5.2, 0x4d4c1d52). -/
  | documentTime
  /-- Rights of a user, in `UR3` (0x0bf83ece). -/
  | usageRights
deriving Repr, DecidableEq, Inhabited

/-- The signatures of a document with the fields that they are in, in the order in which they were made (table 255: 0xee9858d8,
0x3e3399a0). That of the author is there also where only the permissions of the document still lead to it (12.8.1, 0x2d1eb473). -/
def _root_.Pdf.File.signatures (file : File) (limits : Limits := {}) : Except Stop (List (Option Field × Role × Signature)) := do
  let place := file.place
  let inFields : List (Field × Signature) := match ← file.form? limits with
    | some form => form.fields.filterMap fun (field : Field) => if field.type place == "Sig" then
      (field.value? place).map fun value => (field, Signature.read place value.entries) else none
    | none => []
  let permissions := ((Gen.Catalog.get place file.catalog Gen.Catalog.Perms).map Object.entries).getD []
  let of (entry : Entry) : Option Signature := (Gen.Permissions.get place permissions entry).map fun object => Signature.read place object.entries
  let isIn (signature : Signature) : Bool := inFields.any fun (_, own) => own.ranges = signature.ranges && own.contents == signature.contents
  let alone := (of Gen.Permissions.DocMDP).filter (!isIn ·)
  let hasAuthor (signature : Signature) : Bool := (signature.rules place).any fun | .document _ => true | _ => false
  let all : List (Option Field × Signature) := inFields.map (fun (field, own) => (some field, own)) ++ alone.toList.map (none, ·)
  let byTime (all : List (Option Field × Role × Signature)) := all.mergeSort fun a b => a.2.2.revisionEnd ≤ b.2.2.revisionEnd
  -- Only one is that of the author (0xdaa308c5; 12.8.2.2.1, 0x23e971a9), the first.
  let author := ((all.mergeSort fun a b => a.2.revisionEnd ≤ b.2.revisionEnd).find? fun (_, own) => hasAuthor own).map (·.2.ranges)
  let role (signature : Signature) : Role :=
    if signature.format = some .timestamp || nameIn ((place.find? signature.entries "Type").map place.follow) == "DocTimeStamp" then
      .documentTime
    else if hasAuthor signature && author = some signature.ranges then .certification else .approval
  return byTime (all.map (fun (field, signature) => (field, role signature, signature)) ++ ((of Gen.Permissions.UR3).map fun signature => (none, .usageRights, signature)).toList)

/-- What the document allows to whoever has it open (12.8.6: 0xa241474a, 0x8714b9c1, 0xa3715dcd; table 29: 0x6d0c89ca, 0x15fd142b; table
263: 0xb0366173, 0x9fcaf018): all that its author's signature in `DocMDP` (12.8.1, 0x2d1eb473) and its encryption both
allow. Rights in `UR3` are for a viewer that lets nobody do these things without them, and none here does; so they give nothing beyond that, and take away only
where they say that they are the only ones, and if they hold (12.8.2.3, 0x09b4ab76). -/
def _root_.Pdf.File.permitsChange (file : File) (isValid : Signature → Bool) (change : Change) : Bool :=
  let place := file.place
  let permissions := ((Gen.Catalog.get place file.catalog Gen.Catalog.Perms).map Object.entries).getD []
  let byAuthor := match Gen.Permissions.get place permissions Gen.Permissions.DocMDP with
    | some object => ((Signature.read place object.entries).rules place).all (·.allows change)
    | none => true
  let operation : Handler.Operation := match change with
    | .fieldValue _ | .looksMade | .signing _ .there | .signing _ .unseen | .clearing _ => .fillForms
    | .annotation _ => .annotate
    | _ => .modify
  let byRights := match Gen.Permissions.get place permissions Gen.Permissions.UR3 with
    | some object => let signature := Signature.read place object.entries
      !isValid signature || !(signature.usageTerms? place).any (·.2) || (signature.rules place).all (·.allows change)
    | none => true
  byAuthor && byRights && file.security.all (·.permits operation)

/-- Whether a user may do something that changes nothing and for which table 258 has a name: always but where rights say that they are the only ones, and hold. Nobody
needs them for anything here (12.8.1, 0x45a5888e). For annotations these are `Copy` and `Export`, `Online` (0xb9cdc319) and `SummaryView` (0x6b20209d), and for forms
`Import` (0x33ebb494), `Export` (0x2faf5b84), `SubmitStandalone` (0x306ab80d), `BarcodePlaintext` (0xae650254) and `Online` (0x9acba245). -/
def _root_.Pdf.File.permitsUse (file : File) (isValid : Signature → Bool) (name : String) : Bool :=
  let place := file.place
  let permissions := ((Gen.Catalog.get place file.catalog Gen.Catalog.Perms).map Object.entries).getD []
  match (Gen.Permissions.get place permissions Gen.Permissions.UR3).map fun object => Signature.read place object.entries with
  | some signature => !isValid signature || !(signature.usageTerms? place).any (·.2)
    || (signature.rules place).any fun | .rights names => names.contains name | _ => false
  | none => true

/-! ## What the author of a field asks of a signer (12.7.5.5, tables 237 and 238) -/

/-- A wish for a new signature, or a condition for it (12.7.5.5: 0xd8b0ce83, 0x3ab18e94, 0x2c727c08, 0xec5dfb7f; table 237: 0x879d45a7,
0x47f0b774): `Ff` says of each entry whether it has to be so. -/
structure Wish (α : Type) where
  value : α
  isRequired : Bool
deriving Repr, Inhabited

structure SeedValues where
  /-- The handler and the formats, of which the first that a signer can do is taken (0x89fcd092, 0xfcaeecb9, 0x063cad54, 0xe9cfcaee,
  0x4ae03ada). -/
  handler : Option (Wish String)
  formats : Option (Wish (List String))
  /-- The digests, which only some formats leave open (0x3c458675). -/
  digests : Option (Wish (List String))
  /-- The version of these tables that a signer has to know (0xaa73fbb6, 0xfda92b40, 0xddac171e). -/
  version : Option (Wish Rat)
  /-- `none` in it is for no reason at all (0xab64570c, 0xdb4c4e5b). -/
  reasons : Option (Wish (Option (List String)))
  /-- 0 for an ordinary signature, 1 to 3 for one of the author (0xfc282ac2, 0x80842969). -/
  permission : Option Nat
  /-- The server for a time stamp (0x849aec0f). -/
  timeStamp : Option (Wish String)
  attestations : Option (Wish (List String))
  /-- Whether data about certificates are put into the signature, which only the two formats of CMS have (0xec564f45, 0x36208f6b,
  0x69f3422a, 0x36a2eebe, 0x8a80053e, 0x98e5e029). -/
  revocation : Option (Wish Bool)
  /-- `true`, `false` or `auto` (0x42866f68, 0xa2f9e2c6, 0xc2b160ba, 0x331f8583, 0x482cb33e). -/
  locksDocument : Option (Wish String)
  /-- An appearance by its name (0x41fca57d, 0x94da25cf, 0x0ac527e9). -/
  appearance : Option (Wish String)
  certificate : Dictionary

/-- The wishes in `SV` of a signature field. The numbers are those of the bits in `Ff` (0xc58ec116). -/
def SeedValues.read (place : Place) (entries : Dictionary) : SeedValues :=
  let get := Gen.SignatureSeedValue.get place entries
  let has := flagBit (get Gen.SignatureSeedValue.Ff)
  let texts (object : Option Object) : List String := match object with
    | some (.array items) => items.filterMap fun item => match place.follow item with
      | .string text => some (textOf text)
      | .name name => some name
      | _ => none
    | _ => []
  let wish {α : Type} (bit : Nat) (value : Option α) : Option (Wish α) := value.map fun value => ⟨value, has bit⟩
  let list (entry : Entry) : Option (List String) := (get entry).map fun object => texts (some object)
  { handler := wish 1 ((get Gen.SignatureSeedValue.Filter).map fun object => nameIn (some object))
    formats := wish 2 (list Gen.SignatureSeedValue.SubFilter)
    version := wish 3 ((get Gen.SignatureSeedValue.V).bind Object.number?)
    reasons := if has 4 && ((list Gen.SignatureSeedValue.Reasons).all fun reasons => reasons == ["."]) then some ⟨none, true⟩
      else wish 4 ((list Gen.SignatureSeedValue.Reasons).map some)
    attestations := wish 5 (list Gen.SignatureSeedValue.LegalAttestation)
    revocation := wish 6 ((get Gen.SignatureSeedValue.AddRevInfo).map fun object => flagOf (some object))
    digests := wish 7 (list Gen.SignatureSeedValue.DigestMethod)
    locksDocument := wish 8 ((get Gen.SignatureSeedValue.LockDocument).map fun object => nameIn (some object))
    appearance := wish 9 (textOf? (get Gen.SignatureSeedValue.AppearanceFilter))
    permission := match (get Gen.SignatureSeedValue.MDP).map Object.entries with
      | some own => (((place.find? own "P").map place.follow).bind Object.natural?).filter (· ≤ 3)
      | none => none
    timeStamp := match (get Gen.SignatureSeedValue.TimeStamp).map Object.entries with
      | some own => (textOf? ((place.find? own "URL").map place.follow)).map
          fun url => ⟨url, (place.find? own "Ff").map place.follow == some (.integer 1)⟩
      | none => none
    certificate := ((get Gen.SignatureSeedValue.Cert).map Object.entries).getD [] }

/-- The format to sign with: the first of the list that a signer can do, or none where it has to be one of them (0xe9cfcaee, 0x4ae03ada). -/
def SeedValues.format (seeds : SeedValues) (known : List String) : Option String := match seeds.formats with
  | some wish => match wish.value.find? known.contains with
    | some format => some format
    | none => if wish.isRequired then none else known.head?
  | none => known.head?

/-- What is known of a certificate that somebody could sign with. -/
structure CertificateFacts where
  bytes : ByteArray
  /-- The attributes of its subject, by their names. -/
  subject : List (String × String)
  /-- The nine uses of a key that X.509 has, in their order. -/
  keyUsage : List Bool
  /-- Those that it goes back to, and the policies that it names. -/
  issuers : List ByteArray
  policies : List String

/-- Whether a certificate is one that the author of the field asks for (table 237, 0x5165f64c; table 238: 0x5292bf9c, 0x870906c3,
0xbf501977, 0x04c82c87, 0x56f0ca2f, 0x55a28c3c, 0x6c14c90d, 0x15747fb5, 0xf80db1c9, 0xc7cd8d24, 0x6aa5b2dd, 0xa2ec2f61, 0x985f277c,
0xc14248d5, 0xf57d550a). Only what is required counts. -/
def isAcceptable (place : Place) (seed : Dictionary) (certificate : CertificateFacts) : Bool :=
  let get := Gen.CertificateSeedValue.get place seed
  let has := flagBit (get Gen.CertificateSeedValue.Ff)
  let strings (object : Option Object) : List ByteArray := match object with
    | some (.array items) => items.filterMap fun item => match place.follow item with | .string bytes => some bytes | _ => none
    | _ => []
  let subjects := strings (get Gen.CertificateSeedValue.Subject)
  let issuers := strings (get Gen.CertificateSeedValue.Issuer)
  let policies := (strings (get Gen.CertificateSeedValue.OID)).map textOf
  let names : List Dictionary := match get Gen.CertificateSeedValue.SubjectDN with
    | some (.array items) => items.map fun item => (place.follow item).entries
    | _ => []
  let usage (wanted : ByteArray) : Bool := (List.range 9).all fun i =>
    let c := wanted[i]?.getD 'X'.toUInt8
    if c == '0'.toUInt8 then certificate.keyUsage[i]? != some true else if c == '1'.toUInt8 then certificate.keyUsage[i]? == some true
    else true
  let usages := strings (get Gen.CertificateSeedValue.KeyUsage)
  (!has 1 || subjects.isEmpty || subjects.contains certificate.bytes)
    && (!has 2 || issuers.isEmpty || issuers.any certificate.issuers.contains)
    && (!has 3 || issuers.isEmpty || policies.all certificate.policies.contains)
    && (!has 4 || names.all fun attributes => attributes.all fun (name, value) =>
      certificate.subject.lookup name == textOf? (some (place.follow value)))
    && (!has 6 || usages.isEmpty || usages.any usage)

/-- Where a user can get another certificate, if none is fit, and what the address is for (table 238: 0x83b89e4c, 0x100753e4, 0x83cda900,
0x18538964): `Browser` is a page to be shown, whatever the bit for the address says (0x37393722), and other uses have names of their own. -/
def enrollment? (place : Place) (seed : Dictionary) : Option (String × String) :=
  let get := Gen.CertificateSeedValue.get place seed
  (textOf? (get Gen.CertificateSeedValue.URL)).map fun url => (nameIn (get Gen.CertificateSeedValue.URLType), url)

/-- The policy for signatures that the author asks for, whose other entries mean nothing without its identifier (12.7.5.5, 0x9d77843f; table
238: 0x33757efc, 0x415b20cc, 0x709e09c0, 0x2a447648; 12.8.3.4.4: 0x9ed19fbc, 0x4c181703). -/
structure SignaturePolicy where
  identifier : ByteArray
  /-- The digest of the policy, and the hash function that made it. -/
  digest : Option ByteArray
  function : Option String
  /-- To what a signer can commit, or nothing where the policy itself says that: an empty string is for all that it has (0x92488b8d,
  0xfae41193). -/
  commitments : Option (List String)
deriving Inhabited

def policy? (place : Place) (seed : Dictionary) : Option SignaturePolicy :=
  let get := Gen.CertificateSeedValue.get place seed
  let bytes (object : Object) : Option ByteArray := match place.follow object with | .string bytes => some bytes | _ => none
  ((get Gen.CertificateSeedValue.SignaturePolicyOID).bind bytes).map fun identifier => {
    identifier, digest := (get Gen.CertificateSeedValue.SignaturePolicyHashValue).bind bytes
    function := (get Gen.CertificateSeedValue.SignaturePolicyHashAlgorithm).map fun object => nameIn (some object)
    commitments := match get Gen.CertificateSeedValue.SignaturePolicyCommitmentType with
      | some (.array items) =>
        let all := items.filterMap fun item => (bytes item).map textOf
        if all.contains "" then none else some all
      | _ => none }

/-- What the author says that a reader could see otherwise (12.8.7, 0xf602ee3c; table 29, 0x81be316e; table 264): numbers by
their names, and a text. -/
def _root_.Pdf.File.attestation (file : File) : Dictionary × Option String :=
  let entries := ((Gen.Catalog.get file.place file.catalog Gen.Catalog.Legal).map Object.entries).getD []
  (entries, textOf? (Gen.LegalAttestation.get file.place entries Gen.LegalAttestation.Attestation))

end Signature

end Pdf
