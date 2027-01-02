import Pdf.Interactive.Changes

/-!
# Whether the signatures of a document hold (ISO 32000-2, 12.8.1 to 12.8.3 and 12.8.5)

All that a signature says is taken from the document as it was when somebody signed it: whoever changes it later can write the signature dictionary again as
well, and a rule or a name that they leave out or write into it is not the signer's. The signatures of a document are looked at from the last one to the first,
because a stamp of time in a later one says for each before it how long ago it was there.
-/

namespace Pdf.Signature

/-- A signature as it stands in the document that somebody signed, with its field, what it allows afterwards, and what was changed since. -/
structure Signed where
  before : File
  field : Option Field
  signature : Signature
  rules : List ChangeRule
  changes : List Change

/-- The fields that a rule about fields is for, where it names an object to look at (table 256, 0xaabd93c5): those at it and below it if that is a field, and all
where it is something else, such as the catalog. -/
def fieldsAt (form : Form) (place : Place) (object : Option (Nat × Nat)) : List Field :=
  let isBelow (number : Nat × Nat) (field : Field) : Bool := field.identifier = some number || field.widgets.any (·.1 = some number)
    || field.above.contains (place.objects.getD number .null).entries
  let found := (object.map fun number => form.fields.filter (isBelow number)).getD []
  if found.isEmpty then form.fields else found

/-- What a signature allows afterwards: by its references, and by the lock of its field, which counts from that signature on and never allows more than the
signatures before it do (12.7.5.5, 0x0be4716b; table 236: 0x77c41270, 0x0b4d7401, 0x3609bd1d). -/
def rulesIn (before : File) (field : Option Field) (signature : Signature) (limits : Limits) : Except Stop (List ChangeRule) := do
  let place := before.place
  let some form ← before.form? limits | return signature.rules place
  let locking (rule : ChangeRule) (fields : List Field) : ChangeRule :=
    .fields "Include" ((fields.filter fun field => !rule.allows (.fieldValue field.name)).map (·.name))
  let own := (signature.references place).filterMap fun reference => (reference.rule? place).map fun rule =>
    let all := fieldsAt form place reference.data
    if rule matches .fields .. && all.length != form.fields.length then locking rule all else rule
  let some lock := field.bind fun field => (field.signing place).1 | return own
  let earlier := ((← before.signatures limits).filter fun (_, _, one) => one.revisionEnd < signature.revisionEnd).flatMap
    fun (_, _, one) => (one.rules place).filterMap fun | .document p => some p | _ => none
  let (fields, permission) := lockedBy form place lock none
  -- A lock without a number says nothing of the document.
  return own ++ (if fields.isEmpty then [] else [.fields "Include" (fields.map (·.name))]) ++ (permission.map fun own => .document (earlier.foldl min own)).toList

/-- The document as it was when somebody signed it, if the signature stands in it (12.8.2.2.2, 0x807c019d). `reopen` reads its bytes, for which it needs the
password of the document if that has one. -/
def signed? (signature : Signature) (file : File) (reopen : ByteArray → Except Stop File) (limits : Limits) : Except Stop (Option Signed) := do
  let before ← reopen (file.bytes.extract 0 signature.revisionEnd)
  let found := (← before.signatures limits).find? fun (_, _, own) => own.ranges = signature.ranges && own.contents == signature.contents
  found.mapM fun (field, _, own) => return {
    before, field, signature := own, rules := ← rulesIn before field own limits
    -- Nothing was done to a document that ends there, also where it is one that can't be compared.
    changes := ← if signature.revisionEnd = file.bytes.size then pure [] else changes before file limits }

/-- The verdict on a signature with byte ranges (12.8.2.2.2, 0x707d6045; 12.8.2.3: 0x57976775, 0xad7bffe2; 12.8.1: 0xfe504f1a, 0xb411b3b3, 0x96201fc7): first
the signed bytes, then the certificates at the right time, and then the changes that were made since. What was appended and is no change does not count. Where
nobody can say what was signed or what was changed, nobody can say that it holds. -/
def verify (signature : Signature) (file : ByteArray) (verifier : Verifier) (chain lists answers : List ByteArray) (time : ValidationTime)
    (signed : Except Stop (Option Signed)) : Verdict :=
  match signature.format, signature.signedBytes? file with
  | none, _ => .unknown "a format that is in no table"
  | _, none => .unknown "no byte range of the file"
  | some format, some bytes =>
    if !signature.hasOwnValues then .invalid "a value that is not in the signature dictionary itself"
    else if !signature.coversRevision file then .invalid "bytes that nobody has signed"
    else match verifier.signature format signature.contents signature.certificates bytes with
      | .valid => match verifier.certificates format signature.contents (signature.certificates ++ chain) lists answers time with
        | .valid => match signed with
          | .error _ => .unknown "changes that nobody can tell"
          | .ok none => .invalid "a signature that was not there when it was made"
          | .ok (some signed) =>
            if signed.signature.hasUnknownRule signed.before.place then .unknown "a rule about changes that nobody knows"
            else if signed.changes.any fun change => signed.rules.any fun rule => !rule.allows change then .invalid "a change that the signature does not allow"
            else .valid
        | verdict => verdict
      | verdict => verdict

/-- What is known of a signature of a document: as it was signed, or as it stands where nobody can tell that. -/
structure Judged where
  field : Option Field
  role : Role
  signature : Signature
  signed : Except Stop (Option Signed)
  data : List ValidationData
  /-- When it is to hold: at the time of its own stamp, or of the next one behind it that holds, and now where there is none. -/
  time : ValidationTime
  verdict : Verdict

/-- All signatures of a document, in the order in which they were made. A stamp counts for its own signature and for all that are before it, whose bytes it is
about as well (12.8.3.4.5, 0x9d09e2a9; 12.8.3.4.6, 0x8c41a354; 12.8.5.2, 0x7ffaa6e0), and is itself looked at by the time of the next one behind it
(12.8.5.3, 0x8401424a). -/
def _root_.Pdf.File.judge (file : File) (verifier : Verifier) (now : Int) (reopen : ByteArray → Except Stop File := File.read) (limits : Limits := {}) :
    Except Stop (List Judged) := do
  let all ← file.signatures limits
  let (_, found) ← all.reverse.foldlM (init := (ValidationTime.now now, ([] : List Judged))) fun (later, found) (field, role, asItStands) => do
    let signed := asItStands.signed? file reopen limits
    let signature := match signed with | .ok (some signed) => signed.signature | _ => asItStands
    let data ← validationData file signature limits
    let (chain, lists, answers) := (data.flatMap (·.certificates), data.flatMap (·.lists), data.flatMap (·.answers))
    -- A stamp counts only where the signature itself is the signer's.
    let stamp : Option ValidationTime := match signature.format, signature.signedBytes? file.bytes with
      | some format, some bytes =>
        if signature.coversRevision file.bytes && verifier.signature format signature.contents signature.certificates bytes = .valid then
          (verifier.stampedTime? format signature.contents (signature.certificates ++ chain) lists answers later).map .stamped
        else none
      | _, _ => none
    -- A stamp of the document is looked at by the time of the next one, and not by its own.
    let time := if role = .documentTime then later else stamp.getD later
    let verdict := signature.verify file.bytes verifier chain lists answers time signed
    return (stamp.getD later, { field, role, signature, signed, data, time, verdict } :: found)
  return found

end Pdf.Signature
