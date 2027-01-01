import Pdf.FileSpecification
import Pdf.Gen.Interactive

/-!
# What a program does with what it does not know (ISO 32000-2, 6.3 and annexes E, I and K)

A file of a later version is read like any other (I.2, 0xd93d011f; I.1, 0xb2a28ea4; E.1, 0x5270241b), as far as it can be: what nobody knows
has a name and a place, and stops only what needs it (6.3.2.1: 0x1b8668e3, 0xe661c2f7, 0xd73d3c14; I.2, 0x1d782a1b).

Told to whoever writes files: 6.2, 0x844ddbe1; 6.3.2.1: 0xd4acfa0d, 0x9c343134; E.1: 0x17ec0ac8, 0xaee5c3ca, 0xef164e05; E.2: 0x1a01886f,
0xd90b59e7, 0xef1e5a1b, 0xfdde8440, 0x6b6cfed9, 0xb1de9ced, 0x746ba58f; K.2: 0xa1b70387, 0x3bd74a52, 0x6f48c298, 0xfcd4b6e3, 0xbf91e64f.
-/

namespace Pdf

/-- Whose a name is (E.2). -/
inductive NameClass where
  /-- Of the standard. -/
  | first
  /-- Of a developer, by the four characters at its beginning. -/
  | second (developer : String)
  /-- Private (0xec83c0b1): `XX`. -/
  | third
deriving Repr, DecidableEq

/-- The class of a name (E.2): four characters of which the last is `_` or `:`, or that have one of them behind them. -/
def classOf (name : String) : NameClass :=
  let characters := name.toList
  let isMark (c : Option Char) : Bool := c = some '_' || c = some ':'
  if characters.take 2 = ['X', 'X'] then .third
  else if isMark characters[4]? then .second (.ofList (characters.take 4))
  else if isMark characters[3]? then .second (.ofList (characters.take 3))
  else .first

/-- spec 070 FR26: each kind of name of annex E is told from the others. -/
theorem classes_of_names : classOf "ADBE_Extn" = .second "ADBE" ∧ classOf "GTS_PDFX" = .second "GTS" ∧ classOf "XXmine" = .third
    ∧ classOf "FlateDecode" = .first := by decide +kernel

/-- What a user has been told while a document was shown. -/
structure Told where
  /-- What stopped something, in the order in which it came. -/
  errors : List Stop := []
  /-- Something that nobody here knows was among it, and the user knows that no more of that is told. -/
  hasUnknown : Bool := false
deriving Repr

/-- Something has stopped (I.2): the first thing that is not known here is told, with that no more such errors will be, and later ones are not (0xef4143b3). All
else is always told, such as a file that can't be read or a command that failed (0x432599bd). Whatever it was, the rest goes on (0x1d782a1b). -/
def Told.after (told : Told) (stop : Stop) : Told := match stop with
  | .unsupported _ => if told.hasUnknown then told else { errors := told.errors ++ [stop], hasUnknown := true }
  | _ => { told with errors := told.errors ++ [stop] }

/-- What a viewer tells its user about a file before it shows it (I.2, 0x375523cc): that its version is a later one than the viewer's, which
developers have added to it, and which of its requirements the viewer does not meet. -/
structure Warning where
  version : Option Version
  extensions : List Extension
  requirements : List String
deriving Repr

def File.warnings (file : File) (known : Version) (knows : Extension → Bool) (meets : String → Bool) (requirements : List String)
    : Warning :=
  let version := file.place.version
  { version := if (compare version known).isGT then some version else none, extensions := file.extensions.filter (!knows ·)
    requirements := requirements.filter (!meets ·) }

/-- The version of a file that was changed (I.2: 0x6da98d1e, 0x8c2ac6bb): never an earlier one than it had, and the later one of both when
parts of another file came into it (0xf598811d). `needed` is the version of what the changes use. -/
def versionAfter (own needed : Version) (inserted : Option Version := none) : Version :=
  let later (a b : Version) : Version := if (compare a b).isLT then b else a
  later (later own needed) (inserted.getD own)

/-- spec 070 FR26: the version that a file has after a change is the later one of its own and that of whoever changed it. -/
theorem versions_after_a_change : versionAfter ⟨2, 0⟩ ⟨1, 4⟩ = ⟨2, 0⟩ ∧ versionAfter ⟨1, 4⟩ ⟨1, 4⟩ (some ⟨1, 7⟩) = ⟨1, 7⟩ :=
  by decide +kernel

/-! ## Forms of XFA (annex K) -/

/-- The packets of an XFA form (K.2: 0xb2f16e85, 0x2f8a1cce, 0xadefa8b7, 0xf7295ca4, 0xf92a367b): the whole of it as one stream, or parts
with the names of their XML elements, which are one document one behind the other. Nothing here lays such a form out: its fields are those
of the document, and a viewer that has XFA has to say so to its user (K.1, 0xfb726638). -/
def File.xfaPackets (file : File) (limits : Limits := {}) : Except Stop (List (String × ByteArray)) := do
  let place := file.place
  let form := ((Gen.Catalog.get place file.catalog Gen.Catalog.AcroForm).map Object.entries).getD []
  let one (object : Object) : Except Stop ByteArray := match place.follow object with
    | .stream entries data => decoded place entries data limits
    | _ => .error (.wrong ⟨0, .object⟩)
  match (place.find? form "XFA").map place.follow with
  | none => return []
  | some (.array items) =>
    (turns items).mapM fun (name, packet) => return (match place.follow name with | .string bytes => textOf bytes | _ => "", ← one packet)
  | some object => return [("xdp:xdp", ← one object)]

end Pdf
