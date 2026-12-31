import Pdf.Interactive.Action
import Pdf.Reach

/-!
# What a file says of itself and of its parts (ISO 32000-2, 14.2 to 14.5, 14.12 and 14.13)

Told to whoever writes files: 14.2: 0x246c931f, 0xf0554c7c; 14.3.2: 0xa79d4906, 0xcdedc34f, 0x30dda4b3; 14.3.3: 0xfc7597d4; 14.3.4:
0x827379f7, 0x4dea0fbb, 0x8c18074b, 0x4b378b15; 14.4: 0x0137b147, 0x52af5264, 0xa852e289, 0xdcdc1682; 14.5, 0xb5974733; 14.6.1, 0x40cf6594;
14.6.2, 0xe7d72c97; 14.13.1: 0x2d16dabb, 0x678d3cb6; 14.13.2: 0xf8882e79, 0x1f58d8b9, 0xd7616b2b; 14.13.5: 0xc924cfc7, 0x5b874040; 14.13.6,
0x3286bf5e; tables 349, 409 and 409a: 0xba5ecb65, 0x849be15d, 0x366777e8, 0x24294d32.
-/

namespace Pdf

/-! ## Metadata (14.3) -/

/-- What the document information dictionary says (14.3.3: 0x658a0783, 0x11ee5b54; 14.3.1, 0xbf3004ed; table 349): its dates, and all else
that is a text, by its key. -/
structure Information where
  created : Option Date
  modified : Option Date
  texts : List (String × String)
  /-- Whether traps were made for the whole document (table 349, 0x7b11bdf5), or nothing where nobody knows. -/
  isTrapped : Option Bool
deriving Repr

def Information.read (place : Place) (entries : Dictionary) : Information :=
  let get := Gen.DocumentInformation.get place entries
  let date (entry : Entry) : Option Date := (textOf? (get entry)).bind date?
  { created := date Gen.DocumentInformation.CreationDate, modified := date Gen.DocumentInformation.ModDate
    texts := entries.filterMap fun (key, value) =>
      if ["CreationDate", "ModDate", "Trapped"].contains key then none else (textOf? (some (place.follow value))).map (key, ·)
    isTrapped := match nameIn (get Gen.DocumentInformation.Trapped) with | "True" => some true | "False" => some false | _ => none }

def File.information (file : File) : Information :=
  .read file.place (((file.place.find? file.trailer "Info").map fun object => (file.place.follow object).entries).getD [])

/-- The metadata of a document or of one of its parts (14.3.2, 0x82965c61): the text of an XML document by ISO 16684-1. Who asks for a part
that is content gives the properties of its sequence. XMP is ISO 16684-1 (4.2, 0x0deca96e). Tables 29 and 31: 0x47472a79, 0xc8178fe9. -/
def Place.metadata? (place : Place) (entries : Dictionary) (limits : Limits := {}) : Except Stop (Option ByteArray) := do
  match (place.find? entries "Metadata").map place.follow with
  | some (.stream entries data) => return some (← decoded place entries data limits)
  | _ => return none

/-! ## Which file it is (14.4) -/

/-- The two identifiers of a file (0xe4b5203c, 0xd5c47e00): the one that it was made with, and the one of this state of it. -/
def File.identifiers? (file : File) : Option (ByteArray × ByteArray) :=
  match (file.place.find? file.trailer "ID").map file.place.follow with
  | some (.array [first, second]) => match file.place.follow first, file.place.follow second with
    | .string first, .string second => some (first, second)
    | _, _ => none
  | _ => none

/-- What a reference to a file by its identifiers finds in one: the very file, another state of it, or another file. -/
inductive Match where
  | same
  | otherState
  | other
deriving Repr, DecidableEq

def matching (wanted found : ByteArray × ByteArray) : Match :=
  if wanted.1 != found.1 then .other else if wanted.2 = found.2 then .same else .otherState

/-! ## What programs leave there (14.5) -/

/-- What a program has left at a page, a form or a document (0x91b12d1e; tables 350 and 351), and whether it is of what is there now: only
the same date says so, and not a later one (0xb94c1116). Tables 31 and 93: 0x0b142ebb, 0x1fda8694. -/
def Place.leftBy? (place : Place) (entries : Dictionary) (program : String) (modified : Option Date) : Option (Object × Bool) := do
  let pieces := (((place.find? entries "PieceInfo").map place.follow).map Object.entries).getD []
  let own := (place.follow (← place.find? pieces program)).entries
  let date := (textOf? (Gen.PagePieceData.get place own Gen.PagePieceData.LastModified)).bind date?
  let modified := modified <|> (textOf? ((place.find? entries "LastModified").map place.follow)).bind date?
  return ((place.find? own "Private").getD .null, date.isSome && date = modified)

/-! ## Files that belong to something (14.13) -/

/-- The files that belong to a dictionary of a file, whatever it stands for (14.13.6, 0x0066e8d9; 14.13.7, 0xd796cd6c; 14.13.8, 0x220ac208;
14.13.9, 0x5ab6bac2), each with what it is to it (table 43): `Source`, `Data`, `Alternative` and others. -/
def Place.associatedFiles (place : Place) (entries : Dictionary) (key : String := "AF") : List (FileSpecification × String) :=
  match (place.find? entries key).map place.follow with
  | some (.array items) => items.filterMap fun item => (place.fileSpecification? item).map fun file =>
    (file, nameIn (Gen.FileSpecification.get place file.entries Gen.FileSpecification.AFRelationship) "Unspecified")
  | some object => ((place.fileSpecification? object).map fun file =>
    (file, nameIn (Gen.FileSpecification.get place file.entries Gen.FileSpecification.AFRelationship) "Unspecified")).toList
  | none => []

/-- The files that belong to what stands between `BDC` and `EMC` (14.13.1, 0x9f152a89; 14.13.5: 0xfd795797, 0x2650b2b2): only for the tag
`AF` whose properties have `MCAF`, since others use that tag as well (0x9a84a02f). -/
def Place.filesOfContent (place : Place) (tag : String) (properties : Dictionary) : List (FileSpecification × String) :=
  if tag == "AF" then place.associatedFiles properties "MCAF" else []

/-! ## Parts of a document (14.12) -/

/-- A part of a document with those that it has (14.12.2, 0xfecaab08; tables 408 and 409: 0xd4dbeade, 0x6bc611e3, 0x2bd93855, 0x40d17b64,
0x5857b33f): the pages from one to another, and what a program that makes the document says of it, which counts for no other part
(14.12.4.2, 0xcd914eef). -/
inductive DocumentPart where
  | mk (identifier : Option (Nat × Nat)) (pages : Option (Nat × Nat)) (metadata : Dictionary) (files : List (FileSpecification × String))
      (parts : List DocumentPart)

namespace DocumentPart

/-- A part and those below it. `indexOf` gives the index of a page. -/
def readFrom (place : Place) (limits : Limits) (indexOf : Nat × Nat → Option Nat) (root : Object) : Except Stop (Option DocumentPart) := do
  let step (_ : Unit) (object : Object) : Except Stop (Step Unit DocumentPart) := .ok <| match place.follow object with
    | .dictionary entries =>
      let get := Gen.DocumentPart.get place entries
      let page (key : String) : Option Nat := ((place.find? entries key).bind place.identifier?).bind indexOf
      let first := page "Start"
      let kids := match get Gen.DocumentPart.DParts with
        | some (.array rows) => rows.flatMap fun row => match place.follow row with | .array items => items | _ => []
        | _ => []
      .around (kids.map ((), ·)) <| .mk (place.identifier? object) (first.map fun first => (first, (page "End").getD first))
        (((get Gen.DocumentPart.DPM).map Object.entries).getD []) (place.associatedFiles entries)
    | _ => .nothing
  return (← place.nested limits "parts of a document" .copied step [((), root)]).head?

/-- All parts with how deep they are, those of a part behind it. -/
def all (depth : Nat := 0) : DocumentPart → List (Nat × DocumentPart)
  | mk identifier pages metadata files parts => (depth, mk identifier pages metadata files parts) :: go depth parts
where
  go (depth : Nat) : List DocumentPart → List (Nat × DocumentPart)
    | [] => []
    | part :: rest => part.all (depth + 1) ++ go depth rest

/-- The pages of the parts without parts, in their order: a document whose parts are right has each of its pages there once and in the order
of the document (14.12.2: 0x17f6f715, 0x2fc6aade, 0x4f7e001e; 14.12.3: 0x0cd0d3bb, 0x635bfb5c, 0x06157e6e). -/
def pagesInOrder (part : DocumentPart) : List Nat := part.all.flatMap fun
  | (_, mk _ (some (first, last)) _ _ []) => (List.range (last + 1 - first)).map (first + ·)
  | _ => []

end DocumentPart

/-- The parts of a document, the names of their levels, and the level at which each part is a document of its own (table 408: 0xbeb03ff6,
0xc82bd5c9). -/
def File.parts? (file : File) (limits : Limits := {}) : Except Stop (Option (DocumentPart × List String × Option Nat)) := do
  let pages ← file.pages
  let root := ((file.place.find? file.catalog "DPartRoot").map fun object => (file.place.follow object).entries).getD []
  let get := Gen.DocumentPartRoot.get file.place root
  let indexOf (identifier : Nat × Nat) : Option Nat := pages.findIdx? (·.identifier = identifier)
  let first := (← (file.place.find? root "DPartRootNode").mapM (DocumentPart.readFrom file.place limits indexOf)).join
  let names := match get Gen.DocumentPartRoot.NodeNameList with
    | some (.array items) => items.map fun item => nameIn (some (file.place.follow item))
    | _ => []
  return first.map (·, names, (get Gen.DocumentPartRoot.RecordLevel).bind Object.natural?)

/-- What a document whose parts are wrong has: pages that are in no part or in several, or not in the order of the document, a page that
names another part than the one it is in (14.12.3, 0x19814823), a part that does not name the one above it (table 409: 0xc1168dc1,
0xf44369fe), and a list without parts (0x2dec6719). -/
def File.partProblems (file : File) (limits : Limits := {}) : Except Stop (List String) := do
  match ← file.parts? limits with
  | none => return []
  | some (root, _, _) =>
    let place := file.place
    let pages ← file.pages
    let order := if root.pagesInOrder = List.range pages.length then [] else ["pages"]
    let entriesOf (identifier : Option (Nat × Nat)) : Dictionary := ((identifier.bind (file.objects[·]?)).map Object.entries).getD []
    let named := root.all.flatMap fun
      | (_, .mk identifier (some (first, last)) _ _ []) =>
        let own := (pages.drop first).take (last + 1 - first)
        if own.all fun page => (place.find? page.entries "DPart").bind place.identifier? = identifier then [] else ["DPart"]
      | _ => []
    let above := root.all.flatMap fun
      | (_, .mk identifier _ _ _ parts) =>
        let isNamed := parts.all fun | .mk own .. => (place.find? (entriesOf own) "Parent").bind place.identifier? = identifier
        let hasEmpty : Bool := match (place.find? (entriesOf identifier) "DParts").map place.follow with
          | some (.array rows) => rows.any (fun row => (place.follow row) == .array [])
          | _ => false
        (if isNamed then [] else ["Parent"]) ++ if hasEmpty then ["DParts"] else []
    return order ++ named ++ above

/-- Whether an object can stand in the metadata of a part (14.12.4.2: 0x5ac7a1fc, 0xd65ea64d, 0x59a0c3f5, 0x1582abc7; table 408,
0xba382c43), with all that it leads to: only strings, names that are UTF-8, numbers, answers, arrays and dictionaries, whose keys are name tokens of XML. -/
def Place.isPartMetadata (place : Place) (object : Object) : Bool :=
  (place.visit (fun _ _ _ => some ()) [((), object)]).all fun (_, one) => match place.follow one with
    | .string _ | .boolean _ | .integer _ | .real _ | .array _ => true
    | .name name => isText name
    | .dictionary entries => entries.all fun (key, _) => isNameToken key
    | _ => false

where
  isText (name : String) : Bool := (String.fromUTF8? ⟨(name.toList.map fun c => c.toNat.toUInt8).toArray⟩).isSome
  /-- `Nmtoken` of XML 1.0. -/
  isNameToken (name : String) : Bool := match String.fromUTF8? ⟨(name.toList.map fun c => c.toNat.toUInt8).toArray⟩ with
    | none => false
    | some name => !name.isEmpty && name.toList.all fun c =>
      let n := c.toNat
      c.isAlphanum || [':', '_', '-', '.', '\u00B7'].contains c || 0xC0 ≤ n && n ≤ 0xD6 || 0xD8 ≤ n && n ≤ 0xF6 || 0xF8 ≤ n && n ≤ 0x37D
          || 0x37F ≤ n && n ≤ 0x1FFF
        || 0x200C ≤ n && n ≤ 0x200D || 0x203F ≤ n && n ≤ 0x2040 || 0x2070 ≤ n && n ≤ 0x218F || 0x2C00 ≤ n && n ≤ 0x2FEF || 0x3001 ≤ n
            && n ≤ 0xD7FF || 0xF900 ≤ n && n ≤ 0xFDCF
        || 0xFDF0 ≤ n && n ≤ 0xFFFD || 0x10000 ≤ n && n ≤ 0xEFFFF

end Pdf
