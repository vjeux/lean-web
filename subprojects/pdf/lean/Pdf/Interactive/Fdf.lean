import Pdf.Copy
import Pdf.Interactive.Change
import Pdf.Write

/-!
# The data of a form by themselves (ISO 32000-2, 12.7.8)

FDF is a file with the syntax of PDF that has the values of fields, new pages and annotations, to be put into a document or taken out of
one. Its cross-reference table can be left out, so its objects are looked for one after the other (12.7.8.2.1, 0x769bec4d; 12.7.8.2.3,
0x0f59b762).

Told to whoever writes such files: 12.7.8.1: 0x6b609de9, 0xe6b4cb9e, 0x92edd4cf; table 245, 0x9ca85a27; table 246: 0xd026ac22, 0xc022e5a3,
0xb1a2d99c.
-/

namespace Pdf

/-- A field of such a file (12.7.8.3.2, 0xcffea641; table 249), with its name from the root on. -/
structure FdfField where
  name : String
  entries : Dictionary

/-- What an FDF file has (12.7.8.3.1, 0xbeb56be7; tables 245 and 246). XFDF is ISO 19444-1 (4.2, 0xc29bb1d9). -/
structure Fdf where
  /-- The later one of the header's version and that of `Version` (table 245: 0x350934ce, 0xbf92469e). -/
  version : Version
  place : Place
  entries : Dictionary
  fields : List FdfField
  /-- The text of a string in the encoding that the file says (table 246: 0x75774de5, 0xe0ce92d4): values, options and names of fields. One
  with a mark in front is as in any PDF file. -/
  textOf : ByteArray → String

namespace Fdf

def wrong (pos : Nat) (wrong : Wrong) : Stop := .wrong ⟨pos, wrong⟩

/-- The objects of a file from a place on, and its trailer (12.7.8.2.4: 0xa7f26b49, 0x7cc6033d). All have the generation 0, and none is
there twice (12.7.8.1, 0x6b8fa486). The length of a stream stands in it (0x61ad5755). -/
def objectsFrom (bytes : ByteArray) (limits : Limits) : (fuel pos : Nat) → Objects → Except Stop (Objects × Dictionary)
  | 0, pos, _ => .error (wrong pos .fileEnd)
  | fuel + 1, pos, objects => do
    let pos := skipWhite bytes bytes.size pos
    match bytes[pos]? with
    | none => throw (wrong pos .fileEnd)
    | some c =>
      if isDigit c then
        let (definition, next) ← definitionAt bytes pos limits
        if definition.generation ≠ 0 || objects.contains (definition.number, 0) then throw (wrong pos (.numberTwice definition.number))
        match definition.data, definition.value.entries.lookup "Length" with
        | some start, some (.integer length) =>
          let (data, _) ← (dataAt bytes start length.toNat).mapError Stop.wrong
          -- Behind the data stand `endstream` and `endobj`.
          let next := lineEnd bytes bytes.size (skipWhite bytes bytes.size (start + length.toNat))
          let next := lineEnd bytes bytes.size (skipWhite bytes bytes.size next)
          objectsFrom bytes limits fuel next (objects.insert (definition.number, 0) (.stream definition.value.entries data))
        | some _, _ => throw (wrong pos .length)
        | none, _ => objectsFrom bytes limits fuel next (objects.insert (definition.number, 0) definition.value)
      else if isAt bytes pos "trailer" then do
        let ((found, _), _) ← objectsAt bytes (pos + 7) (atMost := limits.depth)
        match found with
        | [.dictionary trailer] => return (objects, trailer)
        | _ => throw (wrong pos .trailer)
      -- A comment, or a cross-reference table, which nobody needs.
      else objectsFrom bytes limits fuel (behindLineEnd bytes (lineEnd bytes bytes.size pos)) objects

/-- The fields at and below some of the tree (table 249, 0xec4cb572): one can be a dictionary by itself. -/
def fieldsFrom (place : Place) (textOf : ByteArray → String) (limits : Limits) (objects : List Object) : Except Stop (List FdfField) := do
  let step (name : String) (object : Object) : Except Stop (Step String (List FdfField)) := .ok <|
    let entries := (place.follow object).entries
    let own := match (place.find? entries "T").map place.follow with | some (.string bytes) => textOf bytes | _ => ""
    let full := if name == "" then own else if own == "" then name else name ++ "." ++ own
    let kids := match (place.find? entries "Kids").map place.follow with | some (.array kids) => kids | _ => []
    let one := if entries.any fun (key, _) => key != "T" && key != "Kids" then [{ name := full, entries }] else []
    .around (kids.map (full, ·)) fun below => one ++ below.flatten
  return (← place.nested limits "fields of a form" .copied step (objects.map ("", ·))).flatten

/-- Read an FDF file (12.7.8.2.2, 0xef9a0b3f). `decode` has the encodings that `Encoding` can name, by their names. -/
def read (bytes : ByteArray) (limits : Limits := {}) (decode : (encoding : String) → ByteArray → Option String := fun _ _ => none)
    : Except Stop Fdf := do
  let some start := Pdf.find? bytes "%FDF-" bytes.size 0 | throw (wrong 0 .header)
  let version : Version := match bytes[start + 5]?, bytes[start + 7]? with
    | some major, some minor => ⟨natural [major], natural [minor]⟩
    | _, _ => ⟨1, 2⟩
  let (objects, trailer) ← objectsFrom bytes limits (bytes.size + 1) (behindLineEnd bytes (lineEnd bytes bytes.size start)) {}
  let place : Place := { version, objects, isSo := fun | .isInFdf => some true | _ => none }
  let catalog := ((Gen.FdfTrailer.get place trailer Gen.FdfTrailer.Root).map Object.entries).getD []
  let version := match (Gen.FdfCatalog.get place catalog Gen.FdfCatalog.Version).bind File.place.later? with
    | some own => if (compare own version).isGT then own else version
    | none => version
  let place := { place with version }
  let some entries := (Gen.FdfCatalog.get place catalog Gen.FdfCatalog.FDF).map Object.entries | throw (wrong 0 .trailer)
  let roots := match Gen.Fdf.get place entries Gen.Fdf.Fields with | some (.array items) => items | _ => []
  let encoding := nameIn (Gen.Fdf.get place entries Gen.Fdf.Encoding) "PDFDocEncoding"
  let isPlain := encoding == "PDFDocEncoding"
  if !isPlain && (decode encoding .empty).isNone then throw (.unsupported s!"FDF in the encoding `{encoding}` (table 246)")
  let text (bytes : ByteArray) : String :=
    let isMarked := bytes[0]? = some 0xfe && bytes[1]? = some 0xff
    if isMarked || isPlain then Pdf.textOf bytes else (decode encoding bytes).getD "\uFFFD"
  return { version, place, entries, fields := ← fieldsFrom place text limits roots, textOf := text }

/-- The key of an FDF file that is encrypted inside of another one (12.7.8.3.1: 0x40c540ab, 0xdceeac1b, 0xbd1c63c5; table 247): the first
five bytes of a digest of the password, which is made as long as those of a PDF file. The rest is as for these, with RC4. -/
def fileKey (password : ByteArray) : ByteArray := (Handler.md5 (Handler.padded password)).extract 0 5

/-- The FDF files inside of one (table 246, 0x74a33846), and what one of them has: decrypted with a password where it says that it is
encrypted (12.7.8.3.1, 0x87c9ef86). There is one way of that, with the number 1 (0x0a5f804f; table 247, 0x0972164e), and it is around all
other filters. -/
def embedded (fdf : Fdf) : List FileSpecification := match Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.EmbeddedFDFs with
  | some (.array items) => items.filterMap fdf.place.fileSpecification?
  | _ => []

def embeddedData (fdf : Fdf) (file : EmbeddedFile) (password : Option ByteArray) (limits : Limits := {}) : Except Stop ByteArray := do
  let data ← match Gen.EncryptedFdfFile.get fdf.place file.entries Gen.EncryptedFdfFile.EncryptionRevision with
    | none => pure file.data
    | some (.integer 1) =>
      let some password := password | throw .password
      let some data := Crypto.Rc4.apply (fileKey password) file.data | throw .password
      pure data
    | some _ => throw (.unsupported "another encryption of an FDF file than revision 1 (table 247)")
  decoded fdf.place file.entries data limits

/-! ## Into a document -/

/-- A flag word after `Ff`, or after `SetFf` and then `ClrFf` (table 249: 0x08a5c638, 0x3ba18e5e, 0x1c0ff502, 0xa15dfa6c, 0x2cad723c,
0x678ae294; the same for `F`: 0x019af431, 0x4ad9364f, 0x6b7a0513, 0xc92f36c2, 0x64310e31, 0xdcec98cf). -/
def flagsAfter (own set clear : Option Nat) (before : Nat) : Nat := match own with
  | some own => own
  | none => let both := before ||| set.getD 0; both ^^^ (both &&& clear.getD 0)

/-- spec 070 FR16: flags are set before they are cleared. -/
theorem set_comes_before_clear : flagsAfter none (some 0b0110) (some 0b0010) 0b1000 = 0b1100 ∧ flagsAfter (some 1) (some 2) none 4 = 1 :=
  by decide +kernel

/-- A page of a file, by its name (table 253: 0xf727358c, 0x47538d31, 0x434fbd66): without a file it is one of the document that the data
belong to. -/
structure NamedPage where
  name : ByteArray
  file : Option FileSpecification

/-- Pages that a push button is to look like, for `N`, `R` and `D` (table 249: 0xd1b4c8b9, 0x99a46f72), which count only where the data have
no appearance themselves (0x3ec7750e). -/
def appearancePages (fdf : Fdf) (own : FdfField) : List (String × NamedPage) :=
  let place := fdf.place
  if (place.find? own.entries "AP").isSome then []
  else
    let all := (((place.find? own.entries "APRef").map place.follow).map Object.entries).getD []
    ["N", "R", "D"].filterMap fun key => do
      let entries := (place.follow (← place.find? all key)).entries
      let .string name ← Gen.FdfNamedPageReference.get place entries Gen.FdfNamedPageReference.Name | none
      return (key, ⟨name, (Gen.FdfNamedPageReference.get place entries Gen.FdfNamedPageReference.F).bind place.fileSpecification?⟩)

/-- The entries of a field after the data of the same name (12.7.8.3.2: 0x90d89476, 0x08f9210d; table 249): most of them take the place of
those that are there. Options are for a choice alone (`Opt`), and how an icon fits (0x15223657, 0x5c7485e2) for a button, whose widgets have
that in `MK`. What the data refer to is an object of theirs, and stands here as it is. -/
def importedInto (fdf : Fdf) (place : Place) (own : FdfField) (field : Field) : Field :=
  let number (entries : Dictionary) (key : String) : Option Nat := ((place.find? entries key).map place.follow).bind Object.flags?
  let data (key : String) : Option Nat := ((fdf.place.find? own.entries key).map fdf.place.follow).bind Object.flags?
  let set (entries : Dictionary) (key : String) (value : Object) : Dictionary := (key, value) :: entries.filter (·.1 != key)
  let isChoice := field.type place == "Ch"
  -- Texts are written as in any PDF file.
  let text (item : Object) : Object := match fdf.place.follow item with
    | .string bytes => Write.text (fdf.textOf bytes)
    | .array items => .array (items.map fun item => match fdf.place.follow item with
      | .string bytes => Write.text (fdf.textOf bytes)
      | item => item)
    | item => item
  let options := match (fdf.place.find? own.entries "Opt").map fdf.place.follow with
    | some (.array items) => some (Object.array (items.map fun item => text (option fdf.place item)))
    | other => other
  let keys := if isChoice then ["V", "Opt", "RV"] else ["V", "RV"]
  let copied := keys.foldl (init := field.entries) fun entries key => match fdf.place.find? own.entries key with
    | some value => set entries key (if key == "Opt" then options.getD .null else if key == "V" then text value else fdf.place.follow value)
    | none => entries
  let hasFlags (names : List String) := names.any fun name => (data name).isSome
  let flags := ((field.get place Gen.Field Gen.Field.Ff).bind Object.flags?).getD 0
  let entries := if hasFlags ["Ff", "SetFf", "ClrFf"] then
    set copied "Ff" (.integer (flagsAfter (data "Ff") (data "SetFf") (data "ClrFf") flags)) else copied
  let fit := if field.type place == "Btn" then (fdf.place.find? own.entries "IF").map fdf.place.follow else none
  -- Table 249: 0xba68b185, 0xbdbb7c7a.
  let widgets := field.widgets.map fun (identifier, widget) =>
    let widget := if hasFlags ["F", "SetF", "ClrF"] then
      set widget "F" (.integer (flagsAfter (data "F") (data "SetF") (data "ClrF") ((number widget "F").getD 0))) else widget
    let widget := match fit with
      | some fit =>
        set widget "MK" (.dictionary (set ((((place.find? widget "MK").map place.follow).map Object.entries).getD []) "IF" fit))
      | none => widget
    (identifier, ["AP", "A", "AA"].foldl (init := widget) fun widget key => match fdf.place.find? own.entries key with
      | some value => set widget key (fdf.place.follow value)
      | none => widget)
  { field with entries, widgets }
where
  /-- An option as a field has it: with a string for its appearance behind it in the FDF file, it is only its text (0x3b1d9d09, 0x16010d68,
  0xfeceb7bb). -/
  option (own : Place) (item : Object) : Object := match own.follow item with
    | .array (text :: _) => own.follow text
    | item => item

/-- A form after an import (12.7.6.4, 0xc11ef008; table 246, 0x2e866c17): every field with a name that the file has (table 252,
0x1bc12544), with its buttons in the state that its value says. -/
def importedIntoForm (fdf : Fdf) (place : Place) (form : Form) : Form :=
  { form with fields := form.fields.map fun field => match fdf.fields.filter (·.name == field.name) with
    | [] => field
    | all => (all.foldl (fun field own => fdf.importedInto place own field) field).settled place }

/-- The data with numbers that are free in a document, and the document with all of their objects: whatever they refer to goes with them. -/
def within (fdf : Fdf) (file : File) (limits : Limits := {}) : Except Stop (Fdf × File) := do
  let (own, others) := fdf.place.copied file.firstFree (.dictionary fdf.entries)
  let file := file.withObjects others
  let place := { file.place with version := fdf.version, isSo := fdf.place.isSo }
  let roots := match Gen.Fdf.get place own.entries Gen.Fdf.Fields with | some (.array items) => items | _ => []
  return ({ fdf with place, entries := own.entries, fields := ← fieldsFrom place fdf.textOf limits roots }, file)

/-- The types of annotations that such data can't have (table 246, 0xb0bd7012). -/
def notInData : List String := ["Link", "Movie", "Widget", "PrinterMark", "Screen", "TrapNet"]

/-- The scripts that come with it, in the order in which they run (12.7.8.3.1: 0xf15770fc, 0x1a78298f; table 248): those of `Doc`, which
stay in the document, and `Before`; then the import, and `After`; and one more when it is known what the user may do (0x8b1d6984,
0x9a696ace, 0x2e268d75, 0xcf3c87c5, 0x815a455f, 0xc74490ac, 0x82cc23ba). -/
structure Scripts where
  forDocument : List (String × String)
  before : Option String
  after : Option String
  afterPermissions : Option String

def scripts (fdf : Fdf) (limits : Limits := {}) : Except Stop Scripts := do
  let entries := ((Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.JavaScript).map Object.entries).getD []
  let get := Gen.FdfEcmaScript.get fdf.place entries
  let rec pairs : List Object → Except Stop (List (String × String))
    | name :: script :: rest => do
      let name := fdf.place.follow name
      return ((textOf? (some name)).getD (nameIn (some name)), (← Action.longText? fdf.place (some script) limits).getD "")
          :: (← pairs rest)
    | _ => .ok []
  return {
    forDocument := ← match get Gen.FdfEcmaScript.Doc with | some (.array items) => pairs items | _ => pure []
    before := ← Action.longText? fdf.place (get Gen.FdfEcmaScript.Before) limits
    after := ← Action.longText? fdf.place (get Gen.FdfEcmaScript.After) limits
    afterPermissions := ← Action.longText? fdf.place (get Gen.FdfEcmaScript.AfterPermsReady) limits }

/-- A page to be added, made of one or more templates (12.7.8.3.3: 0x16f17a71, 0x32a4eda3, 0x18d9e698; table 246, 0x4e5d1750; tables 251 to
253: 0xcd68d337, 0xa263a9f2, 0x13857810, 0x5292953e, 0x434fbd66): each with the file that it is in, or nothing for the document itself, its
name, the fields that come with it, and whether they get other names than those that are there (0x0b605e0a, 0x045c8f76, 0xa8990049). -/
structure Template where
  file : Option FileSpecification
  name : ByteArray
  fields : List FdfField
  renames : Bool

def pages (fdf : Fdf) (limits : Limits := {}) : Except Stop (List (List Template)) :=
  let place := fdf.place
  let template (object : Object) : Except Stop (Option Template) := do
    let get := Gen.FdfTemplate.get place (place.follow object).entries
    let reference := ((get Gen.FdfTemplate.TRef).map Object.entries).getD []
    let some (.string name) := Gen.FdfNamedPageReference.get place reference Gen.FdfNamedPageReference.Name | return none
    let roots := match get Gen.FdfTemplate.Fields with | some (.array items) => items | _ => []
    return some { file := (Gen.FdfNamedPageReference.get place reference Gen.FdfNamedPageReference.F).bind place.fileSpecification?, name
                  fields := ← fieldsFrom place fdf.textOf limits roots
                  renames := get Gen.FdfTemplate.Rename != some (.boolean false) }
  match Gen.Fdf.get place fdf.entries Gen.Fdf.Pages with
  | some (.array items) => items.mapM fun item => match Gen.FdfPage.get place (place.follow item).entries Gen.FdfPage.Templates with
    | some (.array templates) => templates.filterMapM template
    | _ => .ok []
  | _ => .ok []

/-- A name for a field that has one which is there already: with the number of the page, the template and one more number before it. -/
def renamed (page : Nat) (template name : String) (taken : List String) : String :=
  let made (i : Nat) := s!"P{page}.{template}_{i}.{name}"
  match (List.range (taken.length + 1)).find? fun i => !taken.contains (made i) with
  | some i => made i
  | none => made taken.length

/-- The annotations that it brings, each with the page that it is for, 0 for the first (12.7.8.3.4, 0xb0c625a9; table 254, 0x0efbbe7d), its
object if it is one, and its entries. What one is in reply to is named by its `NM` there (table 172, 0x4ca54050). -/
def annotations (fdf : Fdf) : List (Nat × Option (Nat × Nat) × Dictionary) :=
  match Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Annots with
  | some (.array items) => items.filterMap fun item =>
    let entries := (fdf.place.follow item).entries
    match Gen.FdfAnnotation.get fdf.place entries Gen.FdfAnnotation.Page with
    | some (.integer n) => if 0 ≤ n then some (n.toNat, fdf.place.identifier? item, entries) else none
    | _ => none
  | _ => []

/-- What to show to the user, the frame of a browser to open the document in (table 246: 0x3a5ed2ab, 0xa5acff9b), and which document that is
(0x7b7b3c7e, 0xd1817fed). -/
def status? (fdf : Fdf) : Option String := textOf? (Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Status)
def frame? (fdf : Fdf) : Option String := textOf? (Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Target)
def target? (fdf : Fdf) : Option FileSpecification := (Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.F).bind fdf.place.fileSpecification?

/-! ## Out of a document -/

/-- What a submission can have beside the fields (table 240: 0x44374626, 0x1300239d, 0xe2f4d1f2, 0xee3a3eab, 0xf6f80bfe, 0xf5a6b416,
0x630e1c4d, 0x34578b9b, 0x23b9d916): the bytes that were appended to the document since it was opened, once it has all changes (table 246:
0x5461f26d, 0x63d3ba7d, 0xdb8b1596, 0x1127be47), its annotations each with its page from 0 on, and the document itself or its name with its
identifier. `Submission.accompaniment` says which of them go with it, and the user those that are theirs. -/
structure Extras where
  updates : Option ByteArray := none
  annotations : List (Nat × Annotation) := []
  user : String := ""
  file : Option Object := none
  identifier : Option Object := none

/-- An FDF file with the values of some fields, which `Submission.values` has (12.7.6.2; table 240: 0xb6227387, 0xade644df, 0xb2359ecb,
0xd1d11dcb). The names go into the file whole, which reads as the same fields. What a value or an annotation of the document at `place`
refers to goes with it (`Place.copied`). Of the annotations all that are remarks do, but for links and what such a file can't have
(12.7.8.3.4, 0xb0c625a9; table 246, 0xb0bd7012), and an answer names what it answers by the name of that (table 172, 0x4ca54050). -/
def file? (place : Place) (submission : Submission) (extras : Extras := {}) : Option ByteArray := do
  let accompaniment := submission.accompaniment
  let fields := submission.values.map fun (name, value) => Object.dictionary (("T", Write.text name) :: match value with
    | .none => []
    | .text text => [("V", Write.text text)]
    | .state name => [("V", .name name)]
    | .file path => [("V", .dictionary [("Type", .name "Filespec"), ("F", .string path.toUTF8), ("UF", Write.text path)])]
    | .appearance states => [("AP", .dictionary states)])
  let chosen := if !accompaniment.hasAnnotations then [] else extras.annotations.filter fun (_, one) =>
    one.isMarkup && !notInData.contains one.type
      && (!accompaniment.ofUserOnly || textOf? ((place.find? one.entries "T").map place.follow) == some extras.user)
  let nameOf (identifier : Option (Nat × Nat)) : Option Object := do
    let entries := (← place.objects[← identifier]?).entries
    return .string (← match (place.find? entries "NM").map place.follow with | some (.string name) => some name | _ => none)
  let annotations := chosen.map fun (page, one) =>
    let entries := one.entries.filter fun (key, _) => !["P", "Page", "IRT", "StructParent"].contains key
    let answered := (((place.find? one.entries "IRT").map place.identifier?).bind nameOf).map fun name => ("IRT", name)
    Object.dictionary (("Page", .integer page) :: answered.toList ++ entries)
  let optional (key : String) (value : Option Object) : Dictionary := (value.map (key, ·)).toList
  let hasUpdates := accompaniment.hasUpdates && extras.updates.isSome
  let own : Dictionary := [("Fields", .array fields)] ++ (if accompaniment.hasFile then optional "F" extras.file else [])
    ++ optional "ID" extras.identifier ++ (if annotations.isEmpty then [] else [("Annots", .array annotations)])
  -- The catalog is 1, and what was appended is 2.
  let (value, others) := place.copied 3 (.dictionary own)
  let entries := value.entries ++ if hasUpdates then [("Differences", Object.reference 2 0)] else []
  let catalog : Object := .dictionary [("Version", .name s!"{place.version.major}.{place.version.minor}"), ("FDF", .dictionary entries)]
  let updates := if hasUpdates then extras.updates.toList.map fun data => (2, Object.stream [] data) else []
  let written ← ((1, catalog) :: updates ++ others).mapM fun (number, value) => Write.definition? number 0 value
  return "%FDF-1.2\n".toUTF8 ++ ⟨written.flatten.toArray⟩ ++ "trailer\n<</Root 1 0 R>>\n%%EOF\n".toUTF8

/-- The names and values in the way of HTML's `application/x-www-form-urlencoded` (table 240: 0x4ea9019a, 0x785793ed, 0x3b025995,
0x9bb13ade, 0x7bdd3d25): with the coordinates of a click behind them, for which `button` is the name of the button, or a single space for
none. The bytes are those of the encoding that the action names (table 239, 0x10350c3d), which `encode` has by its name; without a name it
is UTF-8. With a file among the values the form is `multipart/form-data` instead (12.7.5.3, 0xa2e51a85), which whoever has the file
makes. -/
def urlencoded (submission : Submission) (button : String) (encode : (charset text : String) → Option ByteArray := fun _ _ => none)
    : Except Stop String := do
  let escape (s : String) : Except Stop String := do
    let bytes ← match submission.charset with
      | none => pure s.toUTF8
      | some charset => if charset.toLower == "utf-8" then pure s.toUTF8 else match encode charset s with
        | some bytes => pure bytes
        | none => throw (.unsupported s!"a submission in {charset} (table 239)")
    return String.join (bytes.toList.map fun c =>
      if c = 0x20 then "+"
      else if isDigit c || 'a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8 || 'A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8 || "*-._".toUTF8.toList.contains c then
        String.singleton (Char.ofNat c.toNat)
      else "%" ++ String.ofList [(Nat.digitChar (c.toNat / 16)).toUpper, (Nat.digitChar (c.toNat % 16)).toUpper])
  let values ← submission.values.mapM fun (name, value) => do
    let text ← match value with
      | .text text | .state text => pure text
      | .none | .appearance _ => pure ""
      | .file _ => throw (.unsupported "a file in a submission as `multipart/form-data` (12.7.5.3)")
    return s!"{← escape name}={← escape text}"
  let click ← match submission.coordinates with
    | some (x, y) => if button == " " then pure [s!"x={x}", s!"y={y}"] else do
      let button ← escape button
      pure [s!"{button}.x={x}", s!"{button}.y={y}"]
    | none => pure []
  return "&".intercalate (values ++ click)

end Fdf

end Pdf
