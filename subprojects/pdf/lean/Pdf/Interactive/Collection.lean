import Pdf.FileSpecification
import Pdf.Interactive.View
import Unicode.Casing.Mappings

/-!
# Collections of files (ISO 32000-2, 12.3.5 and 12.3.6)

A document can be there for the files that it carries: then a viewer shows a list of these, with columns that the document describes, in an
order and in folders that it says.

Told to whoever writes files: 12.3.5.1: 0x28c77d56, 0x148e01f3; 12.3.5.2, 0x41aeab64; 12.3.6, 0x05eb67b3; tables 153 to 160: 0x246a9a46,
0x2b50624e, 0x0198dc37, 0xdd1f8320, 0x306e3c24, 0x6c3d2256, 0xb95742f4.
-/

namespace Pdf

/-- What a file has in a column (tables 46, 47 and 155): something of a kind that can be put in order. -/
inductive FieldValue where
  | text (text : String)
  | number (number : Rat)
  /-- A date, as minutes and seconds in the time zone of Greenwich. -/
  | date (parts : List Int)
deriving Repr, DecidableEq, Inhabited

/-- A value with what stands before it on the screen (table 47, 0x54c04180; 7.11.6, 0xb1fddb1f: that makes no difference for the order). -/
structure Cell where
  value : FieldValue
  before : String := ""
deriving Repr, DecidableEq, Inhabited

/-- A column (12.3.5.1, 0x4091da1b; tables 154 and 155: 0x2c3696a1, 0x155bf41b, 0xb88134b1, 0xd22340e9, 0x73db02ed). -/
structure Column where
  key : String
  type : String
  name : String
  order : Int
  isShown : Bool
  isEditable : Bool
deriving Repr, DecidableEq, Inhabited

/-- How the files are shown (table 153: 0x866bd330, 0x1524190e, 0x746384d1, 0xef9d7c55, 0xd6502ad9, 0x81682872). -/
inductive CollectionView where
  | details
  | tiles
  /-- Only the first document is seen, until somebody asks for the list. -/
  | hidden
  /-- One of the layouts of a navigator, by its name (12.3.6: 0x8b236c4d, 0x6fa4e1c6, 0x84abf077, 0x87bf4879, 0x7d5813d2, 0x0f78e5b3,
  0xb71136a0; table 160: 0xd11877dd, 0xbd0c5616). -/
  | layout (name : String)
deriving Repr, DecidableEq, Inhabited

/-- A folder with those in it (12.3.5.2; table 159). -/
inductive Folder where
  | mk (id : Int) (name : String) (entries : Dictionary) (kids : List Folder)

/-- What a folder says of itself beside its name (table 159): a text about it, when it was made and when something in it was changed last
(0xe717a47a, 0x64808c99, 0x5ed28169), a small picture (0x99d992ba), and what it has in the columns of the files (0x0d3afaaf, 0x766bda9d). -/
structure FolderFacts where
  description : Option String
  created : Option Date
  modified : Option Date
  thumbnail : Option Object
  item : Dictionary

def Folder.facts (place : Place) : Folder → FolderFacts
  | .mk _ _ entries _ =>
    let get := Gen.Folder.get place entries
    let date (entry : Entry) : Option Date := (textOf? (get entry)).bind date?
    { description := textOf? (get Gen.Folder.Desc), created := date Gen.Folder.CreationDate, modified := date Gen.Folder.ModDate
      thumbnail := get Gen.Folder.Thumb, item := ((get Gen.Folder.CI).map Object.entries).getD [] }

/-- The colors of a list of files, each as red, green and blue (table 157: 0x664e660e, 0xdfc0c12f, 0x3cd7ff0e, 0x6ff4dd42, 0x91699ee5):
behind all of it, behind the card of a file and around that, and those of its first text and of all others. -/
structure CollectionColors where
  background : Option (List Rat)
  card : Option (List Rat)
  border : Option (List Rat)
  primary : Option (List Rat)
  secondary : Option (List Rat)
deriving Repr, DecidableEq, Inhabited

/-- A collection (12.3.5.1: 0xaa093dd3, 0xe55cf3dd, 0xf28f65a5, 0xb6c9836a, 0xcd1f99ac; tables 29 and 153: 0xcbe9d034, 0xf230cc43). -/
structure Collection where
  columns : List Column
  /-- The file to show first, by its name in the tree, or the document itself (0xfde49599, 0x2d31f07a). -/
  first : Option ByteArray
  /-- How its files are shown when the document is opened (12.3.5.1, 0x3f27d135). -/
  view : CollectionView
  /-- The columns to sort by, and which of them the other way round (12.3.5.1, 0x6f9a954a; tables 153 and 156: 0xbf76c7c7, 0x4dc8c4a3,
  0x7e0fbb43, 0x5e714693, 0x6772389d). -/
  sort : List (String × Bool)
  root : Option Folder
  /-- How the window is divided: `H`, `V` or `N`, and where in hundredths (tables 153 and 158: 0x0c446c31, 0x55aaf2f3, 0xf719cb1e,
  0x5a99a467, 0xebbadf19). -/
  split : String × Option Rat
  /-- Table 153: 0x81c17e30, 0xa3eb115c. -/
  colors : CollectionColors
  /-- The numbers that a new folder can have, as pairs of the first and the last one, which the root says (table 159: 0xae051680,
  0x87547331, 0xef3eedbe, 0x59b32a7a). -/
  free : List (Int × Int)

namespace Collection

/-- The folders of the lists that begin with some, each with those in it (table 159, `Child` and `Next`). -/
def foldersFrom (place : Place) (limits : Limits) (first : Option Object) : Except Stop (List Folder) := do
  let list (first : Option Object) : Except Fault (List (Unit × Object)) :=
    return (← place.chain (fun _ => some "Next") first).map ((), ·)
  let step (_ : Unit) (object : Object) : Except Stop (Step Unit Folder) := do
    let entries := (place.follow object).entries
    let get := Gen.Folder.get place entries
    let id := match get Gen.Folder.ID with | some (.integer n) => n | _ => 0
    return .around (← list (place.find? entries "Child")) (.mk id ((textOf? (get Gen.Folder.Name)).getD "") entries)
  place.nested limits "folders" .copied step (← list first)

/-- The collection of a document. `known` says which layouts a viewer can show, of which the first in the list is taken (12.3.6, 0x49961f8a;
table 160, 0xfa460c40). -/
def read? (file : File) (known : String → Bool := fun _ => false) (limits : Limits := {}) : Except Stop (Option Collection) := do
  let place := file.place
  let some own := Gen.Catalog.get place file.catalog Gen.Catalog.Collection | return none
  let entries := own.entries
  let get := Gen.Collection.get place entries
  let columns := (((get Gen.Collection.Schema).map Object.entries).getD []).filterMap fun (key, object) =>
    if key == "Type" then none
    else
      let own := Gen.CollectionField.get place (place.follow object).entries
      some { key, type := nameIn (own Gen.CollectionField.Subtype), name := (textOf? (own Gen.CollectionField.N)).getD key
             order := match own Gen.CollectionField.O with
               | some (.integer n) => n
               | _ => 0, isShown := own Gen.CollectionField.V != some (.boolean false)
             isEditable := flagOf (own Gen.CollectionField.E) }
  let names (object : Option Object) : List String := match object with
    | some (.name name) => [name]
    | some (.array items) => items.map fun item => nameIn (some (place.follow item))
    | _ => []
  let layouts := names (((get Gen.Collection.Navigator).map Object.entries).bind fun own =>
    Gen.Navigator.get place own Gen.Navigator.Layout)
  let ofName : String → CollectionView | "T" => .tiles | "H" => .hidden | "D" => .details | name => .layout name
  let view := match nameIn (get Gen.Collection.View) "D" with
    | "C" => match layouts.find? fun name => name == "D" || name == "T" || name == "H" || known name with
      | some name => ofName name
      | none => .details
    | name => ofName name
  let sort := ((get Gen.Collection.Sort).map Object.entries).getD []
  let keys := names (Gen.CollectionSort.get place sort Gen.CollectionSort.S)
  let ascending : List Bool := match Gen.CollectionSort.get place sort Gen.CollectionSort.A with
    | some (.boolean b) => keys.map fun _ => b
    | some (.array items) => items.map fun item => place.follow item != .boolean false
    | _ => []
  let split := ((get Gen.Collection.Split).map Object.entries).getD []
  let direction := match view, nameIn (get Gen.Collection.View) "D" with
    | .hidden, _ | _, "H" | _, "C" => "N"
    | _, _ => nameIn (Gen.CollectionSplit.get place split Gen.CollectionSplit.Direction) (if view = .tiles then "V" else "H")
  let color (entry : Pdf.Entry) : Option (List Rat) :=
    let own := ((get Gen.Collection.Colors).map Object.entries).getD []
    match (Gen.CollectionColors.get place own entry).bind (Function.numbers? place) with
    | some [r, g, b] => some ([r, g, b].map ColorSpace.unit.clip)
    | _ => none
  let rec ranges : List Object → List (Int × Int)
    | low :: high :: rest => match place.follow low, place.follow high with
      | .integer low, .integer high => (if low ≤ high then [(low, high)] else []) ++ ranges rest
      | _, _ => ranges rest
    | _ => []
  let root := ((place.find? entries "Folders").map fun object => (place.follow object).entries).getD []
  return some {
    columns := columns.mergeSort fun a b => a.order ≤ b.order, first := match get Gen.Collection.D with
      | some (.string name) => some name
      | _ => none, view
    -- 0xd084ad8d, 0xa58798c9
    sort := keys.mapIdx fun i key => (key, (ascending[i]?).getD true)
    root := (← foldersFrom place limits (place.find? entries "Folders")).head?
    split :=
      (direction, if direction == "N" then none else
        ((Gen.CollectionSplit.get place split Gen.CollectionSplit.Position).bind Object.number?).map fun part => max 0 (min 100 part))
    colors := {
      background := color Gen.CollectionColors.Background, card := color Gen.CollectionColors.CardBackground
      border := color Gen.CollectionColors.CardBorder, primary := color Gen.CollectionColors.PrimaryText
      secondary := color Gen.CollectionColors.SecondaryText }
    free := match Gen.Folder.get place root Gen.Folder.Free with
      | some (.array items) => ranges items
      | _ => [] }

/-! ## What a file has in a column -/

/-- A date in the time of Greenwich, as numbers that can be compared: 2000-01-01T00:30+01:00 is before 1999-12-31T23:45Z. -/
def dateValue? (text : String) : Option FieldValue := (date? text).map fun d =>
  -- The number of the day, from an era of 400 years on that begins in March.
  let y : Int := (d.year : Int) - (if d.month ≤ 2 then 1 else 0)
  let day : Int := 365 * y + y / 4 - y / 100 + y / 400 + (153 * ((d.month + 9) % 12) + 2) / 5 + d.day
  let minutes : Int := (d.hour : Int) * 60 + d.minute - d.offset
  FieldValue.date [day * 1440 + minutes, d.second]

/-- What an item has under the key of a column, if it is of the type that the column says: a text, a date or a number, or one of these with
what stands before it (tables 46 and 47). Files have such items, and folders do (table 159, 0x124cd15f). -/
def itemCell? (place : Place) (column : Column) (item : Dictionary) : Option Cell :=
  let (object, before) := match (place.find? item column.key).map place.follow with
    | some (.dictionary sub) => ((place.find? sub "D").map place.follow, (textOf? ((place.find? sub "P").map place.follow)).getD "")
    | object => (object, "")
  let own : Option FieldValue := match column.type with
    | "S" => (textOf? object).map .text
    | "D" => (textOf? object).bind dateValue?
    | "N" => (object.bind Object.number?).map .number
    | _ => none
  own.map fun value => { value, before }

/-- The cell of a file (table 155: 0x1faba0d7, 0x35294633, 0xc7576044, 0xdff03a1a, 0x9f66b50e, 0xf82d1a34, 0x364c396e, 0x67c549c2,
0xa5e8dfaa; tables 46 and 47: 0xc60b0ccd, 0xc0669025, 0x1404465a; 7.11.6, 0x124cd15f; table 43, 0xaf947a45): one of the file itself, or one
that its item has under the same key. -/
def cell? (place : Place) (column : Column) (file : FileSpecification) : Option Cell :=
  let embedded := (file.embedded.map (·.entries)).getD []
  let parameters := ((Gen.EmbeddedFile.get place embedded Gen.EmbeddedFile.Params).map Object.entries).getD []
  let ofFile (entry : Pdf.Entry) := Gen.EmbeddedFileParameters.get place parameters entry
  let plain (text : String) : Cell := ⟨.text text, ""⟩
  let number (object : Option Object) : Option Cell := (object.bind Object.number?).map fun x => ⟨.number x, ""⟩
  let date (object : Option Object) : Option Cell := ((textOf? object).bind dateValue?).map fun value => ⟨value, ""⟩
  match column.type with
  | "F" => (textOf? (Gen.FileSpecification.get place file.entries Gen.FileSpecification.UF)
      <|> textOf? (Gen.FileSpecification.get place file.entries Gen.FileSpecification.F)).map plain
  | "Desc" => (textOf? (Gen.FileSpecification.get place file.entries Gen.FileSpecification.Desc)).map plain
  | "ModDate" => date (ofFile Gen.EmbeddedFileParameters.ModDate)
  | "CreationDate" => date (ofFile Gen.EmbeddedFileParameters.CreationDate)
  | "Size" => number (ofFile Gen.EmbeddedFileParameters.Size)
  | "CompressedSize" => number (Gen.Stream.get place embedded Gen.Stream.Length)
  | _ => itemCell? place column (((Gen.FileSpecification.get place file.entries Gen.FileSpecification.CI).map Object.entries).getD [])

/-! ## The order (12.3.5.1, 0x92ac0545, 0xbdcfaeac, 0x78c44b34) -/

/-- Whether one value comes before another one, or is the same: text by its characters, numbers by their size, dates from the oldest on; and
all of it the other way round for a descending order. A file without a value is behind all others in both (`docs/open-points.md`). -/
def compareValues (isAscending : Bool) : Option FieldValue → Option FieldValue → Ordering
  | none, none => .eq
  | none, some _ => .gt
  | some _, none => .lt
  | some a, some b =>
    let own : Ordering := match a, b with
      | .text a, .text b => compareOfLessAndEq a b
      | .number a, .number b => if a < b then .lt else if a = b then .eq else .gt
      | .date a, .date b => if a < b then .lt else if a = b then .eq else .gt
      | _, _ => .eq
    if isAscending then own else own.swap

/-- Two files by the columns of the order, each only where all before it say nothing (table 156: 0x7c560ae3, 0xed931752). -/
def comesBefore (collection : Collection) (place : Place) (a b : FileSpecification) : Bool :=
  let rec go : List (String × Bool) → Bool
    | [] => true
    | (key, isAscending) :: rest =>
      let value (file : FileSpecification) : Option FieldValue :=
        ((collection.columns.find? (·.key == key)).bind (cell? place · file)).map (·.value)
      match compareValues isAscending (value a) (value b) with
      | .eq => go rest
      | .lt => true
      | .gt => false
  go collection.sort

/-! ## Folders (12.3.5.2) -/

/-- The folder that a name of the tree stands for, and the name of the file in it (0xf3b49492, 0x31f5197c, 0x4c01fb2c): `<12>report.pdf`. A
name of another form is one in the root (0x2d0f26c5). -/
def folderOf (name : String) : Option Int × String :=
  match name.toList with
  | '<' :: rest =>
    let digits := rest.takeWhile Char.isDigit
    match rest.drop digits.length with
    | '>' :: own => if digits.isEmpty then (none, name)
      else (some (digits.foldl (fun n c => 10 * n + (c.toNat - 48 : Int)) 0), String.ofList own)
    | _ => (none, name)
  | _ => (none, name)

/-- spec 070 FR16: the number of a folder in front of the name of a file is taken off. -/
theorem names_with_folders : ["<12>a.pdf", "<>a", "<1a>b", "c"].map folderOf =
    [(some 12, "a.pdf"), (none, "<>a"), (none, "<1a>b"), (none, "c")] := by decide +kernel

/-- Whether a name is one that a file or a folder can have (0xe5fcb874, 0x6593efeb, 0xc5b8e84f, 0xb9123022, 0x3b3cc034). What to say about
others is for the viewer (0x66cb62ae). -/
def isFileName (name : String) : Bool :=
  let characters := name.toList
  !characters.isEmpty && characters.length ≤ 255 && characters.all (fun c =>
    c.toNat != 0 && !['/', '\\', ':', '*', '"', '<', '>', '|'].contains c) && characters.getLast? != some '.'

/-- Whether two names can't be in one folder (0x753ccdbc, 0xbf7f54a4): they are the same but for capital letters. -/
def isSameName (db : Unicode.Database) (a b : String) : Bool :=
  let folded (s : String) := db.toCasefold (s.toList.map Char.toNat)
  folded a == folded b

mutual

/-- The numbers of a folder and of all in it. -/
def folderIds : Folder → List Int
  | .mk id _ _ kids => id :: folderIdsOf kids

def folderIdsOf : List Folder → List Int
  | [] => []
  | one :: rest => folderIds one ++ folderIdsOf rest

end

/-- The files of a collection, each with its folder: 0 for those that name none, or one that is not there (0x225b23ba). Without folders it
is one list (0x1abd190e). -/
def filesOf (collection : Collection) (files : List (ByteArray × FileSpecification)) : List (Int × String × FileSpecification) :=

  let root := match collection.root with | some (.mk id _ _ _) => id | none => 0
  let known := match collection.root with | some folder => folderIds folder | none => []
  files.map fun (name, file) =>
    let (folder, own) := folderOf (textOf name)
    match folder with
    | some id => if known.contains id then (id, own, file) else (root, own, file)
    | none => (root, own, file)

/-- A number for a new folder: the least one that `Free` of the root offers, and what is left of `Free` (0x5ad15a8d). -/
def newId? : List (Int × Int) → Option (Int × List (Int × Int))
  | [] => none
  | (low, high) :: rest => if high < low then newId? rest else some (low, if low = high then rest else (low + 1, high) :: rest)

/-- What a viewer shows first (table 153, 0x41785145): the file that is named, the first of the list for a name that
is none, or the document itself. -/
def firstShown (collection : Collection) (files : List (ByteArray × FileSpecification)) : Option (ByteArray × FileSpecification) :=
  match collection.first with
  | none => none
  | some name => files.find? (·.1 == name) <|> files.head?

end Collection

end Pdf
