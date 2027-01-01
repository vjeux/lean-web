import Pdf.Compatibility
import Pdf.Interactive.Collection
import Pdf.Interactive.Document
import Pdf.Interchange.WebCapture
import Pdf.Run.Page

/-!
# The files that a document carries, and how it wants them to be shown (spec 070 FR16, FR25)
-/

namespace Pdf.Run

open Protocol (Json)

def limits : Limits := {}

def ofDate (date : Date) : Json :=
  .str s!"{date.year}-{date.month}-{date.day} {date.hour}:{date.minute}:{date.second} {date.offset}"

/-- A small picture by its size, if there is one that can be shown. -/
def ofThumbnail : Except Stop (Option Image) → Json :=
  orStop (orNull fun image => .arr [.num image.samples.width, .num image.samples.height])

def ofFile (place : Place) (file : FileSpecification) : Json :=
  let target := match file.target with | .name name => name.url | .url text => text | .other system => s!"{system}:"
  let contents := file.embedded.map fun own => (own, own.contents place limits)
  .obj [("target", .str target), ("embedded", .bool file.embedded.isSome), ("pdf", orNull .bool (file.isPdf? place)),
    ("type", orNull .str (file.embedded.bind (·.mediaType? place))), ("keeps", .bool (file.canBeKept place)),
    -- Whether it is what its checksum was made of, where it has one.
    ("whole", orNull .bool (contents.bind fun (own, contents) => contents.toOption.bind (own.isWhole? place))),
    ("thumbnail", ofThumbnail (place.thumbnail? (Gen.FileSpecification.get place file.entries Gen.FileSpecification.Thumb) limits)),
    ("macOs", orNull (fun own => words ((own.macOs place).map (·.1))) file.embedded)]

namespace Attached

/-! ## A list of files (12.3.5, 12.3.6) -/

def ofValue : FieldValue → Json
  | .text text => .str text
  | .number number => .arr [.str "number", .str (near number)]
  | .date parts => .arr (.str "date" :: parts.map .num)

def ofView : CollectionView → Json
  | .details => .str "details"
  | .tiles => .str "tiles"
  | .hidden => .str "hidden"
  | .layout name => .arr [.str name]

def ofCell (cell : Cell) : Json := .arr [.str cell.before, ofValue cell.value]

/-- A folder with those in it, and a new number for one more in the root. -/
def ofFolder (place : Place) (columns : List Column) : Folder → Json
  | .mk id name entries kids =>
    let facts := (Folder.mk id name entries []).facts place
    .obj [("id", .num id), ("name", .str name), ("fit", .bool (Collection.isFileName name)),
      ("description", orNull .str facts.description), ("created", orNull ofDate facts.created), ("modified", orNull ofDate facts.modified),
      ("thumbnail", ofThumbnail (place.thumbnail? facts.thumbnail limits)),
      ("cells", .arr (columns.map fun column => orNull ofCell (Collection.itemCell? place column facts.item))),
      ("kids", .arr (ofFolders place columns kids))]
where
  ofFolders (place : Place) (columns : List Column) : List Folder → List Json
    | [] => []
    | one :: rest => ofFolder place columns one :: ofFolders place columns rest

/-- The files of a collection in the order that it says, each with its folder and what it has in the columns. -/
def collection (file : File) : Json := orStop id do
  let some own ← Collection.read? file (limits := limits) | return .null
  let place := file.place
  let files ← (file.attachments : Except Fault _)
  let listed := (own.filesOf files).mergeSort fun a b => own.comesBefore place a.2.2 b.2.2
  let isTwice (id : Int) (name : String) : Bool :=
    1 < (listed.filter fun (folder, other, _) => folder = id && Collection.isSameName Unicode.reference other name).length
  return .obj [
    ("columns", .arr (own.columns.map fun one => .obj [("key", .str one.key), ("type", .str one.type), ("name", .str one.name),
      ("shown", .bool one.isShown), ("editable", .bool one.isEditable)])),
    ("view", ofView own.view), ("sort", .arr (own.sort.map fun (key, isAscending) => .arr [.str key, .bool isAscending])),
    ("split", .arr [.str own.split.1, orNull (fun part => .str (near part)) own.split.2]),
    ("colors", .arr ([own.colors.background, own.colors.card, own.colors.border, own.colors.primary,
      own.colors.secondary].map (orNull numbers))),
    ("folders", orNull (ofFolder place own.columns) own.root), ("free", orNull (fun (id, _) => .num id) (Collection.newId? own.free)),
    ("first", orNull (fun (name, _) => .str (textOf name)) (own.firstShown files)),
    ("files", .arr (listed.map fun (folder, name, one) => .obj [("folder", .num folder), ("name", .str name),
    ("fit", .bool (Collection.isFileName name)),
      ("twice", .bool (isTwice folder name)), ("cells", .arr (own.columns.map fun column =>
        orNull ofCell (Collection.cell? place column one)))]))]

/-! ## All of them -/

def files (request : Json) (file : File) : Json :=
  let place := file.place
  let associated := place.associatedFiles file.catalog
  -- Names are relative to the file that has them (7.11.2.2).
  let own := FileName.of (((request.field? "file").bind Json.str?).getD "").toUTF8
  let located (one : FileSpecification) : Json := match one.target with | .name name => .str (name.from' own).url | _ => .null
  -- Who changes the document takes its source, who counts with it its data, and who reads it aloud another form of it (table 43).
  let taken (kinds : List String) : Json := orNull (ofFile place) (fileFor? associated kinds)
  .obj [("attached", orFault (fun all => .arr (all.map fun (name, one) => .arr [.str (textOf name), ofFile place one])) file.attachments),
    ("withoutFile", orFault (fun all => .arr (all.map (.str <| textOf ·))) file.attachmentsWithoutFile),
    ("associated", .arr (associated.map fun (one, relationship) => .arr [ofFile place one, .str relationship, located one])),
    ("taken", .obj [("source", taken ["Source"]), ("data", taken ["Data"]), ("instead", taken ["Alternative"])]),
    ("payload", orNull (fun (one, type, version) => .arr [ofFile place one, .str type, orNull .str version]) file.payload?),
    ("collection", collection file),
    ("captured", .arr (file.captureCommands.map fun command => .arr [.str command.url, .num command.levels]))]

end Attached

end Pdf.Run
