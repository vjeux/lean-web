import Pdf.Interchange.Layout
import Pdf.Interchange.Tables
import Pdf.Run.Files

/-!
# Text and structure (spec 070 FR25)

What a document says of its parts to whoever reads it aloud, makes something else of it, or lays it out again: each element with its type
and its attributes, its table with the headers of each cell, its lists, and how it is to be laid out. `"formats"` names what the document is
made into, whose attributes come first then.
-/

namespace Pdf.Run.Structured

open Protocol (Json)
open Pdf.Structure

def ofRun (run : Run) : Json := .obj [("text", .str run.text), ("language", .str run.language), ("apart", .bool run.isApart)]

/-- All text of a document, as one text with its words. -/
def text (file : File) : Json := orStop (fun runs =>
    let whole := joined runs
    .obj [("runs", .arr (runs.map ofRun)), ("whole", .str whole), ("words", .num (Structure.words whole).length)])
  (file.text { reading with program := (Program.forText · (cutsMaps := true)), hasImages := false })

/-! ## Tables and lists -/

/-- A cell with its headers, by their places. -/
def ofCell (tree : Tree) (cells : List Structure.Cell) (cell : Structure.Cell) : Json :=
  let place (one : Structure.Cell) : Json := .arr [.num one.row, .num one.column]
  let (ofRow, ofColumn) := tree.headers cells cell
  .obj [("at", place cell), ("rows", .num cell.rows), ("columns", .num cell.columns), ("header", .bool cell.isHeader),
    ("scope", if cell.isHeader then .str (tree.scope cell) else .null),
    ("short", orNull .str (tree.short? cell)), ("ofRow", .arr (ofRow.map place)), ("ofColumn", .arr (ofColumn.map place))]

/-- The rows and columns of a table, where every cell is as large as its attributes say, or 0 where they say nothing. -/
def ofTracks (tree : Tree) (formats : List String) (above : List Structure.Element) (table : Structure.Element)
    (cells : List Structure.Cell) : Json :=
  let sizes := cells.map fun cell => (cell, tree.layout formats (table :: above) cell.element)
  let count (of : Structure.Cell → Nat) : Nat := cells.foldl (fun most cell => max most (of cell)) 0
  .obj [("rows", numbers (tracks (count fun cell => cell.row + cell.rows) (sizes.map fun (cell, layout) =>
    (cell.row, cell.rows, layout.height.getD 0)))),
    ("columns", numbers (tracks (count fun cell => cell.column + cell.columns) (sizes.map fun (cell, layout) =>
      (cell.column, cell.columns, layout.width.getD 0))))]

/-! ## Layout (14.8.5.4) -/

/-- The page of an element: that of `Pg`, or the nearest one above it. -/
def pageOf (file : File) (pages : List Page) (above : List Structure.Element) (element : Structure.Element) : Option Page :=
  ((element :: above).findSome? fun one => (file.place.find? one.entries "Pg").bind file.place.identifier?).bind fun identifier =>
    pages.find? (·.identifier = identifier)

def ofEdges {α : Type} (of : α → Json) (edges : Edges α) : Json := .arr [of edges.before, of edges.after, of edges.start, of edges.stop]

/-- What the kids of an element take of it, one behind the other in an area of a size: blocks by the height and the width that they say. -/
def ofKids (tree : Tree) (formats : List String) (above : List Structure.Element) (element : Structure.Element) (size : Rat) : Json :=
  let kids := element.kids.filterMap fun | .inl kid => some (kid, tree.layout formats (element :: above) kid) | .inr _ => none
  let ofKid (layout : Layout) : Piece :=
    let (depth, _) := contentSize layout (.picture 0 0)
    allocation layout depth 0 0
  let flowing := kids.filter fun (_, layout) => !layout.floats
  .obj [("floating", .num (kids.length - flowing.length)),
    ("areas", .arr ((packed size (flowing.map fun (_, layout) => ofKid layout) 0 none []).map numbers)),
    ("extents", .arr (flowing.map fun (_, layout) => let (start, stop) := extentIn layout size 0 0; numbers [start, stop]))]

/-- How an element is to be laid out: what its attributes say, and what follows of it for an area as wide as `size`. -/
def ofLayout (tree : Tree) (formats : List String) (above : List Structure.Element) (element : Structure.Element) (size : Rat) : Json :=
  let own := tree.layout formats above element
  let (style, color, thickness) := own.decoration
  let levels := above.map fun one => levelOf (tree.role one).1 []
  let isText := element.kids.any fun | .inr (.sequence ..) => true | _ => false
  let area : Rectangle := own.box.getD ⟨0, 0, size, size⟩
  let (start, stop) := extentIn own size 0 0
  .obj [("placement", .str own.placement), ("mode", .arr [.str (wordOf own.mode.1), .str (wordOf own.mode.2)]), ("floats", .bool own.floats),
    ("background", orNull numbers own.background), ("color", orNull numbers own.color),
    ("borderColor", ofEdges (orNull (orNull numbers)) own.borderColor),
    ("borderStyle", ofEdges .str own.borderStyle), ("borderWidth", ofEdges (fun x => .str (near x)) own.borderWidth),
    ("bands", ofEdges (fun style => .arr ((borderBands style true).map fun (a, b, light) => numbers [a, b, light])) own.borderStyle),
    ("padding", ofEdges (fun x => .str (near x)) own.padding), ("spaces", numbers [own.spaceBefore, own.spaceAfter]),
    ("indents", numbers [own.startIndent, own.endIndent, own.textIndent]), ("extent", numbers [start, stop]),
    ("box", orNull ofRectangle own.box), ("width", orNull (fun x => .str (near x)) own.width),
    ("height", orNull (fun x => .str (near x)) own.height),
    -- Where a line half as wide as the area begins, and the block in an area twice as high as it.
    ("text", let (free, more) := aligned own.textAlign false size (size / 2) 2; .arr [.str own.textAlign, numbers [free, more]]),
    ("block", let (free, _) := aligned own.blockAlign false (2 * size) size 1; .arr [.str own.blockAlign, .str (near free)]),
    ("inline", let (free, _) := aligned own.inlineAlign false size (size / 2) 1; .arr [.str own.inlineAlign, .str (near free)]),
    ("shift", .str (near own.baselineShift)), ("line", .str (near (heightOfLine own.lineHeight 10 own.baselineShift))),
    ("position", .str own.textPosition),
    -- A line of text in 10 points, 10 characters of 5 points each.
    ("size", let (depth, length) := contentSize own (.text 10 (List.replicate 10 5)); numbers [depth, length]),
    ("mixed", let (depth, length) := contentSize own (.mixed [(0, 8, 2), (own.baselineShift, 6, 1)] [5, 5]); numbers [depth, length]),
    ("blocks", let (depth, length) := contentSize own (.blocks [⟨10, 1, 2⟩, ⟨10, 3, 1⟩] size); numbers [depth, length]),
    ("decoration", .arr [.str style, orNull numbers color, orNull (fun x => .str (near x)) thickness, .bool (isDecorated isText levels)]),
    ("ruby", .arr [.str own.rubyAlign, .str (nameOf (rubyForm own.rubyPosition)), numbers (rubyPlaces own.rubyAlign false false 30 [5, 5])]),
    ("orientation", .arr ([true, false].map fun isFull =>
      let (angle, along) := orientationOf own.orientation isFull 10 12
      .arr [.num angle, .str (near along)])),
    ("columns", .arr ((columnsOf own size).map fun (x, width) => numbers [x, width])),
    -- A square of 10 points behind 5 points of both directions.
    ("square", ofRectangle (boxIn own.mode area 5 5 10 10)), ("kids", ofKids tree formats above element size)]

/-! ## An element -/

/-- An element with its type, and what the standard attributes say of it. -/
def ofElement (file : File) (tree : Tree) (formats : List String) (pages : List Page) (size : Option Rat) (element : Structure.Element)
    (above : List Structure.Element) : Json :=
  let place := tree.place
  let (role, _) := tree.role element
  let cells := if role == "Table" then tree.cells above element else []
  let get := Gen.StructureElement.get place element.entries
  let own : List (String × Json) := [("type", .str element.type), ("role", .str role), ("depth", .num above.length),
    ("title", orNull .str (tree.title? element)),
    ("schema", orNull (ofFile place) (element.namespace'.bind tree.schema?)), ("name", match get Gen.StructureElement.ID with
      | some (.string name) => orFault ofIdentifier (tree.named? name)
      | _ => .null),
    ("outdated", .num (tree.outdated element).length), ("refers", .arr ((tree.references element).map fun (number, _) => .num number))]
  let table : List (String × Json) := if cells.isEmpty then [] else [("cells", .arr (cells.map (ofCell tree cells))),
    ("tracks", ofTracks tree formats above element cells),
    ("summary", orNull .str (tree.summary? formats above element))]
  let list : List (String × Json) := if role == "L" then
    let numbering := tree.numbering above element
    let items := (element.kids.filter fun | .inl kid => (tree.role kid).1 == "LI" | .inr _ => false).length
    let language := tree.languageAt (((textOf? (Gen.Catalog.get file.place file.catalog Gen.Catalog.Lang)).map languageIn).getD "") above element
    let (isOrdered, _) := listLabel numbering language 0
    let beside := match above.head? with
      | some parent => parent.kids.filterMap fun | .inl kid => some kid | .inr _ => none
      | none => tree.elements
    [("numbering", .str numbering), ("ordered", .bool isOrdered),
      ("labels", words ((List.range items).map fun i => (listLabel numbering language i).2)),
      ("continues", orFault ofIdentifier (tree.continued? beside element))] else []
  let field : List (String × Json) := (tree.printedField? element).toList.map fun one =>
    ("field", .obj [("role", .str one.role), ("state", .str one.state), ("description", .str one.description)])
  let artifact : List (String × Json) := if role == "Artifact" then
    let one := tree.artifact formats element
    let covers := (pageOf file pages above element).bind fun page => (page.shownBox? file).bind fun crop => one.covers crop
    [("artifact", .obj [("type", .str one.type), ("subtype", .str one.subtype), ("box", orNull ofRectangle one.box),
      ("attached", words one.attached), ("covers", orNull ofRectangle covers)])] else []
  let properties := tree.userProperties element
  let ofUser : List (String × Json) := if properties.isEmpty then [] else [("properties", .arr (properties.map fun one =>
    .obj [("name", .str one.name), ("shown", .str one.shown), ("hidden", .bool one.isHidden)]))]
  let said := tree.pronunciation above element
  let spoken : List (String × Json) := match said.phoneme with
    | some phoneme => [("spoken", .arr [.str said.alphabet, .str phoneme, .num said.lexicons.length])]
    | none => []
  let layout : List (String × Json) := size.toList.map fun size => ("layout", ofLayout tree formats above element size)
  .obj (own ++ table ++ list ++ field ++ artifact ++ ofUser ++ spoken ++ layout)

/-- The types of the elements that are left for another format, each behind those around it: `NonStruct` says nothing there. -/
def exported (tree : Tree) : List String :=
  (tree.exported (tree.elements.map .inl)).filterMap fun | .inl one => some one.type | .inr _ => none

/-- The structure of a document. With `"width"` each element is laid out in an area so many points wide. -/
def structure' (request : Json) (file : File) : Json := match file.structure? limits with
  | .error stop => ofStop stop
  | .ok none => .null
  | .ok (some tree) =>
    let formats := (((request.field? "formats").bind Json.arr?).getD []).filterMap Json.str?
    let pages := file.pages.toOption.getD []
    let size : Option Rat := ((request.field? "width").bind Json.nat?).map fun n => (n : Rat)
    let place := file.place
    let ofPage (page : Page) : Json := orFault ofIdentifier (tree.parentOf? page.entries (some 0))
    let ofAnnotations (page : Page) : Json := .arr ((page.annotations file).map fun one =>
      orFault ofIdentifier (tree.parentOf? one.entries none))
    .obj [("tagged", .bool tree.isTagged), ("doubtful", .bool tree.isDoubtful),
      ("elements", .arr (tree.all.map fun (element, above) => ofElement file tree formats pages size element above)),
      ("problems", .arr (tree.problems.map fun (element, why) => .obj [("type", .str element.type), ("wrong", words why)])),
      ("objects", .arr (tree.objectsInOrder.map fun (number, _) => .num number)), ("exported", words (exported tree)),
      -- The elements that the first sequence of each page and its annotations belong to.
      ("pages", .arr (pages.map ofPage)), ("annotations", .arr (pages.map ofAnnotations)),
      ("labels", orStop (fun form => .arr ((form.map (·.fields)).getD [] |>.map fun field =>
        .str (fieldLabel place field.entries field.name)))
        (file.form? limits))]

end Pdf.Run.Structured
