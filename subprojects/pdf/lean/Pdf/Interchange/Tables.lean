import Pdf.Adobe.Gen.Languages
import Pdf.Interchange.Layout
import Unicode.Casing.Text

/-!
# Tables, lists and fields of a tagged document (ISO 32000-2, 14.8.4.8 and 14.8.5.5 to 14.8.5.8)
-/

namespace Pdf

namespace Structure

/-! ## Tables (tables 371 and 384) -/

/-- A cell with where it is in its table, from the first row and the first column on. -/
structure Cell where
  element : Element
  isHeader : Bool
  row : Nat
  column : Nat
  rows : Nat
  columns : Nat

/-- Put the cells of the rows where they are free, one behind the other along the lines: a cell takes as many rows and columns as it says
(table 384: 0x00034369, 0xc328a6df, 0xc36bf47d, 0x6eef1813, 0x9d3c0a46). -/
def placed (rows : List (List (Element × Bool × Nat × Nat))) : List Cell :=
  (rows.foldl (init := (0, ([] : List Cell))) fun (row, all) cells =>
    let isTaken (all : List Cell) (column : Nat) : Bool := all.any fun one => one.row ≤ row && row < one.row + one.rows
        && one.column ≤ column && column < one.column + one.columns
    let next := (cells.foldl (init := (0, all)) fun (column, all) (element, isHeader, height, width) =>
      let width := max 1 width
      -- The first column from here on that is free, where there are no more taken ones than all cells have.
      let bound := column + (all.foldl (fun n one => n + one.columns) 0) + 1
      let free := ((List.range (bound - column + 1)).map (column + ·)).find? fun start => (List.range width).all fun i =>
        !isTaken all (start + i)
      let start := free.getD bound
      (start + width, { element, isHeader, row, column := start, rows := max 1 height, columns := width } :: all)).2
    (row + 1, next)).2.reverse

/-- The cells of an element of the type `Table`: its rows can be in groups for its head, its body and its foot. -/
def Tree.cells (tree : Tree) (above : List Element) (table : Element) : List Cell :=
  let children (element : Element) : List Element := element.kids.filterMap fun | .inl kid => some kid | .inr _ => none
  let type (element : Element) : String := (tree.role element).1
  let rows : List (Element × List Element) := (children table).flatMap fun kid =>
    if type kid == "TR" then [(kid, [table])]
    else if ["THead", "TBody", "TFoot"].contains (type kid) then ((children kid).filter fun one => type one == "TR").map (·, [kid, table])
    else []
  placed (rows.map fun (row, between) => ((children row).filter fun cell => ["TH", "TD"].contains (type cell)).map fun cell =>
    let number (key : String) : Nat := ((tree.attribute? [] "Table" key (row :: between ++ above) cell).bind Object.natural?).getD 1
    (cell, type cell == "TH", number "RowSpan", number "ColSpan"))

/-- Which rows and columns a header is for (table 384: 0x618ce2c4, 0x64a3acd9): `Row`, `Column` or `Both`, and without its word by where it
is. -/
def Tree.scope (tree : Tree) (cell : Cell) : String := match tree.attribute? [] "Table" "Scope" [] cell.element with
  | some (.name name) => name
  | _ => match cell.row, cell.column with
    | 0, 0 => "Both"
    | 0, _ => "Column"
    | _, 0 => "Row"
    | _, _ => "Both"

/-- The names of the headers that a cell has itself (table 384, 0x21f85be2). -/
def Tree.ownHeaders (tree : Tree) (cell : Cell) : List ByteArray := match tree.attribute? [] "Table" "Headers" [] cell.element with
  | some (.array items) => items.filterMap fun item => match tree.place.follow item with | .string name => some name | _ => none
  | _ => []

/-- What a table is for and how it is made, in a text for whoever has it read aloud (table 384, 0x1df673cb). -/
def Tree.summary? (tree : Tree) (forFormat : List String) (above : List Element) (table : Element) : Option String :=
  textOf? (tree.attribute? forFormat "Table" "Summary" above table)

/-- What a header is called in short, for whoever says it again before each of its cells (table 384: 0xa1120786, 0x618ce2c4). -/
def Tree.short? (tree : Tree) (cell : Cell) : Option String :=
  if cell.isHeader then textOf? (tree.attribute? [] "Table" "Short" [] cell.element) else none

/-- The cells but for one, by its place. -/
def Cell.without (one : Cell) (cells : List Cell) : List Cell := cells.filter fun other => !(other.row = one.row && other.column = one.column)

/-- All headers of a cell, the nearest first, those of its row and those of its column. Where cells name them, they are these and those that
these name in their turn (0x8c10d20d), and one with the scope `Both` is a header for both (0xb87714ce). Elsewhere they are looked for from
the cell to the edge of the table (14.8.4.8.3): up to a data cell behind a header, or to a header that names others itself, which then
count. `isNamed` says whether an element has a name. -/
def Tree.headers (tree : Tree) (cells : List Cell) (cell : Cell) : List Cell × List Cell :=
  let identifierOf (one : Cell) : Option ByteArray := match (tree.place.find? one.element.entries "ID").map tree.place.follow with
    | some (.string name) => some name
    | _ => none
  let named (names : List ByteArray) : List Cell := names.filterMap fun name => cells.find? fun one =>
    one.isHeader && identifierOf one = some name
  -- Each cell once, with those that it names behind all that wait: `left` has the cells that were not there yet.
  let rec spread (left waiting seen : List Cell) : List Cell := match waiting with
    | [] => seen
    | one :: rest =>
      if (one.without left).length < left.length then spread (one.without left) (rest ++ named (tree.ownHeaders one)) (seen ++ [one])
      else spread left rest seen
  termination_by (left.length, waiting.length)
  let explicit := named (tree.ownHeaders cell)
  if !explicit.isEmpty then
    let all := spread cells explicit []
    (all.filter fun one => tree.scope one != "Column", all.filter fun one => tree.scope one != "Row")
  else
    let search (isRow : Bool) : List Cell :=
      let before := if isRow then cells.filter fun one => one.row ≤ cell.row && cell.row < one.row + one.rows
          && one.column + one.columns ≤ cell.column
        else cells.filter fun one => one.column ≤ cell.column && cell.column < one.column + one.columns && one.row + one.rows ≤ cell.row
      let near := before.mergeSort fun a b => if isRow then b.column ≤ a.column else b.row ≤ a.row
      let rec go : List Cell → (hasHeader : Bool) → List Cell
        | [], _ => []
        | one :: rest, hasHeader =>
          if !one.isHeader then if hasHeader then [] else go rest false
          else
            -- A header for the other direction is as if it were not there, whatever it names.
            if !["Both", if isRow then "Row" else "Column"].contains (tree.scope one) then go rest hasHeader
            else
              let own := tree.ownHeaders one
              one :: if own.isEmpty then go rest true else spread cells (named own) []
      go near false
    (search true, search false)

/-- How large the cells of a table are along one direction (14.8.5.4.5, 0x69e270da): each row is as high as its highest cell, and each
column as wide as its widest. What a cell in several of them needs more is spread over them. `sizes` has the first one, how many, and the
size. -/
def tracks (count : Nat) (sizes : List (Nat × Nat × Rat)) : List Rat :=
  let single := (List.range count).map fun i => (sizes.filter fun (start, n, _) => start = i && n = 1).foldl (fun m (_, _, size) =>
    max m size) 0
  (sizes.filter fun (_, n, _) => 1 < n).foldl (init := single) fun all (start, n, size) =>
    let have' := ((all.drop start).take n).foldl (· + ·) 0
    if have' < size then all.mapIdx fun i own => if start ≤ i && i < start + n then own + (size - have') / n else own else all

/-! ## Lists (tables 370 and 382) -/

/-- The capital letters of a language in their order (table 382, 0x33f87f99), by its tag as far as there are letters for that: those of
`zh-Hant-HK` are those of `zh-Hant`. A language without any, and none at all, has those of English. -/
def alphabetOf (language : String) : List String :=
  let of (tag : String) : Option String := Adobe.Gen.alphabets.lookup tag
  let parts := language.toLower.splitOn "-"
  let own := ((List.range parts.length).map fun cut => "-".intercalate (parts.take (parts.length - cut))).findSome? of
  ((own <|> of "en").getD "").splitOn " "

/-- A number in letters: `A` to `Z` and then `AA` to `ZZ`, as the labels of pages have them (table 161), with as many letters as a language has. -/
def lettered (letters : List String) (n : Nat) : String :=
  if n = 0 || letters.isEmpty then "" else String.join (List.replicate ((n - 1) / letters.length + 1) (letters.getD ((n - 1) % letters.length) ""))

/-- Whether a list is in an order (0xc86c69b7 of table 382), and the label of an item where the list itself has none: a number or a letter,
or a mark. The letters are those of the language that holds there (0x33f87f99). -/
def listLabel (numbering language : String) (index : Nat) : Bool × String :=
  let n := index + 1
  match numbering with
  | "Decimal" => (true, toString n)
  | "UpperRoman" => (true, numeral (some "R") n)
  | "LowerRoman" => (true, numeral (some "r") n)
  | "UpperAlpha" => (true, lettered (alphabetOf language) n)
  | "LowerAlpha" => (true, Unicode.String.lowercase (lettered (alphabetOf language) n) (language.toLower.splitOn "-").head?)
  | "Ordered" => (true, toString n)
  | "Disc" => (false, "•")
  | "Circle" => (false, "◦")
  | "Square" => (false, "▪")
  | "Unordered" => (false, "•")
  | _ => (false, "")

/-- How a list is numbered (table 382): one in another one is as that one, unless it says something else. `None` is a list without any. -/
def Tree.numbering (tree : Tree) (above : List Element) (list : Element) : String :=
  nameIn (tree.attribute? [] "List" "ListNumbering" above list) "None"

/-- Which list a list goes on with (table 382): the one that it names, or the last one before it beside it. -/
def Tree.continued? (tree : Tree) (beside : List Element) (list : Element) : Except Fault (Option (Nat × Nat)) :=
  let isList (element : Element) : Bool := (tree.role element).1 == "L"
  if tree.attribute? [] "List" "ContinuedList" [] list != some (.boolean true) then .ok none
  else match tree.attribute? [] "List" "ContinuedFrom" [] list with
    | some (.string name) => tree.named? name
    | _ => .ok (((beside.takeWhile fun one => one.identifier != list.identifier).reverse.find? isList).bind (·.identifier))

/-! ## Fields that are only printed (table 383) -/

/-- A field on a page that nobody can fill in: `rb`, `cb`, `pb`, `tv` or `lb` (0x36d313ab, 0xf5fc380e: the text of a `tv` is the content of
the element), whether it is `on`, `off` or `neutral`, and what it is called. -/
structure PrintedField where
  role : String
  state : String
  description : String
deriving Repr, DecidableEq

def Tree.printedField? (tree : Tree) (element : Element) : Option PrintedField :=
  let find (key : String) : Option Object := tree.attribute? [] "PrintField" key [] element
  match find "Role" with
  | some (.name role) => some { role, state := nameIn (find "Checked" <|> find "checked") "off"
                                description := (textOf? (find "Desc")).getD "" }
  | _ => none

/-! ## What is no content (14.8.2.2, tables 363 and 385) -/

/-- What something is that belongs to the page or its layout and not to what the document says: running heads, rules, marks for the printer,
backgrounds, or what is only here, such as numbers of lines. -/
structure Artifact where
  /-- `Pagination`, `Layout`, `Page`, `Background` or `Inline`. -/
  type : String
  /-- `Header`, `Footer`, `Watermark`, `PageNum`, `Bates`, `LineNum`, `Redaction` or another one; only for the first and the last type
  (0x5ef62412). -/
  subtype : String
  box : Option Rectangle
  /-- The edges of the page, as its crop box has them, that it belongs to (0xf1cf8572, 0xc2eb022b). -/
  attached : List String
deriving Repr, DecidableEq

def Artifact.read (place : Place) (entries : Dictionary) : Artifact :=
  let get := Gen.ArtifactProperties.get place entries
  { type := nameIn (get Gen.ArtifactProperties.Type), subtype := nameIn (get Gen.ArtifactProperties.Subtype)
    box := (get Gen.ArtifactProperties.BBox).bind place.rectangle?
    attached := match get Gen.ArtifactProperties.Attached with
      | some (.array items) => items.map fun item => nameIn (some (place.follow item))
      | _ => [] }

/-- What an `Artifact` element says of itself by its attributes (table 385). They have the names of table 363, but nothing for edges. -/
def Tree.artifact (tree : Tree) (forFormat : List String) (element : Element) : Artifact :=
  .read tree.place (Gen.ArtifactAttributes.entries.filterMap fun entry => match entry.key with
    | .name key => (tree.attribute? forFormat "Artifact" key [] element).map (key, ·)
    | _ => none)

/-- Where a background lies: on all of a page or on what its box says, or, for one that stands below something else than a page, on all of
that, whose rectangle is `around` (table 363: 0xed2a4794, 0xdfa7cd3e). Edges are only for what is of a page as such and for the background
of a whole one (0xcbe4c1e8), and two opposite ones make it as wide or as high as the page (0x5078ebdf). -/
def Artifact.covers (artifact : Artifact) (crop : Rectangle) (around : Option Rectangle := none) : Option Rectangle :=
  let isBackground := artifact.type == "Background"
  let has (edge : String) : Bool := artifact.attached.contains edge
    && (artifact.type == "Pagination" || isBackground && around.isNone)
  let own := artifact.box.getD (around.getD crop)
  let across := if has "Left" && has "Right" then (crop.left, crop.right) else (own.left, own.right)
  let along := if has "Top" && has "Bottom" then (crop.bottom, crop.top) else (own.bottom, own.top)
  if isBackground || artifact.box.isSome then some ⟨across.1, along.1, across.2, along.2⟩ else none

end Structure

end Pdf
