import Pdf.FilterTest
import Pdf.Interactive.Comment
import Pdf.Interactive.Document
import Pdf.PageTest

/-!
# Small documents, and what a viewer knows of them (ISO 32000-2, clauses 12 and 14)
-/

namespace Pdf.DocumentTest

open PageTest FilterTest

def text (value : String) : Object := .string value.toUTF8

/-- A minimal XMP packet for `Metadata` streams. -/
def xmp : ByteArray := "<?xpacket begin=\"\"?><x:xmpmeta xmlns:x=\"adobe:ns:meta/\"></x:xmpmeta>".toUTF8

/-- The same bytes with an RFC 1950 wrapper (`FilterTest.stored`). -/
def xmpCompressed : ByteArray := stored xmp

/-- A file with two pages, with entries for its catalog and its first page, and other objects from the number 10 on. -/
def file? (catalog page : Dictionary) (others : List Object := []) (draws : String := "") : Option File :=
  let own (more : Dictionary) : Object := .dictionary ([("Type", name "Page"), ("Parent", .reference 2 0),
    ("Resources", .dictionary [("Font", .dictionary [("F", .reference 9 0)])]), ("MediaBox", integers [0, 0, 100, 100])].filter
      (fun (key, _) => (more.lookup key).isNone) ++ more)
  let font : Object := .dictionary [("Type", name "Font"), ("Subtype", name "Type1"), ("BaseFont", name "Squares"),
      ("FirstChar", .integer 97),
    ("LastChar", .integer 98), ("Widths", integers [1000, 500]), ("Encoding", name "WinAnsiEncoding"),
    ("FontDescriptor", .dictionary [("Type", name "FontDescriptor"), ("FontName", name "Squares"), ("Flags", .integer 32)])]
  (Write.file? ⟨2, 0⟩ ([
    (1, .dictionary ([("Type", name "Catalog"), ("Pages", .reference 2 0)] ++ catalog)),
    (2, .dictionary [("Type", name "Pages"), ("Kids", .array [.reference 3 0, .reference 4 0]), ("Count", .integer 2)]),
    (3, own ([("Contents", .reference 5 0)] ++ page)), (4, own []), (5, .stream [] draws.toUTF8), (9, font)]
      ++ others.mapIdx fun i object => (10 + i, object)) [("Root", .reference 1 0)]).bind fun bytes => (File.read bytes).toOption

def reading : Page.Reading := { PageTest.reading with
  unicode := { named? := fun | "a" => some 0x61 | "b" => some 0x62 | _ => none } }

/-! ## Outlines, destinations and labels (12.3, 12.4) -/

/-- spec 070 FR2, FR16: an outline with a title, a named destination and an action, the pages that they lead to, and labels of pages. -/
def documents_are_found_their_way_through : Bool :=
  let found := do
    let file ← file? [("Outlines", .reference 10 0), ("Names", .dictionary [("Dests", .dictionary [("Names",
          .array [text "two", .array [.reference 4 0, name "FitH", .integer 50]])])]),
        ("PageLabels", .dictionary [("Nums", .array [.integer 0, .dictionary [("S", name "r")], .integer 1, .dictionary [("S", name "D"),
          ("P", text "A-"), ("St", .integer 7)]])]),
        ("OpenAction", .array [.reference 4 0, name "Fit"])] []
      [.dictionary [("Type", name "Outlines"), ("First", .reference 11 0), ("Last", .reference 12 0), ("Count", .integer 2)],
        .dictionary [("Title", text "One"), ("Parent", .reference 10 0), ("Next", .reference 12 0),
            ("Dest", .array [.reference 3 0, name "Fit"])],
        .dictionary [("Title", text "Two"), ("Parent", .reference 10 0), ("Prev", .reference 11 0),
          ("A", .dictionary [("S", name "GoTo"), ("D", text "two")])]]
    let items ← file.outline.toOption
    let index (goal : Object) : Option Nat :=
      (GoTo.read? file goal).toOption.join.bind fun goTo => (goTo.pageIndex? file).toOption.join
    let goals := items.map fun item => match item with
      | .mk title goal action .. => (title, goal.bind index, match action.bind fun own => (Action.read file.place own).toOption with
        | some (.goTo goal _) => index goal
        | _ => none)
    let first := match ← file.opening.toOption with | .inl goTo => (goTo.pageIndex? file).toOption.join | .inr _ => none
    return (goals, first, ← (file.pageLabels 2).toOption, index (text "none"))
  found == some ([("One", some 0, none), ("Two", none, some 1)], some 1, ["i", "A-7"], none)

#guard documents_are_found_their_way_through

/-- A document with so many bookmarks in a row, the last one of which names what is given, and the entry of its catalog that is given. -/
def inARow? (key : String) (count : Nat) (last : Dictionary) (catalog : Dictionary) : Option File :=
  file? catalog [] ((List.range count).map fun i => .dictionary ([("Title", text s!"{i}")]
    ++ if i + 1 < count then [(key, .reference (11 + i) 0)] else last))

/-- spec 070 FR15, FR16: a list of bookmarks or of folders has all of its items, however many there are, and one that leads in a circle ends
with the number of an object; so do things that are in themselves. A thread is a ring, and all of its beads are there. -/
def lists_are_whole : Bool :=
  let below (key : String) : Dictionary := [(key, .reference 10 0)]
  let outline (count : Nat) (last : Dictionary) : Except Stop (List OutlineItem) :=
    match inARow? "Next" count last [("Outlines", .dictionary (below "First"))] with
    | some file => file.outline
    | none => .ok []
  let size {α : Type} : Except Stop (List α) → Nat ⊕ Stop | .ok all => .inl all.length | .error stop => .inr stop
  let circle (number : Nat) : Nat ⊕ Stop := .inr (.wrong (noNode (some (number, 0))))
  let beads (count : Nat) (last : Dictionary) : List Nat ⊕ Fault :=
    match inARow? "N" count last [("Threads", .array [.dictionary (below "F")])] with
    | some file => match file.articles with | .ok all => .inl (all.map (·.beads.length)) | .error fault => .inr fault
    | none => .inl []
  let folders (last : Dictionary) :=
    match inARow? "Next" 1500 last [("Collection", .dictionary [("Folders", .dictionary (("ID", .integer 0) :: below "Child"))])] with
    | some file => (Collection.read? file).map fun one => ((one.bind (·.root)).map fun folder => (Collection.folderIds folder)).getD []
    | none => .ok []
  size (outline 1500 []) = .inl 1500 && size (outline 20 [("Next", .reference 12 0)]) = circle 12
    && size (outline 20 [("First", .reference 29 0)]) = circle 29
    && size (folders []) = .inl 1501 && size (folders [("Child", .reference 15 0)]) = circle 1509
    && beads 1500 [("N", .reference 10 0)] = .inl [1500] && beads 5 [("N", .reference 11 0)] = .inr (noNode (some (11, 0)))

#guard lists_are_whole

/-! ## Metadata, identifiers and piece information (14.3 to 14.5) -/

/-- spec 070 FR2: the document information dictionary, XMP metadata streams, trailer identifiers, and page-piece data are read. -/
def metadata_is_read : Bool :=
  let first := "AAAAAAAAAAAAAAAA".toUTF8
  let second := "BBBBBBBBBBBBBBBB".toUTF8
  let found := do
    let bytes ← Write.file? ⟨2, 0⟩ [
        (1, .dictionary [("Type", name "Catalog"), ("Pages", .reference 2 0), ("Metadata", .reference 7 0)]),
        (2, .dictionary [("Type", name "Pages"), ("Kids", .array [.reference 3 0]), ("Count", .integer 1)]),
        (3, .dictionary [("Type", name "Page"), ("Parent", .reference 2 0), ("Resources", .dictionary []),
          ("MediaBox", integers [0, 0, 100, 100]),
          ("LastModified", text "D:20261230120000Z"),
          ("PieceInfo", .dictionary [("Maker", .dictionary [("Private", text "left"), ("LastModified", text "D:20261230120000Z")])])]),
        (6, .dictionary [("Title", text "Title"), ("Author", text "Author"), ("Subject", text "Subject"), ("Keywords", text "one, two"),
          ("CreationDate", text "D:20260101000000Z"), ("ModDate", text "D:20261230120000Z"), ("Trapped", name "True")]),
        (7, .stream [("Type", name "Metadata"), ("Subtype", name "XML")] xmp),
        (8, .stream [("Type", name "Metadata"), ("Subtype", name "XML"), ("Filter", name "FlateDecode")] xmpCompressed)]
      [("Root", .reference 1 0), ("Info", .reference 6 0), ("ID", .array [.string first, .string second])]
    let file ← (File.read bytes).toOption
    let place := file.place
    let catalog := file.catalog
    let information := file.information
    let page ← file.pages.toOption >>= fun pages => pages.head?
    let modified := date? "D:20261230120000Z"
    let compressed ← Write.file? ⟨2, 0⟩ [(1, .dictionary [("Metadata", .reference 8 0)]), (8, .stream
        [("Type", name "Metadata"), ("Subtype", name "XML"), ("Filter", name "FlateDecode")] xmpCompressed)] [("Root", .reference 1 0)]
    let compressed ← (File.read compressed).toOption
    return (information, place.metadata? catalog {}, file.identifiers?, matching (first, first) (first, second),
      matching (first, second) (first, second), matching (first, first) (second, second),
      place.leftBy? page.entries "Maker" modified, place.leftBy? page.entries "Maker" none,
      place.leftBy? page.entries "Other" modified, compressed.place.metadata? compressed.catalog {})
  let isXmp (read : Except Stop (Option ByteArray)) :=
    match read with | .ok (some bytes) => bytes == xmp | _ => false
  match found with
  | some (information, catalogMeta, ids, matchOtherState, matchSame, matchOther, byDate, byPage, absent, flateMeta) =>
    information.created == some { year := 2026, month := 1, day := 1 }
      && information.modified == some { year := 2026, month := 12, day := 30, hour := 12 }
      && information.texts == [("Title", "Title"), ("Author", "Author"), ("Subject", "Subject"), ("Keywords", "one, two")]
      && information.isTrapped == some true && isXmp catalogMeta && ids == some (first, second)
      && matchOtherState == .otherState && matchSame == .same && matchOther == .other && byDate == some (text "left", true)
      && byPage == some (text "left", true) && absent == none && isXmp flateMeta
  | none => false

#guard metadata_is_read

/-! ## Annotations and forms (12.5, 12.7) -/

/-- The color of a point of the first page with its annotations, from the lower left corner. -/
def colorAt (file : File) (x y : Rat) : Option (List Rat) := do
  let page ← (← file.pages.toOption).head?
  let box ← page.shownBox? file
  let (matrix, _, _) := Page.toDevice box 0 1
  let (_, context, _, _) ← (page.marks file reading matrix box).toOption
  let marks ← (page.allMarks file reading matrix box).toOption
  let (layers, _) ← (Layer.ofMarks context context.limits.depth context.limits.operators marks).toOption
  let target : Target := { device := screen, place := context.place }
  (Render.pageAt target [1, 1, 1] false none layers ⟨x, 100 - y⟩).toOption

/-- spec 070 FR16: an appearance is made to fit its rectangle, a hidden annotation is not there, one without an appearance is drawn from its
entries, and a click on a link says where it leads (12.5.5, 12.5.6). -/
def annotations_are_shown : Bool :=
  let stamp (flags : Int) : Object := .dictionary [("Type", name "Annot"), ("Subtype", name "Stamp"), ("Rect", integers [20, 20, 60, 40]),
    ("F", .integer flags), ("AP", .dictionary [("N", .reference 11 0)])]
  let form : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"),
      ("BBox", integers [0, 0, 10, 10])] "0 0 1 rg 0 0 5 10 re f".toUTF8
  let square : Object := .dictionary [("Type", name "Annot"), ("Subtype", name "Square"), ("Rect", integers [20, 60, 60, 80]),
    ("C", integers [1, 0, 0]), ("IC", integers [0, 1, 0]), ("BS", .dictionary [("W", .integer 4)])]
  let link : Object := .dictionary [("Type", name "Annot"), ("Subtype", name "Link"), ("Rect", integers [0, 0, 10, 10]),
    ("A", .dictionary [("S", name "URI"), ("URI", text "https://a.example/")])]
  let page (flags : Int) : Option File := file? [] [("Annots", .array [.reference 10 0, .reference 12 0, .reference 13 0])]
    [stamp flags, form, square, link]
  let colors (flags : Int) (points : List (Rat × Rat)) := (page flags).bind fun file => points.mapM fun (x, y) => colorAt file x y
  let leads := do
    let file ← page 0
    let all := (← (← file.pages.toOption).head?).annotations file
    let own ← all.find? (·.type == "Link")
    match (← (own.activation? file.place).toOption) with
    | some (.uri uri _) => return (own.isHit file.place ⟨5, 5⟩ .standard, own.isHit file.place ⟨50, 50⟩ .standard, uri)
    | _ => none
  colors 0 [(30, 30), (50, 30), (21, 70), (40, 70), (90, 90)] == some [blue, white, red, green, white]
    && colors 2 [(30, 30), (40, 70)] == some [white, green] && leads == some (true, false, "https://a.example/")

#guard annotations_are_shown

/-- spec 070 FR16: a free text with a callout has its line from the point that it is about over the knee to the text, with its ending at
that point, and the border of what `RD` leaves for the text (12.5.6.6, table 177, Figure 79). One with another intent has no such line. -/
def callouts_are_drawn : Bool :=
  let own (intent : String) (more : Dictionary) : Option File := file? [] [("Annots", .array [.reference 10 0])]
    [.dictionary ([("Type", name "Annot"), ("Subtype", name "FreeText"), ("Rect", integers [0, 0, 100, 100]),
      ("RD", integers [50, 60, 10, 10]), ("DA", text "/F 10 Tf"), ("C", integers [1, 0, 0]), ("IT", name intent),
      ("CL", integers [10, 80, 30, 50, 50, 50])] ++ more)]
  let border (width : Int) : Dictionary := [("BS", .dictionary [("W", .integer width)])]
  let colors (file : Option File) (points : List (Rat × Rat)) := file.bind fun file => points.mapM fun (x, y) => colorAt file x y
  -- The line goes through `(20, 65)` and `(40, 50)`, and its ending is `3` to each side. `RD` has left, top, right and below, so the text
  -- has `[50 10 90 40]`.
  let line : List (Rat × Rat) := [(20, 65), (40, 50), (50, 45)]
  colors (own "FreeTextCallout" []) line == some [red, red, white] && colors (own "FreeText" []) line == some [white, white, white]
    && colors (own "FreeTextCallout" [("LE", name "Square")]) [(8, 82), (91, 25)] == some [red, white]
    && colors (own "FreeTextCallout" []) [(8, 82)] == some [white]
    && colors (own "FreeTextTypeWriter" (border 2)) (line ++ [(51, 25), (89, 25), (70, 39), (70, 25)]) ==
      some [white, white, white, red, red, red, white]
    && colors (own "FreeText" (border 0)) [(51, 25), (70, 39)] == some [white, white]

#guard callouts_are_drawn

/-- spec 070 FR16: the border of a link (12.5.4, tables 166, 168 and 176): a solid line of width 1 where nothing is said of it, in the
color of `C`, with round corners by `Border`, below by the style `U`, which is below each quadrilateral, and with one side darker than the
other by `B` and `I`. An array without any color draws nothing. The outline of a polygon can be that of a cloud (table 169). -/
def borders_are_drawn : Bool :=
  let own (type : String) (more : Dictionary) : Option File := file? [] [("Annots", .array [.reference 10 0])]
    [.dictionary ([("Type", name "Annot"), ("Subtype", name type), ("Rect", integers [20, 20, 80, 80])] ++ more)]
  let colors (type : String) (more : Dictionary) (points : List (Rat × Rat)) :=
    (own type more).bind fun file => points.mapM fun (x, y) => colorAt file x y
  let style (name' : String) (more : Dictionary := []) : String × Object :=
    ("BS", .dictionary ([("W", .integer 4), ("S", name name')] ++ more))
  let color := ("C", integers [1, 0, 0])
  let dark : List Rat := [1 / 2, 0, 0]
  -- The middles of the edges at the left, above, at the right and below, and the corner below on the left.
  let around (at' : Rat) : List (Rat × Rat) := [(20 + at', 50), (50, 80 - at'), (80 - at', 50), (50, 20 + at'), (20 + at', 20 + at')]
  let quads := ("QuadPoints", integers [30, 40, 70, 40, 70, 60, 30, 60])
  let square := ("Vertices", integers [30, 30, 70, 30, 70, 70, 30, 70])
  colors "Link" [] (around (1 / 2) ++ [(22, 50)]) == some [black, black, black, black, black, white]
    && colors "Link" [("Border", integers [0, 0, 0])] (around (1 / 2)) == some [white, white, white, white, white]
    && colors "Link" [color, ("Border", integers [10, 10, 4])] (around 2) == some [red, red, red, red, white]
    && colors "Link" [color, style "S"] (around 2) == some [red, red, red, red, red]
    && colors "Link" [color, style "U"] (around 2) == some [white, white, white, red, red]
    && colors "Link" [color, style "U", quads] [(50, 42), (50, 22), (50, 39)] == some [red, white, white]
    && colors "Link" [color, style "B"] [(22, 50), (50, 78), (78, 50), (50, 22)] == some [red, red, dark, dark]
    && colors "Link" [color, style "I"] [(22, 50), (50, 78), (78, 50), (50, 22)] == some [dark, dark, red, red]
    && colors "Link" [style "S", ("C", .array [])] (around 2) == some [white, white, white, white, white]
    && colors "Link" [color, style "D" [("D", integers [10])]] [(22, 25), (22, 35)] == some [red, white]
    -- Arcs of 8 along each side of 40 are 4 high, and end 32 from its beginning on.
    && colors "Polygon" [color, square] [(30, 50), (26, 50)] == some [red, white]
    && colors "Polygon" [color, square, ("BE", .dictionary [("S", name "C"), ("I", .integer 1)])]
      [(30, 50), (26, 50), (50, 26), (74, 50), (50, 74)] == some [white, red, red, red, red]

#guard borders_are_drawn

/-- spec 070 FR16: what a pointing device makes happen (12.6.3): nothing is entered while the button is down, only what was entered is left,
and before the next one is entered, and the button goes up only where it went down. -/
def pointers_make_events : Bool :=
  let run (events : List Action.PointerEvent) : List (Nat × Action.Trigger) :=
    (events.foldl (init := (({} : Action.Pointer), [])) fun (pointer, all) event =>
      let (next, more) := pointer.after event
      (next, all ++ more)).2
  run [.moves (some 1), .presses, .releases, .moves none] == [(1, .enter), (1, .down), (1, .up), (1, .exit)]
    && run [.moves (some 1), .moves (some 2), .moves (some 2)] == [(1, .enter), (1, .exit), (2, .enter)]
    && run [.presses, .moves (some 1), .releases, .moves none] == [(1, .enter), (1, .exit)]
    && run [.moves (some 1), .presses, .moves none, .moves (some 2), .releases] == [(1, .enter), (1, .down), (1, .exit), (2, .enter)]
    && run [.moves none, .presses, .releases] == []
    && run [.moves (some 1), .presses, .moves none, .moves (some 1), .releases]
      == [(1, .enter), (1, .down), (1, .exit), (1, .enter), (1, .up)]

#guard pointers_make_events

/-- spec 070 FR16: the fields of a form with their names and values, the state of a box to check, and a form after it is reset (12.7). -/
def forms_have_fields : Bool :=
  let found := do
    let file ← file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0, .reference 11 0])])]
      [("Annots", .array [.reference 11 0, .reference 12 0])]
      [.dictionary [("T", text "person"), ("FT", name "Tx"), ("Kids", .array [.reference 12 0])],
        .dictionary [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [0, 0, 10, 10]), ("T", text "agrees"),
          ("FT", name "Btn"), ("V", name "On"), ("AS", name "On"), ("AP", .dictionary [("N", .dictionary [("On", .reference 13 0),
            ("Off", .reference 13 0)])])],
        .dictionary [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [0, 20, 10, 30]), ("Parent", .reference 10 0),
          ("T", text "name"), ("V", text "Ada"), ("DV", text "Eve")],
        .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] .empty]
    let form ← (← file.form?.toOption)
    let place := file.place
    let shown (form : Form) := form.fields.map fun field => (field.name, field.type place, match field.type place with
      | "Tx" => ((field.text? place).toOption.join).getD ""
      | _ => field.exportValue place)
    return (shown form, shown (form.reset place []))
  found == some ([("person.name", "Tx", "Ada"), ("agrees", "Btn", "On")], [("person.name", "Tx", "Eve"), ("agrees", "Btn", "Off")])

#guard forms_have_fields

/-! ## Structure and text (14.7 to 14.9) -/

/-- spec 070 FR25: the text of a document with a tree is in the order of that tree, and without one in that of the page. The type of an
element is a standard one or leads to one. -/
def texts_are_read : Bool :=
  let draws := "BT /F 10 Tf /P <</MCID 1>> BDC 10 50 Td (b) Tj EMC /Head <</MCID 0>> BDC 0 30 Td (aa) Tj EMC ET"
  let root : List Object := [
    .dictionary [("Type", name "StructTreeRoot"), ("K", .array [.reference 11 0]), ("RoleMap", .dictionary [("Head", name "H1")]),
      ("ParentTree", .dictionary [("Nums", .array [.integer 0, .array [.reference 12 0, .reference 13 0]])])],
    .dictionary [("Type", name "StructElem"), ("S", name "Document"), ("P", .reference 10 0),
        ("K", .array [.reference 12 0, .reference 13 0])],
    .dictionary [("Type", name "StructElem"), ("S", name "Head"), ("P", .reference 11 0), ("Pg", .reference 3 0), ("K", .integer 0)],
    .dictionary [("Type", name "StructElem"), ("S", name "P"), ("P", .reference 11 0), ("Pg", .reference 3 0), ("K", .integer 1)]]
  let said (file : Option File) : Option String := do
    let runs ← (File.text (← file) reading).toOption
    return ("".intercalate (runs.map (·.text))).trimAscii.toString
  let tagged := file? [("StructTreeRoot", .reference 10 0), ("MarkInfo", .dictionary [("Marked", .boolean true)])]
      [("StructParents", .integer 0)]
    root draws
  let roles := do
    let tree ← (← (← tagged).structure?.toOption)
    let owner ← (tree.parentOf? [("StructParents", .integer 0)] (some 1)).toOption
    return (tree.all.map fun (element, _) => (tree.role element).1, owner)
  let words (file : Option File) : Option (List Char) := (said file).map fun text => text.toList.filter fun c => c == 'a' || c == 'b'
  words tagged == some ['a', 'a', 'b'] && words (file? [] [] [] draws) == some ['b', 'a', 'a']
    && roles == some (["Document", "H1", "P"], some (13, 0))

#guard texts_are_read

/-- A table with a header above and one at the left, and one cell, whose attributes these are; and a list in another one. -/
def structure? (ofCell ofCorner : List Object) : Option Structure.Tree := do
  let element (type : String) (above : Nat) (kids : List Nat) (more : Dictionary := []) : Object := .dictionary ([
    ("Type", name "StructElem"), ("S", name type), ("P", .reference above 0), ("K", .array (kids.map (.reference · 0)))] ++ more)
  let id (value : String) : String × Object := ("ID", text value)
  let file ← file? [("StructTreeRoot", .reference 10 0)] [] [
    .dictionary [("Type", name "StructTreeRoot"), ("K", .array [.reference 11 0, .reference 18 0])],
    element "Table" 10 [12, 15],
    element "TR" 11 [13, 14], element "TH" 12 [] [id "corner", ("A", .array ofCorner)], element "TH" 12 [] [id "top"],
    element "TR" 11 [16, 17], element "TH" 15 [] [id "left"], element "TD" 15 [] [("A", .array ofCell)],
    element "L" 10 [19] [("A", .dictionary [("O", name "List"), ("ListNumbering", name "Decimal"), ("ContinuedList", .boolean true)])],
    element "L" 18 []]
  file.structure?.toOption.join

/-- spec 070 FR25: an attribute counts from its own owner and from one that is none of the five common ones, and from no other of these
(14.8.5.4.1 to 14.8.5.8); the tables say which ones go down the tree; and a header that a cell names is one of its row, of its column, or of
both, by its scope (table 384, 0xb87714ce). -/
def attributes_have_their_owners : Bool :=
  let owned (owner : String) (entries : Dictionary) : Object := .dictionary (("O", name owner) :: entries)
  let find (ofCell : List Object) (forFormat : List String) (common key : String) : Option (Option Int) := do
    let tree ← structure? ofCell []
    let (cell, _) ← tree.all.find? fun (element, _) => element.type == "TD"
    return (tree.attribute? forFormat common key [] cell).bind fun | .integer n => some n | _ => none
  let span (owner : String) (n : Int) := owned owner [("RowSpan", .integer n)]
  let headersOf (ofCell ofCorner : List Object) : Option (List (List (Nat × Nat))) := do
    let tree ← structure? ofCell ofCorner
    let table ← tree.elements.head?
    let cells := tree.cells [] table
    let cell ← cells.find? fun one => one.element.type == "TD"
    let (ofRow, ofColumn) := tree.headers cells cell
    return [ofRow, ofColumn].map (·.map fun one => (one.row, one.column))
  let named (names : List String) := owned "Table" [("Headers", .array (names.map text))]
  let withScope (scope : String) := [owned "Table" [("Scope", name scope)]]
  let numberings := do
    let tree ← structure? [] []
    let outer ← tree.elements[1]?
    let inner ← outer.kids.findSome? fun | .inl kid => some kid | .inr _ => none
    return ([tree.numbering [] outer, tree.numbering [outer] inner],
      [tree.attribute? [] "List" "ContinuedList" [] outer, tree.attribute? [] "List" "ContinuedList" [outer] inner].map (·.isSome))
  find [span "Table" 2] [] "Table" "RowSpan" == some (some 2) && find [span "Layout" 2] [] "Table" "RowSpan" == some none
    && find [span "Table" 2, span "List" 3] ["List"] "Table" "RowSpan" == some (some 2)
    && find [span "Table" 2, span "HTML-5.00" 3] ["HTML-5.00"] "Table" "RowSpan" == some (some 3)
    && find [span "Table" 2, span "HTML-5.00" 3] [] "Table" "RowSpan" == some (some 2)
    && headersOf [] [] == some [[(1, 0)], [(0, 1)]]
    && headersOf [named ["corner", "left"]] [] == some [[(0, 0), (1, 0)], [(0, 0)]]
    && headersOf [named ["corner", "left"]] (withScope "Row") == some [[(0, 0), (1, 0)], []]
    && headersOf [named ["corner", "left"]] (withScope "Column") == some [[(1, 0)], [(0, 0)]]
    && numberings == some (["Decimal", "Decimal"], [true, false])

#guard attributes_have_their_owners

/-- spec 070 FR25: an element whose namespace the root of the tree doesn't list is named (table 354), as one is that is not where it can be.
-/
def trees_say_what_is_wrong : Bool :=
  let problems (listed : List Object) : Option (List (String × List String)) := do
    let file ← file? [("StructTreeRoot", .reference 10 0)] [] [
      .dictionary [("Type", name "StructTreeRoot"), ("K", .reference 11 0), ("Namespaces", .array listed)],
      .dictionary [("S", name "Document"), ("NS", .reference 13 0), ("K", .array [.reference 12 0])],
      .dictionary [("S", name "P"), ("NS", .reference 13 0), ("K", .dictionary [("S", name "Sect"), ("NS", .reference 13 0)])],
      .dictionary [("Type", name "Namespace"), ("NS", text "http://iso.org/pdf2/ssn")]]
    return (← (← file.structure?.toOption)).problems.map fun (element, wrong) => (element.type, wrong)
  problems [.reference 13 0] == some [("P", ["Sect"])] && problems [] == some [("Document", ["NS"]), ("P", ["Sect", "NS"]), ("Sect", ["NS"])]

#guard trees_say_what_is_wrong

/-- spec 070 FR15, FR25: an element that is in itself ends the reading of a structure with its number, where each of them had twice as many
below it, and one that only stands at two places is there twice. A tree that is as deep as the limit is read, and a deeper one ends by its
name. -/
def elements_are_in_none_of_their_own : Bool :=
  let tree (elements : List Object) : Except Stop (Option Structure.Tree) :=
    match file? [("StructTreeRoot", .reference 10 0)] [] (.dictionary [("Type", name "StructTreeRoot"), ("K", .reference 11 0)] :: elements) with
    | some file => file.structure?
    | none => .ok none
  let element (kids : List Nat) : Object := .dictionary [("S", name "P"), ("K", .array (kids.map (.reference · 0)))]
  let size (own : Except Stop (Option Structure.Tree)) : Option Nat ⊕ Stop := match own with
    | .ok tree => .inl (tree.map (·.all.length))
    | .error stop => .inr stop
  let deep (count : Nat) := (List.range count).map fun i => element (if i + 1 < count then [12 + i] else [])
  size (tree [element [11, 11]]) = .inr (.wrong (noNode (some (11, 0)))) && size (tree [element [12, 12], element []]) = .inl (some 3)
    && size (tree (deep 1000)) = .inl (some 1000) && size (tree (deep 1001)) = .inr (.limit "elements of a structure in each other")

#guard elements_are_in_none_of_their_own

/-- spec 070 FR25: a type that is mapped is another one, also if it is a standard one, and the way goes on to the first standard type or to
one that was there before (14.7.3, remark 2). So it is with 300 steps, and `P` and a type of its own can stand for each other. -/
def roles_lead_to_a_standard_type : Bool :=
  let role (map : List (String × String)) (type : String) : String :=
    let root : Dictionary := [("RoleMap", .dictionary (map.map fun (from_, to_) => (from_, name to_)))]
    let place : Place := { version := ⟨2, 0⟩ }
    let tree : Structure.Tree := { place, root, roles := Structure.rolesOf place root, elements := [], isTagged := true
                                   hasUserProperties := false, isDoubtful := false }
    (tree.role (.mk none type none [] [])).1
  let both := [("P", "Paragraph"), ("Paragraph", "P")]
  let far := (List.range 300).map fun i => (s!"T{i}", if i < 299 then s!"T{i + 1}" else "H2")
  let along := [("Text", "P"), ("P", "H1")]
  role both "P" == "P" && role both "Paragraph" == "P" && role along "Text" == "P" && role along "P" == "H1" && role far "T0" == "H2" && role [("A", "B"), ("B", "C"), ("C", "A")] "A" == "A" && role [] "Text" == "Text"

#guard roles_lead_to_a_standard_type

/-- spec 070 FR16: comments with their answers (12.5.6.2, 12.5.6.3), however deep they go; one whose answered annotation isn't there stands
by itself, and some that only answer each other in a circle are there once. -/
def comments_have_their_answers : Bool :=
  let one (number : Nat) (to_ : Option Nat) : Annotation := { identifier := some (number, 0), type := "Text", area := ⟨0, 0, 1, 1⟩
                                                              entries := (to_.map fun own => ("IRT", Object.reference own 0)).toList }
  let shown (all : List (Nat × Option Nat)) : List (List Nat) :=
    let place : Place := { version := ⟨2, 0⟩, objects := Objects.of (all.map fun (number, _) => (number, .dictionary [])) }
    (Annotation.threads place (all.map fun (number, to_) => one number to_)).map fun own => own.identifiers.filterMap (·.map (·.1))
  shown [(1, none), (2, some 1), (3, some 2), (4, some 1), (5, some 9)] == [[1, 2, 3, 4], [5]]
    && shown [(1, some 2), (2, some 1), (3, some 2), (4, none)] == [[4], [1, 2, 3]]
    && shown ((List.range 60).map fun i => (i + 1, if i = 0 then none else some i)) == [(List.range 60).map (· + 1)]

#guard comments_have_their_answers

/-- spec 070 FR12: what a page can use of optional content: groups that its resources name in themselves, in an expression, and in a form in
a form, and forms that lead in a circle are looked at once (8.11.3, table 99). The panel has the groups in lists that are in each other
(8.11.4.3). -/
def pages_have_their_groups : Bool :=
  let group (label : String) : Object := .dictionary [("Type", name "OCG"), ("Name", text label)]
  let form (own : Dictionary) : Object := .dictionary ([("Type", name "XObject"), ("Subtype", name "Form")] ++ own)
  let shown : Dictionary := [("ListMode", name "VisiblePages"),
    ("Order", .array [.reference 10 0, .array [text "more", .reference 11 0, .array [.reference 12 0, .reference 13 0]]])]
  let file := file? [("OCProperties", .dictionary [("OCGs", .array ([10, 11, 12, 13].map (.reference · 0))), ("D", .dictionary shown)])]
      [("Resources", .dictionary [("Properties", .dictionary [("a", .reference 10 0), ("b", .dictionary [("Type", name "OCMD"),
          ("VE", .array [name "And", .array [name "Not", .reference 11 0]])])]), ("XObject", .dictionary [("x", .reference 14 0)])])]
      [group "a", group "b", group "c", group "d", form [("Resources", .dictionary [("XObject", .dictionary [("y", .reference 15 0)])])],
        form [("OC", .reference 12 0), ("Resources", .dictionary [("XObject", .dictionary [("x", .reference 14 0)])])]]
  let found := do
    let file ← file
    let page ← (← file.pages.toOption).head?
    return ((page.optionalGroups file).map (·.1), (← (file.optionalContentPanel [page]).toOption).length)
  found == some ([10, 11, 12], 2)

#guard pages_have_their_groups

end Pdf.DocumentTest
