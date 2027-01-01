import Pdf.Interactive.Redaction
import Pdf.Interactive.Session
import Pdf.SessionTest

/-!
# What is left of a document when its redactions are applied (ISO 32000-2, 12.5.6.23)
-/

namespace Pdf.RedactionTest

open DocumentTest PageTest SessionTest

def stream (data : ByteArray) (entries : Dictionary := []) : Object := .stream (("Length", .integer data.size) :: entries) data

/-- A document whose first page draws this, with a redaction of a rectangle as the object 10 and more objects from 11 on. -/
def drawn? (draws : String) (area : List Int) (others : List Object := []) (resources more : Dictionary := []) (page : Dictionary := []) : Option File :=
  file? [] ([("Annots", .array [.reference 10 0])] ++ page ++ if resources.isEmpty then [] else [("Resources", .dictionary resources)])
    (.dictionary ([("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers area)] ++ more) :: others) draws

def applied? (file : Option File) : Option File := do
  let file ← file
  (file.redacted (← (← file.pages.toOption).head?) viewer.reading).toOption

/-- The first page as a sheet that says the color of any point. -/
def sheet? (file : Option File) : Option Page.Sheet := do
  let file ← file
  let page ← (← file.pages.toOption).head?
  (page.sheetOfAll file viewer.reading screen 1 false).toOption

/-- A place near the middle of each square of 5 points, by rows from above. No line of a test goes through one of them. -/
def placeOf (i : Nat) : Raster.Point := ⟨(5 * (i % 20 : Nat) + 2 + 1 / 61 : Rat), (5 * (i / 20 : Nat) + 2 + 1 / 67 : Rat)⟩

/-- The colors at all these places. -/
def colors (file : Option File) : Option (List (List Rat)) := do
  let sheet ← sheet? file
  ((List.range 400).mapM fun i => sheet.at [1, 1, 1] (placeOf i)).toOption

/-- Whether a page looks outside of a rectangle as it did, and has nothing inside, or there what an overlay puts on it. The rectangle is in
squares of 5 points from above on the left. -/
def onlyInside (before : Option File) (left top right bottom : Nat) (inside : List Rat := white) (later : Option File := none) : Bool :=
  match colors before, colors (later <|> applied? before) with
  | some old, some new => (List.range 400).all fun i =>
    let (x, y) := (i % 20, i / 20)
    if left ≤ x && x < right && top ≤ y && y < bottom then new[i]? == some inside else new[i]? == old[i]?
  | _, _ => false

/-- Whether the file, written as it is, has some bytes anywhere. -/
def has (file : Option File) (bytes : ByteArray) : Bool := match file with
  | none => true
  | some file => file.objects.toList.any fun (_, object) =>
    let whole : ByteArray := ⟨((Write.definition? 1 0 object).getD []).toArray⟩
    (List.range (whole.size + 1 - bytes.size)).any fun i => whole.extract i (i + bytes.size) == bytes

/-- spec 070 FR16: filled paths and lines lose what a region has of them and nothing else, also under a transformation, with holes in them
and with curves; a path that clips goes on doing so. -/
def paths_lose_what_is_inside : Bool :=
  let case (draws : String) : Bool := onlyInside (drawn? draws [20, 40, 60, 70]) 4 6 12 12
  case "1 0 0 rg 10 10 80 80 re f" && case "1 0 0 rg 0 0 1 RG 5 w 10 10 80 80 re B" && case "1 0 0 rg 10 10 80 80 re 30 30 40 40 re f*"
    && case "0 1 0 RG 5 w 0 55 m 100 55 l S 42 0 m 42 100 l S" && case "q 2 0 0 2 10 10 cm 1 0 0 rg 0 0 m 40 0 l 40 40 l 0 40 l h f Q"
    && case "1 0 0 rg 50 5 m 95 50 l 50 95 l 5 50 l h f" && case "0 0 1 rg 10 50 m 10 100 90 100 90 50 c 90 0 10 0 10 50 c f"
    && case "30 30 40 40 re W n 1 0 0 rg 0 0 100 100 re f" && case "0 1 0 RG 10 w [20 10] 0 d 0 55 m 100 55 l S"

#guard paths_lose_what_is_inside

/-- spec 070 FR16: a glyph that has something in a region is gone from the file, and all others stand where they stood, whichever operator
has shown them. -/
def glyphs_go_as_a_whole : Bool :=
  let case (draws : String) : Bool := onlyInside (drawn? s!"BT /F 10 Tf {draws} ET" [40, 50, 60, 60]) 8 8 12 10
  let gone := applied? (drawn? "BT /F 10 Tf 0 50 Td (aabbaa) Tj ET" [20, 50, 30, 60])
  case "0 50 Td (aaaaaaaaaa) Tj" && case "0 50 Td [(aaa) -1000 (aaaaaa)] TJ" && case "0 62 Td 12 TL (aaaaaaaaaa) '"
    && case "0 50 Td 2 0 (aaaaaaaaaa) \""
    && case "5 Tc 0 50 Td (aaaaaaaaaa) Tj" && case "50 Tz 0 50 Td (aaaaaaaaaaaaaaaaaaaa) Tj"
      && case "0 50 Td (aaaaaaaaaa) Tj 0 20 Td (aa) Tj"
    && has (drawn? "BT /F 10 Tf 0 50 Td (aabbaa) Tj ET" [20, 50, 30, 60]) "bb".toUTF8 && !has gone "bb".toUTF8 && !has gone "(b".toUTF8
      && !has gone "ab".toUTF8

#guard glyphs_go_as_a_whole

/-- spec 070 FR16: the samples of an image that are in a region are destroyed, in its masks as well, whether it stands in the stream or
beside it, and the same image on another page stays as it was. A stencil paints nothing there. -/
def images_lose_their_samples : Bool :=
  -- Four by four samples, each of another gray, over the whole page: one is 25 points wide, and the region has the four in the middle.
  let samples : ByteArray := ⟨((List.range 16).map fun i => (16 * i + 7).toUInt8).toArray⟩
  let image (more : Dictionary := []) (data : ByteArray := samples) : Object := stream data ([("Type", name "XObject"), ("Subtype",
    name "Image"), ("Width", .integer 4), ("Height", .integer 4),
    ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)] ++ more)
  let resources : Dictionary := [("XObject", .dictionary [("X", .reference 11 0)])]
  let case (others : List Object) (draws : String) (inside : List Rat) : Bool := onlyInside (drawn? draws [30, 30, 70,
    70] others resources) 5 5 15 15 inside
  let gone (others : List Object) (data : ByteArray) : Bool := !has (applied? (drawn? "q 100 0 0 100 0 0 cm /X Do Q" [30, 30, 70,
    70] others resources)) data
  let stencil (more : Dictionary := []) : Object := stream ⟨#[0x00, 0x60, 0x00, 0x00]⟩ ([("Type", name "XObject"), ("Subtype",
    name "Image"), ("Width", .integer 4), ("Height", .integer 4),
    ("ImageMask", .boolean true)] ++ more)
  case [image] "q 100 0 0 100 0 0 cm /X Do Q" black && gone [image] ⟨#[87, 103]⟩ && gone [image] ⟨#[151, 167]⟩
    && case [image [("SMask", .reference 12 0)], image] "q 100 0 0 100 0 0 cm /X Do Q" white && gone [image [("SMask", .reference 12 0)],
      image] ⟨#[87, 103]⟩
    && case [stencil] "1 0 0 rg q 100 0 0 100 0 0 cm /X Do Q" white && case [stencil [("Decode", integers [1,
      0])]] "1 0 0 rg q 100 0 0 100 0 0 cm /X Do Q" white
    && case [] "q 100 0 0 100 0 0 cm BI /W 4 /H 4 /CS /G /BPC 8 /F /AHx ID 0717273747576777 8797A7B7C7D7E7F7> EI Q" black
    -- The other page shows the same image, and has all of it.
    && has (applied? (file? [] [("Annots", .array [.reference 10 0]), ("Resources", .dictionary resources)] [.dictionary [("Type",
      name "Annot"), ("Subtype", name "Redact"),
      ("Rect", integers [30, 30, 70, 70])], image, .dictionary [("Type", name "Used"), ("By",
        .reference 11 0)]] "q 100 0 0 100 0 0 cm /X Do Q" |>.map fun file =>
        file.withEntries (1, 0) (((file.objects.getD (1, 0) .null).entries) ++ [("Other", .reference 12 0)]))) ⟨#[87, 103]⟩

#guard images_lose_their_samples

/-- spec 070 FR16: a form loses what is in a region where it is painted, and only there, and one in it as well. -/
def forms_lose_something_where_they_are : Bool :=
  let form (draws : String) (resources : Dictionary := []) : Object :=
    stream draws.toUTF8 [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 50, 50]), ("Resources",
      .dictionary resources)]
  let resources : Dictionary := [("XObject", .dictionary [("X", .reference 11 0)])]
  let inner : Dictionary := [("XObject", .dictionary [("Y", .reference 12 0)])]
  let case (draws : String) (others : List Object) : Bool := onlyInside (drawn? draws [20, 40, 60, 70] others resources) 4 6 12 12
  let square := form "1 0 0 rg 5 5 40 40 re f"
  case "/X Do q 1 0 0 1 50 50 cm /X Do Q" [square] && case "q 1 0 0 1 10 30 cm /X Do Q /X Do" [form "q 1 0 0 1 2 2 cm /Y Do Q" inner,
    square]
    && case "q 0 1 -1 0 90 10 cm /X Do Q" [square]

#guard forms_lose_something_where_they_are

/-- spec 070 FR16: what says the content in another way goes with it: the texts of marked content and of elements, small pictures, other
annotations and the value of a field; and what has lost nothing keeps its own. The annotation is gone, and no object of the file has
anything left that nobody leads to. -/
def no_trace_is_left : Bool :=
  let text (words : String) : Object := DocumentTest.text words
  let file := file? [("StructTreeRoot", .reference 11 0), ("MarkInfo", .dictionary [("Marked", .boolean true)])]
    [("Annots", .array [.reference 10 0, .reference 14 0, .reference 15 0]), ("Thumb", .reference 16 0), ("StructParents", .integer 0),
      ("Resources", .dictionary [("Font", .dictionary [("F", .reference 9 0), ("G", .reference 17 0)]), ("Properties", .dictionary [("P",
        .reference 18 0), ("Q", .reference 19 0)])])] [
    .dictionary [("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [20, 50, 30, 60])],
    .dictionary [("Type", name "StructTreeRoot"), ("K", .array [.reference 12 0, .reference 13 0])],
    .dictionary [("Type", name "StructElem"), ("S", name "P"), ("P", .reference 11 0), ("Pg", .reference 3 0), ("K", .integer 0),
      ("ActualText", text "secret one")],
    .dictionary [("Type", name "StructElem"), ("S", name "P"), ("P", .reference 11 0), ("Pg", .reference 3 0), ("K", .integer 1),
      ("ActualText", text "open one")],
    .dictionary [("Type", name "Annot"), ("Subtype", name "Square"), ("Rect", integers [15, 45, 35, 65]), ("Contents", text "secret two")],
    .dictionary [("Type", name "Annot"), ("Subtype", name "Square"), ("Rect", integers [60, 10, 80, 20]), ("Contents", text "open two")],
    stream "secret three".toUTF8, .dictionary [("Type", name "Font"), ("Name", text "secret four")],
    .dictionary [("Alt", text "secret five")], .dictionary [("Alt", text "open five")]]
    "/P <</MCID 0>> BDC /Span /P BDC BT /F 10 Tf 0 50 Td (aabb) Tj ET EMC EMC /P <</MCID 1>> BDC /Span /Q BDC BT /F 10 Tf 0 10 Td (aa) Tj ET EMC EMC"
  let after := applied? file
  let says (file : Option File) (words : String) : Bool := has file words.toUTF8
  ["secret one", "secret two", "secret three", "secret four", "secret five", "open one"].all (says file) && !says after "secret"
    && ["open one", "open two", "open five"].all (says after) && !says after "Redact"
    && after.any fun file => ((file.pages.toOption.bind (·.head?)).map fun page => (page.annotations file).map (·.type)) == some ["Square"]

#guard no_trace_is_left

/-- spec 070 FR16: in the place of what was taken out stand a color, a text or a form (table 195). -/
def something_marks_the_place : Bool :=
  let green : List Rat := [0, 1, 0]
  let form := stream "0 1 0 rg 0 0 40 30 re f".toUTF8 [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 40,
    30])]
  let case (others : List Object) (more : Dictionary) (inside : List Rat) : Bool := onlyInside (drawn? "1 0 0 rg 10 10 80 80 re f" [20, 40,
    60, 70] others [] more) 4 6 12 12 inside
  case [] [("IC", integers [0, 1, 0])] green && case [form] [("RO", .reference 11 0), ("IC", integers [0, 0, 1])] green && case [] [] white
    && case [] [("QuadPoints", integers [20, 40, 60, 40, 60, 70, 20, 70])] white
    -- One that is a triangle leaves the other half of its box as it is.
    && (colors (applied? (drawn? "1 0 0 rg 10 10 80 80 re f" [20, 40, 60, 80] [] [] [("QuadPoints", integers [20, 40, 60, 40, 60, 80, 60,
      80])]))).any fun all =>
      all[20 * 8 + 11]? == some white && all[20 * 5 + 5]? == some red

#guard something_marks_the_place

/-- What a redaction of a rectangle says of a page that draws this: nothing where it is refused by name. -/
def isApplied (draws : String) (area : List Int) (others : List Object := []) (resources : Dictionary := []) : Option Bool := do
  let file ← drawn? draws area others resources
  let page ← (← file.pages.toOption).head?
  match file.redacted page viewer.reading with
  | .ok _ => some true
  | .error (.unsupported _) => some false
  | .error _ => none

/-- spec 070 FR16: what a cell of a pattern, a mesh or a soft mask has a part in is refused by name where something of it has to go, and is
left alone beside the region. So is a path that is filled and drawn and isn't opaque, for it is one object and not two. -/
def pictures_are_refused : Bool :=
  let cell := stream "1 0 0 rg 0 0 5 5 re f".toUTF8 [("Type", name "Pattern"), ("PatternType", .integer 1), ("PaintType", .integer 1),
    ("TilingType", .integer 1),
    ("BBox", integers [0, 0, 10, 10]), ("XStep", .integer 10), ("YStep", .integer 10), ("Resources", .dictionary [])]
  let group := stream "0.5 g 0 0 100 100 re f".toUTF8 [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 100,
    100]), ("Group", .dictionary [("S", name "Transparency"),
    ("CS", name "DeviceGray")])]
  let resources : Dictionary := [("Font", .dictionary [("F", .reference 9 0)]), ("Pattern", .dictionary [("P", .reference 11 0)]),
    ("ExtGState", .dictionary [("M", .dictionary [("SMask", .dictionary [("S", name "Luminosity"),
    ("G", .reference 12 0)])]), ("H", .dictionary [("ca", .real (1 / 2))])])]
  let case (draws : String) : Bool := isApplied draws [20, 20, 40, 40] [cell, group] resources == some false && isApplied draws [60, 60, 80,
    80] [cell, group] resources == some true
  case "/Pattern cs /P scn 0 0 50 50 re f" && case "/Pattern CS /P SCN 4 w 0 30 m 50 30 l S" && case "/M gs 1 0 0 rg 0 0 50 50 re f"
    && case "/H gs 1 0 0 rg 0 0 50 50 re B"
    && case "/Pattern cs /P scn BT /F 10 Tf 20 20 Td (aa) Tj ET"
    -- What isn't painted with the cell can go while it is set.
    && isApplied "/Pattern cs /P scn 4 w 0 30 m 50 30 l S" [20, 20, 40, 40] [cell, group] resources == some true

#guard pictures_are_refused

/-- spec 070 FR16: a clip that goes through a region loses what is in it, for a clip by letters shows them; one around the region stays as
it is, and where all letters of a clip are gone nothing is painted behind it. -/
def clips_lose_their_letters : Bool :=
  let black (draws : String) : Bool := onlyInside (drawn? draws [40, 50, 60, 60]) 8 8 12 10
  let after (draws : String) : Option String := do
    let file ← applied? (drawn? draws [40, 50, 60, 60])
    String.fromUTF8? (← (← (← file.pages.toOption).head?).content file |>.toOption)
  black "BT 7 Tr /F 10 Tf 0 50 Td (aaaaaaaaaa) Tj ET 0 0 1 rg 0 0 100 100 re f"
    && black "BT 5 Tr /F 10 Tf 20 50 Td (aaaaaa) Tj ET 0 0 1 rg 0 0 100 100 re f"
    && black "BT 7 Tr /F 10 Tf 40 50 Td (aa) Tj ET 0 0 1 rg 0 0 100 100 re f"
      && black "31 41 m 71 42 l 49 73 l h W n 0 0 1 rg 0 0 100 100 re f"
    && black "q 30 40 40 30 re W n 0 0 1 rg 0 0 100 100 re f Q 1 0 0 rg 0 0 100 20 re f"
      && black "30 40 40 30 re W S 0 0 1 rg 0 0 100 100 re f"
    -- No corner of the letter is left in a stream that lost it.
    && (after "42 52 m 58 52 l 50 58 l h W n 0 0 1 rg 0 0 100 100 re f").any (fun text => (text.splitOn "52").length = 1)
    && (after "10 20 80 70 re W n 0 0 1 rg 0 0 100 100 re f").any (fun text => (text.splitOn "W\n").length = 2)

#guard clips_lose_their_letters

/-- spec 070 FR16: a glyph of a font of type 3 has what its stream paints, which can be far from its place, and the resources that it takes
from the page stay with it. -/
def drawn_glyphs_have_their_picture : Bool :=
  let glyph := stream "500 0 0 300 700 1000 d1 300 700 200 300 re f".toUTF8
  let square := stream "500 0 d0 q 1 0 0 1 0 0 cm /X Do Q".toUTF8
  let form := stream "0 0 400 400 re f".toUTF8 [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 400, 400])]
  let font : Object := .dictionary [("Type", name "Font"), ("Subtype", name "Type3"), ("FontBBox", integers [0, 0, 1000, 1000]),
    ("FontMatrix", .array ([1 / 50, 0, 0, 1 / 50, 0, 0].map fun x =>
    .real (x / 20 : Rat))), ("CharProcs", .dictionary [("p", .reference 12 0), ("q", .reference 13 0)]), ("Encoding", .dictionary [("Type",
      name "Encoding"), ("Differences", .array [.integer 97,
    name "p", name "q"])]), ("FirstChar", .integer 97), ("LastChar", .integer 98), ("Widths", integers [500, 500])]
  let resources : Dictionary := [("Font", .dictionary [("T", .reference 11 0)]), ("XObject", .dictionary [("X", .reference 14 0), ("Y",
    .reference 15 0)])]
  let case (draws : String) (area : List Int) (left top right bottom : Nat) : Bool :=
    onlyInside (drawn? draws area [font, glyph, square, form, stream "secret".toUTF8 [("Subtype",
      name "Form")]] resources) left top right bottom
  -- The picture of the first letter is from 30 to 50 and from 70 to 100, and both are 50 wide.
  case "BT /T 100 Tf (ab) Tj ET" [30, 70, 50, 100] 6 0 10 6 && case "BT /T 100 Tf (ab) Tj ET" [50, 0, 90, 20] 10 12 18 20
    && !has (applied? (drawn? "BT /T 100 Tf (ab) Tj ET" [30, 70, 50, 100] [font, glyph, square, form, stream "secret".toUTF8 [("Subtype",
      name "Form")]] resources)) "secret".toUTF8

#guard drawn_glyphs_have_their_picture

/-- spec 070 FR16: a shading along an axis is clipped to what is outside, and one whose colors stand at places of their own is refused. -/
def shadings_are_clipped : Bool :=
  let axial : Object := .dictionary [("ShadingType", .integer 2), ("ColorSpace", name "DeviceRGB"), ("Coords", integers [0, 0, 100, 0]),
    ("Function", .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]), ("C0", integers [1, 0, 0]), ("C1", integers [0, 0,
      1]), ("N", .integer 1)])]
  let resources : Dictionary := [("Shading", .dictionary [("S", .reference 11 0)])]
  onlyInside (drawn? "/S sh" [20, 40, 60, 70] [axial] resources) 4 6 12 12
    && onlyInside (drawn? "q 10 10 80 80 re W n /S sh Q 0 1 0 rg 0 0 5 5 re f" [20, 40, 60, 70] [axial] resources) 4 6 12 12
    && isApplied "q 10 10 20 20 re W n /S sh Q" [40, 40, 60, 60] [axial] resources == some true

#guard shadings_are_clipped

/-- spec 070 FR16: an overlay's text stands in the region once, or as often as it fits, and not outside of it. -/
def texts_stand_in_the_place : Bool :=
  let form : Dictionary := [("AcroForm", .dictionary [("Fields", .array []), ("DR", .dictionary [("Font", .dictionary [("F",
    .reference 9 0)])])])]
  let of (more : Dictionary) : Option (List (List Rat)) := do
    let annotation : Object := .dictionary ([("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [20, 40, 60, 70]),
      ("OverlayText", DocumentTest.text "a"),
      ("DA", .string "/F 10 Tf 0 0 1 rg".toUTF8)] ++ more)
    colors (applied? (file? form [("Annots", .array [.reference 10 0])] [annotation] "1 0 0 rg 10 10 80 80 re f"))
  let blues (all : List (List Rat)) : List Nat := (List.range 400).filter fun i => all[i]? == some [0, 0, 1]
  match of [], of [("Repeat", .boolean true)] with
  | some once, some often =>
    let isInside (i : Nat) : Bool := 4 ≤ i % 20 && i % 20 < 12 && 6 ≤ i / 20 && i / 20 < 12
    !(blues once).isEmpty && (blues once).length < (blues often).length && (blues often).all isInside
  | _, _ => false

#guard texts_stand_in_the_place

/-- spec 070 FR16: a field whose widget is in a region goes with its value, and so does the field above it that has no other. What an
element says about what it has lost, itself or in one below it, goes too, with the attributes that are texts, and the object of a form that
stands on another page is the one it was. -/
def values_go_with_their_fields : Bool :=
  let text (words : String) : Object := DocumentTest.text words
  let element (parent : Nat) (more : Dictionary) : Object := .dictionary ([("S", name "P"), ("P", .reference parent 0)] ++ more)
  let file := file? [("AcroForm", .dictionary [("Fields", .array [.reference 11 0, .reference 13 0])]), ("StructTreeRoot", .reference 15 0)]
    [("Annots", .array [.reference 10 0, .reference 12 0, .reference 14 0]), ("Resources", .dictionary [("XObject", .dictionary [("X",
      .reference 19 0)])])] [
    .dictionary [("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [0, 0, 50, 50])],
    .dictionary [("FT", name "Tx"), ("T", text "one"), ("V", text "secret one"), ("Kids", .array [.reference 12 0])],
    .dictionary [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [10, 10, 40, 20]), ("Parent", .reference 11 0)],
    .dictionary [("FT", name "Tx"), ("T", text "two"), ("V", text "open one"), ("Kids", .array [.reference 14 0])],
    .dictionary [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [60, 10, 90, 20]), ("Parent", .reference 13 0)],
    .dictionary [("Type", name "StructTreeRoot"), ("K", .array [.reference 16 0, .reference 18 0])],
    element 15 [("K", .reference 17 0), ("Alt", text "secret two"), ("A", .dictionary [("O", name "Table"), ("Summary",
      text "secret three")])],
    element 16 [("Pg", .reference 3 0), ("K", .dictionary [("Type", name "MCR"), ("Stm", .reference 19 0), ("MCID", .integer 4)])],
    element 15 [("Pg", .reference 4 0), ("K", .dictionary [("Type", name "MCR"), ("Stm", .reference 19 0), ("MCID", .integer 4)]), ("Alt",
      text "open two")],
    stream "/P <</MCID 4>> BDC 1 0 0 rg 0 0 30 30 re f EMC".toUTF8 [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox",
      integers [0, 0, 100, 100])]] "/X Do"
  let after := applied? file
  let says (file : Option File) (words : String) : Bool := has file words.toUTF8
  ["secret one", "secret two", "secret three", "open one", "open two"].all (says file) && !says after "secret" && ["open one",
    "open two"].all (says after)
    && after.any fun file => match file.structure? with
      | .ok (some tree) => match tree.items.map fun (item, _) => item with
        | [Structure.ContentItem.sequence _ (some (first, _)) 4 _, Structure.ContentItem.sequence _ (some other) 4 _] => first != 19
          && other == (19, 0)
        | _ => false
      | _ => false

#guard values_go_with_their_fields

/-- spec 070 FR16: pages that share their resources, by one dictionary or from a node above them, have nothing of an image that was taken
out of one of them, unless they show it themselves. -/
def shared_resources_keep_nothing : Bool :=
  let samples : ByteArray := ⟨((List.range 16).map fun i => (16 * i + 7).toUInt8).toArray⟩
  let image := stream samples [("Type", name "XObject"), ("Subtype", name "Image"), ("Width", .integer 4), ("Height", .integer 4),
    ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)]
  let form := stream "/X Do".toUTF8 [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 1, 1])]
  let annotation : Object := .dictionary [("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [0, 0, 100, 100])]
  let resources : Dictionary := [("XObject", .dictionary [("X", .reference 11 0), ("Y", .reference 14 0)])]
  let case (isAbove : Bool) (second : String) : Option Bool := do
    let file ← file? [] [("Annots", .array [.reference 10 0]), ("Resources", .reference 12 0)] [annotation, image, .dictionary resources,
      stream second.toUTF8, form] "q 100 0 0 100 0 0 cm /X Do Q"
    let without (number : Nat) : Dictionary := ((file.objects.getD (number, 0) .null).entries).filter (·.1 != "Resources")
    let own : Dictionary := if isAbove then [] else [("Resources", .reference 12 0)]
    let file := file.withEntries (4, 0) (without 4 ++ own ++ [("Contents", .reference 13 0)])
    let file := if isAbove then (file.withEntries (3, 0) (without 3)).withEntries (2, 0) (without 2 ++ [("Resources", .reference 12 0)]) else file
    let after ← applied? (some file)
    let pages ← after.pages.toOption
    -- The second page can be read, whatever it has.
    guard ((← pages[1]?).sheetOfAll after viewer.reading screen 1 false).toOption.isSome
    return has (some after) samples
  [true, false].all fun isAbove => case isAbove "0 0 10 10 re f" == some false && case isAbove "q 50 0 0 50 0 0 cm /X Do Q" == some true
    -- A form without resources takes those of its page.
    && case isAbove "q 50 0 0 50 0 0 cm /Y Do Q" == some true

#guard shared_resources_keep_nothing

/-! ## Pages drawn by lot -/

/-- A page with some paths and a quadrilateral, each drawn by lot from a number, and how far a pen of it reaches at most. -/
def lot (seed : Nat) : String × List Int × Rat :=
  let numbers : List Nat := ((List.range 200).foldl (init := (([] : List Nat), 7 + 1000003 * seed)) fun (all, s) _ =>
    let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    ((s / 2 ^ 33) :: all, s)).1
  let at' (i below : Nat) : Nat := numbers.getD i 0 % below
  -- No corner is at a place that is looked at.
  let place (i : Nat) : String := s!"{at' i 100}.{1 + at' (i + 1) 9}"
  let one (k : Nat) : String :=
    let i := 40 * k
    let of (all : List String) (j : Nat) : String := all.getD (at' (i + j) all.length) ""
    let point (j : Nat) : String := s!"{place (i + j)} {place (i + j + 2)}"
    let more := if at' (i + 1) 2 = 0 then s!"{point 12} {point 16} {point 20} c" else s!"{point 12} l {point 16} l {point 20} l"
    s!"q {of ["1 0 0 1 0 0", "0.5 0 0 1 20 5", "1 0.3 -0.2 1 3 7"] 2} cm {of ["1 0 0", "0 1 0", "0 0 1"] 3} rg {of ["1 1 0", "0 1 1", "1 0 1"] 4} RG {1 + at' (i + 5) 8} w "
      ++ s!"{at' (i + 6) 3} j {at' (i + 7) 3} J 2 M {of ["[] 0", "[9 7] 3", "[3 8 1 6] 0"] 24} d {point 8} m {more} {of ["f", "f*", "S", "s", "B", "b*"] 25} Q"
  let corner (i x y : Nat) : List Int := [(x + at' i 30 : Nat), (y + at' (i + 1) 30 : Nat)]
  (" ".intercalate ((List.range 4).map one), corner 170 10 10 ++ corner 172 60 10 ++ corner 174 60 60 ++ corner 176 10 60, 17)

/-- How far a point is from a polygon, at least, and whether it is in it: by its sides, each with all of the polygon on one side. -/
def outsideBy (region : List Raster.Point) (p : Raster.Point) : Rat :=
  ((Cutting.halvesOf region).map fun half => -half.at' p / Function.root (half.a * half.a + half.b * half.b)).foldl max (-1000)

/-- spec 070 FR16: of a page drawn by lot nothing is left in the region, and everything is that is farther from it than a pen can reach. A
dash is a curve of its own behind it, whose ends stand across its own direction and not across the last of the lines that stood for the
whole curve: so on a page with dashes a place may change that has an edge within a point and a quarter. -/
def isCut (seed : Nat) : Bool :=
  let (draws, quad, far) := lot seed
  let before := drawn? draws [0, 0, 100, 100] [] [] [("QuadPoints", integers quad)]
  let corners := quad.map fun (x : Int) => (x : Rat)
  let parts := match corners with
    | [a, b, c, d, e, f, g, h] => Cutting.convexParts [⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, ⟨g, h⟩]
    | _ => []
  match sheet? before, sheet? (applied? before) with
  | some old, some new => (List.range 400).all fun i =>
    let p := placeOf i
    let by' := (parts.map (outsideBy · ⟨p.x, 100 - p.y⟩)).foldl min 1000
    let at' (sheet : Page.Sheet) (x y : Rat) : Option (List Rat) := (sheet.at [1, 1, 1] ⟨p.x + x, p.y + y⟩).toOption
    let hasDashes := 1 < (draws.splitOn "[3").length || 1 < (draws.splitOn "[9").length
    let isNearEdge (_ : Unit) : Bool := hasDashes && [((1 : Rat), (0 : Rat)), (-1, 0), (0, 1), (0, -1)].any fun (x, y) =>
      ([1 / 5, 1 / 2, 1, 5 / 4] : List Rat).any fun by' => at' old (x * by') (y * by') != at' old 0 0
    if by' < 0 then at' new 0 0 == some white else if far < by' then at' new 0 0 == at' old 0 0 || isNearEdge () else true
  | _, _ => false

/-- spec 070 FR16: pages drawn by lot: the first ones, one of each kind of a mistake that was made, and a closed line whose end goes on with
its beginning. -/
def lots_are_cut : Bool := [0, 1, 2, 23, 133, 391].all isCut

#guard lots_are_cut

end Pdf.RedactionTest
