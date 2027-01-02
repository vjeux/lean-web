import Pdf.Graphics.Page
import Pdf.Write
import Pdf.Gen.Data.Operators

/-!
# Each operator of a content stream, with operands that it takes and with others (clauses 8 and 9)
-/

namespace Pdf.OperatorTest

/-! ## A page that has the resources that operators name -/

/-- The program of a font whose glyph for `a` is a square as wide and high as the font. -/
def squares : Program where
  named? name := .ok (if name == "a" then some 1 else none)
  builtIn? code := .ok (if code == 0x61 then some "a" else none)
  glyphs := 2
  outline? glyph := .ok (some (if glyph = 1 then
    [⟨⟨0, 0⟩, [.line ⟨1000, 0⟩, .line ⟨1000, 1000⟩, .line ⟨0, 1000⟩, .line ⟨0, 0⟩], true⟩] else []))
  width? glyph := .ok (some (if glyph = 1 then 1000 else 0))
  matrix := ⟨1 / 1000, 0, 0, 1 / 1000, 0, 0⟩

def reading : Page.Reading := { program := fun _ => .ok squares, unicode := { named? := fun _ => none } }

def integers (all : List Int) : Object := .array (all.map .integer)
def name (text : String) : Object := .name text

def font : Object :=
  .dictionary [("Type", name "Font"), ("Subtype", name "Type1"), ("BaseFont", name "Squares"), ("FirstChar", .integer 97),
    ("LastChar", .integer 97), ("Widths", integers [1000]),
    ("FontDescriptor", .dictionary [("Type", name "FontDescriptor"), ("FontName", name "Squares"), ("Flags", .integer 4)])]

def shading : Object :=
  .dictionary [("ShadingType", .integer 2), ("ColorSpace", name "DeviceRGB"), ("Coords", integers [0, 0, 100, 0]),
    ("Function", .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]), ("C0", integers [1, 0, 0]),
      ("C1", integers [0, 0, 1]), ("N", .integer 1)])]

def image : Object :=
  .stream [("Type", name "XObject"), ("Subtype", name "Image"), ("Width", .integer 1), ("Height", .integer 1),
    ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)] ⟨#[0]⟩

def form : Object :=
  .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] "0 0 10 10 re f".toUTF8

def pattern : Object :=
  .stream [("PatternType", .integer 1), ("PaintType", .integer 1), ("TilingType", .integer 1), ("BBox", integers [0, 0, 10, 10]),
    ("XStep", .integer 10), ("YStep", .integer 10), ("Resources", .dictionary [])] "0 0 10 10 re f".toUTF8

def group : Object := .dictionary [("Type", name "OCG"), ("Name", .string "a".toUTF8)]

/-- A font whose glyphs are content streams: `a` begins with `d0`, `b` with `d1`, and `c` has `d0` behind its shape. -/
def drawn : Object :=
  .dictionary [("Type", name "Font"), ("Subtype", name "Type3"), ("FontBBox", integers [0, 0, 1, 1]), ("FontMatrix", integers [1, 0, 0, 1, 0, 0]),
    ("CharProcs", .dictionary [("a", .reference 12 0), ("b", .reference 13 0), ("c", .reference 14 0)]),
    ("Encoding", .dictionary [("Differences", .array [.integer 97, name "a", name "b", name "c"])]), ("FirstChar", .integer 97),
    ("LastChar", .integer 99), ("Widths", integers [1, 1, 1])]

def others : List Object := [font, shading, image, form, pattern, group, drawn, .stream [] "1 0 d0 0 1 0 rg 0 0 1 1 re f".toUTF8,
  .stream [] "1 0 0 0 1 1 d1 0 1 0 rg 0 0 1 1 re f".toUTF8, .stream [] "0 0 1 1 re f 1 0 d0".toUTF8]

def resources : Dictionary :=
  [("Font", .dictionary [("F", .reference 5 0), ("T", .reference 11 0)]),
    ("ExtGState", .dictionary [("GS", .dictionary [("LW", .integer 2)])]),
    ("Shading", .dictionary [("Sh", .reference 6 0)]),
    ("XObject", .dictionary [("Im", .reference 7 0), ("Fm", .reference 8 0)]),
    ("Pattern", .dictionary [("P", .reference 9 0)]),
    ("Properties", .dictionary [("P", .reference 10 0)]),
    ("ColorSpace", .dictionary [("U", .array [name "Pattern", name "DeviceRGB"])])]

/-- A file with one page that draws this, with the resources above. -/
def bytes (draws : String) : ByteArray :=
  (Write.file? ⟨2, 0⟩ ([
    (1, .dictionary [("Type", name "Catalog"), ("Pages", .reference 2 0)]),
    (2, .dictionary [("Type", name "Pages"), ("Kids", .array [.reference 3 0]), ("Count", .integer 1)]),
    (3, .dictionary [("Type", name "Page"), ("Parent", .reference 2 0), ("Resources", .dictionary resources),
      ("Contents", .reference 4 0), ("MediaBox", integers [0, 0, 100, 100])]),
    (4, .stream [] draws.toUTF8)] ++ others.mapIdx fun i object => (5 + i, object)) [("Root", .reference 1 0)]).getD .empty

/-- The marks of that page, or why there are none. -/
def result (draws : String) : Except Stop (List Mark) := do
  let file ← File.read (bytes draws)
  let page ← match (← file.pages).head? with
    | some page => pure page
    | none => throw (.wrong ⟨0, .node⟩)
  let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
  let (matrix, _, _) := Page.toDevice box 0 1
  let (_, _, marks, _) ← page.marks file reading matrix box
  return marks

def succeeds (draws : String) : Bool := (result draws).toOption.isSome

def fails (draws : String) (wrong : Wrong) : Bool :=
  match result draws with
  | .error (.wrong fault) => fault.wrong == wrong
  | _ => false

def marks? (draws : String) : Option (List Mark) := (result draws).toOption

def anyMark (p : Mark → Bool) (draws : String) : Bool := (marks? draws).any (·.any p)

def isFill : Mark → Bool
  | .object (.fill ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isFill
  | _ => false

def isStroke : Mark → Bool
  | .object (.stroke ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isStroke
  | _ => false

def isImage : Mark → Bool
  | .object (.image ..) _ _ | .object (.stencil ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isImage
  | _ => false

def isShading : Mark → Bool
  | .object (.shading ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isShading
  | _ => false

def isText : Mark → Bool
  | .part (.text ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isText
  | _ => false

def isXObject : Mark → Bool
  | .part (.xobject ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isXObject
  | _ => false

def isPoint : Mark → Bool
  | .part (.point ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isPoint
  | _ => false

def isContent : Mark → Bool
  | .part (.content ..) _ _ => true
  | .part _ _ marks | .group _ _ _ marks _ => marks.any isContent
  | _ => false

/-- An inline image of one gray sample, with the names that a stream can abbreviate. -/
def inline : String := "BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI"

def inlineLong : String := "BI /Width 1 /Height 1 /ColorSpace /DeviceGray /BitsPerComponent 8 ID \x00 EI"

/-! ## Valid invocation of every operator -/

/-- Each operator with a stream in which it stands where it can, with operands that it takes. -/
def valid : List (String × String) := [
  ("q", "q Q"),
  ("Q", "q Q"),
  ("cm", "1 0 0 1 10 10 cm"),
  ("w", "2 w"),
  ("J", "1 J"),
  ("j", "1 j"),
  ("M", "4 M"),
  ("d", "[3 1] 0 d"),
  ("ri", "/RelativeColorimetric ri"),
  ("i", "1 i"),
  ("gs", "/GS gs"),
  ("m", "0 0 m 10 0 l S"),
  ("l", "0 0 m 10 0 l S"),
  ("c", "0 0 m 10 0 20 10 20 0 c S"),
  ("v", "0 0 m 10 10 20 0 v S"),
  ("y", "0 0 m 10 10 20 0 y S"),
  ("h", "0 0 m 10 0 l 10 10 l h S"),
  ("re", "0 0 10 10 re f"),
  ("S", "0 0 m 10 0 l S"),
  ("s", "0 0 m 10 0 l 10 10 l s"),
  ("f", "0 0 10 10 re f"),
  ("F", "0 0 10 10 re F"),
  ("f*", "0 0 10 10 re f*"),
  ("B", "0 0 10 10 re B"),
  ("B*", "0 0 10 10 re B*"),
  ("b", "0 0 m 10 0 l 10 10 l b"),
  ("b*", "0 0 m 10 0 l 10 10 l b*"),
  ("n", "0 0 10 10 re n"),
  ("W", "0 0 10 10 re W n"),
  ("W*", "0 0 10 10 re W* n"),
  ("BT", "BT ET"),
  ("ET", "BT ET"),
  ("Tc", "BT 1 Tc ET"),
  ("Tw", "BT 2 Tw ET"),
  ("Tz", "BT 100 Tz ET"),
  ("TL", "BT 14 TL ET"),
  ("Tf", "BT /F 12 Tf ET"),
  ("Tr", "BT 0 Tr ET"),
  ("Ts", "BT 1 Ts ET"),
  ("Td", "BT 10 10 Td ET"),
  ("TD", "BT 10 -14 TD ET"),
  ("Tm", "BT 1 0 0 1 10 10 Tm ET"),
  ("T*", "BT 14 TL T* ET"),
  ("Tj", "BT /F 12 Tf 10 10 Td (a) Tj ET"),
  ("TJ", "BT /F 12 Tf 10 10 Td [(a) -100 (a)] TJ ET"),
  ("'", "BT /F 12 Tf 14 TL 10 50 Td (a) ' ET"),
  ("\"", "BT /F 12 Tf 14 TL 10 50 Td 1 2 (a) \" ET"),
  -- Table 111: each of them is only permitted as the first operator of a glyph.
  ("d0", "BT /T 12 Tf 10 10 Td (a) Tj ET"),
  ("d1", "BT /T 12 Tf 10 10 Td (b) Tj ET"),
  ("CS", "/DeviceGray CS"),
  ("cs", "/DeviceRGB cs"),
  ("SC", "/DeviceGray CS 0.5 SC"),
  ("SCN", "/DeviceGray CS 0.5 SCN"),
  ("sc", "/DeviceRGB cs 1 0 0 sc"),
  ("scn", "/DeviceRGB cs 0 1 0 scn"),
  ("G", "0.5 G"),
  ("g", "0.5 g"),
  ("RG", "1 0 0 RG"),
  ("rg", "0 1 0 rg"),
  ("K", "0 0 0 1 K"),
  ("k", "0 0 0 0 k"),
  ("sh", "/Sh sh"),
  ("BI", inline),
  ("ID", inline),
  ("EI", inline),
  ("Do", "/Im Do /Fm Do"),
  ("MP", "/Tag MP"),
  ("DP", "/Tag << /A 1 >> DP"),
  ("BMC", "/Tag BMC EMC"),
  ("BDC", "/Tag /P BDC EMC"),
  ("EMC", "/Tag BMC EMC"),
  ("BX", "BX EX"),
  ("EX", "BX EX")]

def names : List String := Gen.operatorCategories.flatMap (·.operators)

/-- Each operator of table 50 is in a stream that is read, and painting ones leave a mark of their kind. -/
def every_valid_operator_is_read : Bool :=
  names.length == 73
    && names.all (fun operator => valid.any (·.1 == operator))
    && valid.all (fun (_, draws) => succeeds draws)
    && succeeds inlineLong
    && succeeds "/Pattern CS /P SCN 0 0 10 10 re f"
    && succeeds "/U cs 0 0 1 /P scn 0 0 10 10 re f"
    && succeeds "/DeviceGray CS /DeviceGray cs 0 SC 0 sc"
    && succeeds "BT /F 12 Tf 0 Tr ET BT /F 12 Tf 1 Tr ET BT /F 12 Tf 2 Tr ET BT /F 12 Tf 3 Tr ET"
    && succeeds "BT /F 12 Tf 4 Tr ET BT /F 12 Tf 5 Tr ET BT /F 12 Tf 6 Tr ET BT /F 12 Tf 7 Tr ET"
    && succeeds "BX 1 2 zz EX"
    && anyMark isStroke "0 0 m 10 0 l S"
    && anyMark isStroke "0 0 m 10 0 l 10 10 l s"
    && anyMark isFill "0 0 10 10 re f"
    && anyMark isFill "0 0 10 10 re F"
    && anyMark isFill "0 0 10 10 re f*"
    && anyMark isFill "0 0 10 10 re B"
    && anyMark isStroke "0 0 10 10 re B"
    && anyMark isFill "0 0 10 10 re B*"
    && anyMark isFill "0 0 m 10 0 l 10 10 l b"
    && anyMark isFill "0 0 m 10 0 l 10 10 l b*"
    && anyMark isFill "0 0 m 10 0 20 10 20 0 c 20 10 l h f"
    && anyMark isFill "0 0 m 10 10 20 0 v 20 10 l h f"
    && anyMark isFill "0 0 m 10 10 20 0 y 20 10 l h f"
    && anyMark isShading "/Sh sh"
    && anyMark isImage inline
    && anyMark isImage inlineLong
    && anyMark isImage "/Im Do"
    && anyMark isXObject "/Im Do"
    && anyMark isXObject "/Fm Do"
    && anyMark isFill "/Fm Do"
    && anyMark isText "BT /F 12 Tf 10 10 Td (a) Tj ET"
    && anyMark isText "BT /F 12 Tf 10 10 Td [(a)] TJ ET"
    && anyMark isText "BT /F 12 Tf 14 TL 10 50 Td (a) ' ET"
    && anyMark isText "BT /F 12 Tf 14 TL 10 50 Td 1 2 (a) \" ET"
    && anyMark isPoint "/Tag MP"
    && anyMark isPoint "/Tag << /A 1 >> DP"
    && anyMark isPoint "/Tag /P DP"
    && anyMark isContent "/Tag BMC 0 0 10 10 re f EMC"
    && anyMark isContent "/Tag /P BDC 0 0 10 10 re f EMC"
    && anyMark isContent "/Tag << /A 1 >> BDC 0 0 10 10 re f EMC"
    && succeeds "q 2 w 1 J 1 j 4 M [3 1] 0 d /AbsoluteColorimetric ri 0 i /GS gs 1 0 0 1 0 0 cm Q"
    && succeeds "0 0 50 50 re W n 0 0 100 100 re f"
    && succeeds "0 0 50 50 re W* n 0 0 100 100 re f"

/-! ## Operands that an operator does not take -/

/-- Too few operands, a name where a number is asked for, a number where a name is asked for, and other operands that the operator refuses.
Each is `.operands` of that operator, or another fault that the machine names. -/
def wrongOperands : List (String × Wrong) := [
  -- Graphics state (table 56)
  ("1 q Q", .operands "q"),
  ("q 1 Q", .operands "Q"),
  ("1 0 0 1 0 cm", .operands "cm"),
  ("/A 0 0 1 0 0 cm", .operands "cm"),
  ("w", .operands "w"),
  ("/A w", .operands "w"),
  ("J", .operands "J"),
  ("/A J", .operands "J"),
  ("3 J", .operands "J"),
  ("1.0 J", .operands "J"),
  ("j", .operands "j"),
  ("/A j", .operands "j"),
  ("3 j", .operands "j"),
  ("M", .operands "M"),
  ("/A M", .operands "M"),
  ("d", .operands "d"),
  ("[3 1] d", .operands "d"),
  ("3 0 d", .operands "d"),
  ("[3 /A] 0 d", .operands "d"),
  ("[-1 1] 0 d", .operands "d"),
  ("[0 0] 0 d", .operands "d"),
  ("ri", .operands "ri"),
  ("1 ri", .operands "ri"),
  ("i", .operands "i"),
  ("/A i", .operands "i"),
  ("gs", .operands "gs"),
  ("1 gs", .operands "gs"),
  -- Path construction (table 58), after a beginning so that they stand at a path
  ("0 0 m 10 l S", .operands "l"),
  ("0 0 m /A 10 l S", .operands "l"),
  ("0 0 m 1 2 3 4 5 c S", .operands "c"),
  ("0 0 m /A 0 1 1 2 2 c S", .operands "c"),
  ("0 0 m 1 2 3 v S", .operands "v"),
  ("0 0 m /A 2 3 4 v S", .operands "v"),
  ("0 0 m 1 2 3 y S", .operands "y"),
  ("0 0 m /A 2 3 4 y S", .operands "y"),
  ("0 0 m 1 h S", .operands "h"),
  ("0 m 10 0 l S", .operands "m"),
  ("/A 0 m 10 0 l S", .operands "m"),
  ("0 0 10 re f", .operands "re"),
  ("/A 0 10 10 re f", .operands "re"),
  -- Path painting (table 59)
  ("0 0 10 10 re 1 S", .operands "S"),
  ("0 0 10 10 re 1 s", .operands "s"),
  ("0 0 10 10 re 1 f", .operands "f"),
  ("0 0 10 10 re 1 F", .operands "F"),
  ("0 0 10 10 re 1 f*", .operands "f*"),
  ("0 0 10 10 re 1 B", .operands "B"),
  ("0 0 10 10 re 1 B*", .operands "B*"),
  ("0 0 10 10 re 1 b", .operands "b"),
  ("0 0 10 10 re 1 b*", .operands "b*"),
  ("0 0 10 10 re 1 n", .operands "n"),
  -- Clipping (table 60)
  ("0 0 10 10 re 1 W n", .operands "W"),
  ("0 0 10 10 re 1 W* n", .operands "W*"),
  -- Text objects (table 105)
  ("1 BT ET", .operands "BT"),
  ("BT 1 ET", .operands "ET"),
  -- Text state (table 103)
  ("BT Tc ET", .operands "Tc"),
  ("BT /A Tc ET", .operands "Tc"),
  ("BT Tw ET", .operands "Tw"),
  ("BT /A Tw ET", .operands "Tw"),
  ("BT Tz ET", .operands "Tz"),
  ("BT /A Tz ET", .operands "Tz"),
  ("BT TL ET", .operands "TL"),
  ("BT /A TL ET", .operands "TL"),
  ("BT Tf ET", .operands "Tf"),
  ("BT 12 /F Tf ET", .operands "Tf"),
  ("BT /F /A Tf ET", .operands "Tf"),
  ("BT Tr ET", .operands "Tr"),
  ("BT /A Tr ET", .operands "Tr"),
  ("BT 8 Tr ET", .operands "Tr"),
  ("BT 1.0 Tr ET", .operands "Tr"),
  ("BT Ts ET", .operands "Ts"),
  ("BT /A Ts ET", .operands "Ts"),
  -- Text positioning (table 106)
  ("BT Td ET", .operands "Td"),
  ("BT 10 Td ET", .operands "Td"),
  ("BT /A 10 Td ET", .operands "Td"),
  ("BT TD ET", .operands "TD"),
  ("BT 10 TD ET", .operands "TD"),
  ("BT /A 10 TD ET", .operands "TD"),
  ("BT 1 0 0 1 0 Tm ET", .operands "Tm"),
  ("BT /A 0 0 1 0 0 Tm ET", .operands "Tm"),
  ("BT 1 T* ET", .operands "T*"),
  -- Text showing (table 107)
  ("BT /F 12 Tf Tj ET", .operands "Tj"),
  ("BT /F 12 Tf /A Tj ET", .operands "Tj"),
  ("BT /F 12 Tf 1 Tj ET", .operands "Tj"),
  ("BT /F 12 Tf TJ ET", .operands "TJ"),
  ("BT /F 12 Tf (a) TJ ET", .operands "TJ"),
  ("BT /F 12 Tf [/A] TJ ET", .operands "TJ"),
  ("BT /F 12 Tf ' ET", .operands "'"),
  ("BT /F 12 Tf /A ' ET", .operands "'"),
  ("BT /F 12 Tf \" ET", .operands "\""),
  ("BT /F 12 Tf 1 2 \" ET", .operands "\""),
  ("BT /F 12 Tf 1 2 /A \" ET", .operands "\""),
  ("BT /F 12 Tf /A 2 (a) \" ET", .operands "Tw"),
  -- Type 3 (table 111)
  ("d0", .operands "d0"),
  ("0 d0", .operands "d0"),
  ("d1", .operands "d1"),
  ("0 0 0 0 1 d1", .operands "d1"),
  ("0 0 d0", .misplaced "d0"),
  ("0 0 0 0 1 1 d1", .misplaced "d1"),
  ("BT /T 12 Tf (c) Tj ET", .misplaced "d0"),
  -- Colour (table 73)
  ("CS", .operands "CS"),
  ("1 CS", .operands "CS"),
  ("cs", .operands "cs"),
  ("1 cs", .operands "cs"),
  ("SC", .operands "SC"),
  ("/A SC", .operands "SC"),
  ("0 0 0 SC", .operands "SC"),
  ("SCN", .operands "SCN"),
  ("/A SCN", .operands "SCN"),
  ("sc", .operands "sc"),
  ("/A sc", .operands "sc"),
  ("0 0 0 sc", .operands "sc"),
  ("scn", .operands "scn"),
  ("/A scn", .operands "scn"),
  ("G", .operands "G"),
  ("/A G", .operands "G"),
  ("g", .operands "g"),
  ("/A g", .operands "g"),
  ("RG", .operands "RG"),
  ("1 0 RG", .operands "RG"),
  ("/A 0 0 RG", .operands "RG"),
  ("rg", .operands "rg"),
  ("1 0 rg", .operands "rg"),
  ("/A 0 0 rg", .operands "rg"),
  ("K", .operands "K"),
  ("0 0 0 K", .operands "K"),
  ("/A 0 0 0 K", .operands "K"),
  ("k", .operands "k"),
  ("0 0 0 k", .operands "k"),
  ("/A 0 0 0 k", .operands "k"),
  ("/DeviceRGB CS 0 SC", .operands "SC"),
  ("/DeviceRGB cs 0 sc", .operands "sc"),
  ("/Pattern CS 0 SCN", .operands "SCN"),
  ("/Pattern cs 0 scn", .operands "scn"),
  -- Shading, XObjects, marked content, compatibility
  ("sh", .operands "sh"),
  ("1 sh", .operands "sh"),
  ("Do", .operands "Do"),
  ("1 Do", .operands "Do"),
  ("MP", .operands "MP"),
  ("1 MP", .operands "MP"),
  ("DP", .operands "DP"),
  ("/Tag DP", .operands "DP"),
  ("1 << >> DP", .operands "DP"),
  ("BMC", .operands "BMC"),
  ("1 BMC EMC", .operands "BMC"),
  ("BDC", .operands "BDC"),
  ("/Tag BDC EMC", .operands "BDC"),
  ("1 << >> BDC EMC", .operands "BDC"),
  ("/Tag 1 BDC EMC", .operands "BDC"),
  ("/Tag BMC 1 EMC", .operands "EMC"),
  ("1 BX EX", .operands "BX"),
  ("BX 1 EX", .operands "EX"),
  -- Names that the resources do not have, and showing without a font
  ("/Nope gs", .resource "Nope"),
  ("/Nope CS", .resource "Nope"),
  ("/Nope cs", .resource "Nope"),
  ("/Nope sh", .resource "Nope"),
  ("/Nope Do", .resource "Nope"),
  ("BT /Nope 12 Tf ET", .resource "Nope"),
  ("/Tag /Nope DP", .resource "Nope"),
  ("/Tag /Nope BDC EMC", .resource "Nope"),
  ("BT (a) Tj ET", .font),
  ("BT [(a)] TJ ET", .font),
  ("BT (a) ' ET", .font),
  ("BT 1 2 (a) \" ET", .font)]

/-- Pairs without their other half, operators that can't stand where they do, leftover operands, and an unknown operator outside a
compatibility section. Inside `BX`/`EX` an unknown operator is left out with its operands. -/
def recovery : List (String × Wrong) := [
  ("Q", .unbalanced "Q"),
  ("q", .unbalanced "q"),
  ("ET", .misplaced "ET"),
  ("BT q ET Q", .unbalanced "ET"),
  ("BT", .unbalanced "BT"),
  ("EX", .unbalanced "EX"),
  ("BX", .unbalanced "BX"),
  ("EMC", .unbalanced "EMC"),
  ("/Tag BMC", .unbalanced "BMC"),
  ("/Tag /P BDC", .unbalanced "BMC"),
  ("0 0 m", .unbalanced "m"),
  ("0 0 10 10 re", .unbalanced "m"),
  ("0 0 10 10 re W", .unbalanced "m"),
  ("l 10 10", .misplaced "l"),
  ("W", .misplaced "W"),
  ("W*", .misplaced "W*"),
  ("h", .misplaced "h"),
  ("c 1 2 3 4 5 6", .misplaced "c"),
  ("BT m 0 0 ET", .misplaced "m"),
  ("BT re 0 0 1 1 ET", .misplaced "re"),
  ("BT Do /Im ET", .misplaced "Do"),
  ("BT sh /Sh ET", .misplaced "sh"),
  ("Tj (a)", .misplaced "Tj"),
  ("Td 10 10", .misplaced "Td"),
  ("T* ", .misplaced "T*"),
  ("(a) Tj", .misplaced "Tj"),
  ("ID", .misplaced "ID"),
  ("EI", .misplaced "EI"),
  ("BT BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI ET", .misplaced "BI"),
  ("1 BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI", .misplaced "BI"),
  ("BI /W 1 /H 1 /CS /G /BPC 8", .misplaced "BI"),
  ("BI /W /H 1 ID \x00 EI", .image),
  ("1 2 3", .operands ""),
  ("zz", .operator "zz"),
  ("1 2 zz", .operator "zz"),
  ("BX EX zz", .operator "zz"),
  ("BX zz", .unbalanced "BX")]

def every_wrong_operand_is_said : Bool :=
  wrongOperands.all (fun (draws, wrong) => fails draws wrong)
    && recovery.all (fun (draws, wrong) => fails draws wrong)
    -- 8.5.3.1, 0xa41cf5ed: what paints a path does nothing without one.
    && ["S", "s", "f", "F", "f*", "B", "B*", "b", "b*", "n", "n f S", "BT f ET", "BT n ET f"].all succeeds && fails "1 f" (.operands "f")
    && succeeds "BX zz EX"
    && succeeds "BX 1 /A (x) [0] << /K 1 >> unknown EX"

/-- What a page is made of, for whoever takes pairs of operators apart (`Pairing.apart`): each fill with its color and what is around it. -/
def shapeOf (draws : String) : Option (List String) := do
  let file ← (File.read (bytes draws)).toOption
  let page ← (file.pages.toOption.bind (·.head?))
  let box ← page.shownBox? file
  let (_, _, marks, _) ← (page.marks file { reading with pairing := .apart } {} box).toOption
  return marks.flatMap (go 100)
where
  go : Nat → Mark → List String
    | 0, _ => []
    | fuel + 1, mark => match mark with
      | .object _ (.color _ values) _ => [s!"fill {values.map (·.floor)}"]
      | .object .. => ["other"]
      | .part (.content tag _) _ marks => s!"{tag} (" :: marks.flatMap (go fuel) ++ [")"]
      | .part (.text ..) _ marks => "text (" :: marks.flatMap (go fuel) ++ [")"]
      | .part _ _ marks | .group _ _ _ marks _ => marks.flatMap (go fuel)

/-- spec 070 FR4, FR12: for a reader who does as both viewers do, `q` with `Q` and the operators of marked content are pairs for
themselves: they can cross each other, an end without its beginning says nothing, and what is open at the end is closed there. The standard
has them nested (7.8.2, 0xc03b945f), so it is no reading of a page by itself. -/
def pairs_can_cross : Bool :=
  let square := " 0 0 10 10 re f "
  let green := " 0 1 0 rg "
  shapeOf ("q /A BMC" ++ green ++ square ++ "Q" ++ square ++ "EMC" ++ square) == some ["A (", "fill [0, 1, 0]", "fill [0]", ")", "fill [0]"]
    && shapeOf ("/A BMC q" ++ green ++ square ++ "EMC" ++ square ++ "Q" ++ square)
      == some ["A (", "fill [0, 1, 0]", ")", "fill [0, 1, 0]", "fill [0]"]
    && shapeOf ("Q EMC" ++ square ++ "EMC Q") == some ["fill [0]"] && shapeOf ("q /A BMC" ++ square) == some ["A (", "fill [0]", ")"]
    && shapeOf ("/A BMC BT /F 10 Tf (a) Tj EMC (a) Tj ET" ++ square)
      == some ["A (", "text (", "fill [0]", ")", ")", "text (", "fill [0]", ")", "fill [0]"]
    && shapeOf ("BT /F 10 Tf /A BMC (a) Tj ET" ++ square ++ "EMC") == some ["A (", "text (", "fill [0]", ")", "fill [0]", ")"]
    && !succeeds ("q /A BMC" ++ square ++ "Q EMC") && !succeeds (square ++ "Q")

#guard pairs_can_cross

/-- spec 070 FR12: each operator of a content stream is interpreted, and operands that are wrong are said, also for an unknown operator
outside and inside `BX`/`EX`. -/
def every_operator_interpreted : Bool :=
  every_valid_operator_is_read && every_wrong_operand_is_said

#guard every_valid_operator_is_read
#guard every_wrong_operand_is_said
#guard every_operator_interpreted

end Pdf.OperatorTest
