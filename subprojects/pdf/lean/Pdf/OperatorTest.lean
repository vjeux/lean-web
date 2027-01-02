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

/-- Operators that are wrong, and that the two viewers take in different ways: one fills in what is missing and the other leaves the operator out, or both find another number or string in
it. The standards profile refuses such a page by the operator (spec 070 DEC-12). Asked of both on Jan 2 2027. -/
def refused : List (String × Wrong) := [
  ("1 0 0 1 0 cm", .operands "cm"), ("/A 0 0 1 0 0 cm", .operands "cm"), ("w", .operands "w"), ("/A w", .operands "w"), ("J", .operands "J"),
  ("/A J", .operands "J"), ("j", .operands "j"), ("/A j", .operands "j"), ("M", .operands "M"), ("/A M", .operands "M"), ("[3 /A] 0 d", .operands "d"),
  ("i", .operands "i"), ("/A i", .operands "i"), ("0 0 m /A 10 l S", .operands "l"), ("0 0 m 1 2 3 4 5 c S", .operands "c"),
  ("0 0 m /A 0 1 1 2 2 c S", .operands "c"), ("0 0 m 1 2 3 v S", .operands "v"), ("0 0 m /A 2 3 4 v S", .operands "v"), ("0 0 m 1 2 3 y S", .operands "y"),
  ("0 0 m /A 2 3 4 y S", .operands "y"), ("/A 0 m 10 0 l S", .operands "m"), ("0 0 10 re f", .operands "re"), ("/A 0 10 10 re f", .operands "re"),
  ("BT Tc ET", .operands "Tc"), ("BT /A Tc ET", .operands "Tc"), ("BT Tw ET", .operands "Tw"), ("BT /A Tw ET", .operands "Tw"), ("BT /A Tz ET", .operands "Tz"),
  ("BT TL ET", .operands "TL"), ("BT /A TL ET", .operands "TL"), ("BT /F /A Tf ET", .operands "Tf"), ("BT Tr ET", .operands "Tr"), ("BT 8 Tr ET", .operands "Tr"),
  ("BT Ts ET", .operands "Ts"), ("BT /A Ts ET", .operands "Ts"), ("BT Td ET", .operands "Td"), ("BT 10 Td ET", .operands "Td"), ("BT /A 10 Td ET", .operands "Td"),
  ("BT TD ET", .operands "TD"), ("BT 10 TD ET", .operands "TD"), ("BT /A 10 TD ET", .operands "TD"), ("BT 1 0 0 1 0 Tm ET", .operands "Tm"),
  ("BT /A 0 0 1 0 0 Tm ET", .operands "Tm"), ("BT /F 12 Tf /A Tj ET", .operands "Tj"), ("BT /F 12 Tf (a) TJ ET", .operands "TJ"),
  ("BT /F 12 Tf ' ET", .operands "'"), ("BT /F 12 Tf /A ' ET", .operands "'"), ("BT /F 12 Tf \" ET", .operands "\""), ("BT /F 12 Tf 1 2 \" ET", .operands "\""),
  ("BT /F 12 Tf 1 2 /A \" ET", .operands "\""), 
  ("G", .operands "G"), ("/A G", .operands "G"), ("g", .operands "g"), ("/A g", .operands "g"), ("/A 0 0 RG", .operands "RG"), ("/A 0 0 rg", .operands "rg"),
  ("/A 0 0 0 K", .operands "K"), ("/A 0 0 0 k", .operands "k"), ("/DeviceRGB CS 0 SC", .fewNumbers "SC"), ("/DeviceRGB cs 0 sc", .fewNumbers "sc"),
  ("BT re 0 0 1 1 ET", .operands "re"), ("Td 10 10", .operands "Td"), ("BI /W 1 /H 1 /CS /G /BPC 8", .misplaced "BI"), ("BI /W /H 1 ID \x00 EI", .image)]

/-- Operators that are wrong in other ways: too many operands, a place where none can stand, a pair without its other half, a name that the resources don't have, a word that is no operator, and
operands that are left over. Both viewers go on, and so does every profile (`docs/spec-issues/pdf-wrong-operators.md`). -/
def passedOver : List String := [
  "d0", "0 d0", "d1", "0 0 0 0 1 d1", "0 0 d0", "0 0 0 0 1 1 d1", "BT /T 12 Tf (c) Tj ET",
  "1 q Q", "q 1 Q", "3 J", "1.0 J", "3 j", "d", "[3 1] d", "3 0 d", "[-1 1] 0 d", "[0 0] 0 d", "ri", "1 ri", "gs", "1 gs", "0 0 m 10 l S", "0 0 m 1 h S",
  "0 m 10 0 l S", "0 0 10 10 re 1 S", "0 0 10 10 re 1 s", "0 0 10 10 re 1 f", "0 0 10 10 re 1 F", "0 0 10 10 re 1 f*", "0 0 10 10 re 1 B", "0 0 10 10 re 1 B*",
  "0 0 10 10 re 1 b", "0 0 10 10 re 1 b*", "0 0 10 10 re 1 n", "0 0 10 10 re 1 W n", "0 0 10 10 re 1 W* n", "1 BT ET", "BT 1 ET", "BT Tz ET", "BT Tf ET",
  "BT 12 /F Tf ET", "BT /A Tr ET", "BT 1.0 Tr ET", "BT 1 T* ET", "BT /F 12 Tf Tj ET", "BT /F 12 Tf 1 Tj ET", "BT /F 12 Tf TJ ET", "BT /F 12 Tf [/A] TJ ET",
  "BT /F 12 Tf /A 2 (a) \" ET", "CS", "1 CS", "cs", "1 cs", "SC", "/A SC", "0 0 0 SC", "SCN", "/A SCN", "sc", "/A sc", "0 0 0 sc", "scn", "/A scn", "RG", "1 0 RG",
  "rg", "1 0 rg", "K", "0 0 0 K", "k", "0 0 0 k", "/Pattern CS 0 SCN", "/Pattern cs 0 scn", "sh", "1 sh", "Do", "1 Do", "MP", "1 MP", "DP", "/Tag DP", "1 << >> DP",
  "BMC", "1 BMC EMC", "BDC", "/Tag BDC EMC", "1 << >> BDC EMC", "/Tag 1 BDC EMC", "/Tag BMC 1 EMC", "1 BX EX", "BX 1 EX", "/Nope gs", "/Nope CS", "/Nope cs",
  "/Nope sh", "/Nope Do", "BT /Nope 12 Tf ET", "/Tag /Nope DP", "/Tag /Nope BDC EMC", "BT (a) Tj ET", "BT [(a)] TJ ET", "BT (a) ' ET", "BT 1 2 (a) \" ET", "Q", "q",
  "ET", "BT q ET Q", "BT", "EX", "BX", "EMC", "/Tag BMC", "/Tag /P BDC", "0 0 m", "0 0 10 10 re", "0 0 10 10 re W", "l 10 10", "W", "W*", "h", "c 1 2 3 4 5 6",
  "BT m 0 0 ET", "BT Do /Im ET", "BT sh /Sh ET", "Tj (a)", "T* ", "(a) Tj", "ID", "EI", "BT BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI ET",
  "1 BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI", "1 2 3", "zz", "1 2 zz", "BX EX zz", "BX zz"]

/-- How many marks there are, with those in others. -/
def countOf : List Mark → Nat := go 100
where
  go : Nat → List Mark → Nat
    | 0, _ => 0
    | fuel + 1, marks => (marks.map fun | .part _ _ own | .group _ _ _ own _ => go fuel own | _ => 1).sum

/-- Whether behind this a square is painted, as by a page that goes on. -/
def goesOn (draws : String) : Bool := (marks? draws).any fun before => (marks? (draws ++ " 0 g 0 0 9 9 re f")).any fun all => countOf before < countOf all

/-- spec 070 FR4: what both viewers pass over stops no page, and what they take in two ways is said. -/
def wrong_operators_as_both : Bool :=
  refused.all (fun (draws, wrong) => fails draws wrong) && passedOver.all goesOn
    -- 8.5.3.1, 0xa41cf5ed: what paints a path does nothing without one.
    && ["S", "s", "f", "F", "f*", "B", "B*", "b", "b*", "n", "n f S", "BT f ET", "BT n ET f"].all goesOn
    && goesOn "BX zz EX" && goesOn "BX 1 /A (x) [0] << /K 1 >> unknown EX"

/-- What a page is made of: each fill with its color and what is around it. -/
def shapeOf (draws : String) : Option (List String) := do
  let file ← (File.read (bytes draws)).toOption
  let page ← (file.pages.toOption.bind (·.head?))
  let box ← page.shownBox? file
  let (_, _, marks, _) ← (page.marks file reading {} box).toOption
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

/-- spec 070 FR4, FR12: `q` with `Q` and the operators of marked content are pairs for themselves, as both viewers have them: they can cross each other, an end without its beginning says
nothing, and what is open at the end is closed there. The text asks a file to nest them (7.8.2, 0xc03b945f), and says nothing to who reads others. -/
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
    && shapeOf ("q /A BMC" ++ square ++ "Q EMC") == some ["A (", "fill [0]", ")"] && shapeOf (square ++ "Q") == some ["fill [0]"]

#guard pairs_can_cross

/-- spec 070 FR12: each operator of a content stream is interpreted, and one that is wrong is said or passed over, also one that there isn't, outside and inside `BX`/`EX`. -/
def every_operator_interpreted : Bool :=
  every_valid_operator_is_read && wrong_operators_as_both

#guard every_valid_operator_is_read
#guard wrong_operators_as_both
#guard every_operator_interpreted

end Pdf.OperatorTest
