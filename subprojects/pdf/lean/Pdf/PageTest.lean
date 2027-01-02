import Pdf.Graphics.Page
import Pdf.Write

/-!
# Small pages, and the colors at some of their points (ISO 32000-2, clauses 8, 9 and 11)

Each page is 100 points wide and high. The colors that it has to have are worked out from the text, and not taken from what comes out.
-/

namespace Pdf.PageTest

open Raster (Point)

/-! ## A page and what it is shown on -/

/-- A screen of red, green and blue whose light is that of CIE itself, so that a color of CIE can be told from its numbers. -/
def screen : Device :=
  { space := .rgb, ofLight := fun _ _ _ _ _ light => .ok [light.x, light.y, light.z], ofProfile? := fun _ _ _ => none }

/-- The program of a font whose glyph for every code is a square: `a` is as wide and high as the font, and `b` half of that. -/
def squares : Program where
  named? name := .ok (match name with | "a" => some 1 | "b" => some 2 | _ => none)
  builtIn? code := .ok (match code with | 0x61 => some "a" | 0x62 => some "b" | _ => none)
  glyphs := 3
  outline? glyph := .ok (some (match glyph with | 1 => square 1000 | 2 => square 500 | _ => []))
  width? glyph := .ok (some (match glyph with | 1 => 1000 | 2 => 500 | _ => 0))
  matrix := ⟨1 / 1000, 0, 0, 1 / 1000, 0, 0⟩
where
  square (size : Rat) : Raster.Path := [⟨⟨0, 0⟩, [.line ⟨size, 0⟩, .line ⟨size, size⟩, .line ⟨0, size⟩, .line ⟨0, 0⟩], true⟩]

def reading : Page.Reading := { program := fun _ => .ok squares, unicode := { named? := fun _ => none } }

def integers (all : List Int) : Object := .array (all.map .integer)
def name (text : String) : Object := .name text

/-- A file with one page: what it draws, the resources that it has, other entries of the page and of the catalog, and other objects from the
number 5 on. -/
structure Case where
  draws : String
  resources : Dictionary := []
  page : Dictionary := []
  catalog : Dictionary := []
  others : List Object := []

def Case.bytes (own : Case) : ByteArray :=
  (Write.file? ⟨2, 0⟩ ([
    (1, .dictionary ([("Type", name "Catalog"), ("Pages", .reference 2 0)] ++ own.catalog)),
    (2, .dictionary [("Type", name "Pages"), ("Kids", .array [.reference 3 0]), ("Count", .integer 1)]),
    (3, .dictionary ([("Type", name "Page"), ("Parent", .reference 2 0), ("Resources", .dictionary own.resources),
      ("Contents", .reference 4 0), ("MediaBox", integers [0, 0, 100, 100])].filter (fun (key, _) => (own.page.lookup key).isNone)
        ++ own.page)),
    (4, .stream [] own.draws.toUTF8)] ++ own.others.mapIdx fun i object => (5 + i, object)) [("Root", .reference 1 0)]).getD .empty

/-- The colors at some points of the device, whose first axis goes to the right and whose second one goes down; nothing where the page
can't be read. -/
def Case.at (own : Case) (points : List (Rat × Rat)) (reading : Page.Reading := reading) : Option (List (List Rat)) := do
  let file ← (File.read own.bytes).toOption
  let page ← (← file.pages.toOption).head?
  let sheet ← (page.sheet file reading screen 1).toOption
  points.mapM fun (x, y) => (sheet.at [1, 1, 1] ⟨x, y⟩).toOption

/-- The same from the lower left corner of a page that is not turned. -/
def Case.has (own : Case) (points : List (Rat × Rat × List Rat)) : Bool :=
  own.at (points.map fun (x, y, _) => (x, 100 - y)) == some (points.map (·.2.2))

def white : List Rat := [1, 1, 1]
def black : List Rat := [0, 0, 0]
def red : List Rat := [1, 0, 0]
def green : List Rat := [0, 1, 0]
def blue : List Rat := [0, 0, 1]

/-! ## Paths (8.5) -/

/-- spec 070 FR12: what is inside of a path by each of the two rules, a path that is filled and stroked, one that is closed, curves by all
three operators, and what a clip leaves (8.5.3, 8.5.4). -/
def paths_are_painted : Bool :=
  let two := "10 10 80 80 re 30 30 40 40 re "
  let curve (operator : String) : Case := { draws := "0 g 0 0 m " ++ operator ++ " 100 0 l h f" }
  Case.has ⟨"1 0 0 rg " ++ two ++ "f", [], [], [], []⟩ [(20, 20, red), (50, 50, red), (5, 5, white)]
    && Case.has ⟨"1 0 0 rg " ++ two ++ "f*", [], [], [], []⟩ [(20, 20, red), (50, 50, white)]
    && Case.has ⟨"1 0 0 rg 0 0 1 RG 4 w 20 20 40 40 re B", [], [], [], []⟩ [(40, 40, red), (20, 40, blue), (17, 40, white), (23, 40, red)]
    && Case.has ⟨"0 0 1 RG 4 w 20 20 m 60 20 l 60 60 l s", [], [], [], []⟩ [(40, 40, blue), (40, 45, white)]
    && Case.has ⟨"0 0 1 RG 4 w 20 20 m 60 20 l 60 60 l S", [], [], [], []⟩ [(40, 40, white), (60, 40, blue)]
    -- `(1 - t)³ p₀ + 3 t (1 - t)² p₁ + 3 t² (1 - t) p₂ + t³ p₃` at one half is 75 high for the first, and 37.5 for both others.
    && (curve "0 100 100 100 100 0 c").has [(50, 70, black), (50, 80, white)]
    && (curve "100 100 100 0 v").has [(75 / 2 + 25, 37, black), (75 / 2, 45, white)]
    && (curve "0 100 100 0 y").has [(75 / 2, 37, black), (75 / 2 + 25, 45, white)]
    && Case.has ⟨"q 20 20 20 20 re W n 0 g 0 0 100 100 re f Q 60 60 10 10 re f", [], [], [], []⟩
      [(30, 30, black), (50, 50, white), (65, 65, black)]
    && Case.has ⟨two ++ "W* n 0 g 0 0 100 100 re f", [], [], [], []⟩ [(20, 20, black), (50, 50, white)]

#guard paths_are_painted

/-- spec 070 FR12: a line with each cap and each join, with dashes from a phase on, and as wide as the transformation makes it (8.4.3). -/
def lines_have_their_shapes : Bool :=
  let line (before : String) : Case := { draws := before ++ " 4 w 20 50 m 60 50 l S" }
  let corner (before : String) : Case := { draws := before ++ " 10 w 20 20 m 50 20 l 50 50 l S" }
  let dashes (phase : String) : Case := { draws := s!"[10 5] {phase} d 4 w 0 50 m 100 50 l S" }
  (line "0 J").has [(59, 50, black), (61, 50, white)] && (line "2 J").has [(61, 51, black), (63, 50, white)]
    -- 1.9 from the end, and then 1.9 along both axes, which is further than 2.
    && (line "1 J").has [(619 / 10, 50, black), (619 / 10, 519 / 10, white)]
    && (corner "0 j").has [(54, 16, black), (52, 18, black)] && (corner "1 j").has [(54, 16, white), (53, 17, black)]
    && (corner "2 j").has [(54, 16, white), (52, 18, black)]
    -- The miter of a right angle is √2 times as long as the line is wide.
    && (corner "1.4 M").has [(54, 16, white)] && (corner "1.5 M").has [(54, 16, black)]
    && (dashes "0").has [(5, 50, black), (12, 50, white), (20, 50, black), (27, 50, white)]
    && (dashes "10").has [(2, 50, white), (7, 50, black), (17, 50, white)]
    && Case.has ⟨"2 0 0 2 10 10 cm 4 w 0 10 m 20 10 l S", [], [], [], []⟩ [(30, 33, black), (30, 35, white), (51, 30, white)]

#guard lines_have_their_shapes

/-! ## Colors (8.6) -/

/-- spec 070 FR13: a color of each space, for what is filled and for what is stroked, and the one that a space begins with. -/
def colors_are_of_their_space : Bool :=
  let box := " 20 20 60 60 re f"
  let linear (from_ to : List Int) : Object := .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]),
    ("C0", integers from_), ("C1", integers to), ("N", .integer 1)]
  let spaces : Dictionary := [("ColorSpace", .dictionary [
    ("Spot", .array [name "Separation", name "Gold", name "DeviceRGB", linear [1, 1, 1] [1, 0, 0]]),
    ("None", .array [name "Separation", name "None", name "DeviceRGB", linear [1, 1, 1] [1, 0, 0]]),
    ("Table", .array [name "Indexed", name "DeviceRGB", .integer 1, .string ⟨#[255, 0, 0, 0, 0, 255]⟩]),
    ("Gamma", .array [name "CalGray", .dictionary [("WhitePoint", .array [.real (19 / 20), .integer 1, .real (109 / 100)]),
      ("Gamma", .integer 2)]])])]
  let one (draws : String) (color : List Rat) : Bool := Case.has { draws := draws ++ box
                                                                   resources := spaces } [(50, 50, color), (10, 10, white)]
  one "0.5 g" [1 / 2, 1 / 2, 1 / 2] && one "1 0 0 rg" red
    -- 10.4.2.5: `1 - min 1 (c + k)`
    && one "0 1 0.5 0.25 k" [3 / 4, 0, 1 / 4] && one "/DeviceCMYK cs" black && one "/DeviceRGB cs 0 1 0 sc" green
    && one "/Spot cs 0.5 scn" [1, 1 / 2, 1 / 2] && one "/Spot cs" red && one "/None cs 1 scn" white && one "/Table cs 1 sc" blue
    -- 8.6.5.2: the light is the white point times `a²`.
    && one "/Gamma cs 0.5 sc" [19 / 80, 1 / 4, 109 / 400]
    && Case.has ⟨"1 0 0 RG 0 0 1 rg 10 w 20 50 m 80 50 l S 0 0 10 10 re f", [], [], [], []⟩ [(50, 50, red), (5, 5, blue)]

#guard colors_are_of_their_space

/-- spec 070 FR13: where colors say nothing, in a cell without its own and in a glyph behind `d1`, every operator for them is left out, also
one whose space nobody has and one with other numbers than it takes, and so are images and shadings (8.6.8: 0x53f628e2, 0x584c4fc1).
Elsewhere both viewers pass over most of these, too, and only one with no number in front of it is another thing to each (spec 070 DEC-12). -/
def colors_say_nothing_where_none_count : Bool :=
  let wrongs := ["/Nowhere cs", "/Nowhere CS", "1 2 scn", "(a) SCN", "/Nowhere sc", "1 0 rg", "0 RG", "g", "(a) G", "1 1 k", "K", "1 ri",
    "/Nowhere sh", "BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI"]
  let cell (draws : String) : Object := .stream [("PatternType", .integer 1), ("PaintType", .integer 2), ("TilingType", .integer 1),
    ("BBox", integers [0, 0, 10, 10]), ("XStep", .integer 10), ("YStep", .integer 10), ("Resources", .dictionary [])] draws.toUTF8
  let inCell (draws : String) : Case := { draws := "/U cs 0 0 1 /N scn 0 0 100 100 re f"
                                          resources := [("ColorSpace", .dictionary [("U", .array [name "Pattern", name "DeviceRGB"])]),
                                            ("Pattern", .dictionary [("N", .reference 5 0)])]
                                          others := [cell (draws ++ " 0 0 5 5 re f")] }
  let isRefused (draws : String) : Bool := (Case.mk (draws ++ " 0 0 5 5 re f") [] [] [] []).at [(1, 1)] == none
  wrongs.all (fun draws => (inCell draws).has [(2, 2, blue), (7, 7, white)])
    && (inCell "1 0 0 rg /DeviceGray cs 0 sc").has [(2, 2, blue), (7, 7, white)]
    && wrongs.filter isRefused == ["g", "(a) G"]

#guard colors_say_nothing_where_none_count

/-- A shading from red on the left to blue on the right, between 20 and 80. -/
def across (extend : Bool) : Object := .dictionary [("ShadingType", .integer 2), ("ColorSpace", name "DeviceRGB"),
  ("Coords", integers [20, 0, 80, 0]), ("Extend", .array [.boolean extend, .boolean extend]),
  ("Function", .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]), ("C0", integers [1, 0, 0]),
      ("C1", integers [0, 0, 1]),
    ("N", .integer 1)])]

/-- spec 070 FR13: a shading that is painted as it is and as a pattern, one between two circles, and a pattern of cells with colors of its
own and with the current one (8.7). -/
def patterns_are_painted : Bool :=
  let around : Object := .dictionary [("ShadingType", .integer 3), ("ColorSpace", name "DeviceGray"),
      ("Coords", integers [50, 50, 0, 50, 50, 40]),
    ("Function", .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]), ("N", .integer 1)])]
  let cell (type : Int) (draws : String) : Object :=
    .stream [("PatternType", .integer 1), ("PaintType", .integer type), ("TilingType", .integer 1),
    ("BBox", integers [0, 0, 10, 10]), ("XStep", .integer 10), ("YStep", .integer 20), ("Resources", .dictionary [])] draws.toUTF8
  let resources : Dictionary := [("Shading", .dictionary [("A", across false), ("E", across true), ("R", around)]),
    ("ColorSpace", .dictionary [("U", .array [name "Pattern", name "DeviceRGB"])]),
    ("Pattern", .dictionary [("S", .dictionary [("PatternType", .integer 2), ("Shading", across false)]), ("C", .reference 5 0),
        ("N", .reference 6 0)])]
  let one (draws : String) (points : List (Rat × Rat × List Rat)) : Bool :=
    Case.has { draws, resources, others := [cell 1 "1 0 0 rg 0 0 5 5 re f", cell 2 "0 0 5 5 re f"] } points
  one "/A sh" [(35, 10, [3 / 4, 0, 1 / 4]), (65, 90, [1 / 4, 0, 3 / 4]), (10, 50, white)]
    && one "/E sh" [(10, 50, red), (90, 50, blue)] && one "20 20 60 60 re W n /E sh" [(50, 50, [1 / 2, 0, 1 / 2]), (10, 50, white)]
    && one "/R sh" [(60, 50, [1 / 4, 1 / 4, 1 / 4]), (50, 20, [3 / 4, 3 / 4, 3 / 4]), (95, 50, white)]
    && one "/Pattern cs /S scn 0 0 100 50 re f" [(50, 25, [1 / 2, 0, 1 / 2]), (50, 75, white)]
    && one "/Pattern cs /C scn 0 0 100 100 re f" [(2, 2, red), (7, 2, white), (12, 2, red), (2, 12, white), (2, 22, red)]
    && one "/U cs 0 0 1 /N scn 0 0 50 100 re f" [(2, 2, blue), (42, 22, blue), (52, 2, white), (47, 2, white)]

#guard patterns_are_painted

/-! ## Images and forms (8.8 to 8.10) -/

/-- spec 070 FR13: images of two rows with two samples each: inline, with `Decode`, with a mask by color, with a mask of its own, and one
that is a mask (8.9). -/
def images_are_painted : Bool :=
  let image (more : Dictionary) (data : List UInt8) : Object :=
    .stream ([("Type", name "XObject"), ("Subtype", name "Image"), ("Width", .integer 2),
    ("Height", .integer 2)] ++ more) ⟨data.toArray⟩
  let gray : Dictionary := [("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)]
  let shown (more : Dictionary) (data : List UInt8) (colors : List (List Rat)) (others : List Object := []) : Bool :=
    Case.has { draws := "0 0 1 rg 80 0 0 80 10 10 cm /X Do", resources := [("XObject", .dictionary [("X", .reference 5 0)])]
               others := image more data :: others }
      (([(30, 70), (70, 70), (30, 30), (70, 30)].zip colors).map fun ((x, y), color) => (x, y, color))
  let level (n : Rat) : List Rat := [n / 255, n / 255, n / 255]
  Case.has ⟨"q 80 0 0 80 10 10 cm BI /W 2 /H 2 /CS /G /BPC 8 ID \x00\x40\x50\x7f EI Q", [], [], [], []⟩
      [(30, 70, black), (70, 70, level 0x40), (30, 30, level 0x50), (70, 30, level 0x7f), (95, 95, white)]
    && shown gray [0, 0x33, 0x66, 0xff] [black, level 0x33, level 0x66, white]
    && shown (gray ++ [("Decode", integers [1, 0])]) [0, 0x33, 0x66, 0xff] [white, level 0xcc, level 0x99, black]
    && shown (gray ++ [("Mask", integers [0, 0x40])]) [0, 0x40, 0x41, 0xff] [white, white, level 0x41, white]
    -- One bit for each sample: 0 is painted with the current color, and with the other `Decode` 1 is.
    && shown [("ImageMask", .boolean true), ("BitsPerComponent", .integer 1)] [0x40, 0x80] [blue, white, white, blue]
    && shown [("ImageMask", .boolean true), ("BitsPerComponent", .integer 1), ("Decode", integers [1, 0])] [0x40, 0x80] [white, blue, blue,
        white]
    && shown (gray ++ [("SMask", .reference 6 0)]) [0, 0, 0, 0] [white, black, level (255 - 0x33), black]
      [image gray [0, 0xff, 0x33, 0xff]]

#guard images_are_painted

/-- spec 070 FR13: an image with alternates (8.9.5.4): on paper the one that is for that, and elsewhere the first whose optional content is
seen, or the image itself. A group that is seen only on paper is by its usage (8.11.4.5: 0xb005689b, 0x5af187b3). -/
def alternates_are_shown : Bool :=
  let image (level : UInt8) (more : Dictionary := []) : Object := .stream ([("Type", name "XObject"), ("Subtype", name "Image"),
    ("Width", .integer 1), ("Height", .integer 1), ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)] ++ more) ⟨#[level]⟩
  let own (alternates : List Object) (off : List Object := []) (applied : List Object := []) : Case := {
    draws := "100 0 0 100 0 0 cm /X Do", resources := [("XObject", .dictionary [("X", .reference 5 0)])]
    catalog := [("OCProperties", .dictionary [("OCGs", .array [.reference 8 0]),
      ("D", .dictionary [("OFF", .array off), ("AS", .array applied)])])]
    others := [image 0 [("Alternates", .array alternates)], image 255, image 51,
      .dictionary [("Type", name "OCG"), ("Name", .string "a".toUTF8),
        ("Usage", .dictionary [("Print", .dictionary [("PrintState", name "ON")])])]] }
  let one (number : Nat) (more : Dictionary) : Object := .dictionary (("Image", .reference number 0) :: more)
  let forPaper := one 6 [("DefaultForPrinting", .boolean true)]
  let grouped := one 7 [("OC", .reference 8 0)]
  let paper := { reading with occasion := .print }
  let is (own : Case) (reading : Page.Reading) (color : List Rat) : Bool := own.at [(50, 50)] reading == some [color]
  let dark : List Rat := [1 / 5, 1 / 5, 1 / 5]
  is (own [forPaper]) reading black && is (own [forPaper]) paper white && is (own [grouped, forPaper]) reading dark
    && is (own [grouped, forPaper]) paper white && is (own [grouped] [.reference 8 0]) reading black
    && is (own [grouped] [.reference 8 0]) paper black
    && is (own [grouped] [.reference 8 0] [.dictionary [("Event", name "Print"), ("OCGs", .array [.reference 8 0]),
      ("Category", .array [name "Print"])]]) paper dark
    && is (own [grouped] [.reference 8 0] [.dictionary [("Event", name "Print"), ("OCGs", .array [.reference 8 0]),
      ("Category", .array [name "Print"])]]) reading black

#guard alternates_are_shown

/-- spec 070 FR12: a form is painted in its own space, no more of it than its box has, and the state is what it was behind it (8.10). A form
that paints itself ends with a limit. -/
def forms_are_painted : Bool :=
  let form (more : Dictionary) (draws : String) : Object := .stream ([("Type", name "XObject"), ("Subtype", name "Form"),
    ("BBox", integers [0, 0, 20, 20]), ("Matrix", integers [2, 0, 0, 2, 10, 10])] ++ more) draws.toUTF8
  let itself : Case := { draws := "/X Do", resources := [("XObject", .dictionary [("X", .reference 5 0)])]
                         others := [form [("Resources", .dictionary [("XObject", .dictionary [("X", .reference 5 0)])])] "/X Do"] }
  let ends := do
    let file ← (File.read itself.bytes).toOption
    let page ← (← file.pages.toOption).head?
    match page.sheet file { reading with limits := { reading.limits with depth := 20 } } screen 1 with
    | .error (.limit _) => return true
    | _ => return false
  Case.has { draws := "0 1 0 rg /X Do 80 80 10 10 re f", resources := [("XObject", .dictionary [("X", .reference 5 0)])]
             others := [form [] "0 0 1 rg 0 0 50 50 re f"] } [(30, 30, blue), (49, 49, blue), (51, 51, white), (9, 9, white),
                 (85, 85, green)]
    && ends == some true

#guard forms_are_painted

/-- spec 070 FR15, FR22: twenty nested forms where each invokes the next twice (`F0` -> `F1` x2 -> ... -> `F19`) stay well within `depth`
but would run over a million operators without a page-wide budget. Both `page.marks` and `page.sheet` stop with the operator limit. -/
def form_bomb_hits_operator_limit : Bool :=
  let form (more : Dictionary) (draws : String) : Object := .stream ([("Type", name "XObject"), ("Subtype", name "Form"),
    ("BBox", integers [0, 0, 10, 10])] ++ more) draws.toUTF8
  let forms := (List.range 20).map fun i =>
    if i < 19 then form [("Resources", .dictionary [("XObject", .dictionary [("F", .reference (6 + i) 0)])])] "/F Do /F Do"
    else form [] "0 0 1 rg 0 0 1 1 re f"
  let bomb : Case := { draws := "/F Do", resources := [("XObject", .dictionary [("F", .reference 5 0)])], others := forms }
  let isLimit {α : Type} : Except Stop α → Bool
    | .error (.limit "operators on a page") => true
    | _ => false
  let checked := do
    let file ← (File.read bomb.bytes).toOption
    let page ← (← file.pages.toOption).head?
    let box ← page.shownBox? file
    let (matrix, _, _) := Page.toDevice box 0 1
    let reading := { reading with limits := { reading.limits with operators := 1000 } }
    return isLimit (page.marks file reading matrix box) && isLimit (page.sheet file reading screen 1)
  checked == some true

#guard form_bomb_hits_operator_limit

/-! ## Transparency (11) -/

/-- Two squares over each other, red and then green, drawn by a form with these entries in its group, on a page with something below. -/
def group (entries : Dictionary) (state : String := "/G gs ") (below : String := "") : Case where
  draws := below ++ "/X Do"
  resources := [("XObject", .dictionary [("X", .reference 5 0)])]
  others := [.stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 100, 100]),
    ("Group", .dictionary ([("S", name "Transparency")] ++ entries)), ("Resources", .dictionary [("ExtGState", .dictionary [
      ("G", .dictionary [("ca", .real (1 / 2))]), ("M", .dictionary [("BM", name "Multiply")])])])]
    (state ++ "1 0 0 rg 10 10 40 40 re f 0 1 0 rg 30 30 40 40 re f").toUTF8]

/-- spec 070 FR13: colors that let something through, blend modes in a page whose group is isolated, groups that are isolated or not and
knockout or not, and a soft mask by its light and by its opacity (11.3 to 11.5). -/
def groups_are_composited : Bool :=
  let states : Dictionary :=
    [("ExtGState", .dictionary [("A", .dictionary [("ca", .real (1 / 2))]), ("M", .dictionary [("BM", name "Multiply")]),
    ("S", .dictionary [("BM", name "Screen")]),
        ("L", .dictionary [("SMask", .dictionary [("S", name "Luminosity"), ("G", .reference 5 0)])]),
    ("P", .dictionary [("SMask", .dictionary [("S", name "Alpha"), ("G", .reference 5 0)])])])]
  let mask : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 100, 100]),
    ("Group", .dictionary [("S", name "Transparency"), ("CS", name "DeviceGray")])] "0.25 g 0 0 50 100 re f".toUTF8
  let two (state : String) : Case := { draws := state ++ " gs 1 0 0 rg 10 10 40 40 re f 0 1 0 rg 30 30 40 40 re f", resources := states
                                       others := [mask] }
  -- Half of the red on white, half of the green on that, and half of the green on white.
  let half : List (Rat × Rat × List Rat) := [(20, 20, [1, 1 / 2, 1 / 2]), (40, 40, [1 / 2, 3 / 4, 1 / 4]), (60, 60, [1 / 2, 1, 1 / 2])]
  (two "/A").has half && (two "/M").has [(20, 20, red), (40, 40, black), (60, 60, green), (90, 90, white)]
    && (two "/S").has [(20, 20, red), (40, 40, [1, 1, 0]), (60, 60, green)]
    -- A group whose objects are half there is the same on white as without it, and a knockout group has only the last one at each point.
    && (group []).has half && (group [("I", .boolean true)]).has half
    && (group [("K", .boolean true)]).has [(20, 20, [1, 1 / 2, 1 / 2]), (40, 40, [1 / 2, 1, 1 / 2]), (60, 60, [1 / 2, 1, 1 / 2])]
    -- `Multiply` sees what is below the group, unless that is isolated.
    && (group [] "/M gs " "0 0 1 rg 0 0 100 100 re f ").has [(20, 20, black), (60, 60, black), (90, 90, blue)]
    && (group [("I", .boolean true)] "/M gs " "0 0 1 rg 0 0 100 100 re f ").has [(20, 20, red), (40, 40, black), (60, 60, green)]
    -- The mask is a gray of one quarter on the left, and black or nothing on the right.
    && (two "/L").has [(20, 20, [1, 3 / 4, 3 / 4]), (60, 60, white)] && (two "/P").has [(20, 20, red), (60, 60, white)]

#guard groups_are_composited

/-! ## Text (9) -/

/-- spec 070 FR10, FR12: glyphs one behind the other, with each parameter of the text state, the operators that move and show, text that is
stroked, not seen, or a clip, and a font of glyphs that are content streams (9.3, 9.4, 9.6.4). -/
def texts_are_painted : Bool :=
  let square : Object := .stream [] "1000 0 0 0 1000 1000 d1 0 0 1000 1000 re f".toUTF8
  let resources : Dictionary := [("Font", .dictionary [
    ("F", .dictionary [("Type", name "Font"), ("Subtype", name "Type1"), ("BaseFont", name "Squares"), ("FirstChar", .integer 97),
      ("LastChar", .integer 98), ("Widths", integers [1000, 500]), ("FontDescriptor", .dictionary [("Type", name "FontDescriptor"),
        ("FontName", name "Squares"), ("Flags", .integer 4)])]),
    ("T", .dictionary [("Type", name "Font"), ("Subtype", name "Type3"), ("FontBBox", integers [0, 0, 1000, 1000]),
      ("FontMatrix", .array [.real (1 / 1000), .integer 0, .integer 0, .real (1 / 1000), .integer 0, .integer 0]),
          ("FirstChar", .integer 97),
      ("LastChar", .integer 97), ("Widths", integers [1000]), ("CharProcs", .dictionary [("sq", .reference 5 0)]),
          ("Resources", .dictionary []),
      ("Encoding", .dictionary [("Type", name "Encoding"), ("Differences", .array [.integer 97, name "sq"])])])])]
  let one (draws : String) (points : List (Rat × Rat × List Rat)) : Bool :=
    Case.has { draws := "0 g BT /F 20 Tf " ++ draws, resources, others := [square] } points
  -- `a` covers 20 by 20 and `b` 10 by 10.
  one "10 10 Td (ab) Tj ET" [(15, 25, black), (31, 15, black), (31, 25, white), (45, 15, white)]
    && one "10 10 Td 5 Tc (ab) Tj ET" [(32, 15, white), (36, 15, black)]
    && one "10 10 Td 50 Tz (ab) Tj ET" [(15, 25, black), (21, 15, black), (21, 25, white), (26, 15, white)]
    && one "10 10 Td 5 Ts (a) Tj ET" [(15, 12, white), (15, 34, black)]
    -- A thousandth of the size to the left for each number between two strings.
    && one "10 10 Td [(a) -500 (a)] TJ ET" [(35, 15, white), (45, 15, black)]
    && one "30 TL 10 60 Td (a) Tj T* (a) Tj ET" [(15, 65, black), (15, 35, black), (15, 55, white)]
    && one "10 60 Td (a) Tj 5 -30 TD (a) ' ET" [(15, 65, black), (16, 5, black), (16, 35, white)]
    && one "0 1 -1 0 50 10 Tm (b) Tj ET" [(45, 15, black), (55, 15, white)]
    && one "2 Tr 1 0 0 RG 4 w 10 10 Td (a) Tj ET" [(20, 20, black), (10, 20, red), (7, 20, white)]
    && one "3 Tr 10 10 Td (a) Tj ET" [(20, 20, white)]
    && one "7 Tr 10 10 Td (a) Tj ET 0 0 1 rg 0 0 100 100 re f" [(20, 20, blue), (40, 40, white)]
    && one "/T 20 Tf 0 0 1 rg 10 10 Td (aa) Tj ET" [(15, 15, blue), (45, 25, blue), (55, 15, white)]

#guard texts_are_painted

/-- spec 070 FR10, FR12: a glyph that names something and has no resources has those of its font, and then those of the stream that shows it: inside of a
form not the page's, which have another thing with that name (7.8.3). -/
def glyphs_have_resources : Bool :=
  let form (own : Dictionary) (content : String) : Object := .stream ([("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 1000, 1000])] ++ own)
    content.toUTF8
  let named (number : Nat) : Dictionary := [("XObject", .dictionary [("G", .reference number 0)])]
  let font (own : Dictionary) : Dictionary := [("Type", name "Font"), ("Subtype", name "Type3"), ("FontBBox", integers [0, 0, 1000, 1000]),
    ("FontMatrix", .array [.real (1 / 1000), .integer 0, .integer 0, .real (1 / 1000), .integer 0, .integer 0]), ("FirstChar", .integer 97),
    ("LastChar", .integer 97), ("Widths", integers [1000]), ("CharProcs", .dictionary [("sq", .reference 5 0)]),
    ("Encoding", .dictionary [("Type", name "Encoding"), ("Differences", .array [.integer 97, name "sq"])])] ++ own
  let colored (color : String) := form [] (color ++ " rg 0 0 1000 1000 re f")
  let one (ofGlyph ofFont ofForm : Dictionary) (color : List Rat) : Bool :=
    let fonts : Dictionary := [("Font", .dictionary [("T", .reference 6 0)])]
    let case : Case := { draws := "/F Do", resources := [("XObject", .dictionary [("F", .reference 7 0), ("G", .reference 8 0)])]
                         others := [.stream ofGlyph "1000 0 d0 /G Do".toUTF8, .dictionary (font ofFont),
                           form [("Resources", .dictionary (fonts ++ ofForm))] "BT /T 50 Tf 10 10 Td (a) Tj ET", colored "1 0 0", colored "0 1 0",
                           colored "0 0 1"] }
    case.at [(30, 70)] == some [color]
  one [] [] (named 9) green && one [] [] (named 8) red && one [("Resources", .dictionary (named 10))] [("Resources", .dictionary (named 8))] (named 9) blue
    && one [] [("Resources", .dictionary (named 10))] (named 9) blue

#guard glyphs_have_resources

/-! ## The page -/

/-- spec 070 FR12, FR14: a page that is turned, one that shows only a part of itself, content in several streams, and content that a
document hides (7.7.3.3, 7.8.2, 8.11). -/
def pages_are_shown : Bool :=
  let turned (degrees : Int) : Case := { draws := "0 g 10 10 20 10 re f", page := [("Rotate", .integer degrees)] }
  let hidden (isOff : Bool) : Case :=
    { draws := "/OC /P BDC 0 0 100 100 re f EMC", resources := [("Properties", .dictionary [("P", .reference 5 0)])]
      catalog := [("OCProperties", .dictionary [("OCGs", .array [.reference 5 0]),
        ("D", .dictionary [("OFF", .array (if isOff then [.reference 5 0] else []))])])]
      others := [.dictionary [("Type", name "OCG"), ("Name", .string "a".toUTF8)]] }
  -- To the right is up on the page, and down is to the right, after a quarter of a turn clockwise.
  (turned 90).at [(15, 25), (25, 15)] == some [black, white] && (turned 180).at [(75, 15), (75, 25)] == some [black, white]
    && (turned 270).at [(85, 75), (75, 85)] == some [black, white] && (turned 0).at [(25, 85), (15, 75)] == some [black, white]
    && (Case.mk "0 g 50 50 10 10 re f" [] [("CropBox", integers [50, 50, 100, 100])] [] []).at [(5, 45), (15, 45)] == some [black, white]
    && (Case.mk "" [] [("Contents", .array [.reference 5 0, .reference 6 0])] [] [.stream [] "0 0 1 rg 0 0".toUTF8,
        .stream [] "100 100 re f".toUTF8]).has
      [(50, 50, blue)]
    && (hidden true).has [(50, 50, white)] && (hidden false).has [(50, 50, black)]

#guard pages_are_shown

/-- spec 070 FR13: the numbers of the example, for the lights of a Trinitron screen and the white D65, come out to one unit of their last
place, with the sign that the printed formula does not give (8.6.5.3, `docs/spec-issues/pdf-second-light.md`). The lights of sRGB have some of
the second number each, and together they are exactly the white. -/
def lights_together_are_white : Bool :=
  let white : Rat × Rat := (3127 / 10000, 3290 / 10000)
  let (_, first, second, third) :=
    ColorSpace.ofChromaticities (625 / 1000, 340 / 1000) (280 / 1000, 595 / 1000) (155 / 1000, 70 / 1000) white
  let isAs (light : Xyz) (printed : List Rat) : Bool := ([light.x, light.y, light.z].zip printed).all fun (own, printed) =>
    10000 * own - 1 ≤ printed && printed ≤ 10000 * own + 1
  let (sum, red, green, blue) := ColorSpace.ofChromaticities (64 / 100, 33 / 100) (30 / 100, 60 / 100) (15 / 100, 6 / 100) white
  isAs first [4497, 2446, 252] && isAs second [3163, 6720, 1412] && isAs third [1845, 833, 9227]
    && sum.x = 3127 / 3290 && sum.y = 1 && sum.z = 3583 / 3290 && 0 < red.y && 0 < green.y && 0 < blue.y

#guard lights_together_are_white

end Pdf.PageTest
