import Pdf.Graphics.Extent
import Pdf.Graphics.Picture
import Pdf.PageTest

/-!
# Pictures of small pages (ISO 32000-2, 10.7; spec 070 FR14)

Each page is 40 points wide and high, where nothing else is said, with one pixel for each. A picture is compared with the sheet itself at
every pixel: the program goes row by row, and what the definition says is asked by itself here.
-/

namespace Pdf.PictureTest

open PageTest

def small (draws : String) (resources : Dictionary := []) (others : List Object := []) (side : Nat := 40) : Case :=
  { draws, resources, others, page := [("MediaBox", integers [0, 0, side, side])] }

def sheet (own : Case) (asPixels : Bool) (reading : Page.Reading := reading) : Except Stop Page.Sheet := do
  let file ← File.read own.bytes
  let some page := (← file.pages)[0]? | throw (.wrong ⟨0, .node⟩)
  page.sheet file reading screen 1 asPixels

/-- Whether a picture has at each pixel what the sheet has there, and how many pixels are not white. -/
def painted (own : Case) (asPixels : Bool) (side : Nat) : Except Stop (Bool × Nat) := do
  let sheet ← sheet own asPixels
  let picture ← sheet.picture
  let colors ← (List.range (side * side)).mapM fun i => sheet.pixelColor (i % side : Nat) (i / side : Nat)
  let same := picture.bytes.toList == colors.flatten.map Picture.byteOf && picture.width == side && picture.height == side && picture.size == 3
  return (same, (colors.filter (· != white)).length)

/-- Which rule paints how many pixels: that of the text, and that of the middles. -/
def counts (own : Case) (side : Nat := 40) : Option (Nat × Nat) := do
  let (same, touched) ← (painted own true side).toOption
  let (same', middles) ← (painted own false side).toOption
  guard (same && same')
  return (touched, middles)

/-- spec 070 FR14: a picture has at each pixel what its sheet has, where a shortcut by the box around a shape would lose some: a thin line
that is adjusted to the grid of pixels is wider than its pen, and a great curve reaches farther than the lines of a coarser cut. More than
a thousand shapes on a pixel are as good as one.

The curve is `y = 20 - 0.002048 (x - 20)²` with all that is below it: so the pixels of 20 rows are touched, and of the highest of these rows
the 32 middles count for which `|x - 20| ≤ 15.62`. The miter of the line, whose sides meet at 26.4 degrees, has its tip 2.19 above the
corner when the line is one pixel wide, so at 7.81 from the top. -/
def pictures_are_their_sheets : Bool :=
  let adjusted := small "/A gs 0.1 w 0 0 0 RG 10 5 m 20 30 l 22 5 l S" [("ExtGState", .dictionary [("A", .dictionary [("SA", .boolean true)])])]
  let great := "-2011.25 -8430 m -677.916667 2663.333333 655.416667 2834 1988.75 -7918 c"
  let pixel (own : Case) (x y : Int) : Option (List Rat) := do
    let sheet ← (sheet own true).toOption
    (sheet.pixelColor x y).toOption
  (counts adjusted).isSome && pixel adjusted 20 7 == some black && pixel adjusted 20 6 == some white
    && counts (small s!"0 g {great} f") == some (800, 792) && counts (small s!"{great} W n 0 g 0 0 40 40 re f") == some (800, 792)
    && counts (small (String.join (List.replicate 1100 "0 0 2 2 re f ")) (side := 4)) (side := 4) == some (4, 4)
    && counts (small "0 g 10.5 10.5 9 9 re f") == some (100, 81)

#guard pictures_are_their_sheets

/-- `y = 20 - (x - 20)² / 16`, for `x` from -2011.25 to 1988.75: its highest point is in the middle of a page. -/
def steep : String := "-2011.25 -257853.53515625 m -677.916667 80688.131510 655.416667 85896.464844 1988.75 -242228.535156 c"

/-- `y = 20 - 0.002048 (x - 20)²`. -/
def flat : String := "-2011.25 -8430 m -677.916667 2663.333333 655.416667 2834 1988.75 -7918 c"

/-- spec 070 FR12: a curve is as near to its lines when it is great, filled or drawn (10.7.2).

Below `steep`, a column that begins `k` beside the middle touches the pixels up to `20 - k² / 16`: 20, 20, 20, 20, 19, 19, 18, 17, 16, 15,
14, 13, 11, 10, 8, 6, 4 and 2 of them, and as many on the other side, which is 504. The middles that are below `20 - (k + 1 / 2)² / 16` are
20, 20, 20, 19, 19, 18, 17, 16, 15, 14, 13, 12, 10, 9, 7, 5, 3 and 1, which is 476 for both sides. With 1,024 lines the curve is up to 0.24
too low, and 4 of the middles are lost.

A line of the width 1 along `flat` reaches from 19.5 to 20.5 where the curve is highest: it touches two pixels, and has the middle of the
lower one. -/
def great_curves_are_where_they_are : Bool :=
  let line := small s!"0 G 1 w {flat} S"
  let column (asPixels : Bool) : Option (List (List Rat)) := do
    let sheet ← (sheet line asPixels).toOption
    [18, 19, 20, 21].mapM fun y => (sheet.pixelColor 20 y).toOption
  counts (small s!"0 g {steep} f") == some (504, 476) && counts (small s!"{steep} W n 0 g 0 0 40 40 re f") == some (504, 476)
    && column true == some [white, black, black, white] && column false == some [white, white, black, white]

#guard great_curves_are_where_they_are

/-- spec 070 FR16: the box around what a page paints reaches as far as that does (12.3.2.2): that of a thin line which is adjusted to one
pixel has this width (10.7.5), and a great curve reaches up to 20, less a 64th at most (10.7.2). -/
def contents_reach_as_far_as_they_are_painted : Bool :=
  let box (own : Case) : Option (Option Rectangle) := do
    let file ← (File.read own.bytes).toOption
    ((← (← file.pages.toOption).head?).contentBox? file reading).toOption
  let line (before : String) := box (small s!"{before} 0.1 w 5 20 m 30 20 l S"
    [("ExtGState", .dictionary [("A", .dictionary [("SA", .boolean true)])])])
  let isUpTo20 (own : Option (Option Rectangle)) : Bool := own.any (·.any fun r =>
    r.left == 0 && r.bottom == 0 && r.right == 40 && decide (20 - 1 / 64 ≤ r.top) && decide (r.top ≤ 20))
  line "" == some (some ⟨5, 1995 / 100, 30, 2005 / 100⟩) && line "/A gs" == some (some ⟨5, 195 / 10, 30, 205 / 10⟩)
    && isUpTo20 (box (small s!"0 g {flat} f")) && isUpTo20 (box (small s!"{flat} W n 0 g 0 0 40 40 re f"))
    -- Up to the 38 columns that `steep` is above 0 in, and a line of the width 1 along `flat`.
    && (box (small s!"0 g {steep} f")).any (·.any fun r => decide (20 - 1 / 64 ≤ r.top) && decide (r.top ≤ 20))
    && (box (small s!"0 G 1 w {flat} S")).any (·.any fun r => decide (205 / 10 - 1 / 64 ≤ r.top) && decide (r.top ≤ 206 / 10))

#guard contents_reach_as_far_as_they_are_painted

/-- spec 070 FR15: the page has one budget, for a picture as for its sheet: five shapes whose pattern has a cell of 600 operators are over a
limit of 2,000, and one is not. -/
def patterns_share_a_budget : Bool :=
  let cell := String.join (List.replicate 300 "0 0 1 1 re f ")
  let own (times : Nat) := small ("/Pattern cs /P scn " ++ String.join (List.replicate times "0 0 9 9 re f "))
    [("Pattern", .dictionary [("P", .reference 5 0)])]
    [.stream [("PatternType", .integer 1), ("PaintType", .integer 1), ("TilingType", .integer 1), ("BBox", integers [0, 0, 5, 5]),
      ("XStep", .integer 5), ("YStep", .integer 5), ("Resources", .dictionary [])] cell.toUTF8]
  let reading := { reading with limits := { reading.limits with operators := 2000 } }
  let isLimit : Except Stop Page.Sheet → Bool | .error (.limit "operators on a page") => true | _ => false
  isLimit (sheet (own 5) true reading) && (sheet (own 1) true reading).toOption.isSome

#guard patterns_share_a_budget

/-- spec 070 FR10: a glyph that the program of its font has and nobody can read stops the page by its name, and it is not left out. Text
that is neither painted nor a part of the clip needs none (table 104). -/
def unread_glyphs_stop_the_page : Bool :=
  let font : Object := .dictionary [("Type", name "Font"), ("Subtype", name "Type1"), ("BaseFont", name "F"),
    ("Encoding", .dictionary [("Differences", .array [.integer 97, name "a", name "b"])]), ("FirstChar", .integer 97),
    ("Widths", integers [1000, 500])]
  let own (text : String) := small s!"BT /F 10 Tf ({text}) Tj ET" [("Font", .dictionary [("F", .reference 5 0)])] [font]
  let stop : Stop := .limit "operators of a glyph"
  let program : Program := { squares with outline? := fun glyph => if glyph = 2 then .error stop else squares.outline? glyph }
  let reading := { reading with program := fun _ => .ok program }
  let stopOf : Except Stop Page.Sheet → Option Stop | .error stop => some stop | .ok _ => none
  let hidden := small "BT 3 Tr /F 10 Tf (ab) Tj ET" [("Font", .dictionary [("F", .reference 5 0)])] [font]
  let clipped := small "BT 7 Tr /F 10 Tf (ab) Tj ET" [("Font", .dictionary [("F", .reference 5 0)])] [font]
  stopOf (sheet (own "a") true reading) == none && stopOf (sheet (own "ab") true reading) == some stop
    && stopOf (sheet hidden true reading) == none && stopOf (sheet clipped true reading) == some stop

#guard unread_glyphs_stop_the_page

end Pdf.PictureTest
