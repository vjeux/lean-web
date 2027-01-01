import Run.DrawingTest

/-!
# The numbers of a text on a canvas, from an inline box whose lines all differ

`tests/operations/text.js` asks the browsers in Ahem, whose em box ends where its ascent and its descent do and where its ideographic baseline is, so those cases can't tell a step that takes the wrong one. Here
`measureText` (HTML §4.12.5.1.12) runs with an inline box in which no two lines are the same and whose left edge isn't 0, and its twelve numbers are compared with what the text says of each, for every alignment,
baseline and direction.
-/

namespace Run.CanvasTextTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-- The edges and lines of the box, downwards from the line's own origin, and its only glyph, a rectangle. -/
def left : Int := 2
def width : Int := 10
def ascent : Int := -3
def descent : Int := 16
def over : Int := 1
def hanging : Int := 4
def alphabetic : Int := 9
def ideographic : Int := 11
def under : Int := 13
def glyph : Int × Int × Int × Int := (3, 2, 8, 10)

/-- `TheInlineBoxOf`, which CSS makes: this one. -/
def box : Alg := DrawingTest.alg n%"TheInlineBoxOf" [n%"text", n%"language", n%"direction", n%"font", n%"target"] [
  .let_ 1 n%"path" (.call n%"NewPath" []),
  .perform 2 (.call n%"AddASubpathOfLines" [x n%"path", .list [.list [int glyph.1, int glyph.2.1], .list [int glyph.2.2.1, int glyph.2.1], .list [int glyph.2.2.1, int glyph.2.2.2], .list [int glyph.1, int glyph.2.2.2]], yes]),
  .let_ 3 n%"glyph" (.record n%"glyph shape" [n%"path", n%"origin", n%"narrowing"] [x n%"path", .list [int left, int alphabetic], int 1]),
  .let_ 4 n%"baselines" (.call n%"MapOf" ([(u%"em-over", over), (u%"hanging", hanging), (u%"alphabetic", alphabetic), (u%"ideographic-under", ideographic), (u%"em-under", under)].map fun (name, y) => .list [text name, int y])),
  .return_ 5 (.record n%"inline box" [n%"left", n%"width", n%"ascent", n%"descent", n%"baselines", n%"glyphs"] [int left, int width, int ascent, int descent, x n%"baselines", .list [x n%"glyph"]])]

def numbers : List Name := [n%"width", n%"actualBoundingBoxLeft", n%"actualBoundingBoxRight", n%"fontBoundingBoxAscent", n%"fontBoundingBoxDescent", n%"actualBoundingBoxAscent", n%"actualBoundingBoxDescent",
  n%"emHeightAscent", n%"emHeightDescent", n%"hangingBaseline", n%"alphabeticBaseline", n%"ideographicBaseline"]

/-- What Web IDL makes of an interface here: a Record with its fields. -/
def newObject : Alg := DrawingTest.alg n%"NewObject" [n%"interface", n%"realm"] [.return_ 1 (.record n%"Record" numbers (numbers.map fun _ => int 0))]
def theInterface : Alg := DrawingTest.alg n%"TheInterface" [n%"name"] [.return_ 1 (x n%"name")]

/-- `Measured ( align, baseline, direction )`: the twelve numbers, in the order of the interface but for the last two pairs. -/
def measured : Alg := DrawingTest.alg n%"Measured" [n%"align", n%"baseline", n%"direction"] [
  .let_ 1 n%"target" (.record n%"Record" [n%"Realm", n%"font", n%"language", n%"textAlign", n%"textBaseline", n%"direction"] [.lit .null, text u%"5px x", text u%"en", x n%"align", x n%"baseline", x n%"direction"]),
  .let_ 2 n%"metrics" (.field (.call n%"CanvasText.measureText" [x n%"target", text u%"x"]) n%"Value"),
  .return_ 3 (.list (numbers.map fun name => .field (x n%"metrics") name))]

/-- What §4.12.5.1.12 says of each, by the point that §4.12.5.1.5 aligns. -/
def expected (align baseline direction : String) : List Int :=
  let isLeft := align == "left" || align == (if direction == "ltr" then "start" else "end")
  let x := if align == "center" then left + width / 2 else if isLeft then left else left + width
  let y := match baseline with
    | "top" => over | "hanging" => hanging | "middle" => (over + under) / 2 | "alphabetic" => alphabetic | "ideographic" => ideographic | _ => under
  let (a, b, c, d) := glyph
  [width, x - a, c - x, y - ascent, descent - y, y - b, d - y, y - over, under - y, y - hanging, y - alphabetic, y - ideographic]

/-- With what the text asks of ECMA-262 for the characters of a String. -/
def program (more : List Alg) : Machine.Program :=
  programWith (measured :: box :: newObject :: theInterface :: more ++ [n%"StringToCodePoints", n%"CodePointAt", n%"CodePointsToString", n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint"].filterMap Ecma.Gen.Es2026.program.algs.find?)

def cases : List (String × String × String) :=
  ["left", "right", "center", "start", "end"].flatMap fun align => ["top", "hanging", "middle", "alphabetic", "ideographic", "bottom"].flatMap fun baseline => ["ltr", "rtl"].map fun direction => (align, baseline, direction)

/-- How many of the 60 cases have another number than the text says; none if one of them gives no twelve numbers. -/
def wrongOnes (more : List Alg) : Option Nat :=
  let program := program more
  cases.foldlM (init := 0) fun count (align, baseline, direction) => do
    let .xs all := gives program n%"Measured" [.s (.ofString align), .s (.ofString baseline), .s (.ofString direction)] | none
    let all ← all.mapM fun | .n i => some i | _ => none
    return if all == expected align baseline direction then count else count + 1

/-- spec 023 FR4 (HTML §4.12.5.1.5, §4.12.5.1.12): every number of `TextMetrics` is from the line and the edge that the text names. -/
def metrics_are_from_the_lines_of_the_text (_ : Unit) : Bool := cases.length == 60 && wrongOnes [] == some 0

set_option exponentiation.threshold 1024 in
/-- spec 023 FR4, spec 005 FR13: a top that is the font's ascent, a bottom that is its ideographic baseline and a left edge that is always 0 are noticed, none of which a text in Ahem shows. -/
def wrong_lines_are_noticed (_ : Unit) : Bool :=
  let top := DrawingTest.alg n%"TheTopOfTheEmBoxOf" [n%"inlineBox"] [.return_ 1 (.field (x n%"inlineBox") n%"ascent")]
  let bottom := DrawingTest.alg n%"TheBottomOfTheEmBoxOf" [n%"inlineBox"] [.return_ 1 (.call n%"TheBaselineOf" [x n%"inlineBox", text u%"ideographic-under"])]
  let edge := DrawingTest.alg n%"TheLeftEdgeOf" [n%"inlineBox"] [.return_ 1 (int 0)]
  [top, bottom, edge].all fun wrong => (wrongOnes [wrong]).any (0 < ·)

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) := [("metrics_are_from_the_lines_of_the_text", metrics_are_from_the_lines_of_the_text), ("wrong_lines_are_noticed", wrong_lines_are_noticed)]

end Run.CanvasTextTest
