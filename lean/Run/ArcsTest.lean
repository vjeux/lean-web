import Run.DrawingTest

/-!
# Arcs and angles, run

Which points are inside of a path with an arc, the colors of a conic gradient, and the matrices that turn a vector: what takes an angle from two coordinates, or goes from an angle to a point.
The answers are those that Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 gave alike on Dec 31 2026
(`tests/profiles/canvas/arcs`).

The host of these runs answers for the functions of real numbers (`Web.RealsRun`); no point of a case is as near to an edge as its fractions are to the numbers.
-/

namespace Run.ArcsTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-! ## The cases -/

def number (e : Expr) : Expr := .prim .toNumber [e]
def call (method : Name) (args : List Expr) : Step := .perform 0x20 (.call method (x n%"context" :: args.map number))
def moveTo (a b : Int) : Step := call n%"CanvasPath.moveTo" [int a, int b]
def lineTo (a b : Int) : Step := call n%"CanvasPath.lineTo" [int a, int b]
def arcTo (args : List Int) : Step := call n%"CanvasPath.arcTo" (args.map int)
/-- `arc` with angles in quarters of a radian. -/
def arc (cx cy radius from_ to : Int) (back : Expr := no) : Step :=
  .perform 0x20 (.call n%"CanvasPath.arc" ([x n%"context", number (int cx), number (int cy), number (int radius), number (frac from_ 4), number (frac to 4), back]))

/-- `Row ( j )`: which of the eight points (i + 3 / 4, j / 2 + 1 / 4) are inside of the path that these steps make. -/
def inside (id : Name) (steps : List Step) : Alg := alg id [n%"j"] <|
  .let_ 1 n%"context" (.call n%"NewContext" [int 8, int 8, yes]) :: steps ++ [
  .let_ 0x91 n%"row" (.list []),
  .forEach 0x92 n%"i" (.list ((List.range 8).map fun i => int (.ofNat i))) [
    .act 0x9201 .append [.call n%"IsPointInPathSteps" [x n%"context", .lit .null, number (.prim .add [x n%"i", frac 3 4]),
      number (.prim .add [.prim .div [x n%"j", int 2], frac 1 4]), DrawingTest.text u%"nonzero"], x n%"row"]],
  .return_ 0x93 (x n%"row")]

/-- The paths, and for three rows of each the eight points as the digits of a number, the leftmost first. The page has more points and rows, which would take minutes here. -/
def paths : List (Alg × List (Nat × Nat)) := [
  (inside n%"right, then down" [moveTo 0 0, arcTo [8, 0, 8, 8, 6], lineTo 8 8],
    [(0, 0b11100000), (3, 0b01111100), (9, 0b00001111)]),
  (inside n%"right, then up" [moveTo 0 8, arcTo [8, 8, 8, 0, 6], lineTo 8 0],
    [(6, 0b00001111), (10, 0b00111110), (15, 0b11100000)]),
  (inside n%"a sharp corner" [moveTo 0 1, arcTo [8, 1, 0, 7, 2], lineTo 0 7],
    [(2, 0b11100000), (7, 0b11110000), (9, 0b11100000)]),
  (inside n%"a wide corner" [moveTo 0 0, arcTo [4, 0, 8, 3, 6], lineTo 8 8],
    [(0, 0b11100000), (6, 0b00011100), (10, 0b00000110)]),
  (inside n%"a small angle" [moveTo 1 1, arc 1 1 7 1 3],
    [(4, 0b00111100), (6, 0b00011110), (10, 0b00000100)]),
  (inside n%"the long way" [moveTo 4 4, arc 4 4 4 1 3 yes],
    [(1, 0b01111100), (8, 0b11110111), (13, 0b01111110)]),
  (inside n%"a part of an ellipse, turned" [.perform 0x20 (.call n%"CanvasPath.ellipse" ([x n%"context"] ++ [int 4, int 4, int 4, int 2, frac 1 2, int 0, int 2].map number ++ [no]))],
    [(10, 0b00110000), (11, 0b00011100), (12, 0b00001110)])]

/-- `Cone ( angle )`: the reds of the sixteen pixels around the middle of a gradient from black to white that starts at an angle in quarters of a radian. -/
def cone : Alg := alg n%"Cone" [n%"angle"] [
  .let_ 1 n%"context" (.call n%"NewContext" [int 4, int 4, yes]),
  .let_ 2 n%"gradient" (.record n%"Record" [n%"kind", n%"center", n%"start angle", n%"stops"]
    [.lit (.enum n%"conic"), .list [int 2, int 2], .prim .div [x n%"angle", int 4], .list []]),
  .perform 3 (.call n%"PlaceANewStop" [x n%"gradient", int 0, rgb 0 0 0]),
  .perform 4 (.call n%"PlaceANewStop" [x n%"gradient", int 1, white]),
  .let_ 5 n%"reds" (.list []),
  .forEach 6 n%"place" (.list ((List.range 16).map fun i => .list [int (.ofNat (i % 4)), int (.ofNat (i / 4))])) [
    .let_ 0x0601 n%"color" (.call n%"TheColorThatAGradientPaints" [.call n%"TheColorOfAGradientOnTheBitmap" [x n%"context", x n%"gradient",
      .prim .add [item (x n%"place") 0, frac 1 2], .prim .add [item (x n%"place") 1, frac 1 2]]]),
    .act 0x0602 .append [.prim .floor [.prim .add [.prim .mul [int 255, item (x n%"color") 0], frac 1 2]], x n%"reds"]],
  .return_ 7 (x n%"reds")]
where item (e : Expr) (i : Int) : Expr := .index e (int i)

/-- `Turned by ( x, y )`: the first two columns of the matrix that `rotateFromVectorSelf` makes of the identity, in millionths. -/
def turnedBy : Alg := alg n%"TurnedBy" [n%"x", n%"y"] [
  .let_ 1 n%"matrix" (.call n%"The4x4IdentityMatrix" []),
  .set 2 (.field (x n%"matrix") n%"is 2D") yes,
  .perform 3 (.call n%"DOMMatrix.rotateFromVectorSelf" [x n%"matrix", number (x n%"x"), number (x n%"y")]),
  .return_ 4 (.list ([n%"m11 element", n%"m12 element", n%"m21 element", n%"m22 element"].map fun part => millionths (.field (x n%"matrix") part)))]
where millionths (e : Expr) : Expr := .prim .floor [.prim .add [.prim .mul [int 1000000, e], frac 1 2]]

/-- The same for the matrix that SVG 1.1's `rotateFromVector` multiplies by. -/
def turnedByAnSVGMatrix : Alg := alg n%"TurnedByAnSVGMatrix" [n%"x", n%"y"] [
  .let_ 1 n%"matrix" (.call n%"InThePlane" [.call n%"TheMatrixOfAPrimitive" [.lit (.enum n%"rotate"), .list [.prim .div [.prim .mul [.call n%"TheAngleOfAVector" [x n%"x", x n%"y"], int 180], .call n%"Pi" []]]]]),
  .return_ 2 (.list ([n%"a", n%"b", n%"c", n%"d"].map fun part => turnedBy.millionths (.field (x n%"matrix") part)))]

/-- An angle with the two coordinates exchanged, as `arcTo` and `rotateFromVector` once took it. -/
def exchanged : Alg := alg n%"TheAngleOfTheVector" [n%"x", n%"y"] [.return_ 1 (.call n%"TheAngleFromTheAxisOfY" [x n%"x", x n%"y"])]

/-! ## The program and what it gives -/

/-- The algorithms of the cases. -/
def own : List Alg := [cone, turnedBy, turnedByAnSVGMatrix] ++ paths.map (·.1)

def program (_ : Unit) : Machine.Program := programWith own

/-- The steps of SVG 2 for an angle under another name, and an angle that calls them with its coordinates exchanged. -/
def wrongProgram (_ : Unit) : Machine.Program :=
  match Web.Gen.Svg2.R20261006.program.algs.find? n%"TheAngleOfTheVector" with
  | some right => programWith ({ right with id := n%"TheAngleFromTheAxisOfY", params := right.params.reverse, quantities := true } :: exchanged :: own)
  | none => program ()

/-- The rows of a path that are something else, each with what it gives. -/
def otherRows (program : Machine.Program) (path : Alg × List (Nat × Nat)) : List (Nat × V) :=
  path.2.filterMap fun (j, bits) =>
    match gives program path.1.id [.n j] with
    | .xs row => match row.length == 8 && (List.range 8).all fun i => same (row.getD i .other) (.b (bits.testBit (7 - i))) with
      | true => none
      | false => some (j, .xs row)
    | v => some (j, v)

/-- Whether numbers are no further than one from others. -/
def areNear : List V → List Int → Bool
  | [], [] => true
  | .n a :: more, b :: others => (a - b).natAbs ≤ 1 && areNear more others
  | _, _ => false

def arcsAreThoseOfTheBrowsers (program : Machine.Program) (paths : List (Alg × List (Nat × Nat))) : Bool :=
  paths.all fun path => (otherRows program path).isEmpty

/-- spec 065 FR11 (HTML §4.12.5.1.6): the arcs of `arcTo`, of `arc` and of a turned `ellipse` have the points inside that three browsers have there. -/
def arcs_are_those_of_the_browsers (_ : Unit) : Bool := paths.length == 7 && arcsAreThoseOfTheBrowsers (program ()) paths

/-- spec 065 FR11 (HTML §4.12.5.1.10): a conic gradient goes clockwise from its start angle, which is on the right for 0. -/
def cones_are_those_of_the_browsers (_ : Unit) : Bool :=
  let program := program ()
  [(0, [159, 178, 204, 224, 141, 159, 223, 242, 114, 96, 31, 13, 96, 77, 51, 32]), (4, [118, 138, 163, 183, 100, 119, 183, 201, 73, 55, 246, 228, 55, 36, 10, 246])].all
    fun (angle, reds) => match gives program n%"Cone" [.n angle] with
      | .xs own => areNear own reds
      | _ => false

/-- The vectors, and the cosine and the sine of the angle that each has in tenths. -/
def vectors : List (Int × Int × Int × Int) := [(3, 4, 6, 8), (4, 3, 8, 6), (-3, 4, -6, 8), (3, -4, 6, -8), (-4, -3, -8, -6)]

def turned (program : Machine.Program) (id : Name) (vectors : List (Int × Int × Int × Int)) : Bool :=
  vectors.all fun (a, b, cos, sin) => match gives program id [.n a, .n b] with
    | .xs own => areNear own [100000 * cos, 100000 * sin, -100000 * sin, 100000 * cos]
    | _ => false

/-- spec 065 FR12 (Geometry Interfaces 1 §5.4, SVG 1.1 §7.15.3): `rotateFromVector` turns the x-axis to the vector, in `DOMMatrix` and in `SVGMatrix`. -/
def vectors_turn_the_axis_to_themselves (_ : Unit) : Bool :=
  let program := program ()
  turned program n%"TurnedBy" (vectors ++ [(0, 5, 0, 10), (5, 0, 10, 0)]) && turned program n%"TurnedByAnSVGMatrix" vectors

/-- spec 065 FR11, spec 005 FR13: with the coordinates of the angle exchanged, as `arcTo` and `rotateFromVector` of `DOMMatrix` once had them, each of these is wrong. An arc around a right corner
is the same then, for it is its own mirror image, and so the cases have others. -/
def exchanged_coordinates_are_noticed (_ : Unit) : Bool :=
  let wrongProgram := wrongProgram ()
  let rows (i : Nat) := (paths.getD i default).map id (·.take 1)
  !arcsAreThoseOfTheBrowsers wrongProgram [rows 1] && arcsAreThoseOfTheBrowsers wrongProgram [rows 0] &&
    !turned wrongProgram n%"TurnedBy" [(3, 4, 6, 8)] &&
    (match gives wrongProgram n%"Cone" [0] with | .xs own => !areNear own [159, 178, 204, 224, 141, 159, 223, 242, 114, 96, 31, 13, 96, 77, 51, 32] | _ => false)

/-- `Scaled ( )`: the elements that SVG's steps give for the function `scaleX(2)` of CSS. -/
def scaled : Alg := alg n%"Scaled" [] [
  .return_ 1 (.call n%"TheElementsOfATransformFunction" [.record n%"transform function" [n%"name", n%"arguments"] [.lit (.enum n%"scalex"), .list [int 2]]])]

/-- spec 023 FR10 (CSS Transforms 1 §9): `scaleX(2)` scales. It was a rotation by two degrees once. -/
def a_scale_is_no_rotation (_ : Unit) : Bool :=
  match gives (programWith [scaled]) n%"Scaled" [] with
    | .xs own => same (.xs own) (.xs ([2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1].map fun n => .n n))
    | _ => false

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) :=
  [("arcs_are_those_of_the_browsers", arcs_are_those_of_the_browsers), ("cones_are_those_of_the_browsers", cones_are_those_of_the_browsers),
    ("vectors_turn_the_axis_to_themselves", vectors_turn_the_axis_to_themselves), ("exchanged_coordinates_are_noticed", exchanged_coordinates_are_noticed),
    ("a_scale_is_no_rotation", a_scale_is_no_rotation)]

end Run.ArcsTest
