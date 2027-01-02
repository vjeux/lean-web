import Run.ArcsTest
import Web.Gen.Css2.R20110607.Clauses.Stops
import Web.Gen.CssMasking.R20210805.Clauses.Masking

/-!
# The matrices of transforms, run

What CSS Transforms 1 and 2 give for each function of a transform, beside the matrices that the two texts print (Level 1 §14, Level 2 §16), and that the matrix of another function is noticed.

The host of these runs answers for the functions of real numbers (`Web.RealsRun`).
-/

namespace Run.TransformsTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-- `Matrix ( name, numbers )`: the sixteen elements of the function with these numbers, in the order of `matrix3d()` and in thousandths. -/
def matrix : Alg := alg n%"Matrix" [n%"name", n%"numbers"] [
  .let_ 1 n%"function" (.record n%"transform function" [n%"name", n%"arguments"] [x n%"name", x n%"numbers"]),
  .let_ 2 n%"elements" (.call n%"TheElementsInColumnMajorOrder" [.call n%"TheMatrixOfATransformFunction" [x n%"function", .lit .null, .lit .null, .lit .null]]),
  .let_ 3 n%"out" (.list []),
  .forEach 4 n%"element" (x n%"elements") [.act 0x0401 .append [.prim .floor [.prim .add [.prim .mul [int 1000, x n%"element"], frac 1 2]], x n%"out"]],
  .return_ 5 (x n%"out")]

/-- A matrix by its four columns, whose elements are whole numbers. -/
def whole (columns : List (List Int)) : List Int := columns.flatten.map (1000 * ·)
def translation (tx ty tz : Int) : List Int := whole [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [tx, ty, tz, 1]]
def scaling (sx sy sz : Int) : List Int := whole [[sx, 0, 0, 0], [0, sy, 0, 0], [0, 0, sz, 0], [0, 0, 0, 1]]
/-- A matrix of the plane by its six parameters. -/
def plane (a b c d e f : Int) : List Int := whole [[a, b, 0, 0], [c, d, 0, 0], [0, 0, 1, 0], [e, f, 0, 1]]

/-- Each function with each number of its arguments: angles of 90 and 45 degrees have whole matrices. -/
def rows : List (Name × List V × List Int) := [
  (n%"matrix", [1, 2, 3, 4, 5, 6], plane 1 2 3 4 5 6), (n%"matrix3d", (List.range 16).map fun i => .n (.ofNat (i + 1)), whole [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]]),
  (n%"translate", [3], translation 3 0 0), (n%"translate", [3, 2], translation 3 2 0), (n%"translatex", [3], translation 3 0 0), (n%"translatey", [2], translation 0 2 0),
  (n%"translatez", [4], translation 0 0 4), (n%"translate3d", [3, 2, 4], translation 3 2 4),
  (n%"scale", [2], scaling 2 2 1), (n%"scale", [2, 3], scaling 2 3 1), (n%"scalex", [2], scaling 2 1 1), (n%"scaley", [3], scaling 1 3 1), (n%"scalez", [4], scaling 1 1 4), (n%"scale3d", [2, 3, 4], scaling 2 3 4),
  (n%"rotate", [90], plane 0 1 (-1) 0 0 0), (n%"rotatez", [90], plane 0 1 (-1) 0 0 0), (n%"rotate3d", [0, 0, 5, 90], plane 0 1 (-1) 0 0 0), (n%"rotate3d", [0, 0, 0, 90], plane 1 0 0 1 0 0),
  (n%"rotatex", [90], whole [[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0], [0, 0, 0, 1]]), (n%"rotatey", [90], whole [[0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]),
  (n%"rotate", [90, 1, 2], plane 0 1 (-1) 0 3 1),
  (n%"skew", [45], plane 1 0 1 1 0 0), (n%"skew", [0, 45], plane 1 1 0 1 0 0), (n%"skew", [45, 45], plane 1 1 1 1 0 0), (n%"skewx", [45], plane 1 0 1 1 0 0), (n%"skewy", [45], plane 1 1 0 1 0 0),
  (n%"perspective", [.e n%"none"], plane 1 0 0 1 0 0), (n%"perspective", [4], (plane 1 0 0 1 0 0).set 11 (-250)), (n%"perspective", [0], (plane 1 0 0 1 0 0).set 11 (-1000))]

/-- The functions whose matrix is another one than in the row. -/
def others (program : Machine.Program) : List Name :=
  (rows.filter fun (name, numbers, elements) => match gives program n%"Matrix" [.e name, .xs numbers] with
    | .xs own => !ArcsTest.areNear own elements
    | _ => true).map (·.1)

/-- spec 023 FR10 (CSS Transforms 1 §9, §14; CSS Transforms 2 §12, §16): each function of a transform has the matrix that the texts print for it. -/
def functions_have_the_matrices_of_the_texts (_ : Unit) : Bool := rows.length == 29 && (others (programWith [matrix])).isEmpty

/-- spec 023 FR10, spec 005 FR13: with the steps of `skewY` under the name of those for `skewX`, the functions that call them are wrong and no other one is. -/
def another_matrix_is_noticed (_ : Unit) : Bool :=
  match Web.Gen.CssTransforms.R20190214.program.algs.find? n%"The2DSkewYMatrix" with
  | some other => others (programWith [matrix, { other with id := n%"The2DSkewXMatrix" }]) == [n%"skewx"]
  | none => false

/-- `OfACalculation ( whole )`: `calc(25% + 3px)`, and `max(25%, 3px)` behind it, as an argument of a function whose percentages refer to `whole`. -/
def calculated : Alg := alg n%"OfACalculation" [n%"whole"] [
  .let_ 1 n%"parts" (.list [.call n%"ANumericValue" [.prim .toNumber [int 25], DrawingTest.text u%"%"], .call n%"ANumericValue" [.prim .toNumber [int 3], DrawingTest.text u%"px"]]),
  .let_ 2 n%"out" (.list []),
  .forEach 3 n%"name" (.list [DrawingTest.text u%"sum", DrawingTest.text u%"max"]) [
    .let_ 0x0301 n%"function" (.record n%"math function" [n%"tree", n%"type", n%"range"] [.call n%"AnOperatorNode" [x n%"name", x n%"parts"], DrawingTest.text u%"<length-percentage>", .lit .null]),
    .act 0x0302 .append [.call n%"TheNumberOfAnArgument" [x n%"function", x n%"whole", .lit .null], x n%"out"]],
  .return_ 4 (x n%"out")]

/-- What the steps of a calculation call of ES2026, which draw nothing and so aren't in `programWith`. -/
def ofStrings : List Alg := [n%"StringToCodePoints", n%"CodePointAt", n%"UTF16SurrogatePairToCodePoint", n%"CodePointsToString", n%"UTF16EncodeCodePoint"].filterMap Ecma.Gen.Es2026.program.algs.find?

/-- spec 023 FR10 (CSS Transforms 1 §9; CSS Values 4 §10.11): a percentage inside of a math function is one of the reference box, 2 and 5 of 8 and 20. -/
def a_percentage_in_a_calculation_is_one_of_the_box (_ : Unit) : Bool :=
  let program := programWith (calculated :: ofStrings)
  same (gives program n%"OfACalculation" [8]) (.xs [5, 3]) && same (gives program n%"OfACalculation" [20]) (.xs [8, 5])

/-- `TheNumberOfAnArgument` with the size of the box as the numeric value of a calculation, and not as the length that CSS Values 4 is given here; all else is the text's. -/
def withANumericValue : List Alg := match Web.Gen.CssTransforms.R20190214.program.algs.find? n%"TheNumberOfAnArgument" with
  | none => []
  | some own => [{ own with id := n%"OfTheText" }, alg n%"TheNumberOfAnArgument" [n%"value", n%"whole", n%"element"] [
    .let_ 1 n%"size" (.call n%"ANumericValue" [.prim .toNumber [x n%"whole"], DrawingTest.text u%"px"]),
    .if_ 2 (.isA (x n%"value") (.record n%"math function")) [.return_ 0x0200 (.call n%"OfTheText" [.call n%"TheComputedValueOfAMathFunction" [x n%"value", x n%"element", .lit .null, x n%"size"], x n%"whole", x n%"element"])] [],
    .return_ 3 (.call n%"OfTheText" [x n%"value", x n%"whole", x n%"element"])]]

/-- spec 023 FR10, spec 005 FR13: with that, none of the two has an answer. -/
def another_size_of_the_box_is_noticed (_ : Unit) : Bool :=
  match gives (programWith (calculated :: withANumericValue ++ ofStrings)) n%"OfACalculation" [8] with | .stops _ => true | _ => false

/-- `ThereAndBack ( numbers, inSpace )`: a matrix that was taken apart and put together again, in the plane (CSS Transforms 1 §13.2) or in space (CSS Transforms 2 §13.1): its elements in thousandths. -/
def thereAndBack : Alg := alg n%"ThereAndBack" [n%"numbers", n%"inSpace"] [
  .let_ 1 n%"matrix" (.call n%"AbstractMatrix" [x n%"numbers"]),
  .if_ 2 (.is (x n%"inSpace") (.lit (.bool true)))
    [.set 0x0200 (x n%"matrix") (.call n%"TheRecomposed3DMatrix" [.call n%"TheDecomposed3DMatrix" [x n%"matrix"]])]
    [.set 0x0201 (x n%"matrix") (.call n%"TheRecomposed2DMatrix" [.call n%"TheDecomposed2DMatrix" [x n%"matrix"]])],
  .let_ 3 n%"out" (.list []),
  .forEach 4 n%"element" (.call n%"TheElementsInColumnMajorOrder" [x n%"matrix"]) [.act 0x0401 .append [.prim .floor [.prim .add [.prim .mul [int 1000, x n%"element"], frac 1 2]], x n%"out"]],
  .return_ 5 (x n%"out")]

/-- Matrices with an inverse: each kind that decomposing tells apart. A rotation, a shear, one that mirrors, and a translation behind each; in space about every axis, and with a perspective. -/
def parted : List (Bool × List Int) := [
  (false, [1, 2, 0, 0, 3, 4, 0, 0, 0, 0, 1, 0, 5, 6, 0, 1]), (false, [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 1]), (false, [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1]),
  (false, [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 3, 0, 0, 1]), (false, [3, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 1]),
  (true, [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 3, 4, 5, 1]), (true, [1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1]), (true, [0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 3, 4, 1]),
  (true, [2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 3, 0, 2, 3, 4, 1]), (true, [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]), (true, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1])]

/-- Those that come back as another one, by their places. -/
def changed (program : Machine.Program) : List Nat :=
  (parted.zipIdx.filter fun ((inSpace, numbers), _) => match gives program n%"ThereAndBack" [.xs (numbers.map .n), .b inSpace] with
    | .xs own => !ArcsTest.areNear own (whole [numbers])
    | _ => true).map (·.2)

/-- spec 023 FR10 (CSS Transforms 1 §13.2, CSS Transforms 2 §13.1; CSS Values 4 §3, “_p_ = 0 produces _VA_”): what is taken apart and put together again is the same matrix. -/
def matrices_come_back_from_their_parts (_ : Unit) : Bool := parted.length == 11 && (changed (programWith [thereAndBack])).isEmpty

/-- An operation of a text under the name `OfTheText`, and in its place the same with other arguments. -/
def withOthers (program : Notation.Program) (name : Name) (names : List Name) (handed : List Expr) : List Alg := match program.algs.find? name with
  | none => []
  | some own => [{ own with id := n%"OfTheText", quantities := true }, alg name names [.return_ 1 (.call n%"OfTheText" handed)]]

/-- spec 023 FR10, spec 005 FR13: as the pseudo code of the two texts has it, other matrices come back: in the plane with the rotation on the other side, each that is turned and isn't only turned; and in space with the
quaternion's rotation the other way around, each that is turned. -/
def another_way_back_is_noticed (_ : Unit) : Bool :=
  let sides := withOthers Web.Gen.Geometry.R20251204.program n%"TheProductOf" [n%"A", n%"B"] [x n%"B", x n%"A"]
  let component (i : Nat) (sign : Int) : Expr := .prim .mul [int sign, .call n%"ItemAt" [x n%"quaternion", .lit (.math i 1)]]
  let turned := withOthers Web.Gen.CssTransforms2.R20211109.program n%"TheRotationMatrixOfAQuaternion" [n%"quaternion"] [.list [component 0 (-1), component 1 (-1), component 2 (-1), component 3 1]]
  (changed (programWith (thereAndBack :: sides))).filter (· < 5) == [0, 1] && changed (programWith (thereAndBack :: turned)) == [5, 6, 7]

/-- The steps of a text with a table of computed values under `TheComputedValueOf`, in which an element is a Record of its own properties; every other property has the value that isn't of a group. -/
def withStyles : List Alg := [Web.Gen.CssMasking.R20210805.«TheListOfAProperty»,
  alg n%"TheComputedValueOf" [n%"element", n%"name"] [
    .if_ 1 (.hasField (x n%"element") n%"own") [.forEach 0x0100 n%"one" (.field (x n%"element") n%"own") [.if_ 0x010001 (.is (.index (x n%"one") (int 0)) (x n%"name")) [.return_ 0x01000100 (.index (x n%"one") (int 1))] []]] [],
    .if_ 2 (.is (x n%"name") (DrawingTest.text u%"opacity")) [.return_ 0x0200 (int 1)] [],
    .if_ 3 (.is (x n%"name") (DrawingTest.text u%"clip-path")) [.return_ 0x0300 (.list [.lit (.enum n%"none")])] [],
    .if_ 4 (.or [.is (x n%"name") (DrawingTest.text u%"overflow-x"), .is (x n%"name") (DrawingTest.text u%"overflow-y")]) [.return_ 0x0400 (.lit (.enum n%"visible"))] [],
    .if_ 5 (.or [.is (x n%"name") (DrawingTest.text u%"clip"), .is (x n%"name") (DrawingTest.text u%"isolation")]) [.return_ 0x0500 (.lit (.enum n%"auto"))] [],
    .if_ 6 (.is (x n%"name") (DrawingTest.text u%"mix-blend-mode")) [.return_ 0x0600 (.lit (.enum n%"normal"))] [],
    .return_ 7 (.lit (.enum n%"none"))]]

/-- An element that has only these values. -/
def styled (own : List (String × V)) : V := .r n%"Record" [(n%"own", .xs (own.map fun (name, value) => .xs [.s (.ofString name), value]))]

/-- Whether an element with each of these values has to be drawn into one plane (CSS Transforms 2 §7.1): `clip-path` and `mask-image` are Lists, as their grammars give them, and the others single values. -/
def planes : List (List (String × V) × Bool) := [
  ([], false), ([("clip-path", .xs [.e n%"none"])], false), ([("clip-path", .xs [.r n%"url value" [(n%"url function", .s u%"#a")]])], true), ([("filter", .xs [.r n%"url value" [(n%"url function", .s u%"#a")]])], true),
  ([("opacity", .n 0)], true), ([("overflow-x", .e n%"hidden")], true), ([("overflow-y", .e n%"clip")], false), ([("isolation", .e n%"isolate")], true), ([("mix-blend-mode", .e n%"multiply")], true),
  ([("mask-image", .xs [.e n%"none", .r n%"url value" [(n%"url function", .s u%"#a")]])], true), ([("contain", .xs [.e n%"paint"])], true), ([("contain", .xs [.e n%"none"])], false)]

def flat (program : Machine.Program) : List Bool := planes.map fun (own, isFlat) => same (gives program n%"HasAGroupingPropertyValue" [styled own]) (.b isFlat)

/-- spec 023 FR10 (CSS Transforms 2 §7.1): what of a style makes `preserve-3d` flat is asked of the values as the grammars of their properties give them, one in a List as one that stands alone. -/
def values_in_a_list_are_looked_into (_ : Unit) : Bool := (flat (programWith withStyles)).all id

/-- spec 023 FR10, spec 005 FR13: where `TheSingleValueOf` leaves the List as it is, as these steps did before, a `clip-path` of `none` makes an element flat, and so each that shouldn't be. -/
def a_list_that_is_not_looked_into_is_noticed (_ : Unit) : Bool :=
  flat (programWith (alg n%"TheSingleValueIn" [n%"value"] [.return_ 1 (x n%"value")] :: withStyles)) == planes.map (·.2)

/-- `Kerned ( first, second )`: whether the glyphs of two elements can be kerned together (SVG 1.1 §20.7). -/
def families : List (V × V × Bool) := [(.xs [.s u%"a"], .xs [.s u%"a"], true), (.xs [.s u%"a"], .xs [.s u%"b"], false), (.xs [.s u%"a", .s u%"b"], .xs [.s u%"a"], false), (.e n%"none", .e n%"none", true)]

/-- spec 023 FR10 (SVG 1.1 §20.7): two glyphs are kerned where font-family, font-size and the others have the same values for both, which two Lists with the same items are. -/
def glyphs_with_the_same_properties_are_kerned (_ : Unit) : Bool :=
  families.all fun (first, second, isKerned) => same (gives (programWith (Web.Gen.Css2.R20110607.«AreEqualInCSS» :: withStyles)) n%"AreGlyphsKerned" [styled [("font-family", first)], styled [("font-family", second)]]) (.b isKerned)

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) :=
  [("functions_have_the_matrices_of_the_texts", functions_have_the_matrices_of_the_texts), ("another_matrix_is_noticed", another_matrix_is_noticed),
    ("a_percentage_in_a_calculation_is_one_of_the_box", a_percentage_in_a_calculation_is_one_of_the_box), ("another_size_of_the_box_is_noticed", another_size_of_the_box_is_noticed),
    ("matrices_come_back_from_their_parts", matrices_come_back_from_their_parts), ("another_way_back_is_noticed", another_way_back_is_noticed),
    ("values_in_a_list_are_looked_into", values_in_a_list_are_looked_into), ("a_list_that_is_not_looked_into_is_noticed", a_list_that_is_not_looked_into_is_noticed),
    ("glyphs_with_the_same_properties_are_kerned", glyphs_with_the_same_properties_are_kerned)]

end Run.TransformsTest
