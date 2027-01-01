import Run.DrawingTest
import Web.Gen.SmilAnimation.R20010904.Program

/-!
# Places, times and sizes of a picture, beside what the texts say of them in a few lines

What the address of a drawing can select is a place or a time of Media Fragments URI 1.0 (SVG 2 §16.3.2), and how large a picture is comes from the default sizing algorithm and `object-fit` of CSS Images 3 (SVG 2
§12.2). Many texts and sizes go through the steps of `spec-data/svg2/` here, and beside them stands the same as a function of Lean. `tests/operations/views.js` and `embedded.js` ask three browsers.
-/

namespace Run.ViewsTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

def none_ : Expr := .lit (.enum n%"none")

/-- A decimal number without a sign, which is all that the texts here have: ECMA-262's `ToNumber` would need its parser. -/
def decimalValue : Alg := DrawingTest.alg n%"TheDecimalValueOf" [n%"text"] [
  .let_ 1 n%"number" (int 0),
  .let_ 2 n%"scale" (int 0),
  .forEach 3 n%"c" (.call n%"StringToCodePoints" [x n%"text"]) [
    .if_ 0x0301 (.is (x n%"c") (int 0x2E)) [.set 0x030101 (x n%"scale") (int 1)] [
      .set 0x030102 (x n%"number") (.prim .add [.prim .mul [int 10, x n%"number"], .prim .sub [x n%"c", int 48]]),
      .set 0x030103 (x n%"scale") (.prim .mul [int 10, x n%"scale"])]],
  .if_ 4 (.is (x n%"scale") (int 0)) [.return_ 0x0401 (x n%"number")] [],
  .return_ 5 (.prim .div [x n%"number", x n%"scale"])]

/-- SVG 2's steps with these, the times of SMIL, and what they call of ECMA-262. -/
def given (more : List Alg) : List Alg :=
  more ++ decimalValue :: (Web.Gen.SmilAnimation.R20010904.program.algs.toList.map (·.2)) ++
  [n%"StringToCodePoints", n%"CodePointAt", n%"CodePointsToString", n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint"].filterMap Ecma.Gen.Es2026.program.algs.find?

/-! ## Places and times -/

/-- `Selected ( part )`: a place as its four numbers and whether they are of a hundred, and a time as four times its two numbers, with an empty List for no end. Nothing for a part that isn't correctly formed. -/
def selected : Alg := DrawingTest.alg n%"Selected" [n%"part"] [
  .if_ 1 (.is (.call n%"StartsWith" [x n%"part", text u%"xywh="]) yes) [
    .let_ 0x0101 n%"place" (.call n%"TheSpaceSegmentIn" [x n%"part"]),
    .if_ 0x0102 (.is (x n%"place") (.lit (.enum n%"not correctly formed"))) [.return_ 0x010200 (.list [])] [],
    .return_ 0x0103 (.list [.field (x n%"place") n%"unit", .field (x n%"place") n%"x", .field (x n%"place") n%"y", .field (x n%"place") n%"w", .field (x n%"place") n%"h"])] [],
  .let_ 2 n%"time" (.call n%"TheTimeSegmentIn" [x n%"part"]),
  .if_ 3 (.is (x n%"time") (.lit (.enum n%"not correctly formed"))) [.return_ 0x0300 (.list [])] [],
  .let_ 4 n%"start" (.prim .mul [int 4, .field (x n%"time") n%"start"]),
  .if_ 5 (.is (.field (x n%"time") n%"end") none_) [.return_ 0x0500 (.list [x n%"start"])] [],
  .return_ 6 (.list [x n%"start", .prim .mul [int 4, .field (x n%"time") n%"end"]])]

def digits? (s : String) : Option Nat := if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

/-- `xywh` by its grammar: `[ "pixel:" | "percent:" ] 1*DIGIT 3( "," 1*DIGIT )`, with a width and a height above 0, and within a hundred of a hundred. -/
def placeIn (s : String) : Option (Bool × List Nat) := do
  let (isPercent, rest) := if s.startsWith "percent:" then (true, (s.drop 8).toString) else if s.startsWith "pixel:" then (false, (s.drop 6).toString) else (false, s)
  let [a, b, w, h] ← (rest.splitOn ",").mapM digits? | none
  guard (0 < w && 0 < h && (!isPercent || a + w ≤ 100 && b + h ≤ 100))
  return (isPercent, [a, b, w, h])

/-- A normal play time in quarters of a second: `12`, `12.5`, `1:02`, `0:01:02.25`, whose minutes and seconds have two digits and end at 59 where something stands in front of them. -/
def quartersIn (s : String) : Option Nat := do
  let (whole, part) := match s.splitOn "." with | [a] => (a, some 0) | [a, b] => (a, ([("0", 0), ("25", 1), ("5", 2), ("50", 2), ("75", 3)] : List (String × Nat)).lookup b) | _ => ("", none)
  let two (t : String) : Option Nat := do let n ← digits? t; if t.length == 2 && n < 60 then some n else none
  let seconds ← match whole.splitOn ":" with
    | [s] => digits? s
    | [m, s] => (two m).bind fun m => (two s).map (60 * m + ·)
    | [h, m, s] => (digits? h).bind fun h => (two m).bind fun m => (two s).map (3600 * h + 60 * m + ·)
    | _ => none
  return 4 * seconds + (← part)

/-- `t` by its grammar: a start, an end behind a comma, or both, and the end is later. -/
def timeIn (s : String) : Option (Nat × Option Nat) := do
  let s := if s.startsWith "npt:" then (s.drop 4).toString else s
  match s.splitOn "," with
  | [a] => return (← quartersIn a, none)
  | [a, b] => do
    let start ← if a.isEmpty then some 0 else quartersIn a
    let stop ← quartersIn b
    guard (start < stop)
    return (start, some stop)
  | _ => none

/-- Every four of these numbers behind each of these units, and some with fewer and with more. -/
def places : List String :=
  let numbers := ["0", "50", "60", "+1", "1.0", ""]
  let fours := numbers.flatMap fun a => numbers.flatMap fun b => numbers.flatMap fun c => numbers.map fun d => ",".intercalate [a, b, c, d]
  (["", "pixel:", "percent:", "Percent:"].flatMap fun unit => fours.map (unit ++ ·)) ++ ["", "1", "1,2", "1,2,3", "1,2,3,4,5", "1,2,3,4,", ",1,2,3,4", "1, 2,3,4", "1,2,3,4 ", "em:1,2,3,4", "percent:pixel:1,2,3,4", "pixel"]

/-- Each of these alone and each pair of them, with and without the name of the format. -/
def times : List String :=
  let each := ["", "0", "3", "12.5", "3.25", "0:03", "00:03", "01:02.75", "0:00:03", "1:00:00", "61:00", "00:61", "3s", "x", " 3", "-3"]
  let all := each ++ each.flatMap fun a => each.map fun b => a ++ "," ++ b
  all ++ all.map ("npt:" ++ ·) ++ ["1,2,3", "NPT:3", "npt:npt:3"]

def isSelected (program : Machine.Program) (part : String) : Bool :=
  match gives program n%"Selected" [.s (.ofString part)] with
  | .xs [] => if part.startsWith "xywh=" then (placeIn (part.drop 5).toString).isNone else (timeIn (part.drop 2).toString).isNone
  | .xs (.e unit :: numbers) => match placeIn (part.drop 5).toString with
    | some (isPercent, own) => (unit == if isPercent then n%"percent" else n%"pixel") && same (.xs numbers) (.xs (own.map fun n => .n (Int.ofNat n)))
    | none => false
  | .xs numbers => match timeIn (part.drop 2).toString with
    | some (start, stop) => same (.xs numbers) (.xs (.n (Int.ofNat start) :: (stop.map fun n => V.n (Int.ofNat n)).toList))
    | none => false
  | _ => false

def parts : List String := places.map ("xywh=" ++ ·) ++ times.map ("t=" ++ ·)

def wrongParts (program : Machine.Program) : Nat := (parts.filter (!isSelected program ·)).length

/-- spec 023 FR13 (SVG 2 §16.3.2): a part of an identifier is a place or a time exactly where the grammar of Media Fragments URI 1.0 says so, with these numbers. -/
def places_and_times_are_those_of_the_grammar (_ : Unit) : Bool := parts.length == 5743 && wrongParts (programWith (given [selected])) == 0

/-- In how many parts it shows that a size of 0 and a place beyond a hundred percent are taken, and that a time may have a unit. -/
def wrongPartCounts (_ : Unit) : List Nat :=
  let anySize := DrawingTest.alg n%"TheSpaceSegmentIn" [n%"part"] [
    .let_ 1 n%"value" (.call n%"StringWithoutItsStart" [x n%"part", int 5]),
    .let_ 2 n%"unit" (.lit (.enum n%"pixel")),
    .let_ 3 n%"place" (.call n%"WithoutASingleLeading" [x n%"value", text u%"pixel:"]),
    .if_ 4 (.is (.call n%"StartsWith" [x n%"value", text u%"percent:"]) yes) [
      .set 0x0401 (x n%"unit") (.lit (.enum n%"percent")), .set 0x0402 (x n%"place") (.call n%"WithoutASingleLeading" [x n%"value", text u%"percent:"])] [],
    .let_ 5 n%"all" (.list []),
    .forEach 6 n%"one" (.call n%"StrictlySplit" [x n%"place", int 0x2C]) [
      .if_ 0x0601 (.is (.call n%"AreAllDigits" [x n%"one"]) no) [.return_ 0x060100 (.lit (.enum n%"not correctly formed"))] [],
      .act 0x0602 .append [.call n%"TheDecimalValueOf" [x n%"one"], x n%"all"]],
    .if_ 7 (.is (.prim .listLength [x n%"all"]) (int 4)) [] [.return_ 0x0700 (.lit (.enum n%"not correctly formed"))],
    .return_ 8 (.record n%"Record" [n%"unit", n%"x", n%"y", n%"w", n%"h"] [x n%"unit", .index (x n%"all") (int 0), .index (x n%"all") (int 1), .index (x n%"all") (int 2), .index (x n%"all") (int 3)])]
  let withUnits := DrawingTest.alg n%"TheNormalPlayTimeIn" [n%"text"] [.return_ 1 (.call n%"ParseAClockValue" [x n%"text"])]
  [anySize, withUnits].map fun wrong => wrongParts (programWith (given [selected, wrong]))

/-- spec 023 FR13, spec 005 FR13: both are noticed. -/
def wrong_places_and_times_are_noticed (_ : Unit) : Bool := wrongPartCounts () == [162, 14]

/-! ## Tokens between commas -/

/-- spec 023 FR10 (SVG 2 §5.6.5; `svg/struct/systemLanguage-parsing.html` of web-platform-tests): there is one token more than commas, each without the white space around it. -/
def tokens_are_between_commas (_ : Unit) : Bool :=
  let program := programWith (given [])
  ["", ",", "en", "en,fr", " en , fr ", "en,,fr", "en,", ",en", " \t\nen, fr\t\n ", " ", "a b,c", ",,"].all fun given =>
    same (gives program n%"SetOfCommaSeparatedTokens" [.s (.ofString given)]) (.xs ((given.splitOn ",").map fun one => .s (.ofString one.trimAscii.toString)))

/-! ## Sizes -/

/-- A size or a ratio that may be missing: a fraction with a small denominator. -/
abbrev Part := Option (Int × Nat)

/-- What a case asks: the specified size, `object-fit` in the place of it or nothing, the natural dimensions, and the box or the default size. -/
structure Sizes where
  width : Option Int
  height : Option Int
  fit : Option Name
  naturalWidth : Option Int
  naturalHeight : Option Int
  ratio : Part
  box : Int × Int

def rat (i : Int) : Rat := i

/-- CSS Images 3 §4.3.1 and §5.5 with fractions: the missing one of two sizes comes from the ratio, else from the natural sizes, else from the default; and a picture that is fitted has the ratio and touches the box. -/
def Sizes.size (s : Sizes) : Rat × Rat :=
  let ratio : Option Rat := s.ratio.map fun (p, q) => mkRat p q
  let (w, h) := (rat s.box.1, rat s.box.2)
  let inside := (ratio.map fun r => (min w (h * r), min h (w / r))).getD (w, h)
  let around := (ratio.map fun r => (max w (h * r), max h (w / r))).getD (w, h)
  let by_ (width height : Option Int) : Option (Rat × Rat) := match width, height with
    | some a, some b => some (rat a, rat b)
    | some a, none => some (rat a, (ratio.map (rat a / ·)).getD ((s.naturalHeight.map rat).getD h))
    | none, some b => some ((ratio.map (rat b * ·)).getD ((s.naturalWidth.map rat).getD w), rat b)
    | none, none => none
  let own := (by_ s.naturalWidth s.naturalHeight).getD inside
  match s.fit with
  | none => (by_ s.width s.height).getD own
  | some fit =>
    if fit == n%"fill" then (w, h) else if fit == n%"contain" then inside else if fit == n%"cover" then around
    else if fit == n%"none" then own else if inside.1 < own.1 then inside else own

/-- `Sized ( width, height, fit, naturalWidth, naturalHeight, up, down, boxWidth, boxHeight )`: 24 times the size that the steps give. -/
def sized : Alg := DrawingTest.alg n%"Sized" [n%"width", n%"height", n%"fit", n%"naturalWidth", n%"naturalHeight", n%"up", n%"down", n%"boxWidth", n%"boxHeight"] [
  .let_ 1 n%"ratio" none_,
  .if_ 2 (.is (x n%"up") none_) [] [.set 0x0200 (x n%"ratio") (.prim .div [x n%"up", x n%"down"])],
  .let_ 3 n%"natural" (.record n%"Record" [n%"width", n%"height", n%"ratio"] [x n%"naturalWidth", x n%"naturalHeight", x n%"ratio"]),
  .let_ 4 n%"box" (.list [x n%"boxWidth", x n%"boxHeight"]),
  .let_ 5 n%"size" none_,
  .if_ 6 (.is (x n%"fit") none_) [.set 0x0600 (x n%"size") (.call n%"TheDefaultSizingAlgorithm" [.record n%"Record" [n%"width", n%"height"] [x n%"width", x n%"height"], x n%"natural", x n%"box"])]
    [.set 0x0601 (x n%"size") (.call n%"TheSizeByObjectFit" [x n%"natural", x n%"box", x n%"fit"])],
  .return_ 7 (.list [.prim .mul [int 24, .index (x n%"size") (int 0)], .prim .mul [int 24, .index (x n%"size") (int 1)]])]

/-- Two boxes, every natural size with one, both or none of its parts, with three ratios and without one, and for each of them nine specified sizes and five values of `object-fit`, whose `none` is another word here. -/
def sizes : List Sizes :=
  [(12, 6), (6, 12)].flatMap fun box => [none, some 2, some 9].flatMap fun naturalWidth => [none, some 3, some 8].flatMap fun naturalHeight =>
  ([none, some (1, 2), some (3, 1), some (2, 1)] : List Part).flatMap fun ratio =>
    ([none, some 6, some 8].flatMap fun width => [none, some 6, some 9].map fun height => ({ width, height, fit := none, naturalWidth, naturalHeight, ratio, box } : Sizes)) ++
    [n%"fill", n%"contain", n%"cover", n%"none", n%"scale-down"].map fun fit => { width := none, height := none, fit := some fit, naturalWidth, naturalHeight, ratio, box }

def isSized (program : Machine.Program) (s : Sizes) : Bool :=
  let part (v : Option Int) (missing : Name) : V := (v.map V.n).getD (.e missing)
  let (w, h) := s.size
  let values := [part s.width n%"auto", part s.height n%"auto", .e (s.fit.getD n%"none"), part s.naturalWidth n%"none", part s.naturalHeight n%"none",
    part (s.ratio.map (·.1)) n%"none", .n ((s.ratio.map fun r => Int.ofNat r.2).getD 1), .n s.box.1, .n s.box.2]
  let values := if s.fit == some n%"none" then values.set 2 (.e n%"own") else values
  match gives program n%"Sized" values with
  | .xs [.n a, .n b] => decide (rat a = 24 * w) && decide (rat b = 24 * h)
  | _ => false

def wrongSizes (program : Machine.Program) : Nat := (sizes.filter (!isSized program ·)).length

/-- spec 023 FR10 (SVG 2 §12.2; CSS Images 3 §4.3.1, §4.3.2, §5.5): every size is the one that the fractions give. -/
def sizes_are_those_of_css_images (_ : Unit) : Bool := sizes.length == 1008 && wrongSizes (programWith (given [sized])) == 0

/-- In how many sizes it shows that a box is filled where a picture should be inside of it, and that the ratio says nothing of a missing size. -/
def wrongSizeCounts (_ : Unit) : List Nat :=
  let around := DrawingTest.alg n%"TheConstrainedSizeWithARatio" [n%"ratio", n%"box", n%"isAround"] [.return_ 1 (x n%"box")]
  let flat := DrawingTest.alg n%"HasARatio" [n%"ratio"] [.return_ 1 no]
  [around, flat].map fun wrong => wrongSizes (programWith (given [sized, wrong]))

/-- spec 023 FR10, spec 005 FR13: both are noticed. -/
def wrong_sizes_are_noticed (_ : Unit) : Bool := wrongSizeCounts () == [98, 362]

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) := [("places_and_times_are_those_of_the_grammar", places_and_times_are_those_of_the_grammar), ("wrong_places_and_times_are_noticed", wrong_places_and_times_are_noticed),
  ("tokens_are_between_commas", tokens_are_between_commas), ("sizes_are_those_of_css_images", sizes_are_those_of_css_images), ("wrong_sizes_are_noticed", wrong_sizes_are_noticed)]

end Run.ViewsTest
