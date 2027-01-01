import Run.DrawingTest

/-!
# Where the letters of an SVG text stand, by the words of its attributes

SVG 2 says it twice. Its layout algorithm (§11.5) goes over all characters again and again, and the description of `x`, `y`, `dx`, `dy` and `rotate` (§11.2.1) has one current text position that each of them sets or moves. Here the steps of
the first run for 1,152 texts, and every place is compared with one that is computed from the second. Each text has a `tspan` with attributes of its own in it.
-/

namespace Run.TextPlacesTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-- The attributes of one element. -/
structure Lists where
  x : List Int := []
  y : List Int := []
  dx : List Int := []
  dy : List Int := []
  rotate : List Int := []

/-- A `text` with its code units, those from `first` on and before `last` in a `tspan`. Each letter is 10 wide. -/
structure Given where
  units : List Nat
  first : Nat
  last : Nat
  own : Lists
  inner : Lists
  anchor : String

/-! ## By §11.2.1 and §11.10.1.1 -/

/-- Whether a code unit is the second one of a code point. -/
def Given.isSecond (g : Given) (i : Nat) : Bool := match i with
  | 0 => false
  | i + 1 => 0xD800 ≤ g.units[i]?.getD 0 && g.units[i]?.getD 0 < 0xDC00 && 0xDC00 ≤ g.units[i + 1]?.getD 0 && g.units[i + 1]?.getD 0 < 0xE000

/-- How many code points stand in front of a code unit, from the one on with which an element begins: a list counts code points (§11.1.1). -/
def Given.place (g : Given) (from_ i : Nat) : Nat := ((List.range i).filter fun j => from_ ≤ j && !g.isSecond j).length

/-- What a list says of a letter: that of the `tspan` in which it stands, or that of the `text`. -/
def Given.valueOf (g : Given) (list : Lists → List Int) (i : Nat) : Option Int :=
  let inner := if g.first ≤ i && i < g.last then (list g.inner)[g.place g.first i]? else none
  inner.or (list g.own)[g.place 0 i]?

/-- The last number of `rotate` is for all letters behind it, too. -/
def Given.angleOf (g : Given) (i : Nat) : Option Int :=
  let last (values : List Int) (place : Nat) : Option Int := if values.isEmpty then none else some ((values[place]?).getD (values.getLast?.getD 0))
  (if g.first ≤ i && i < g.last then last g.inner.rotate (g.place g.first i) else none).or (last g.own.rotate (g.place 0 i))

/-- The places of the letters: “the current text position” goes to what `x` and `y` say, is moved by `dx` and `dy`, and then by the advance of the letter. A letter with an `x` or a `y` begins a chunk, which `text-anchor` moves as one:
its left end, its middle or its right end comes to where its first letter was. -/
def Given.places (g : Given) : List (Rat × Rat × Option Int) :=
  let letters := (List.range g.units.length).filter (!g.isSecond ·)
  let (placed, _) := letters.foldl (init := (([] : List (Bool × Rat × Rat × Option Int)), ((0, 0) : Rat × Rat))) fun (done, x, y) i =>
    let (toX, toY) := (g.valueOf Lists.x i, g.valueOf Lists.y i)
    let x := ((toX.map fun (n : Int) => (n : Rat)).getD x) + ((g.valueOf Lists.dx i).getD 0 : Int)
    let y := ((toY.map fun (n : Int) => (n : Rat)).getD y) + ((g.valueOf Lists.dy i).getD 0 : Int)
    ((i == 0 || toX.isSome || toY.isSome, x, y, g.angleOf i) :: done, x + 10, y)
  let chunks := placed.reverse.foldl (init := ([] : List (List (Rat × Rat × Option Int)))) fun chunks (begins, one) => match chunks with
    | chunk :: more => if begins then [one] :: chunks else (chunk ++ [one]) :: more
    | [] => [[one]]
  chunks.reverse.flatMap fun chunk =>
    let first := (chunk.head?.map (·.1)).getD 0
    let left := (chunk.map (·.1)).foldl min first
    let right := (chunk.map (·.1)).foldl max first + 10
    let point := if g.anchor == "start" then left else if g.anchor == "end" then right else (left + right) / 2
    chunk.map fun (x, y, angle) => (x + first - point, y, angle)

/-! ## By the steps of §11.5 -/

/-- A list of numbers by the name of its attribute. -/
def listOf : Alg := DrawingTest.alg n%"TheListOfValuesOf" [n%"node", n%"name"] [
  .if_ 1 (.is (x n%"name") (text u%"x")) [.return_ 2 (.field (x n%"node") n%"x")] [],
  .if_ 3 (.is (x n%"name") (text u%"y")) [.return_ 4 (.field (x n%"node") n%"y")] [],
  .if_ 5 (.is (x n%"name") (text u%"dx")) [.return_ 6 (.field (x n%"node") n%"dx")] [],
  .if_ 7 (.is (x n%"name") (text u%"dy")) [.return_ 8 (.field (x n%"node") n%"dy")] [],
  .return_ 9 (.field (x n%"node") n%"rotate")]

def newElement (name : Utf16) (lists : Name) : Expr :=
  .record n%"Record" [n%"local name", n%"children", n%"parent", n%"all characters", n%"x", n%"y", n%"dx", n%"dy", n%"rotate"] (
    [text name, .list [], .lit .null, .list []] ++ ([0, 1, 2, 3, 4] : List Int).map fun i => .index (x lists) (int i))

/-- `Places ( units, own, inner, anchor )`: a text whose letters were laid out on one line, and what the steps make of it. A unit is a list: its String, whether it stands in the `tspan`, and whether it is the second one of its letter. -/
def places : Alg := DrawingTest.alg n%"Places" [n%"units", n%"own", n%"inner", n%"anchor"] [
  .let_ 1 n%"text" (newElement u%"text" n%"own"),
  .let_ 2 n%"tspan" (newElement u%"tspan" n%"inner"),
  .set 3 (.field (x n%"tspan") n%"parent") (x n%"text"),
  .set 4 (.field (x n%"text") n%"anchor") (x n%"anchor"),
  .act 5 .append [x n%"tspan", .field (x n%"text") n%"children"],
  .let_ 6 n%"letters" (.list []),
  .let_ 7 n%"along" (int 0),
  .forEach 8 n%"unit" (x n%"units") [
    .let_ 0x0801 n%"element" (x n%"text"),
    .if_ 0x0802 (.is (.index (x n%"unit") (int 1)) yes) [.set 0x080201 (x n%"element") (x n%"tspan")] [],
    .let_ 0x0803 n%"character" (.record n%"Record" [n%"node", n%"element", n%"index", n%"code units", n%"global index"]
      [x n%"element", x n%"element", .prim .listLength [.field (x n%"element") n%"all characters"], .index (x n%"unit") (int 0), .prim .listLength [.field (x n%"text") n%"all characters"]]),
    .act 0x0804 .append [x n%"character", .field (x n%"text") n%"all characters"],
    .if_ 0x0805 (.is (x n%"element") (x n%"tspan")) [.act 0x080501 .append [x n%"character", .field (x n%"tspan") n%"all characters"]] [],
    .if_ 0x0806 (.is (.index (x n%"unit") (int 2)) yes) [
        .let_ 0x080601 n%"before" (.index (x n%"letters") (.prim .sub [.prim .listLength [x n%"letters"], int 1])),
        .act 0x080602 .append [x n%"character", .field (x n%"before") n%"characters"]] [
      .act 0x080603 .append [.record n%"typographic character" [n%"characters", n%"glyphs", n%"element", n%"x", n%"y", n%"starts a line", n%"is from right to left", n%"horizontal advance", n%"vertical advance", n%"kerning", n%"stretch"]
        [.list [x n%"character"], .list [], x n%"element", x n%"along", int 0, no, no, int 10, int 10, int 0, int 1], x n%"letters"],
      .set 0x080604 (x n%"along") (.prim .add [x n%"along", int 10])]],
  .set 9 (.field (.index (x n%"letters") (int 0)) n%"starts a line") yes,
  .set 10 (.field (x n%"text") n%"made layout") (.record n%"text layout" [n%"typographic characters", n%"paths"] [x n%"letters", .list []]),
  .let_ 11 n%"result" (.call n%"TheSVGSpecificTextLayoutAlgorithm" [x n%"text"]),
  .let_ 12 n%"places" (.list []),
  .forEach 13 n%"one" (x n%"result") [
    -- Twice the place, which is a whole number also in the middle of two.
    .if_ 0x0D01 (.is (.field (x n%"one") n%"middle") no) [.act 0x0D0101 .append [.list [.prim .mul [int 2, .field (x n%"one") n%"x"], .prim .mul [int 2, .field (x n%"one") n%"y"], .field (x n%"one") n%"rotate"], x n%"places"]] []],
  .return_ 14 (x n%"places")]

/-- What the steps ask of other texts: who the elements are, and what CSS says of them. -/
def others : List Alg := [
  DrawingTest.alg n%"TheCSSLayoutOf" [n%"text"] [.return_ 1 (.field (x n%"text") n%"made layout")],
  DrawingTest.alg n%"TheDOMCharactersIn" [n%"element"] [.return_ 1 (.field (x n%"element") n%"all characters")],
  DrawingTest.alg n%"IsAnElement" [n%"node"] [.return_ 1 yes],
  DrawingTest.alg n%"IsAnSVGElementNamed" [n%"node", n%"name"] [.if_ 1 (.is (.field (x n%"node") n%"local name") (x n%"name")) [.return_ 2 yes] [], .return_ 3 no],
  DrawingTest.alg n%"IsInclusiveDescendant" [n%"node", n%"ancestor"] [
    .if_ 1 (.or [.is (x n%"node") (x n%"ancestor"), .is (.field (x n%"node") n%"parent") (x n%"ancestor")]) [.return_ 2 yes] [], .return_ 3 no],
  DrawingTest.alg n%"TheParentInTheRenderedTreeOf" [n%"node"] [.return_ 1 (.field (x n%"node") n%"parent")],
  DrawingTest.alg n%"TheTextPathAround" [n%"text", n%"index"] [.return_ 1 (.lit .null)],
  DrawingTest.alg n%"TheBlockFlowDirectionOf" [n%"element"] [.return_ 1 (.lit (.enum n%"horizontal-tb"))],
  DrawingTest.alg n%"TheInlineBaseDirectionOf" [n%"element"] [.return_ 1 (.lit (.enum n%"ltr"))],
  DrawingTest.alg n%"DoesAGlyphStandUpright" [n%"typographicCharacter"] [.return_ 1 no],
  DrawingTest.alg n%"HasAValidTextLength" [n%"element"] [.return_ 1 no],
  DrawingTest.alg n%"TheComputedValueOf" [n%"element", n%"name"] [.return_ 1 (.field (.call n%"TheTextElementAround" [x n%"element"]) n%"anchor")]]

def program (more : List Alg) : Machine.Program :=
  programWith (more ++ (places :: listOf :: others).filter fun one => !more.any (·.id == one.id))

def Lists.values (lists : Lists) : V := .xs ([lists.x, lists.y, lists.dx, lists.dy, lists.rotate].map fun all => .xs (all.map fun (n : Int) => .n n))

/-- The letter of each place by the steps, or nothing when they come to none. -/
def Given.placesByTheSteps (g : Given) (program : Machine.Program) : Option (List (Rat × Rat × Option Int)) :=
  let units := (List.range g.units.length).map fun i => .xs [.s (.ofUnits [g.units[i]?.getD 0]), .b (g.first ≤ i && i < g.last), .b (g.isSecond i)]
  match gives program n%"Places" [.xs units, g.own.values, g.inner.values, .e (Name.ofString g.anchor)] with
  | .xs all => all.mapM fun
    | .xs [.n x, .n y, .e _] => some (mkRat x 2, mkRat y 2, none)
    | .xs [.n x, .n y, .n angle] => some (mkRat x 2, mkRat y 2, some angle)
    | _ => none
  | _ => none

/-- Five letters, and four with one of two code units in the `tspan`. -/
def cases : List Given :=
  let texts : List (List Nat × Nat × Nat) := [([97, 98, 99, 100, 101], 1, 3), ([97, 0xD83D, 0xDE00, 98, 99], 1, 4), ([0xD83D, 0xDE00, 97, 98, 99], 3, 5)]
  let some_ (x : List Int) (i : Nat) : Lists :=
    { x, y := ([[], [3, 9], []] : List (List Int))[i % 3]?.getD [], dx := ([[], [2], [0, -12], [1, 0, 7]] : List (List Int))[i % 4]?.getD [], dy := ([[], [1, 1]] : List (List Int))[i % 2]?.getD []
      rotate := ([[], [30], [10, 20], [], [45, 5, 15]] : List (List Int))[i % 5]?.getD [] }
  texts.flatMap fun (units, first, last) => (List.range 32).flatMap fun i => ([[], [7], [40, 10], [5, 50, 30]] : List (List Int)).flatMap fun outer =>
    ["start", "middle", "end"].map fun anchor => { units, first, last, own := some_ outer i, inner := some_ (([[], [100], [60, 20]] : List (List Int))[(i / 3) % 3]?.getD []) (i * 7 + 3), anchor }

/-- How many texts have a letter elsewhere, or none at all. -/
def wrongOnes (more : List Alg) : Nat :=
  let program := program more
  (cases.filter fun g => g.placesByTheSteps program != some g.places).length

/-- spec 023 FR10 (SVG 2 §11.5, §11.2.1): the layout algorithm puts each letter where the description of its attributes does. -/
def letters_stand_where_their_attributes_say (_ : Unit) : Bool := cases.length == 1152 && wrongOnes [] == 0

/-- With an operation that is wrong: a list counts code units; only the first letter of a chunk counts for its ends; every chunk begins at its place, whatever `text-anchor` says; and a `tspan` begins where the text does. -/
def wrongCounts (_ : Unit) : List Nat := [
  [DrawingTest.alg n%"IsAddressableByAnAttribute" [n%"information", n%"characters"] [.return_ 1 (.field (x n%"information") n%"addressable")]],
  [DrawingTest.alg n%"TheAddressableIndexesFrom" [n%"result", n%"first", n%"last"] [.return_ 1 (.call n%"TheRange" [x n%"first", x n%"first"])]],
  [DrawingTest.alg n%"TheTextAnchorAndDirectionAt" [n%"text", n%"index"] [.return_ 1 (.lit (.enum n%"start ltr"))]],
  [DrawingTest.alg n%"TheGlobalIndexNumberOfTheFirstCharacterIn" [n%"node"] [.return_ 1 (int 0)]]].map wrongOnes

def wrong_places_are_noticed (_ : Unit) : Bool := (wrongCounts ()).all (0 < ·)

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) := [("letters_stand_where_their_attributes_say", letters_stand_where_their_attributes_say), ("wrong_places_are_noticed", wrong_places_are_noticed)]

end Run.TextPlacesTest
