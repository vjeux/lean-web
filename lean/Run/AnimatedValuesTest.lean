import Run.DrawingTest
import Web.Gen.SvgAnimations.R20261214.Program

/-!
# Animated paths and dash patterns, beside what SVG 2 says of them in a few lines

A path is animated in absolute coordinates, parameter by parameter (SVG 2 §9.3.2), and two patterns of dashes are repeated until both have the same length (§13.5.6). Here every pair of commands behind a moveto and
every two lengths of patterns go through the steps of `spec-data/svg2/`, and beside them stands what the text says, as a function of Lean. `tests/operations/attributes.js` asks three browsers the same of some paths.
-/

namespace Run.AnimatedValuesTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-- A command of a path. -/
structure Command where
  letter : Char
  parameters : List Int
deriving BEq

/-- The current point and the one that the subpath began at. -/
structure Pen where
  x : Int := 0
  y : Int := 0
  startX : Int := 0
  startY : Int := 0

/-- A command with an uppercase letter that draws the same, and where the pen is behind it (§9.3.3 to §9.3.8). -/
def absolute (pen : Pen) (command : Command) : Command × Pen :=
  let (dx, dy) := if command.letter.isLower then (pen.x, pen.y) else (0, 0)
  let letter := command.letter.toUpper
  let drawn (own : List Int) (x y : Int) : Command × Pen := (⟨letter, own ++ [x + dx, y + dy]⟩, { pen with x := x + dx, y := y + dy })
  match command.parameters with
  | [x] => if letter == 'H' then (⟨letter, [x + dx]⟩, { pen with x := x + dx }) else (⟨letter, [x + dy]⟩, { pen with y := x + dy })
  | [x, y] => if letter == 'M' then (⟨letter, [x + dx, y + dy]⟩, ⟨x + dx, y + dy, x + dx, y + dy⟩) else drawn [] x y
  | [a, b, x, y] => drawn [a + dx, b + dy] x y
  | [a, b, c, d, x, y] => drawn [a + dx, b + dy, c + dx, d + dy] x y
  | [rx, ry, turn, isLarge, isSwept, x, y] => drawn [rx, ry, turn, isLarge, isSwept] x y
  | _ => (⟨letter, []⟩, { pen with x := pen.startX, y := pen.startY })

def absolutes (pen : Pen) : List Command → List Command
  | [] => []
  | one :: more => let (own, pen) := absolute pen one; own :: absolutes pen more

/-- A command at so many quarters of the way to another one: a flag is 0 only where nothing of a 1 is in it. -/
def between (quarters : Int) (a b : Command) : Command :=
  let isFlag (i : Nat) := a.letter == 'A' && (i == 3 || i == 4)
  ⟨a.letter, (a.parameters.zip b.parameters).zipIdx.map fun ((p, q), i) =>
    let v := p * (4 - quarters) + q * quarters
    if isFlag i then (if v == 0 then 0 else 1) else v / 4⟩

/-! ## The same by the steps -/

def given (commands : List Command) : V :=
  .xs (commands.map fun one => .r n%"Record" [(n%"letter", .s (.ofString one.letter.toString)), (n%"parameters", .xs (one.parameters.map .n))])

/-- `Listed ( commands )`: of each command its letter and its parameters. -/
def listed : Alg := DrawingTest.alg n%"Listed" [n%"commands"] [
  .let_ 1 n%"all" (.list []),
  .forEach 2 n%"one" (x n%"commands") [.act 0x0201 .append [.list [.field (x n%"one") n%"letter", .field (x n%"one") n%"parameters"], x n%"all"]],
  .return_ 3 (x n%"all")]
def inAbsolute : Alg := DrawingTest.alg n%"InAbsolute" [n%"commands"] [.return_ 1 (.call n%"Listed" [.call n%"TheAbsoluteCommandsOf" [x n%"commands"]])]
def pathBetween : Alg := DrawingTest.alg n%"PathBetween" [n%"first", n%"second", n%"quarters"] [
  .return_ 1 (.call n%"Listed" [.call n%"TheInterpolatedPathData" [x n%"first", x n%"second", .prim .div [x n%"quarters", int 4]]])]
def dashesBetween : Alg := DrawingTest.alg n%"DashesBetween" [n%"first", n%"second"] [
  .return_ 1 (.call n%"InterpolatedByItsOwnRule" [.lit (.enum n%"dashes"), x n%"first", x n%"second", frac 1 2])]

/-- SVG 2's steps with what they call of SVG Animations and of ECMA-262. -/
def program (more : List Alg) : Machine.Program :=
  programWith (more ++ [listed, inAbsolute, pathBetween, dashesBetween] ++ [n%"InterpolatedPart", n%"WithTheNumber", n%"TheNumberOfAPart"].filterMap Web.Gen.SvgAnimations.R20261214.program.algs.find? ++
    [n%"StringToCodePoints", n%"CodePointAt", n%"CodePointsToString", n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint"].filterMap Ecma.Gen.Es2026.program.algs.find?)

def commandsIn : V → Option (List Command)
  | .xs all => all.mapM fun
    | .xs [.s letter, .xs parameters] => do
      let some unit := letter.units[0]? | none
      return ⟨Char.ofNat unit, ← parameters.mapM fun (v : V) => match v with | .n i => some i | _ => none⟩
    | _ => none
  | _ => none

/-- Every command, with parameters that are all different and multiples of 4, and other ones and the other flags for the second path. -/
def commands (more : Int) : List Command :=
  let of (letter : Char) (count : Nat) : Command := ⟨letter, (List.range count).map fun (i : Nat) => 4 * (Int.ofNat i * Int.ofNat i + more) + 4⟩
  let arc (letter : Char) (isLarge isSwept : Int) : Command := ⟨letter, [20 + 4 * more, 24, 8, isLarge, isSwept, 12 + 4 * more, 16]⟩
  let one : Int := if more == 0 then 1 else 0
  [of 'M' 2, of 'L' 2, of 'T' 2, of 'H' 1, of 'V' 1, of 'C' 6, of 'S' 4, of 'Q' 4, of 'Z' 0, arc 'A' (1 - one) one, arc 'A' one (1 - one)].flatMap fun one => [one, { one with letter := one.letter.toLower }]

/-- Two commands each behind the same moveto: what the first path has and the second one. -/
def paths (more : Int) : List (List Command) :=
  (commands more).flatMap fun a => (commands more).map fun b => [⟨'M', [4, 20 + 4 * more]⟩, a, b]

/-- How many paths have other commands than the text says; none if one of them stops. -/
def wrongPaths (program : Machine.Program) : Option Nat :=
  (paths 0).foldlM (init := 0) fun count path => do
    let own ← commandsIn (gives program n%"InAbsolute" [given path])
    return if own == absolutes {} path then count else count + 1

/-- How many of them have other commands at some quarters of the way to the one with the same letters. -/
def wrongBetween (program : Machine.Program) : Option Nat :=
  (((paths 0).zip (paths 3)).map fun (a, b) => (absolutes {} a, absolutes {} b)).foldlM (init := 0) fun count (a, b) => do
    let all ← [0, 1, 2, 4].mapM fun (quarters : Int) => do
      let own ← commandsIn (gives program n%"PathBetween" [given a, given b, .n quarters])
      return own == (a.zip b).map fun (p, q) => between quarters p q
    return if all.all id then count else count + 1

/-- How many of 36 pairs of lengths don't give the values in the middle of both patterns, each repeated for ever, up to where both end together. -/
def wrongDashes (program : Machine.Program) : Option Nat :=
  ((List.range 6).flatMap fun m => (List.range 6).map fun n => (m + 1, n + 1)).foldlM (init := 0) fun count ((m, n) : Nat × Nat) => do
    let first := (List.range m).map fun (i : Nat) => 2 * Int.ofNat i
    let second := (List.range n).map fun (i : Nat) => 20 + 2 * Int.ofNat (i * i)
    let .xs own := gives program n%"DashesBetween" [.xs (first.map .n), .xs (second.map .n)] | none
    let own ← own.mapM fun | .n i => some i | _ => none
    return if own == (List.range (Nat.lcm m n)).map (fun i => (first.getD (i % m) 0 + second.getD (i % n) 0) / 2) then count else count + 1

/-- spec 023 FR10, FR11 (SVG 2 §9.3.2, §13.5.6): a path is animated as the one with absolute coordinates, each parameter by itself, and patterns of dashes are as long as both together. -/
def animated_values_are_those_of_the_text (_ : Unit) : Bool :=
  let program := program []
  (paths 0).length == 484 && wrongPaths program == some 0 && wrongBetween program == some 0 && wrongDashes program == some 0

/-- How many cases each of four wrong steps changes: a vertical line that is moved by x, the radii of an arc taken for coordinates, a flag that is 1 only once nothing of the 0 is left, and a pattern that is cut at the longer one. -/
def wrongCounts (_ : Unit) : List (Option Nat) :=
  let moved (isMoved down : Cond) : Alg := DrawingTest.alg n%"MovedParameters" [n%"letter", n%"parameters", n%"x", n%"y"] [
    .let_ 1 n%"moved" (.list []),
    .forEach 2 n%"place" (.call n%"TheExclusiveRange" [int 0, .call n%"SizeOf" [x n%"parameters"]]) [
      .let_ 0x0201 n%"own" (.index (x n%"parameters") (x n%"place")),
      .if_ 0x0202 isMoved [.if_ 0x020201 down [.set 0x02020101 (x n%"own") (.prim .add [x n%"own", x n%"y"])] [.set 0x02020102 (x n%"own") (.prim .add [x n%"own", x n%"x"])]] [],
      .act 0x0203 .append [x n%"own", x n%"moved"]],
    .return_ 3 (x n%"moved")]
  let isArc : Cond := .is (x n%"letter") (text u%"A")
  let isOdd : Cond := .is (.prim .modulo [x n%"place", int 2]) (int 1)
  let byX := moved (.or [.not isArc, .compare .gt (x n%"place") (int 4)]) (.or [.and [.not isArc, isOdd], .and [isArc, .is (x n%"place") (int 6)]])
  let radii := moved (.is yes yes) (.or [isOdd, .is (x n%"letter") (text u%"V")])
  let fraction := DrawingTest.alg n%"TheInterpolatedParameter" [n%"kind", n%"from", n%"to", n%"progress"] [
    .return_ 1 (.prim .floor [.prim .add [x n%"from", .prim .mul [.prim .sub [x n%"to", x n%"from"], x n%"progress"]]])]
  let cut := DrawingTest.alg n%"RepeatedToTheSameLength" [n%"first", n%"second"] [
    .let_ 1 n%"count" (.prim .max [.call n%"SizeOf" [x n%"first"], .call n%"SizeOf" [x n%"second"]]),
    .let_ 2 n%"all" (.list []),
    .forEach 3 n%"list" (.list [x n%"first", x n%"second"]) [
      .let_ 0x0301 n%"own" (.list []),
      .forEach 0x0302 n%"i" (.call n%"TheExclusiveRange" [int 0, x n%"count"]) [.act 0x030201 .append [.index (x n%"list") (.prim .modulo [x n%"i", .call n%"SizeOf" [x n%"list"]]), x n%"own"]],
      .act 0x0303 .append [x n%"own", x n%"all"]],
    .return_ 4 (x n%"all")]
  [wrongPaths (program [byX]), wrongPaths (program [radii]), wrongBetween (program [fraction]), wrongDashes (program [cut])]

/-- spec 023 FR11, spec 005 FR13: each of the four is noticed by another number. -/
def wrong_animated_values_are_noticed (_ : Unit) : Bool := (wrongCounts ()).all fun count => count.any (0 < ·)

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) := [("animated_values_are_those_of_the_text", animated_values_are_those_of_the_text), ("wrong_animated_values_are_noticed", wrong_animated_values_are_noticed)]

end Run.AnimatedValuesTest
