import Run.VerticesTest
import Web.Gen.Dom.R202612.Program
import Web.Gen.SmilAnimation.R20010904.Program

/-!
# The intervals that an animation plays, beside SMIL's own pseudo-code

SMIL Animation has code for the intervals of an element: `getFirstInterval` and `getNextInterval` (3.6.8). It is written down here once more, in whole seconds and without anything that changes while a document
plays. The steps of `spec-data/smil-animation/` do the same with lists of instance times, notices to other elements and a clock that goes on. Each combination of some begins, ends, durations and ways to restart
is played by both, second for second, with another animation that begins when the first one ends. `tests/operations/animation.js` has such animations beside Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2.
-/

namespace Run.IntervalsTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-- A time as the code compares them: INDEFINITE is later than every number, and UNRESOLVED than both. -/
inductive Time where
  | second (n : Int)
  | indefinite
  | unresolved
deriving BEq

def Time.isBefore : Time → Time → Bool
  | .second a, .second b => a < b
  | .second _, _ | .indefinite, .unresolved => true
  | _, _ => false

inductive Restart where
  | always
  | whenNotActive
  | never
deriving BEq

/-- The attributes of an animation: its begins and its ends, both in order, `dur`, and `restart`. Without `end` there are no ends, and without `dur` it is indefinite. -/
structure Given where
  begins : List Int
  ends : Option (List Time)
  dur : Option Int
  restart : Restart

/-- An interval with the end that it has while it waits, and the one that it has while it plays, which a restart can make earlier. -/
structure Interval where
  begin : Int
  planned : Time
  end_ : Time

/-- `calcActiveEnd` (3.3.4), without repeats, `min` and `max`. -/
def Given.activeEnd (g : Given) (b : Int) : Time → Time
  | .second e => match g.dur with
    | some d => .second (b + min d (e - b))
    | none => .second e
  | _ => match g.dur with
    | some d => .second (b + d)
    | none => .indefinite

/-- `tempEnd` for a `tempBegin`, or nothing, which is the code's FAILURE. An end that is the begin isn't taken a second time. -/
def Given.endFor (g : Given) (b : Int) (isUsed : Time → Bool) : Option Time := do
  let some ends := g.ends | return g.activeEnd b .unresolved
  if ends.isEmpty then return g.activeEnd b .unresolved
  let e ← ends.find? (!·.isBefore (.second b))
  let e ← if e == .second b && isUsed e then ends.find? e.isBefore else some e
  return g.activeEnd b e

/-- `getFirstInterval`, whose loop goes through the begins at most. -/
def Given.first (g : Given) : (fuel : Nat) → (beginAfter : Option Int) → (used : List Time) → Option (Int × Time)
  | 0, _, _ => none
  | fuel + 1, beginAfter, used => do
    let b ← g.begins.find? fun b => beginAfter.all (· ≤ b)
    let e ← g.endFor b used.contains
    if (Time.second 0).isBefore e then return (b, e)
    if g.restart == .never then none
    let .second e := e | none
    g.first fuel (some e) (.second e :: used)

/-- `getNextInterval`, when the last one has ended. -/
def Given.next (g : Given) (ended : Int) : Option (Int × Time) := do
  if g.restart == .never then none
  let b ← g.begins.find? (ended ≤ ·)
  return (b, ← g.endFor b (· == .second ended))

/-- All intervals from one on: with `always` the next begin ends each of them once it plays (3.6.8, “Active time”). -/
def Given.from (g : Given) : (fuel : Nat) → Option (Int × Time) → List Interval
  | 0, _ | _, none => []
  | fuel + 1, some (b, planned) =>
    let again := if g.restart == .always then g.begins.find? fun t => b < t && (Time.second t).isBefore planned else none
    let e := (again.map Time.second).getD planned
    { begin := b, planned, end_ := e } :: match e with
      | .second e => g.from fuel (g.next e)
      | _ => []

def Given.intervals (g : Given) : List Interval := g.from 12 (g.first 12 none [])

/-- What an animation is at a second: whether it plays, and the begin and the end that its interval has then, if there is one. -/
abbrev State := Option (Bool × Int × Time)

def stateAt (second : Int) (intervals : List Interval) : State :=
  (intervals.find? fun i => (Time.second second).isBefore i.end_).map fun i => if i.begin ≤ second then (true, i.begin, i.end_) else (false, i.begin, i.planned)

/-- The begins at a second of an animation that begins a second behind each end of another one: each interval of that is there from when the last one has ended, with the end that it has then. -/
def beginsBehind (second : Int) : List Interval → List Int
  | [] => []
  | i :: more => match if i.begin ≤ second then i.end_ else i.planned with
    | .second e => (e + 1) :: if (Time.second second).isBefore i.end_ then [] else beginsBehind second more
    | _ => []

/-! ## The same for the steps -/

def seconds : Nat := 9

def secondsText (n : Int) : Utf16 := .ofString s!"{n}s"

def listText (all : List Utf16) : Utf16 := .ofUnits ((all.map (·.units)).intersperse (Utf16.ofString ";").units).flatten

/-- An attribute of an element. -/
def attr (name : String) (value : Utf16) : V := .r n%"Record" [(n%"namespace", .null), (n%"local name", .s (.ofString name)), (n%"value", .s value)]

def Given.attributes (g : Given) : List V :=
  [attr "begin" (listText (g.begins.map secondsText))] ++
  (g.ends.map fun ends => attr "end" (listText (ends.map fun | .second n => secondsText n | _ => .ofString "indefinite"))).toList ++
  (g.dur.map fun d => attr "dur" (secondsText d)).toList ++
  [attr "restart" (.ofString (match g.restart with | .always => "always" | .whenNotActive => "whenNotActive" | .never => "never"))]

def none_ : Expr := .lit (.enum n%"none")

/-- Plays two elements by their attributes, and has of each second whether each of them is active, and the begin and the end of its current interval. The clock is one of a seek, so that no events are raised. -/
def plays : Alg := DrawingTest.alg n%"Plays" [n%"first", n%"second"] [
  .let_ 1 n%"a" (.record n%"Record" [n%"id", n%"attribute list", n%"timing"] [text u%"a", x n%"first", none_]),
  .let_ 2 n%"b" (.record n%"Record" [n%"id", n%"attribute list", n%"timing"] [text u%"b", x n%"second", none_]),
  .let_ 3 n%"elements" (.list [x n%"a", x n%"b"]),
  .set 4 (.field (x n%"a") n%"elements") (x n%"elements"),
  .set 5 (.field (x n%"b") n%"elements") (x n%"elements"),
  .let_ 6 n%"timeline" (.record n%"animation timeline"
    [n%"elements", n%"timings", n%"time", n%"has begun", n%"is paused", n%"is advancing", n%"is seeking", n%"events to raise"] [x n%"elements", .list [], int 0, no, no, no, yes, .list []]),
  .perform 7 (.call n%"StartTheTimeline" [x n%"timeline"]),
  .let_ 8 n%"states" (.list []),
  .forEach 9 n%"t" (.list ((List.range seconds).map fun (t : Nat) => int (Int.ofNat t))) [
    .perform 0x0901 (.call n%"AdvanceTheTimelineTo" [x n%"timeline", x n%"t"]),
    .forEach 0x0902 n%"one" (x n%"elements") [
      .let_ 0x090201 n%"timing" (.field (x n%"one") n%"timing"),
      .let_ 0x090202 n%"interval" (.field (x n%"timing") n%"current interval"),
      .if_ 0x090203 (.is (x n%"interval") none_) [.act 0x09020301 .append [.list [], x n%"states"]] [
        .act 0x09020302 .append [.list [.field (x n%"timing") n%"is active", .field (x n%"interval") n%"begin", .field (x n%"interval") n%"end"], x n%"states"]]]],
  .return_ 10 (x n%"states")]

/-- The element with an ID, among those of the same clock. -/
def named : Alg := DrawingTest.alg n%"TheElementNamedBy" [n%"id", n%"element"] [
  .forEach 1 n%"one" (.field (x n%"element") n%"elements") [.if_ 2 (.is (.field (x n%"one") n%"id") (x n%"id")) [.return_ 3 (x n%"one")] []],
  .return_ 4 (.lit .null)]
def idOf : Alg := DrawingTest.alg n%"ElementID" [n%"element"] [.return_ 1 (.field (x n%"element") n%"id")]

/-- A number of one digit, which is all that the cases have. -/
def digit : Alg := DrawingTest.alg n%"TheDecimalValueOf" [n%"text"] [.return_ 1 (.prim .sub [.call n%"CodePointWithIndex" [x n%"text", int 0], int 48])]

/-- What SVG does when the clock moves: nothing here, where nobody looks at a value. -/
def shown : Alg := DrawingTest.alg n%"ShowTheAnimationsOf" [n%"timeline"] [.return_ 1 (.lit (.enum n%"unused"))]

/-- SMIL's steps with these, those of DOM that read an attribute, and what they call of ECMA-262. -/
def given : List Alg := [plays, named, idOf, digit, shown] ++ ([n%"AttributeWith"].filterMap Web.Gen.Dom.R202612.program.algs.find?) ++
  (Web.Gen.SmilAnimation.R20010904.program.algs.toList.map (·.2)).filter (fun a => a.id != named.id) ++
  [n%"StringToCodePoints", n%"CodePointAt", n%"CodePointsToString", n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint"].filterMap Ecma.Gen.Es2026.program.algs.find?
def program (_ : Unit) : Machine.Program := programWith given

/-- The steps with one of them changed. -/
def programWithout (wrong : Alg) : Machine.Program := programWith (wrong :: given.filter (·.id != wrong.id))

/-- Every combination of up to two of four begins and of up to two of four ends, one of which is indefinite, with three durations and the three ways to restart. -/
def cases : List Given :=
  (pairs [-2, 0, 2, 3]).flatMap fun begins =>
  (none :: (pairs [.second (-1), .second 2, .second 4, .indefinite]).map some).flatMap fun ends =>
  [some 1, some 3, none].flatMap fun dur =>
  [.always, .whenNotActive, .never].map fun restart => { begins, ends, dur, restart }
where
  pairs {α : Type} (all : List α) : List (List α) := (all.map fun one => [one]) ++ (all.zipIdx.flatMap fun (one, i) => (all.drop (i + 1)).map fun other => [one, other])

/-- The other animation: a second behind the end of each interval it begins, for three seconds. -/
def other : List V := [attr "begin" (.ofString "a.end + 1s"), attr "dur" (.ofString "3s")]

/-- Whether a state of the steps is one of the code. -/
def isState : State → V → Bool
  | none, .xs [] => true
  | some (active, b, e), .xs [.b own, .n begin, end_] => active == own && decide (b = begin) && match e, end_ with
    | .second n, .n m => decide (n = m)
    | .indefinite, .e name => name == n%"indefinite"
    | _, _ => false
  | _, _ => false

/-- Whether both animations play as the code says, each second. -/
def isAsWritten (program : Machine.Program) (one : Given) : Bool :=
  let first := one.intervals
  let expected := (List.range seconds).flatMap fun (t : Nat) =>
    [stateAt t first, stateAt t ({ begins := beginsBehind t first, ends := none, dur := some 3, restart := .always } : Given).intervals]
  match gives program n%"Plays" [.xs one.attributes, .xs other] with
  | .xs states => states.length == expected.length && (expected.zip states).all fun (code, steps) => isState code steps
  | _ => false

def wrongOnes (program : Machine.Program) : Nat := (cases.filter (!isAsWritten program ·)).length

/-- spec 023 FR11 (SMIL Animation §3.6.8): every combination plays the intervals that the text's own code gives, and what depends on them begins when they end. -/
def intervals_are_those_of_the_text (_ : Unit) : Bool := cases.length == 990 && wrongOnes (program ()) == 0

/-- In how many cases it shows that a begin is looked for only behind a time and not at it, that a begin doesn't end the interval that plays, and that nobody is told of a changed end. -/
def wrongCounts (_ : Unit) : List Nat :=
  let later := DrawingTest.alg n%"TheFirstTimeFrom" [n%"times", n%"from"] [
    .forEach 1 n%"time" (x n%"times") [.if_ 2 (.and [.isA (x n%"time") (.kind .mathematicalValue), .or [.is (x n%"from") (.lit (.enum n%"the start")), .compare .gt (x n%"time") (x n%"from")]]) [.return_ 3 (x n%"time")] []],
    .return_ 4 none_]
  let uncut := DrawingTest.alg n%"CutShortByARestart" [n%"timing", n%"interval"] [.return_ 1 (.lit (.enum n%"unused"))]
  let untold := DrawingTest.alg n%"PropagateAChangeOf" [n%"timing", n%"visited"] [.return_ 1 (.lit (.enum n%"unused"))]
  [later, uncut, untold].map (fun wrong => wrongOnes (programWithout wrong))

/-- spec 023 FR11, spec 005 FR13: each of the three is noticed. -/
def wrong_intervals_are_noticed (_ : Unit) : Bool := wrongCounts () == [174, 130, 38]

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) := [("intervals_are_those_of_the_text", intervals_are_those_of_the_text), ("wrong_intervals_are_noticed", wrong_intervals_are_noticed)]

end Run.IntervalsTest
