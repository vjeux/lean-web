import Codecs.Notation.Noted
import Codecs.Notation.Test

/-!
# Tests of what a run notes

A program that notes its steps does the same as the one without notes, and notes exactly the steps that it does (spec 006 FR16, spec 068 FR21).
-/

namespace Codecs.Notation.NotedTest

open Codecs.Notation.Test

/-- What a program leaves, and the numbers that it noted. -/
def noting (routines : List Routine) : Except String (Int × Int × List Nat) := do
  let l ← (program routines).noting.link
  let s := l.call "f" [] l.start
  let (low, items, _) := (l.array noted s).allNumbers
  let own := (List.range items.size).filter fun n => items[n]? == some 1
  return ((l.number "A" s).getD nothing, (l.number "B" s).getD nothing, own.map (· - low))

/-- What one function leaves without notes and with them, when both are the same, and what is noted. -/
def noted? (body : List Stmt) (others : List Routine := []) : Option (List Nat) :=
  match ends (routine "f" body :: others), noting (routine "f" body :: others) with
  | .ok (a, b, _, _), .ok (c, d, own) => if a = c && b = d then some own else none
  | _, _ => none

local infix:20 " ≔ " => Expr.is

/-- spec 006 FR16, spec 068 FR21: 0 is the call. A case has a number for each of its two sides and one for its condition, which is noted when it holds; a step has one. -/
def cases_are_noted : Bool :=
  let body (a : Nat) := [A ≔ .num a, .branch (.between .gt A (.num 1)) (B ≔ .num 2) (B ≔ .num 3)]
  noted? (body 5) == some [0, 1, 2, 4, 5] && noted? (body 0) == some [0, 1, 3, 6]
#guard cases_are_noted

/-- spec 006 FR16, spec 068 FR21: each part of a condition is noted by itself, and one that is not asked any more is not. -/
def conditions_are_noted_in_parts : Bool :=
  let body (a b : Nat) := [A ≔ .num a, B ≔ .num b, .require (.between .or (.between .eq A (.num 1)) (.between .eq B (.num 1)))]
  noted? (body 1 1) == some [0, 1, 2, 3, 4, 5] && noted? (body 0 1) == some [0, 1, 2, 3, 4, 6]
#guard conditions_are_noted_in_parts

/-- spec 006 FR16, spec 068 FR21: a choice notes the side that it takes, also one between arrays, and a loop that never turns notes nothing of what it does. -/
def choices_and_loops_are_noted : Bool :=
  let choose (a : Nat) := [A ≔ .num a, B ≔ .choice (.between .eq A (.num 1)) (.num 7) (.num 9)]
  noted? (choose 1) == some [0, 1, 2, 3] && noted? (choose 0) == some [0, 1, 2, 4]
    && noted? [A ≔ .num 0, .whileLoop (.between .lt A (.num 0)) (B ≔ .num 1)] == some [0, 1]
    && noted? [A ≔ .num 0, .whileLoop (.between .lt A (.num 2)) (.step (.after A true))] == some [0, 1, 2, 3, 4]
#guard choices_and_loops_are_noted

/-- spec 006 FR16, spec 068 FR21: a step that stops the run is not noted, nor what stands behind it, and each function begins at its own number. -/
def what_stops_is_not_noted : Bool :=
  let other := routine "g" [B ≔ .num 1]
  noted? [A ≔ .num 1, .require (.num 0), B ≔ .num 2] == some [0, 1]
    && noted? [.step (.call "g" [])] [other] == some [0, 1, 2, 3]
    && (program [routine "f" [.step (.call "g" [])], other]).firstNumbers == [("f", 0), ("g", 2)]
#guard what_stops_is_not_noted

end Codecs.Notation.NotedTest
