import Codecs.Notation.Collected
import Codecs.Notation.Test

/-!
# Tests of a run that goes on behind what does not hold

A program that notes the conditions that do not hold does the steps behind them, too, and says each of them by its place (spec 068 FR9).
-/

namespace Codecs.Notation.CollectedTest

open Codecs.Notation.Test

/-- What a program leaves in `A`, and the places that it noted. -/
def collecting (body : List Stmt) (others : List Routine := []) : Option (Int × List String) :=
  let (p, places) := (program (routine "f" body :: others)).collecting
  match p.link with
  | .error _ => none
  | .ok l =>
    let s := l.call "f" [] l.start
    let (low, items, _) := (l.array broken s).allNumbers
    some ((l.number "A" s).getD nothing, ((List.range items.size).filter fun n => items[n]? == some 1).filterMap fun n => places[n - low]?)

local infix:20 " ≔ " => Expr.is

/-- spec 068 FR9: a run goes on behind a condition that does not hold, and one that holds is not noted. -/
def runs_go_on_behind_what_does_not_hold : Bool :=
  let body (a : Nat) := [A ≔ .num a, .said "1/1" [.require (.between .gt A (.num 1))], .said "1/2" [.require (.between .gt A (.num 2))], .step (.after A true)]
  collecting (body 1) == some (2, ["1/1", "1/2"]) && collecting (body 2) == some (3, ["1/2"]) && collecting (body 3) == some (4, [])
#guard runs_go_on_behind_what_does_not_hold

/-- spec 068 FR9: a condition inside of a loop or a case, or of another function, is noted once, and one without a place by the name of its function. -/
def conditions_inside_are_noted : Bool :=
  let other := routine "g" [.require (.between .lt A (.num 2))]
  collecting [A ≔ .num 0, .whileLoop (.between .lt A (.num 4)) (.block [.step (.after A true), .said "2/1" [.require (.between .lt A (.num 3))]]), .step (.call "g" [])] [other]
    == some (4, ["2/1", "g"])
#guard conditions_inside_are_noted

end Codecs.Notation.CollectedTest
