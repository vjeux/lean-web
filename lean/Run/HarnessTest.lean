import Run.Harness

/-!
# What a mark does to a run

The pages themselves are in `tests/wpt/own/`, which the suite `wpt` opens: what a subtest gives that stops, and what the others see of it. Here is what the runner adds to the host of a page: a choice at each place where a run can come
back to, and nothing of what the run gives then.
-/

namespace Run.HarnessTest

open Ecma Ecma.Notation
open Run.Interfaces (M)
open Run.Harness (goesOn stopped orItsStop asOne string)

/-- What an operation of the host gives for one choice. -/
def given {S : Type} (a : HostAnswer M S Host.Choice) (x : Host.Choice) : Option (Value M × M.Store × S) := match a with
  | .value v σ s => some (v, σ, s)
  | .choose f => f x
  | _ => none

/-- spec 004 FR2, spec 014 FR3: work that comes to its turn is the same with a mark as without one, as long as nothing stops. -/
theorem a_mark_changes_nothing (whose : String) (a : HostAnswer M Harness.State Host.Choice) (h : ∀ f, a ≠ .choose f) : given (orItsStop whose a) goesOn = given a goesOn := by
  cases a with
  | value v σ s => cases v <;> rfl
  | call => rfl
  | choose f => exact (h f rfl).elim
  | stop => rfl

/-- spec 004 FR2: work that stopped is done in place of itself by the news of it: the same task, whose steps tell the page why. -/
theorem stopped_work_tells_why (whose why : String) (task : Ref) (σ : M.Store) (s : Harness.State) :
    given (orItsStop whose (.value (.record task) σ s)) (stopped why) =
      some (.record task, M.setField σ task n%"steps" (.closure n%"Wpt.Tell" [string why, string whose]), s) := rfl

/-- spec 004 FR2: the steps that a mark is around have the text's name with `Wpt.` before it. -/
theorem names_of_what_is_marked : Harness.marked.map (fun a => Harness.itself a.id) =
    [n%"Wpt.ScriptEvaluation", n%"Wpt.InvokeACallbackFunction", n%"Wpt.CallAUserObjectsOperation", n%"Wpt.TreeConstructionDispatcher"] := by decide +kernel

/-- spec 004 FR2: each operation with a mark is one of the texts, with as many parameters, and nobody else has the name that its steps get. -/
theorem marks_are_around_steps_of_the_texts :
    Harness.marked.map (fun a => (Page.language :: Page.webs).filterMap fun p =>
      match p.algs.find? a.id, p.algs.find? (Harness.itself a.id) with
      | some own, none => some (own.params.length == a.params.length)
      | none, none => none
      | _, some _ => some false) = [[true], [true], [true], [true]] := by decide +kernel

/-- spec 004 FR2: the steps around a mark end with what the text's steps gave. -/
theorem marks_end_with_the_result : Harness.marked.all (fun a => match a.body with
    | .steps steps => match steps.reverse with
      | .return_ _ (.var x) :: .perform _ (.call ends []) :: _ => Nat.beq x n%"result" && Nat.beq ends n%"HostWorkEnds"
      | _ => false
    | _ => false) = true := by decide +kernel

end Run.HarnessTest
