import Lean.Elab.Tactic

/-!
# One step of an evaluation at a time

A goal about what a function of the machine gives ends with its call. `unfold_eval` puts the function's definition there, so that the next `split` sees what it asks first; it fails where the call is a
result already, or a question. `at_result` and `at_question` say which of the two it is, without unfolding a function. The kernel checks what comes of these, as with every tactic.
-/

namespace EcmaEngine.Additions

open Lean Elab Tactic Meta in
/-- Unfolds the function that the evaluation begins with. -/
elab "unfold_eval" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  let e := args.back!.headBeta
  let e' ← whnfCore e
  if e' != e then
    replaceMainGoal [← g.change (mkAppN t.getAppFn (args.pop.push e'))]
    return
  let .const n _ := e.getAppFn | throwError "no function"
  if (← getEnv).isConstructor n then throwError "a result"
  if ← isMatcher n then throwError "a match"
  let some e' ← unfoldDefinition? e | throwError "not unfolded"
  replaceMainGoal [← g.change (mkAppN t.getAppFn (args.pop.push e'.headBeta))]

open Lean Elab Tactic Meta in
/-- What the evaluation begins with, as far as that can be seen without unfolding a function. -/
def beginning : TacticM Name := withMainContext do
  let .const n _ := (← whnfCore (← instantiateMVars (← (← getMainGoal).getType)).getAppArgs.back!).getAppFn | throwError "no function"
  return n

open Lean Elab Tactic Meta in
/-- Goes on where the evaluation has come to a result, and fails elsewhere. -/
elab "at_result" : tactic => do unless (← getEnv).isConstructor (← beginning) do throwError "no result"

open Lean Elab Tactic Meta in
/-- Goes on where the evaluation asks which form something has, and fails elsewhere. -/
elab "at_question" : tactic => do unless ← isMatcher (← beginning) do throwError "no question"

end EcmaEngine.Additions
