import Lean.Elab.Tactic

/-!
# One step of an evaluation at a time

A goal about what a function of the machine gives ends with its call. `unfold_eval` puts the function's definition there, so that the next `split` sees what it asks first; it fails where the call is a
result already, or a question. The kernel checks what comes of it, as with every tactic.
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

end EcmaEngine.Additions
