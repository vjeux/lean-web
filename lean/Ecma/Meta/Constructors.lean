import Lean.Elab.Term

/-!
# The names of constructors

`constructors_of% T` is the list of the names of the constructors of `T`, in their order, as Lean has them: `T.ctorIdx x` says which one is that of `x`. `Repr` says a name too, by way of `Std.Format`, which has a
`partial` function, so no theorem may reach that.
-/

namespace Ecma.Meta

open Lean Elab Term

elab "constructors_of% " id:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let some (.inductInfo info) := (← getEnv).find? name | throwErrorAt id "{name} is no inductive type"
  return toExpr (info.ctors.map fun c => c.getString!)

end Ecma.Meta
