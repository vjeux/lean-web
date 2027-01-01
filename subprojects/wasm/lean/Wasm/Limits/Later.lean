import Wasm.Limits.Modules
import Wasm.Validation.Modules

/-!
# Functions that are validated later

"An implementation may defer validation of individual functions until they are first invoked. If a function turns out to be invalid, then the invocation, and every consecutive call to the same function, results in a trap"
(`appendix/implementation.rst`, Validation). So with a module that is valid but for some functions, another one runs, in which these trap (spec 016 FR13). That it is the one that the appendix describes is `Validation.later_iff`.
-/

namespace Wasm

namespace Validation

/-- The module that runs when the code of each function is only looked at when it is called, and its type; or the condition that something else of the module does not meet. -/
def validateLater (m : Module) : V (Module × ModuleType) := do
  let (C, _) ← surroundings m
  let m' := { m with funcs := m.funcs.map fun f => match function C f with | .ok _ => f | .error _ => Limit.trapping f }
  pure (m', ← validate m')

end Validation

/-- The same with the proposals that are on, as in `validate`. -/
def validateLater (m : Module) (f : Features := {}) : Except Validation.Invalid (Module × ModuleType) := do
  match f.missing m with
  | some p => throw (.needs p)
  | none => match m.legacyBeside with
    | some what => throw (.legacyBeside what)
    | none => Validation.validateLater m

end Wasm
