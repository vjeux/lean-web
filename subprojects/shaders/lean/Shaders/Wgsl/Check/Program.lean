import Shaders.Wgsl.Check.Declaration
import Shaders.Wgsl.Check.EntryPoint
import Shaders.Wgsl.Check.Uniformity

/-!
# From the text of a module to a program

All that is done when a shader module is created (WGSL §2.1): the text is parsed, every expression gets its type, and what the text asks of whole functions and
of entry points is checked.
-/

namespace Shaders.Wgsl

/-- Why a text is no module (§2.2): “A program error occurs if the shader does not satisfy the requirements of the WGSL or WebGPU specifications.” -/
inductive ModuleError where
  | syntax (is : SyntaxError)
  | rejected (is : Rejected)
deriving Repr

/-- A module that can be used, and what is said of it all the same. -/
structure Checked where
  program : Program
  /-- Diagnostics that are no errors: “The diagnostic describes an anomaly that merits the attention of the application developer, but is not an error.” -/
  diagnostics : List Uniformity.Diagnostic
  /-- Warnings about filters whose rule nobody knows, each with its name and its place. -/
  unknownRules : List (Place × String) := []

/-- What a module has to be as a whole. -/
def checkProgram (p : Program) : Except Rejected (List Uniformity.Diagnostic) := do
  for f in p.functions do
    if !f.hasValidBehavior p.types.features.profile then throw { place := f.place, why := .behavior f.name }
  if let some (site, name) := (accessesOf p.functions).2 then throw { place := site.place, why := .aliased name }
  if !p.types.features.supported.contains .unrestricted_pointer_parameters then
    if let some site := partPassed p.functions then throw { place := site.place, why := .languageFeature .unrestricted_pointer_parameters }
  if let some (site, why) := refuseViews p.types p.functions then throw { place := site.place, why := .fault why }
  for f in p.functions do
    if let some stage := f.stage then
      if let some (place, why) := checkEntryPoint p f stage then throw { place, why }
  let diagnostics := Uniformity.diagnose p
  -- “If at least one remaining diagnostic has error severity, then: […] A program error is generated.”
  if let some d := diagnostics.find? (·.severity = .error) then throw { place := d.trigger.place, why := .notUniform d.trigger.rule }
  return diagnostics

/-- Create a shader module from its text. -/
def createModule (text : String) (support : Support := {}) : Except ModuleError Checked := do
  let tree ← (parse text support.profile).mapError .syntax
  let some module := abstract tree | throw (.rejected { place := 0, why := .unsupported "a tree that is none of the grammar" })
  let (program, notes) ← ((declareAll support module).run {}).mapError .rejected
  return { program, diagnostics := ← (checkProgram program).mapError .rejected, unknownRules := notes.unknownRules.reverse }

end Shaders.Wgsl
