import Fonts.Metrics
import Fonts.Rules.Cff
import Fonts.Rules.Layout

/-!
# All rules together

What a font says to every rule that the pages of OpenType and Adobe's notes have for the makers of fonts.
-/

namespace Fonts.Rules

/-- All rules of all texts. -/
def everything : List Rule := all ++ ofOs2 ++ ofRecom ++ ofCff2 ++ ofCff ++ ofFeatures

/-- The rules that a font breaks, by their sentences. -/
def broken (f : Font) (strength : Strength := .must) : List String :=
  (everything.filter fun r => r.strength = strength && r.verdict f = .broken).map (·.source)

/-- The rules that nobody can hold a font to, since something that they are about cannot be read, each with why. -/
def unreadable (f : Font) : List (String × Fault) := everything.filterMap fun r => match r.verdict f with
  | .unreadable why => some (r.source, why)
  | _ => none

/-- spec 064 FR2: no sentence has two rules, so that its name says which one a font breaks. -/
theorem each_sentence_once : (everything.map (·.source)).Nodup := by decide +kernel

/-- spec 064 FR3: no registered axis and no registered metadata has a tag that a foundry can take (`dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/8`,
`meta#metadata-tags/7`).
[`dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/9`] -/
theorem registered_tags_are_not_private : (Registry.axes.map (·.1) ++ Registry.metadata.map (·.1)).all (fun tag => !isPrivateTag (.of tag)) = true := by decide +kernel

end Fonts.Rules
