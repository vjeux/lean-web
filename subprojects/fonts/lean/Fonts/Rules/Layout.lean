import Fonts.Layout.Shape
import Fonts.Rules.Rule

/-!
# What the pages about features ask of a font

Of `cv01` to `cv99`, whose parameters name the forms that a user can choose among (`features_ae#tag-cv01--cv99`), and of `rvrn`, which a client can apply without looking at scripts and languages (`features_pt#tag-rvrn`).
-/

namespace Fonts.Rules

open Common Layout

/-- The features of `GSUB` with a tag, in the order of their records, each with its number. -/
private def substitutions? (f : Font) : Read (Option Choices) := do
  let some (_, h) ← f.known? (.of "GSUB") Gsub.Header.read | return none
  let some scripts ← h.scriptListOffset.get? | return none
  let some features ← h.featureListOffset.get? | return none
  let variations? ← match h.featureVariationsOffset with
    | some l => l.get?
    | none => pure none
  return some { scripts, features, variations? }

/-- The forms that a lookup has for each of its glyphs: as many as it gives for an alternate substitution, and one for a plain one. -/
private def formsOf (all : Array (Step Gsub.LookupSubtable)) (lookup : Nat) : Read (List Nat) := do
  let some step := all[lookup]? | return []
  step.subtables.flatMapM fun
    | .alternate (.format1 t) => do (← list t.alternateSetOffsets).mapM fun l => return ((← l.get?).map (·.glyphCount)).getD 0
    | .single _ => return [1]
    | _ => return []

/-- Every feature of `GSUB` for a variant of characters, with its parameters and the forms that its lookups have for their glyphs. -/
private def variants? (f : Font) : Read (Option (List (CharacterVariantParams × List Nat))) := do
  let some c ← substitutions? f | return none
  let some (_, h) ← f.known? (.of "GSUB") Gsub.Header.read | return none
  let all ← match ← h.lookupListOffset.get? with
    | some l => steps l.lookupOffsets
    | none => pure #[]
  let own ← (← list c.features.featureRecords).filterMapM fun r => do
    if !Layout.ofCharacters r.featureTag.toString then return none
    let some feature ← r.featureOffset.get? | return none
    let some own ← feature.featureParamsOffset.read? CharacterVariantParams.read | return none
    return some (own, ← (← list feature.lookupListIndices).flatMapM (formsOf all))
  return if own.isEmpty then none else some own

/-- What a font has for `rvrn`: the number of the first record with this tag, and the features of the default language of the script `DFLT`. -/
private def required? (f : Font) : Read (Option (Nat × List Nat)) := do
  let some c ← substitutions? f | return none
  let records ← list c.features.featureRecords
  let some first := records.findIdx? (·.featureTag = .of "rvrn") | return none
  let some r := (← list c.scripts.scriptRecords).find? (·.scriptTag = .of "DFLT") | return none
  let some script ← r.scriptOffset.get? | return none
  let some l ← script.defaultLangSysOffset.get? | return none
  let own := (← list l.featureIndices).filter fun k => records[k]?.any (·.featureTag = .of "rvrn")
  return if own.isEmpty then none else some (first, own)

/-- What the pages about features ask of a font. -/
def ofFeatures : List Rule := [
  .about variants? "features_ae#tag-cv01--cv99/35" (fun _ all => return all.all fun (own, forms) => forms.all (own.numNamedParameters ≤ ·)) .should,
  -- without names nothing is said of the first one
  .about variants? "features_ae#tag-cv01--cv99/39" (fun _ all => return all.all fun (own, _) => own.numNamedParameters = 0 || own.firstParamUiLabelNameId + own.numNamedParameters - 1 ≤ 32767) .should,
  .about required? "features_pt#tag-rvrn/21" (fun _ (first, own) => return own.contains first) .should]

end Fonts.Rules
