import Fonts.Layout.Glyphs
import Fonts.Gen.Gsub
import Fonts.Gen.Gpos

/-!
# Which features and lookups a text has

How `GSUB` and `GPOS` are asked for a script and a language (`chapter2#scriptlist-table` to `chapter2#featuretablesubstitution-table`), step
by step as `gsub#gsub-table-organization/10` and `gpos#gpos-table-organization/10` say it: the script, the language or what the script has for
all others, the features that it names, others in their place for some instances (`gsub#gsub-table-organization/15`,
`gpos#gpos-table-organization/15`), and their lookups in the order of the font's list.
-/

namespace Fonts.Layout

open Common

/-- What `GSUB` and `GPOS` have in common, and the features that conditions put in the place of others. -/
structure Choices where
  scripts : ScriptList
  features : FeatureList
  variations? : Option FeatureVariations := none

/-- The features of a language: the one that is always on, and those that can be chosen, by their numbers. -/
structure Language where
  required? : Option Nat := none
  features : List Nat := []
deriving Repr, DecidableEq, Inhabited

/-- A language system: number 0xFFFF is no required feature (`chapter2#language-system-table`). -/
def Language.of (l : LangSys) : Read Language := do
  return { required? := if l.requiredFeatureIndex = 0xFFFF then none else some l.requiredFeatureIndex
           features := (← l.featureIndices.toArray).toList }

namespace Choices

/-- The table of a script: that of the first tag that the font has, or else that of `DFLT` (`chapter2#scriptlist-table/11`). A script can have
several tags, the newest one first. -/
def record? (c : Choices) (tags : List Tag) : Read (Option ScriptRecord) := do
  let records := (← c.scripts.scriptRecords.toArray).toList
  return (tags ++ [Tag.of "DFLT"]).findSome? fun tag => records.find? fun r => r.scriptTag = tag

def script? (c : Choices) (tags : List Tag) : Read (Option Script) := do
  let some r ← c.record? tags | return none
  r.scriptOffset.get?

/-- The features of a text, by its script and its language (`script-standard#appendix-writing-system-tags/1`, `script-thaana#appendix-a-writing-system-tags/1`, `script-lao#appendix-a-writing-system-tags/1`): those of the
language if the script has it, also with `DFLT` (`chapter2#scriptlist-table/20`), and otherwise those that the script has for all languages (`chapter2#script-table`, `script-standard#appendix-writing-system-tags/7`,
`script-thaana#appendix-a-writing-system-tags/6`, `script-lao#appendix-a-writing-system-tags/6`). Those of a language stand for all of its features: nothing of the others counts beside them
(`chapter2#example-3-featurelist-table-and-feature-table/13`). -/
def language (c : Choices) (scripts languages : List Tag) : Read Language := do
  let some s ← c.script? scripts | return {}
  let records := (← s.langSysRecords.toArray).toList
  match languages.findSome? fun tag => records.find? fun r => r.langSysTag = tag with
  | some r => Language.of (← r.langSysOffset.get)
  | none => match ← s.defaultLangSysOffset.get? with
    | some l => Language.of l
    | none => return {}

/-- The features of a text, and beside them those with some tags that its script lacks, from anywhere in the font: the page has only those of the script (`chapter2#script-table`), and an engine can look
farther (`Layout.Profile.looksUpEverywhere`). Of several with one tag it is the first. -/
def withOthers (c : Choices) (l : Language) (tags : List String) : Read Language := do
  let all := (← c.features.featureRecords.toArray).toList.map (·.featureTag)
  let own := l.features.filterMap (all[·]?)
  let more := tags.filterMap fun tag => if own.contains (Tag.of tag) then none else all.findIdx? (· = Tag.of tag)
  return { l with features := l.features ++ more }

/-- Whether a condition holds for an instance: the value of an axis is in a range, both ends included. One in a format that nobody knows does
not (`chapter2#condition-table/5`), and one about an axis that the font does not have
(`chapter2#condition-table-format-1-font-variation-axis-range/3`) says so with `none`: its record is left out. -/
def holds (instance_ : Array Int) (axisCount : Nat) (l : Link Condition) : Read (Option Bool) := do
  let some c ← orUnknown (some <$> l.get) | return some false
  match c with
  | .format1 c =>
    if c.axisIndex ≥ axisCount then return none
    let value := instance_[c.axisIndex]?.getD 0
    return some (c.filterRangeMinValue ≤ value ∧ value ≤ c.filterRangeMaxValue)
where
  orUnknown {α : Type} : Read (Option α) → Read (Option α)
    | .error (.broken _) => .ok none
    | r => r

/-- The features that an instance has in the place of others, by their numbers: those of the first record whose conditions all hold
(`chapter2#conditionset-table/4`, `chapter2#featurevariations-table/20`). One without conditions always holds, and one whose substitutions have
a version that is not known is passed over. -/
def replaced (c : Choices) (instance_ : Array Int) (axisCount : Nat) : Read (List (Nat × Feature)) := do
  let some v := c.variations? | return []
  let records := (← v.featureVariationRecords.toArray).toList
  let rec first : List FeatureVariationRecord → Read (List (Nat × Feature))
    | [] => return []
    | r :: rest => do
      let conditions ← match ← r.conditionSetOffset.get? with
        | some set => pure (← set.conditionOffsets.toArray).toList
        | none => pure []
      let all ← conditions.mapM (holds instance_ axisCount)
      if !all.all (· == some true) then return ← first rest
      if r.featureTableSubstitutionOffset.isNull then return []
      match ← ifKnown r.featureTableSubstitutionOffset.get with
      | none => first rest
      | some t => (← t.substitutions.toArray).toList.mapM fun s => return (s.featureIndex, ← s.alternateFeatureOffset.get)
  first records

/-- The features of any text for a client that looks at no scripts and languages: `rvrn` alone, by the first record with this tag (`features_pt#tag-rvrn/21,22`). -/
def withoutScripts (c : Choices) : Read Language := do
  return { features := ((← c.features.featureRecords.toArray).toList.findIdx? (·.featureTag = .of "rvrn")).toList }

/-- A feature by its number, with its tag, which it keeps when another table takes its place. The first substitution with its number counts
(`chapter2#featuretablesubstitution-table`): they are in the order of the numbers (`chapter2#featuretablesubstitution-table/5`), and a search
that ends at a higher one finds the same. -/
def feature? (c : Choices) (others : List (Nat × Feature)) (k : Nat) : Read (Option (Tag × Feature)) := do
  if k ≥ c.features.featureCount then return none
  let r ← c.features.featureRecords.get k
  match others.find? (·.1 = k) with
  | some (_, f) => return some (r.featureTag, f)
  | none => return (← r.featureOffset.get?).map (r.featureTag, ·)

/-- The lookups of some features that are applied together, each with the features that have it, in the order of the font's list whatever
feature they are of (`chapter2#overview-1/17`, `chapter2#lookuplist-table`). `none` stands for the required feature. -/
def lookups (c : Choices) (l : Language) (others : List (Nat × Feature)) (isAsked : Option Tag → Bool) :
    Read (List (Nat × List (Option Tag))) := do
  let required : List (Option Tag × Feature) ← match l.required? with
    | some k => do
      let f ← c.feature? others k
      pure <| (f.filter fun _ => isAsked none).toList.map fun (_, f) => (none, f)
    | none => pure []
  let chosen : List (Option Tag × Feature) ← l.features.filterMapM fun k => do
    return ((← c.feature? others k).filter fun f => isAsked (some f.1)).map fun (tag, f) => (some tag, f)
  let each ← (required ++ chosen).mapM fun (tag, f) => return (← f.lookupListIndices.toArray).toList.map (·, tag)
  return each.flatten.foldl (fun all (k, tag) => insert k tag all) []
where
  insert (k : Nat) (tag : Option Tag) : List (Nat × List (Option Tag)) → List (Nat × List (Option Tag))
    | [] => [(k, [tag])]
    | (j, tags) :: rest =>
      if k < j then (k, [tag]) :: (j, tags) :: rest
      else if k = j then (j, if tags.contains tag then tags else tags ++ [tag]) :: rest
      else (j, tags) :: insert k tag rest

/-- The tag of the feature that a language always has (`chapter2#language-system-table`). -/
def requiredTag? (c : Choices) (l : Language) : Read (Option Tag) := do
  match l.required? with
  | some k => return (← c.feature? [] k).map (·.1)
  | none => return none

/-- The tags of all features that a text can have. -/
def tags (c : Choices) (l : Language) : Read (List Tag) :=
  l.features.filterMapM fun k => return (← c.feature? [] k).map (·.1)

end Choices
end Fonts.Layout
