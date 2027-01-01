import Intl.Locale.Id

/-!
# Likely subtags

The most likely language, script and region of an identifier that does not say all three (UTS #35 Part 1, `#Likely_Subtags`).
-/

namespace Intl.Locale

/-- The likely subtags of a release: what each identifier becomes, by how it is written with `-`. -/
structure LikelySubtags where
  find : String → Option LanguageId
  /-- What is put in place of an old language or region first (step 1.1). An identifier in canonical form has none, but ICU also adds likely subtags to others. -/
  current : LanguageId → LanguageId := id

/-- The first of some identifiers that the data has, and what it becomes. -/
def firstMatch (likely : LikelySubtags) : List LanguageId → Option LanguageId
  | [] => none
  | id :: ids => match likely.find id.toString with
    | some found => some found
    | none => firstMatch likely ids

/-- Add Likely Subtags, from step 1.2 on: for an identifier in canonical form. `none` where the text signals an error. The variants stay as they are, and extensions are none of its business. -/
def addLikelyTo (likely : LikelySubtags) (id : LanguageId) : Option LanguageId :=
  -- 1.2: `Zzzz` and `ZZ` are no script and no region.
  let id := { id with script := id.script.filter (·.toLower != "zzzz"), region := id.region.filter (·.toLower != "zz") }
  match id.language, id.script, id.region with
  -- 1.4: nothing is empty.
  | some _, some _, some _ => some id
  | _, _, _ =>
    -- 2, 3
    let own : LanguageId := { id with variants := [] }
    let tried := [own, { own with region := none }, { own with script := none }, { own with script := none, region := none }]
    (firstMatch likely tried).map fun found =>
      { id with language := id.language <|> found.language, script := id.script <|> found.script, region := id.region <|> found.region }

/-- Add Likely Subtags. -/
def addLikely (likely : LikelySubtags) (id : LanguageId) : Option LanguageId := addLikelyTo likely (likely.current id)

/-- Which of the two is kept where one of them suffices. -/
inductive Favor where
  | region
  | script
deriving DecidableEq, Repr

/-- Remove Likely Subtags, for an identifier in canonical form; `none` where the text signals an error. -/
def removeLikely (likely : LikelySubtags) (favor : Favor) (id : LanguageId) : Option LanguageId :=
  (addLikelyTo likely id).map fun most =>
    let max := { most with variants := [] }
    let only := { max with script := none, region := none }
    let trials := match favor with
      | .region => [only, { max with script := none }, { max with region := none }]
      | .script => [only, { max with region := none }, { max with script := none }]
    { (trials.find? fun trial => addLikelyTo likely trial == some max).getD max with variants := id.variants }

end Intl.Locale
