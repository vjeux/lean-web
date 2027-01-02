import Fonts.Script.Stage
import Unicode.Text

/-!
# Letters that join

Arabic, Syriac and other scripts have letters whose form depends on their neighbors. Which form that is follows from Unicode's Joining_Type
(`script-arabic#analyzing-the-characters`, `script-syriac#analyze-characters`, `script-use#topographical-features-gsub`,
`features_fj#tag-init/15,17,18`, `features_fj#tag-fina/15,17`, `features_ko#tag-medi`, `features_fj#tag-isol/19,21`), and each form has its feature.
Marks and other transparent characters stand between two letters without parting them; `U+200D` joins and `U+200C` does not.
-/

namespace Fonts.Script

open Layout Unicode

/-- The form of a letter by its neighbors. -/
inductive Form where
  | isolated | initial | medial | final
deriving DecidableEq, Repr, Inhabited

/-- The feature of a form.
[`script-arabic#analyzing-the-characters/3`] -/
def Form.tag : Form → String
  | .isolated => "isol" | .initial => "init" | .medial => "medi" | .final => "fina"

/-- Whether a character joins the one after it, and the one before it, in the order of the text. In a script that is written to the left the
next one stands on its left. -/
def joinsNext (t : JoiningType) : Bool := t = .Dual_Joining ∨ t = .Left_Joining ∨ t = .Join_Causing
def joinsLast (t : JoiningType) : Bool := t = .Dual_Joining ∨ t = .Right_Joining ∨ t = .Join_Causing

/-- The forms of the letters of a text by the types of its characters. What does not join, and what is transparent, has none. What makes others join, such as a tatweel, is not among the types that the
registry has for these features (`features_fj#tag-init/15`); an engine can give it a form (`joinersHaveForms`).
[`features_fj#tag-fina/4-8,11`, `features_fj#tag-init/4-8,11`, `features_fj#tag-isol/4-9`, `features_ko#tag-medi/4,5,8`, `script-arabic#handling-invalid-combining-marks/8`,
`script-syriac#invalid-combining-marks/8`, `script-use#topographical-features-gsub/7,8`] -/
def forms (types : Array JoiningType) (joinersHaveForms : Bool := false) : Array (Option Form) :=
  (Array.range types.size).map fun k =>
    let t := types.getD k .Non_Joining
    if t = .Transparent ∨ t = .Non_Joining ∨ (t = .Join_Causing ∧ !joinersHaveForms) then none
    else
      let before := (List.range k).reverse.find? fun i => types.getD i .Non_Joining ≠ .Transparent
      let after := (List.range' (k + 1) (types.size - k - 1)).find? fun i => types.getD i .Non_Joining ≠ .Transparent
      let last := joinsLast t && before.any fun i => joinsNext (types.getD i .Non_Joining)
      let next := joinsNext t && after.any fun i => joinsLast (types.getD i .Non_Joining)
      some (if last && next then .medial else if last then .final else if next then .initial else .isolated)

/-- The letter Alaph, whose forms in Syriac are its own. -/
def alaph : Nat := 0x0710
/-- Dalath, Rish and the letter for both without a dot. -/
def dalathAndRish : List Nat := [0x0715, 0x0716, 0x072A, 0x072F]

/-- The feature of an Alaph that is not at the start of a word (`script-syriac#shaping-features`, `script-syriac#final-form-2`,
`script-syriac#final-form-3`, `script-syriac#medial-form-2`, `features_fj#tag-fin2/8`, `features_fj#tag-fin3/8`, `features_ko#tag-med2/8`).
After a letter that joins it, it has `fina` at the end of a word and `med2` in the middle. After one that doesn't, `fin3` behind Dalath and
Rish and `fin2` behind others at the end, and in the middle the form of a letter that joins nothing: `med2` is for "when the preceding base
character can be joined to". One sentence contradicts that: the picture of `script-syriac#medial-form-2` has `med2` behind a Waw
(`docs/open-points.md`).
[`features_fj#tag-fin2/3`, `features_fj#tag-fin3/3`, `features_ko#tag-med2/3`, `script-syriac#analyze-characters/3`, `script-syriac#final-form-2/2,4`, `script-syriac#final-form-3/2,4`,
`script-syriac#medial-form/5`, `script-syriac#medial-form-2/2,4`] -/
def alaphForm (before : Option (Nat × JoiningType)) (isAtEnd : Bool) : Option String := match before with
  | none => none
  | some (letter, type) =>
    if joinsNext type then if isAtEnd then some "fina" else some "med2"
    else if !isAtEnd then some "isol"
    else if dalathAndRish.contains letter then some "fin3" else some "fin2"

/-- The scripts whose letters join: those that `ArabicShaping.txt` names characters of (`features_fj#tag-isol`).
[`features_fj#tag-fina/19`, `features_fj#tag-init/19`, `features_fj#tag-isol/12,23`, `features_ko#tag-medi/16`] -/
def joiningScripts : List String := ["Adlm", "Arab", "Chrs", "Kthi", "Mand", "Mani", "Mong", "Nkoo", "Ougr", "Phag", "Phlp", "Rohg", "Sogd", "Syrc"]

/-- What the forms of letters depend on besides their types. -/
structure JoiningRules where
  /-- Whether what makes others join has a form itself (`forms`). -/
  joinersHaveForms : Bool := false
  /-- Characters that have the form of the one before them. -/
  follows : Nat → Bool := fun _ => false
  /-- Whether a character that never joins has the isolated form, in a script whose letters do (`features_fj#tag-isol`). -/
  hasIsolated : Bool := true
  /-- The characters before and behind the text, in the order of the text: a letter at an end of it joins them, too. -/
  before : List Nat := []
  after : List Nat := []
deriving Inhabited

/-- The features by which each character of a text gets its form. -/
def joining (db : Database) (characters : Array Nat) (rules : JoiningRules := {}) : Array (Option String) :=
  let types := characters.map db.joiningType
  let own := forms types rules.joinersHaveForms
  let isIsolated (k : Nat) : Bool := rules.hasIsolated && types.getD k .Non_Joining = .Non_Joining && joiningScripts.contains ((Named.names (db.script (characters.getD k 0x20))).headD "")
  let isLetter (k : Nat) : Bool := types.getD k .Non_Joining ≠ .Transparent
  let inWord (k : Nat) : Bool := match db.generalCategory (characters.getD k 0x20) with
    | .Lo | .Lm | .Mn | .Mc => true
    | _ => false
  (Array.range characters.size).map fun k =>
    if characters.getD k 0 = alaph then
      let before := (List.range k).reverse.find? isLetter
      let after := (List.range' (k + 1) (characters.size - k - 1)).find? isLetter
      let letter := before.bind fun i => if inWord i then some (characters.getD i 0, types.getD i .Non_Joining) else none
      match alaphForm letter (!after.any inWord) with
      | some tag => some tag
      | none => (own.getD k none).map Form.tag
    else if isIsolated k then some "isol"
    else (own.getD k none).map Form.tag

/-- All features of forms, each on only for the letters that have it.
[`script-use#topographical-features-gsub/2-5`] -/
def joiningFeatures : List String := ["isol", "fina", "fin2", "fin3", "medi", "med2", "init"]

/-- The letters of a text with their forms.
[`features_fj#tag-fina/16`, `features_fj#tag-init/16`, `features_fj#tag-isol/20`, `features_ko#tag-medi/13`, `script-arabic#final-form/2`, `script-arabic#initial-form/2`,
`script-arabic#isolated-form/2`, `script-arabic#medial-form/2`, `script-syriac#final-form/2`, `script-syriac#initial-form/2`, `script-syriac#isolated-form/2`, `script-syriac#medial-form/2`,
`script-use#topographical-features-gsub/6,9,10`] -/
def withForms (db : Database) (items : Array Item) (rules : JoiningRules := {}) : Array Item :=
  let own := (joining db (rules.before.toArray ++ items.map (·.char) ++ rules.after.toArray) rules).extract rules.before.length (rules.before.length + items.size)
  let own := (Array.range items.size).foldl (init := own) fun own k => if k > 0 && items[k]?.any (rules.follows ·.char) then own.set! k (own.getD (k - 1) none) else own
  (Array.range items.size).map fun k =>
    let x := items.getD k default
    let form := own.getD k none
    joiningFeatures.foldl (fun x tag => x.set tag (if form = some tag then 1 else 0)) x

end Fonts.Script
