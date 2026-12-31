import Fonts.Script.Stage
import Unicode.Normalization.Forms

/-!
# Arabic in fonts without rules

A font for Arabic has the forms of its letters under features of `GSUB` (`script-arabic#features`), and one without that table shows each letter alone. Unicode has characters for the forms, too, in the blocks Arabic Presentation Forms-A and -B,
each with its letter and with the form that it has (its Decomposition_Type), and older fonts have glyphs for these. An engine can take them in the place of the features (`Layout.Profile.hasPresentationForms`); no page asks for it.
-/

namespace Fonts.Script.Presentation

open Fonts.Layout Unicode

/-- What a feature is called in the decompositions of Unicode. -/
def formOf : String → Option DecompositionType
  | "isol" => some .Isolated
  | "init" => some .Initial
  | "medi" => some .Medial
  | "fina" => some .Final
  | _ => none

/-- The characters for a form, each with what it stands for. Those of a mark by itself have it with a space or with `U+0640` before it. -/
def forms (db : Database) (form : DecompositionType) : List (Nat × List Nat) :=
  ((List.range' 0xFB50 0x2B0 ++ List.range' 0xFE70 0x90).filter (db.decompositionType · = form)).filterMap fun c =>
    let own := Database.decompositionMapping db c
    if own.isEmpty || own = [c] then none else some (c, own)

/-- What one feature does with the letters of a font: each that has the feature gets the glyph of its form, if the font has both. -/
def letters (forms : List (Nat × List Nat)) (glyphOf : Nat → Option Nat) (d : Definitions) (isOn : Item → Bool) (items : List Item) : List Item := items.map fun x =>
  if !isOn x then x
  else match forms.find? (·.2 = [x.char]) with
    | some (c, _) => match glyphOf c with
      | some glyph => { x with glyph, class_ := d.classOf glyph false false }
      | none => x
    | none => x

/-- The sequences of glyphs that are one character of Unicode, among those that an engine takes: letters by the forms that stand beside each other, or marks. A character for letters that stand alone has the first one in its
form for the start of a word and the last one in that for its end; one for the end of a word has the first one in its middle form, and one for the start the last one. The longest come first. -/
def sequences (db : Database) (glyphOf : Nat → Option Nat) (taken : List Nat) (more : List (Nat × List Nat)) (areMarks : Bool) : List (List Nat × Nat) :=
  let of (form : DecompositionType) (letter : Nat) : Option Nat := (((forms db form).find? (·.2 = [letter])).bind (glyphOf ·.1))
  let isMark (c : Nat) : Bool := match db.generalCategory c with | .Mn | .Mc | .Me => true | _ => false
  let all := [DecompositionType.Isolated, .Initial, .Final].flatMap fun form =>
    ((forms db form).filter fun (c, _) => taken.contains c) ++ (if form = .Isolated then more else []) |>.flatMap fun (c, own) =>
      if areMarks then match own with
        -- Unicode has the shadda behind the vowel, and it stands before it once marks are in the order of UAX #53
        | [0x20, a, b] => if isMark a && isMark b then (do some ([← glyphOf b, ← glyphOf a], ← glyphOf c)).toList else []
        | _ => []
      else if own.length < 2 || own.any fun c => c = 0x20 || c = 0x0640 || isMark c then []
      else (do
        let forms : List (DecompositionType × Nat) := own.zipIdx.map fun (letter, k) =>
          (if k = 0 && form ≠ DecompositionType.Final then DecompositionType.Initial else if k + 1 = own.length && form ≠ DecompositionType.Initial then DecompositionType.Final else DecompositionType.Medial, letter)
        some (← forms.mapM fun (form, letter) => of form letter, ← glyphOf c)).toList
  all.mergeSort fun a b => a.1.length ≥ b.1.length

/-- The rest of a text behind some glyphs, with what is between them and each one's part: letters can have marks between them, and marks have none. Characters that nobody sees can stand between all of them. -/
def behind? (isHidden : Item → Bool) (areMarks : Bool) (isOn : Item → Bool) : (glyphs : List Nat) → (part : Nat) → List Item → Option (List (Item × Nat) × List Item)
  | [], _, rest => some ([], rest)
  | glyph :: glyphs, part, rest =>
    let marks := rest.takeWhile fun x => isHidden x || !areMarks && x.class_ = Gdef.GlyphClass.markGlyph
    match rest.drop marks.length with
    | y :: after =>
      if y.glyph = glyph && isOn y then (behind? isHidden areMarks isOn glyphs (part + 1) after).map fun (more, rest) => (marks.map (·, part) ++ more, rest) else none
    | [] => none

/-- Glyphs that follow each other become one, from the start of the text on. Marks between them stay behind the new glyph, each with the part that it is on (`Item.component`). -/
def join (table : List (List Nat × Nat)) (isHidden : Item → Bool) (areMarks : Bool) (d : Definitions) (isOn : Item → Bool) (items : List Item) : List Item := go items.length items
where
  go : Nat → List Item → List Item
    | 0, items => items
    | _, [] => []
    | left + 1, x :: rest =>
      let found := if !isOn x then none else table.findSome? fun (glyphs, glyph) => match glyphs with
        | first :: glyphs => if x.glyph ≠ first then none else (behind? isHidden areMarks isOn glyphs 1 rest).map fun (marks, after) => (glyph, glyphs.length + 1, marks, after)
        | [] => none
      match found with
      | none => x :: go left rest
      | some (glyph, count, marks, after) =>
        let used := rest.take (rest.length - after.length)
        let number := 1 + ((x :: rest).map (·.ligature)).foldl max 0
        let made : Item := { x with
          glyph, isMade := true, isLigature := true, class_ := d.classOf glyph areMarks (!areMarks), last := (used.map (·.last)).foldl max x.last, cluster := (used.map (·.cluster)).foldl min x.cluster
          ligature := if areMarks then x.ligature else number, components := if areMarks then 1 else count, component := if areMarks then x.component else 0 }
        if areMarks then made :: marks.map (·.1) ++ go left after
        else
          let own := after.takeWhile (·.class_ = Gdef.GlyphClass.markGlyph)
          made :: (marks.map fun (m, part) => { m with ligature := number, component := part }) ++ own.map (fun m => { m with ligature := number, component := count }) ++ go left (after.drop own.length)

/-- What the features do in a font without rules: the four forms one after the other, ligatures of marks, and those of letters. `taken` are the characters for several letters that an engine takes, and `more` some that Unicode doesn't have. -/
def apply (db : Database) (glyphOf : Nat → Option Nat) (d : Definitions) (isHidden : Item → Bool) (taken : List Nat) (more : List (Nat × List Nat)) (valueOf : Item → String → Nat) (items : List Item) : List Item :=
  let withForms := ["isol", "fina", "medi", "init"].foldl (init := items) fun items tag => match formOf tag with
    | some form => letters (forms db form) glyphOf d (valueOf · tag ≠ 0) items
    | none => items
  let withMarks := join (sequences db glyphOf taken more true) isHidden true d (valueOf · "rlig" ≠ 0) withForms
  join (sequences db glyphOf taken more false) isHidden false d (valueOf · "rlig" ≠ 0) withMarks

end Fonts.Script.Presentation
