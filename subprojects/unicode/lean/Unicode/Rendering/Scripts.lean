import Unicode.Combination

/-!
# Scripts of characters and of runs of a text (UAX #24)

Script gives a character one script, or one of three values that are none: Common, Inherited and Unknown. Script_Extensions gives it a set of them (§3.1, whose rules for the sets are proved for every code point in `ScriptsTest`).

Whoever cuts a text into runs of one script has to find one for the characters that have none of their own (§5). The annex asks for that and leaves open how: `scriptsOf` takes the choices as `ScriptRules`, whose default is what §5.1 and §5.2 recommend.
-/

namespace Unicode

/-- UAX #24 §2.1/prose-3: the implicit values, which name no script. All others are explicit ones. -/
def Script.isImplicit : Script → Bool
  | .Common | .Inherited | .Unknown => true
  | _ => false

/-- What the annex leaves to whoever cuts a text into runs of a script. -/
structure ScriptRules where
  /-- §5.1/requirement-2: whether a closing bracket gets the script that the opening one got. -/
  hasPairs : Bool := true
  /-- §5.3/requirement-2 and §3.1/prose-5: whether a character of a few scripts only, by Script_Extensions, goes on with a run of none but these. -/
  hasExtensions : Bool := true
  /-- §5.2/requirement-4: whether a character without a script of its own gets that of the marks behind it, where they have one. -/
  isBaseLikeMarks : Bool := false
  /-- Whether what stands before the first character with a script gets the script of that one, for there is nothing before it that it could go on with. §5.1 says nothing of that. -/
  isFirstLikeNext : Bool := true

namespace Database

variable (db : Database)

/-- The scripts of Script_Extensions, when it has any; nothing for a character that can go with every script. -/
def explicitScripts (c : Nat) : List Script := (db.scriptExtensions c).filter (!·.isImplicit)

/-- UAX #24 §5.2/requirement-1 and §5.2/requirement-3: a text cut into its combining character sequences, and all other characters alone: none of them is ever parted, and each has the script of its first character. The sequences are D56's, so joiners belong to what is before them (§2.1/prose-5). [UAX #24: 2.1/prose-5/3; 5.2/requirement-1/2, requirement-3/1; explains: 5.2/requirement-1/3, requirement-3/2 to 4] -/
def scriptSequences : (fuel : Nat) → (text : List Nat) → List (List Nat)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, c :: text =>
    let marks := text.takeWhile db.isCombiningPart
    (c :: marks) :: scriptSequences fuel (text.drop marks.length)

/-- The script that a sequence has by itself: that of its first character, when it is an explicit one; or else, if one wants that, that of the first mark with an explicit one (§5.2/requirement-4). [UAX #24: 5.2/requirement-3/1, requirement-4/1, 3; explains: 5.2/requirement-4/4] -/
def ownScript? (rules : ScriptRules) (sequence : List Nat) : Option Script :=
  let own (c : Nat) : Option Script := if (db.script c).isImplicit then none else some (db.script c)
  match sequence with
  | [] => none
  | c :: marks => match own c, rules.isBaseLikeMarks with
    | some script, _ => some script
    | none, true => marks.findSome? own
    | none, false => none

/-- The scripts that a sequence without one of its own can go with, when its first character has only a few. -/
def fewScripts? (rules : ScriptRules) (sequence : List Nat) : Option (List Script) :=
  match rules.hasExtensions, sequence.head?.map db.explicitScripts with
  | true, some (script :: scripts) => some (script :: scripts)
  | _, _ => none

/-- The script of each sequence of a text from left to right (§5.1/requirement-1, §5.1/requirement-2). `last` is the one of the sequence before, `opened` the brackets that are open, the innermost first, each with what closes it and its own script.

A sequence with a script has it. Another one goes on with the one before it (§5.1/requirement-1, the second sentence), but not where its character belongs to a few scripts and this is none of them (§5.3/requirement-2): then it gets the next script of the text, where that is one of them, or else the first of
these, by the order of their names, which the annex leaves open. A closing bracket gets what its opening one got, and with it all brackets that were opened in between are forgotten. [UAX #24: 5.1/requirement-1/1, 2, requirement-2/1; explains: 5.1/requirement-1/3] -/
def scriptsAfter (rules : ScriptRules) (last : Option Script) (opened : List (Nat × Option Script)) : List (List Nat) → List (Option Script)
  | [] => []
  | sequence :: rest =>
    let c := sequence.headD 0
    let isMark := rules.hasPairs && (db.bidiPairedBracketType c == .Close)
    let pair := (opened.dropWhile fun (close, _) => close != c)
    let found : Option Script := match db.ownScript? rules sequence, isMark, pair with
      | some script, _, _ => some script
      | none, true, (_, script) :: _ => script
      | none, _, _ => match db.fewScripts? rules sequence with
        | some scripts => last.filter scripts.contains <|> ((rest.findSome? (db.ownScript? rules)).filter scripts.contains <|> scripts.head?)
        | none => last
    let opened := match rules.hasPairs, isMark, pair, db.bidiPairedBracketType c with
      | true, true, _ :: outer, _ => outer
      | true, _, _, .Open => match db.bidiPairedBracket c with
        | some (close :: _) => (close, found) :: opened
        | _ => opened
      | _, _, _, _ => opened
    found :: scriptsAfter rules found opened rest

/-- What stands before the first sequence with a script gets that one. -/
def scriptsFromNext (rules : ScriptRules) (scripts : List (Option Script)) : List (Option Script) :=
  if rules.isFirstLikeNext then scripts.map fun script => script <|> (scripts.findSome? id) else scripts

/-- UAX #24 §5.1 and §5.2: the script of each character of a text, for the boundaries of its runs. Where the whole text has none it is Common. -/
def scriptsOf (text : List Nat) (rules : ScriptRules := {}) : List Script :=
  let sequences := db.scriptSequences text.length text
  let scripts := scriptsFromNext rules (db.scriptsAfter rules none [] sequences)
  (sequences.zip scripts).flatMap fun (sequence, script) => .replicate sequence.length (script.getD .Common)

/-- The runs of a text: a script with how many characters in a row have it. -/
def scriptRuns (text : List Nat) (rules : ScriptRules := {}) : List (Script × Nat) :=
  (db.scriptsOf text rules).foldr (fun script runs => match runs with
    | (other, count) :: rest => if script = other then (script, count + 1) :: rest else (script, 1) :: runs
    | [] => [(script, 1)]) []

variable {db}

/-! ## What holds of every text -/

theorem drop_length_takeWhile (p : Nat → Bool) (l : List Nat) : l.drop (l.takeWhile p).length = l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.takeWhile_cons, List.dropWhile_cons]; split <;> simp [ih]

theorem scriptSequences_flatten (fuel : Nat) (text : List Nat) (h : text.length ≤ fuel) : (db.scriptSequences fuel text).flatten = text := by
  induction fuel generalizing text with
  | zero => rw [List.length_eq_zero_iff.1 (by omega : text.length = 0)]; rfl
  | succ fuel ih =>
    cases text with
    | nil => rfl
    | cons c text =>
      have hm : text.takeWhile db.isCombiningPart ++ text.drop (text.takeWhile db.isCombiningPart).length = text := by rw [drop_length_takeWhile, List.takeWhile_append_dropWhile]
      rw [scriptSequences, List.flatten_cons, ih _ (by simp at h ⊢; omega), List.cons_append, hm]

theorem length_scriptsAfter (rules : ScriptRules) (last : Option Script) (opened : List (Nat × Option Script)) (sequences : List (List Nat)) :
    (db.scriptsAfter rules last opened sequences).length = sequences.length := by
  induction sequences generalizing last opened with
  | nil => rfl
  | cons s rest ih => unfold scriptsAfter; simp only [List.length_cons, ih]

theorem length_of_sequences (sequences : List (List Nat)) (scripts : List (Option Script)) (h : scripts.length = sequences.length) :
    ((sequences.zip scripts).flatMap fun (sequence, script) => List.replicate sequence.length (script.getD .Common)).length = sequences.flatten.length := by
  induction sequences generalizing scripts with
  | nil => rfl
  | cons s rest ih =>
    cases scripts with
    | nil => cases h
    | cons x scripts => simp at h; simp [ih scripts h]

/-- Each character of a text has a script. -/
theorem length_scriptsOf (rules : ScriptRules) (text : List Nat) : (db.scriptsOf text rules).length = text.length := by
  have hl : (scriptsFromNext rules (db.scriptsAfter rules none [] (db.scriptSequences text.length text))).length = (db.scriptSequences text.length text).length := by
    rw [scriptsFromNext]; split <;> simp [length_scriptsAfter]
  rw [scriptsOf, length_of_sequences _ _ hl, scriptSequences_flatten _ _ (Nat.le_refl _)]

/-- spec 061 FR9: UAX #24 §5.2/requirement-1: between a mark, or a joiner, and what is before it there is never a boundary: both have the same script. [UAX #24: 2.1/prose-5/1, 2; 5.2/requirement-1/1] -/
theorem scriptsOf_mark (rules : ScriptRules) {text : List Nat} {i c : Nat} (hi : text[i + 1]? = some c) (hc : db.isCombiningPart c = true) :
    (db.scriptsOf text rules)[i + 1]? = (db.scriptsOf text rules)[i]? := by
  suffices ∀ (fuel : Nat) (text : List Nat) (scripts : List (Option Script)), text.length ≤ fuel → scripts.length = (db.scriptSequences fuel text).length → ∀ i, text[i + 1]? = some c →
      (((db.scriptSequences fuel text).zip scripts).flatMap fun (sequence, script) => List.replicate sequence.length (script.getD Script.Common))[i + 1]? =
        (((db.scriptSequences fuel text).zip scripts).flatMap fun (sequence, script) => List.replicate sequence.length (script.getD Script.Common))[i]? from by
    refine this text.length text _ (Nat.le_refl _) ?_ i hi
    rw [scriptsFromNext]; split <;> simp [length_scriptsAfter]
  intro fuel
  induction fuel with
  | zero => intro text _ h; rw [List.length_eq_zero_iff.1 (by omega : text.length = 0)]; simp
  | succ fuel ih =>
    intro text scripts h hs i hi
    cases text with
    | nil => simp at hi
    | cons d text =>
      cases scripts with
      | nil => simp [scriptSequences] at hs
      | cons x scripts =>
        rw [scriptSequences] at hs ⊢
        simp only [List.zip_cons_cons, List.flatMap_cons] at hs ⊢
        have hlen : (d :: text.takeWhile db.isCombiningPart).length = (text.takeWhile db.isCombiningPart).length + 1 := rfl
        by_cases hlt : i + 1 < (d :: text.takeWhile db.isCombiningPart).length
        · rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate, List.getElem?_replicate,
            ite_eq_left hlt, ite_eq_left (by omega)]
        · -- The characters behind the marks of a sequence begin with one that is no mark.
          have hdrop := drop_length_takeWhile db.isCombiningPart text
          have hi' : (text.dropWhile db.isCombiningPart)[i - (text.takeWhile db.isCombiningPart).length]? = some c := by
            rw [List.getElem?_cons_succ] at hi
            rw [← List.takeWhile_append_dropWhile (p := db.isCombiningPart) (l := text), List.getElem?_append_right (by simp at hlt; omega)] at hi
            exact hi
          have hne : i - (text.takeWhile db.isCombiningPart).length ≠ 0 := by
            intro h0
            rw [h0] at hi'
            have := List.head?_dropWhile_not db.isCombiningPart text
            rw [← List.head?_eq_getElem?] at hi'
            rw [hi'] at this
            simp [hc] at this
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have hle := (List.dropWhile_sublist (l := text) db.isCombiningPart).length_le
          have := ih (text.dropWhile db.isCombiningPart) scripts (by simp at h; omega) (by rw [hdrop] at hs; simpa using hs) j (by rw [hj] at hi'; exact hi')
          rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlt), List.getElem?_append_right (by simp; omega)]
          simp only [List.length_replicate, hdrop, hlen]
          rw [show i + 1 - ((text.takeWhile db.isCombiningPart).length + 1) = j + 1 by omega, show i - ((text.takeWhile db.isCombiningPart).length + 1) = j by omega]
          exact this

end Database
end Unicode
