import Unicode.Collation.Elements

/-!
# Collation elements of a text by a tailoring

UTS #35 Part 5 has more in a table than UTS #10: mappings that count only behind certain characters (`#Context_Sensitive_Mappings`), a
fourth weight and a case for each element, and numbers that sort by their value (`#Setting_Options`, `kn`). A text is divided as in
`Unicode.Collation.Elements`, whose definitions this repeats with these additions; a law at the end says that both are the same without
them.
-/

namespace Unicode.Collation

open Database

/-- An element of a tailoring. Its weights are only compared with each other, so they can be any numbers. -/
structure TailoredElement where
  isVariable : Bool := false
  primary : Nat
  secondary : Nat
  tertiary : Nat
  quaternary : Nat := 0
  /-- `#Case_Parameters`: 0 for small letters and what has no case, 1 for both, 2 for capitals. -/
  letterCase : Nat := 0
  /-- `#Setting_Options`, `kh`: whether it is of a character that the fourth level puts in front of all else that is not variable. -/
  isFirstAtFourth : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- A collation element table with what tailorings add to it. -/
structure TailoredTable where
  db : Database
  /-- The elements of a string behind some characters that were read already, which are none for most (`#Context_Sensitive_Mappings`). -/
  find? : (before string : List Nat) → Option (List TailoredElement)
  /-- How many characters the longest contraction has, and the longest prefix. -/
  longest : Nat
  longestPrefix : Nat := 0
  /-- The elements of a character that it does not list. -/
  implicit : Nat → List TailoredElement
  /-- The primary weight of U+FFFE, which parts a text into segments. -/
  separator : Option Nat := none
  /-- What every number begins with where runs of decimal digits count as numbers: an element in front of all characters that are digits. -/
  numbers : Option TailoredElement := none
  /-- How many digits a number has at most, for a library that takes what is behind them for another number. -/
  mostDigits : Option Nat := none
  /-- The characters whose elements are in front of all others that are not variable at the fourth level (`kh`). -/
  isFirstAtFourth : Nat → Bool := fun _ => false

/-- A character of a text, with those in front of it, the last one first. A prefix is looked for in the text as it is, so a mark that a contraction passes over keeps its place. -/
structure Placed where
  c : Nat
  before : List Nat

/-- The characters of a text at their places. -/
def placed : (before text : List Nat) → List Placed
  | _, [] => []
  | before, c :: rest => ⟨c, before⟩ :: placed (c :: before) rest

namespace TailoredTable

variable (t : TailoredTable)

/-- The longest string of `length` characters or fewer at the beginning of a text that the table lists behind a prefix. [Context_Sensitive_Mappings/requirement-2/2 to 5] -/
def longestMatch (before : List Nat) (text : List Placed) : (length : Nat) → Option (List Nat × List TailoredElement)
  | 0 => none
  | length + 1 =>
    let own := (text.take (length + 1)).map (·.c)
    match if own.length = length + 1 then t.find? before own else none with
    | some elements => some (own, elements)
    | none => longestMatch before text length

/-- What a match becomes by the non-starters after it that are not blocked, as in `ElementTable.extended`. [Context_Sensitive_Mappings/requirement-1/1 to 3; Context_Sensitive_Mappings/prose-22] -/
def extended (before own : List Nat) (elements : List TailoredElement) : (passed rest : List Placed) → List TailoredElement × List Placed
  | passed, [] => (elements, passed.reverse)
  | passed, x :: rest => match t.db.isStarter x.c with
    | true => (elements, passed.reverse ++ x :: rest)
    | false => match if !t.db.isBlocked (passed.map (·.c)) x.c then t.find? before (own ++ [x.c]) else none with
      | some elements => extended before (own ++ [x.c]) elements passed rest
      | none => extended before own elements (x :: passed) rest

/-- The elements of the string at the beginning of a text, and what is left. The longest prefix for which the table has a string is taken, and only its strings count then. [Context_Sensitive_Mappings/prose-3/1 to 4; Context_Sensitive_Mappings/prose-4/1, 2; Context_Sensitive_Mappings/prose-5/1, 2; Context_Sensitive_Mappings/prose-6/1, 2; Context_Sensitive_Mappings/requirement-2/1; Context_Sensitive_Mappings/requirement-3/1 to 5; Context_Sensitive_Mappings/prose-7/1, 2; Context_Sensitive_Mappings/prose-9; Context_Sensitive_Mappings/prose-10; Context_Sensitive_Mappings/prose-11; Context_Sensitive_Mappings/prose-12; Context_Sensitive_Mappings/prose-13; Context_Sensitive_Mappings/prose-14; Context_Sensitive_Mappings/prose-15; Context_Sensitive_Mappings/prose-16; Context_Sensitive_Mappings/prose-18; Context_Sensitive_Mappings/prose-19; Context_Sensitive_Mappings/prose-20; Context_Sensitive_Mappings/prose-21; Context_Sensitive_Mappings/prose-23; Context_Sensitive_Mappings/prose-24; Context_Sensitive_Mappings/prose-25] -/
def next (x : Placed) (rest : List Placed) : (length : Nat) → List TailoredElement × List Placed
  | 0 => match t.longestMatch [] (x :: rest) t.longest with
    | some (own, elements) => t.extended [] own elements [] ((x :: rest).drop own.length)
    -- A character without an entry has its elements all the same, and a rule can have a contraction that begins with it.
    | none => t.extended [] [x.c] (t.implicit x.c) [] rest
  | length + 1 =>
    let behind := (x.before.take (length + 1)).reverse
    match if behind.length = length + 1 then t.longestMatch behind (x :: rest) t.longest else none with
    | some (own, elements) => t.extended behind own elements [] ((x :: rest).drop own.length)
    | none => next x rest length

/-! ## Numbers by their value -/

/-- The value of a decimal digit. -/
def digit? (c : Nat) : Option Nat := match t.db.generalCategory c, t.db.numericValue c with
  | .Nd, some value => some value.num.toNat
  | _, _ => none

/-- The digits at the beginning of a text by their values, and what is left. -/
def takeNumber : List Placed → List Nat × List Placed
  | [] => ([], [])
  | x :: rest => match t.digit? x.c with
    | some value => let (digits, left) := takeNumber rest; (value :: digits, left)
    | none => ([], x :: rest)

/-- A number: what all begin with, how many digits it has without the zeros in front, and these digits. So a number with more
digits is behind one with fewer, and these weights are only ever compared with those of another number. -/
def numberElements (first : TailoredElement) (digits : List Nat) : List TailoredElement :=
  let digits := digits.dropWhile (Nat.beq 0)
  first :: (digits.length :: digits).map fun n => { first with primary := first.primary + 1 + n }

/-- The elements of a run of digits: one number, or several of `most` digits, each without the zeros in front of it. -/
def numbersOf (first : TailoredElement) (most : Option Nat) : (fuel : Nat) → (digits : List Nat) → List TailoredElement
  | 0, digits => numberElements first digits
  | fuel + 1, digits =>
    let own := digits.dropWhile (Nat.beq 0)
    match most with
    | some most => if most < own.length then numberElements first (own.take most) ++ numbersOf first (some most) fuel (own.drop most) else numberElements first own
    | none => numberElements first own

/-! ## A whole text -/

/-- The elements of a text that is normalized. Every step takes a character or more, so `fuel` is as many as there are. What a step
takes is what is not left, so a mark that a contraction passed over is still to come. -/
def elementsFrom : (fuel : Nat) → (text : List Placed) → List TailoredElement
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x :: rest =>
    let (elements, left) := match t.numbers.map fun first => (first, t.takeNumber (x :: rest)) with
      | some (first, digits@(_ :: _), left) => (numbersOf first t.mostDigits digits.length digits, left)
      | _ => t.next x rest t.longestPrefix
    (if t.isFirstAtFourth x.c then elements.map ({ · with isFirstAtFourth := true }) else elements) ++ elementsFrom fuel left

/-- The collation element array of a text. [Normalization_Setting/requirement-1/1 to 4] -/
def elements (text : List Nat) : List TailoredElement :=
  let normalized := t.db.normalize .nfd text
  t.elementsFrom normalized.length (placed [] normalized)

end TailoredTable

/-! ## Laws -/

/-- An element of UTS #10 in a tailoring. -/
def TailoredElement.of (e : CollationElement) : TailoredElement :=
  { isVariable := e.isVariable, primary := e.primary, secondary := e.secondary, tertiary := e.tertiary }

/-- A table of UTS #10 without anything that a tailoring adds. -/
def TailoredTable.of (t : ElementTable) : TailoredTable :=
  { db := t.db, find? := fun before string => if before.isEmpty then (t.find? string).map (·.map .of) else none, longest := t.longest,
    implicit := fun c => (t.implicit c).map .of, separator := t.separator }

theorem placed_map (text : List Nat) : ∀ before, (placed before text).map (·.c) = text := by
  induction text with
  | nil => intros; rfl
  | cons c rest ih => intro before; simp [placed, ih]

theorem longestMatch_of (t : ElementTable) (text : List Placed) (length : Nat) :
    (TailoredTable.of t).longestMatch [] text length = (t.longestMatch (text.map (·.c)) length).map fun (own, elements) => (own, elements.map .of) := by
  induction length with
  | zero => rfl
  | succ length ih =>
    have hf (own : List Nat) : (TailoredTable.of t).find? [] own = (t.find? own).map (·.map .of) := rfl
    rw [TailoredTable.longestMatch, ElementTable.longestMatch]
    simp only [hf, ih, List.map_take]
    by_cases h : ((text.map (·.c)).take (length + 1)).length = length + 1
    · rw [ite_eq_left h, ite_eq_left h]
      cases t.find? ((text.map (·.c)).take (length + 1)) <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]

/-- Where no string at the beginning of a text has an entry, its first character has none. -/
theorem longestMatch_none {t : ElementTable} {c : Nat} {rest : List Nat} {length : Nat} (h : t.longestMatch (c :: rest) length = none) (hl : 0 < length) : t.find? [c] = none := by
  induction length with
  | zero => exact absurd hl (Nat.lt_irrefl 0)
  | succ length ih =>
    rw [ElementTable.longestMatch] at h
    cases length with
    | zero =>
      simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, ↓reduceIte] at h
      cases hf : t.find? [c] with
      | none => rfl
      | some found => rw [hf] at h; exact absurd h (by simp)
    | succ length =>
      refine ih ?_ (Nat.succ_pos _)
      dsimp only at h
      generalize (if ((c :: rest).take (length + 1 + 1)).length = length + 1 + 1 then t.find? ((c :: rest).take (length + 1 + 1)) else none) = found at h
      cases found with
      | none => exact h
      | some found => exact absurd h (by simp)

theorem extended_of (t : ElementTable) (rest : List Placed) : ∀ (own : List Nat) (elements : List CollationElement) (passed : List Placed),
    ((TailoredTable.of t).extended [] own (elements.map .of) passed rest).1 = (t.extended own elements (passed.map (·.c)) (rest.map (·.c))).1.map .of ∧
      ((TailoredTable.of t).extended [] own (elements.map .of) passed rest).2.map (·.c) = (t.extended own elements (passed.map (·.c)) (rest.map (·.c))).2 := by
  induction rest with
  | nil => intro own elements passed; simp [TailoredTable.extended, ElementTable.extended]
  | cons x rest ih =>
    intro own elements passed
    have hd : (TailoredTable.of t).db = t.db := rfl
    have hf : (TailoredTable.of t).find? [] (own ++ [x.c]) = (t.find? (own ++ [x.c])).map (·.map .of) := rfl
    simp only [List.map_cons]
    rw [TailoredTable.extended, ElementTable.extended, hd, hf]
    unfold ElementTable.isUnblocked
    generalize t.db.isStarter x.c = s, t.db.isBlocked (passed.map (·.c)) x.c = b, t.find? (own ++ [x.c]) = found
    cases s with
    | true => simp
    | false =>
      cases b with
      | true => exact ih own elements (x :: passed)
      | false =>
        cases found with
        | none => exact ih own elements (x :: passed)
        | some found => exact ih (own ++ [x.c]) found passed

/-- Nothing extends a character that begins no string of the table. -/
theorem extended_none (t : ElementTable) (elements : List CollationElement) {own : List Nat} (h : ∀ c, t.find? (own ++ [c]) = none) (rest : List Nat) :
    ∀ passed, t.extended own elements passed rest = (elements, passed.reverse ++ rest) := by
  induction rest with
  | nil => intro passed; simp [ElementTable.extended]
  | cons c rest ih =>
    intro passed
    rw [ElementTable.extended, h c]
    cases t.db.isStarter c with
    | true => rfl
    | false =>
      have hn : (if t.isUnblocked passed c = true then none else none : Option (List CollationElement)) = none := by split <;> rfl
      simp only [hn, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- spec 061 FR5: without prefixes and numbers a text has the elements that UTS #10 gives it, if every character that begins a contraction of two characters has an entry itself. -/
theorem elements_of (t : ElementTable) (whole : ∀ c d, t.find? [c, d] ≠ none → t.find? [c] ≠ none) (hl : 0 < t.longest) (text : List Nat) :
    (TailoredTable.of t).elements text = (t.elements text).map .of := by
  suffices h : ∀ (fuel : Nat) (text : List Placed), (TailoredTable.of t).elementsFrom fuel text = (t.elementsFrom fuel (text.map (·.c))).map .of by
    unfold TailoredTable.elements ElementTable.elements
    exact (h _ _).trans (by rw [placed_map]; rfl)
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro text
    cases text with
    | nil => rfl
    | cons x rest =>
      have hp : (TailoredTable.of t).longestPrefix = 0 := rfl
      have hz : (TailoredTable.of t).numbers = none := rfl
      have hk : (TailoredTable.of t).longest = t.longest := rfl
      have hh : (TailoredTable.of t).isFirstAtFourth x.c = false := rfl
      have hn : ((TailoredTable.of t).next x rest 0).1 = (t.next x.c (rest.map (·.c))).1.map .of ∧
          ((TailoredTable.of t).next x rest 0).2.map (·.c) = (t.next x.c (rest.map (·.c))).2 := by
        simp only [TailoredTable.next, ElementTable.next, longestMatch_of, hk, List.map_cons]
        cases hm : t.longestMatch (x.c :: rest.map (·.c)) t.longest with
        | none =>
          have h1 : t.find? [x.c] = none := longestMatch_none hm hl
          have h2 : ∀ c, t.find? ([x.c] ++ [c]) = none := fun c => Classical.byContradiction fun h => whole x.c c h h1
          have h := extended_of t rest [x.c] (t.implicit x.c) []
          simp only [List.map_nil, extended_none t _ h2, List.reverse_nil, List.nil_append] at h
          exact h
        | some found =>
          have h := extended_of t ((x :: rest).drop found.1.length) found.1 found.2 []
          simp only [List.map_drop, List.map_cons, List.map_nil] at h
          exact h
      simp only [TailoredTable.elementsFrom, ElementTable.elementsFrom, hp, hz, hh, Option.map_none, List.map_cons, ih, hn.1, hn.2, List.map_append, Bool.false_eq_true, ite_false]

end Unicode.Collation
