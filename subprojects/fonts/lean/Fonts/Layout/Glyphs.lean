import Fonts.Table.Device
import Fonts.Gen.Common

/-!
# Sets and classes of glyphs

What a Coverage table and a class definition table say of a glyph (the page `chapter2` of the OpenType specification). Each is read as a
list, and the answer is what the text says for each glyph, in the order of the table. For a table that is in the order that the text asks
for, a binary search finds the same: `coverageIndex_isIndex` and `classOf_isClass` say what they are without any order of looking. -/

namespace Fonts.Common

/-! ## Coverage (`chapter2#coverage-table`)

The table gives each of its glyphs a number, its Coverage Index, and has nothing to say to a subtable for any other glyph. -/

/-- The glyphs of a Coverage table as ranges: the first glyph, the last one, and the index of the first one. A list of glyphs has ranges of
one. -/
abbrev Ranges := List (Nat × Nat × Nat)

/-- What a Coverage table lists (`chapter2#coverage-format-1`, `chapter2#coverage-format-2`): the glyphs of a list have the indexes 0, 1,
2 and so on.
[`chapter2#coverage-format-1/3`, `chapter2#coverage-table/4-8`] -/
def Coverage.ranges : Coverage → Read Ranges
  | .format1 t => do return (← t.glyphArray.toArray).toList.zipIdx.map fun (glyph, index) => (glyph, glyph, index)
  | .format2 t => do return (← t.rangeRecords.toArray).toList.map fun r => (r.startGlyphID, r.endGlyphID, r.startCoverageIndex)

/-- The Coverage Index of a glyph, by the first range that has it: as far from the first index of the range as the glyph is from its first
one.
[`chapter2#coverage-format-2/4,7`, `chapter2#coverage-table/9,11,12`, `chapter2#example-6-coverageformat2-table-glyph-id-ranges/3,4`] -/
def coverageIndex (ranges : Ranges) (glyph : Nat) : Option Nat :=
  (ranges.find? fun (first, last, _) => first ≤ glyph ∧ glyph ≤ last).map fun (first, _, index) => index + (glyph - first)

/-- What the text asks of ranges: they are in the order of their glyphs and have none in common (`chapter2#coverage-format-2/3`), and the
first index of a range is the one after the last of the range before it (`chapter2#coverage-format-2/6`). The first of all is 0. The
glyphs of a list are in order too (`chapter2#coverage-format-1/2`). `next` is the index that the next range has to have, and `after` the
first glyph that it can have. -/
def InOrder (ranges : Ranges) (next : Nat := 0) (after : Nat := 0) : Prop :=
  match ranges with
  | [] => True
  | (first, last, index) :: rest =>
    after ≤ first ∧ first ≤ last ∧ index = next ∧ InOrder rest (next + (last - first + 1)) (last + 1)

instance decidableInOrder : (ranges : Ranges) → (next after : Nat) → Decidable (InOrder ranges next after)
  | [], _, _ => isTrue trivial
  | (first, last, index) :: rest, next, after =>
    have := decidableInOrder rest (next + (last - first + 1)) (last + 1)
    inferInstanceAs (Decidable (after ≤ first ∧ first ≤ last ∧ index = next ∧ _))

/-- The glyphs of ranges one by one. -/
def glyphsOf (ranges : Ranges) : List Nat :=
  ranges.flatMap fun (first, last, _) => (List.range (last - first + 1)).map (first + ·)

/-- What is asked of an index: it is the place of the glyph among all glyphs of a table in order, from 0 on, and there is none for a glyph
that is not there. No index is left out, and none is there twice.
[`chapter2#coverage-table/10`] -/
def IsIndex (index : Ranges → Nat → Option Nat) : Prop :=
  ∀ ranges, InOrder ranges → ∀ glyph, index ranges glyph = (glyphsOf ranges).idxOf? glyph

theorem idxOf?_append (a b : List Nat) (x : Nat) :
    (a ++ b).idxOf? x = (a.idxOf? x).or ((b.idxOf? x).map (· + a.length)) := by
  simp [List.idxOf?, List.findIdx?_append]

/-- A glyph in a range of glyphs that follow each other. -/
theorem idxOf?_range (first count glyph : Nat) :
    ((List.range count).map (first + ·)).idxOf? glyph =
      if first ≤ glyph ∧ glyph < first + count then some (glyph - first) else none := by
  induction count with
  | zero =>
    have : ¬ (first ≤ glyph ∧ glyph < first + 0) := by omega
    rw [ite_eq_right this]
    rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, idxOf?_append, ih]
    by_cases h : first ≤ glyph ∧ glyph < first + n
    · have h' : first ≤ glyph ∧ glyph < first + (n + 1) := by omega
      simp [h, h']
    · by_cases e : glyph = first + n
      · subst e
        have h' : first ≤ first + n ∧ first + n < first + (n + 1) := by omega
        simp [h', List.idxOf?, List.findIdx?_cons]
      · have h' : ¬ (first ≤ glyph ∧ glyph < first + (n + 1)) := by omega
        have e' : ¬ first + n = glyph := fun h => e h.symm
        rw [ite_eq_right h, ite_eq_right h']
        simp [List.idxOf?, List.findIdx?_cons, e']

/-- spec 064 FR6: the index that `coverageIndex` finds is the place of the glyph in a table that is in order. -/
theorem coverageIndex_isIndex : IsIndex coverageIndex := by
  have general : ∀ (ranges : Ranges) (next after : Nat), InOrder ranges next after → ∀ glyph,
      coverageIndex ranges glyph = ((glyphsOf ranges).idxOf? glyph).map (· + next) := by
    intro ranges
    induction ranges with
    | nil => intros; rfl
    | cons range rest ih =>
      obtain ⟨first, last, index⟩ := range
      intro next after ⟨_, le, eq, order⟩ glyph
      subst eq
      have rest' := ih _ _ order glyph
      show coverageIndex ((first, last, index) :: rest) glyph =
        ((((List.range (last - first + 1)).map (first + ·)) ++ glyphsOf rest).idxOf? glyph).map _
      rw [idxOf?_append, idxOf?_range]
      unfold coverageIndex at rest' ⊢
      by_cases h : first ≤ glyph ∧ glyph ≤ last
      · have h' : first ≤ glyph ∧ glyph < first + (last - first + 1) := by omega
        simp only [List.find?_cons, h, h', and_self, decide_true, ite_true, Option.map_some, Option.some_or]
        rw [Nat.add_comm]
      · have h' : ¬ (first ≤ glyph ∧ glyph < first + (last - first + 1)) := by omega
        simp only [List.find?_cons, h, h', decide_false, ite_false, Option.none_or]
        rw [rest']
        simp only [List.length_map, List.length_range, Option.map_map]
        congr 1
        funext k
        show k + _ = k + _ + _
        omega
  intro ranges order glyph
  rw [general ranges 0 0 order glyph]
  simp

/-- spec 064 FR6: `coverageIndex_isIndex` refuses an index that counts from 1 (spec 005 FR13). -/
theorem index_from_one_is_wrong : ¬ IsIndex fun ranges glyph => (coverageIndex ranges glyph).map (· + 1) :=
  fun h => absurd (h [(5, 5, 0)] (by decide) 5) (by decide)

/-! ## Classes (`chapter2#class-definition-table`)

Every glyph of a font has one class: the one that the table gives it, or class 0. -/

/-- What a class definition table assigns: the first glyph and the last one of a range, and their class (`chapter2#class-definition-format-1`,
`chapter2#class-definition-format-2`).
[`chapter2#class-definition-format-1/4,5`, `chapter2#class-definition-table/9`, `merg#table-formats/12`] -/
def ClassDef.ranges : ClassDef → Read Ranges
  | .format1 t => do return (← t.classValues.toArray).toList.zipIdx.map fun (class_, k) => (t.startGlyphID + k, t.startGlyphID + k, class_)
  | .format2 t => do return (← t.classRangeRecords.toArray).toList.map fun r => (r.startGlyphID, r.endGlyphID, r.class_)

/-- The class of a glyph, by the first range that has it. A glyph that is in none has class 0, in both formats.
[`chapter2#class-definition-format-1/6`, `chapter2#class-definition-format-2/6`, `chapter2#class-definition-table/7,8`, `chapter2#example-8-classdefformat2-table-class-ranges/2`,
`gdef#glyph-class-definition-table/3,5`, `merg#table-formats/15`] -/
def classOf (ranges : Ranges) (glyph : Nat) : Nat :=
  ((ranges.find? fun (first, last, _) => first ≤ glyph ∧ glyph ≤ last).map (·.2.2)).getD 0

/-- What the text asks of ranges with classes: they have no glyph in common, and are in the order of their first glyphs
(`chapter2#class-definition-format-2/3,5`). -/
def AreApart (ranges : Ranges) : Prop := ranges.Pairwise fun a b => a.2.1 < b.1

/-- What is asked of a class: that of every range that has the glyph, wherever it stands, and 0 for a glyph that no range has. -/
def IsClass (class_ : Ranges → Nat → Nat) : Prop :=
  ∀ ranges, AreApart ranges → ∀ glyph,
    (∀ r ∈ ranges, r.1 ≤ glyph → glyph ≤ r.2.1 → class_ ranges glyph = r.2.2) ∧
    ((∀ r ∈ ranges, ¬ (r.1 ≤ glyph ∧ glyph ≤ r.2.1)) → class_ ranges glyph = 0)

/-- spec 064 FR6: a glyph has one class, by whichever range one looks, if the ranges do not overlap. -/
theorem classOf_isClass : IsClass classOf := by
  intro ranges
  induction ranges with
  | nil => intro _ glyph; exact ⟨fun r hr => absurd hr (by simp), fun _ => rfl⟩
  | cons range rest ih =>
    obtain ⟨first, last, class_⟩ := range
    intro apart glyph
    obtain ⟨before, apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨has, none⟩ := ih apart glyph
    unfold classOf at has none ⊢
    by_cases h : first ≤ glyph ∧ glyph ≤ last
    · refine ⟨fun r hr low high => ?_, fun outside => absurd h (outside _ (List.mem_cons_self ..))⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [h]
      · have := before r hr
        simp only at this
        omega
    · simp only [List.find?_cons, h, decide_false]
      refine ⟨fun r hr low high => ?_, fun outside => none fun r hr => outside r (List.mem_cons_of_mem _ hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact absurd ⟨low, high⟩ h
      · exact has r hr low high

/-- spec 064 FR6: `classOf_isClass` refuses a class of 1 for the glyphs that no range has (spec 005 FR13). -/
theorem class_one_for_others_is_wrong : ¬ IsClass fun ranges glyph =>
    ((ranges.find? fun (first, last, _) => first ≤ glyph ∧ glyph ≤ last).map (·.2.2)).getD 1 :=
  fun h => absurd ((h [] List.Pairwise.nil 5).2 (by simp)) (by decide)

end Fonts.Common
