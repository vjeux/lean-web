import Fonts.Table.MathTable
import Fonts.Math.Values

/-!
# Glyphs that grow

A parenthesis around a tall fraction, a root over it or an arrow with words: `MathVariants` has larger glyphs for a glyph, and parts from which a shape of any size is put together
(`math#mathvariants-table`, `math#mathglyphconstruction-table`, `math#glyphassembly-table`). Everything is in design units, along the direction in which the glyph grows.
-/

namespace Fonts.MathTable

open Layout Common

/-- What a font has for a glyph in a direction: as many tables as the coverage has glyphs, in its order (`math#mathvariants-table`). -/
def MathVariants.construction? (t : MathVariants) (isVertical : Bool) (glyph : Nat) : Read (Option MathGlyphConstruction) := do
  let (coverage, offsets) := if isVertical then (t.vertGlyphCoverageOffset, t.vertGlyphConstructionOffsets) else (t.horizGlyphCoverageOffset, t.horizGlyphConstructionOffsets)
  let some c ← coverage.get? | return none
  let some k := coverageIndex (← c.ranges) glyph | return none
  offsets.linked? k

/-! ## Connections -/

/-- How much two parts overlap at most, and how much longer their connection can get. -/
structure Joint where
  most : Rat
  extra : Rat
deriving Repr, DecidableEq, Inhabited

/-- Where a part ends and the next one begins (`math#glyphassembly-table/13`): they overlap by no more than the connector of either end, and by no less than the font wants, `least`. Of a
connector that is shorter than that, all is used (`docs/open-points.md`).
[`math#glyphassembly-table/12`, `math#mathvariants-table/6,10`] -/
def jointOf (least : Nat) (a b : GlyphPart) : Joint :=
  let most : Rat := min (a.endConnectorLength : Rat) b.startConnectorLength
  { most, extra := most - min (least : Rat) most }

/-- [`math#glyphassembly-table/23`] -/
def joints (least : Nat) : List GlyphPart → List Joint
  | a :: b :: rest => jointOf least a b :: joints least (b :: rest)
  | _ => []

/-- The sizes of an assembly with all connections as short and as long as they can be. -/
def shortest (least : Nat) (parts : List GlyphPart) : Rat := (parts.map fun p => (p.fullAdvance : Rat)).sum - ((joints least parts).map (·.most)).sum
def longest (least : Nat) (parts : List GlyphPart) : Rat := shortest least parts + ((joints least parts).map (·.extra)).sum

/-- By how much each connection gets longer, so that all together get longer by `wanted`: each by the same amount, as step 2 of the page says, and one that has less to give than the others
by all that it has. What they can give is in order, the least first.
[`math#glyphassembly-table/24`] -/
def level : List Rat → Rat → Rat
  | [], _ => 0
  | x :: rest, wanted => let each := wanted / (rest.length + 1); if each ≤ x then each else level rest (wanted - x)

/-- What all connections give when each gives `each`, or all that it has. -/
def given (each : Rat) (extras : List Rat) : Rat := (extras.map (min each)).sum

/-! ## Places -/

/-- A part with where it begins. -/
structure PlacedPart where
  glyph : Nat
  offset : Rat
  advance : Rat
deriving Repr, DecidableEq, Inhabited

/-- Each part behind the one before it, but for what the two overlap.
[`math#glyphassembly-table/4`] -/
def place : List GlyphPart → List Rat → Rat → List PlacedPart
  | [], _, _ => []
  | p :: rest, overlaps, offset => ⟨p.glyphID, offset, p.fullAdvance⟩ :: place rest (overlaps.drop 1) (offset + p.fullAdvance - overlaps.headD 0)

/-- How long an assembly is: where its last part begins, and all of that part (`math#glyphassembly-table`).
[`math#glyphassembly-table/16`] -/
def sizeOf (placed : List PlacedPart) : Rat := match placed.getLast? with
  | some p => p.offset + p.advance
  | none => 0

/-- Steps 1 and 2 of the page: the parts with their largest overlaps, and every connection longer by the same amount until the size is reached. They are as short or as long as they can be for
a size that is less or more than that.
[`math#glyphassembly-table/21,22`] -/
def joined (least : Nat) (parts : List GlyphPart) (size : Rat) : List PlacedPart :=
  let all := joints least parts
  let extras := (all.map (·.extra)).mergeSort
  let wanted := max 0 (min (size - shortest least parts) extras.sum)
  let each := level extras wanted
  place parts (all.map fun j => j.most - min each j.extra) 0

/-- The parts with every extender so many times, and with none of them for 0 (step 1).
[`math#glyphassembly-table/3`] -/
def repeated (parts : List GlyphPart) (count : Nat) : List GlyphPart :=
  parts.flatMap fun p => if Fonts.has p.partFlags EXTENDER_FLAG then List.replicate count p else [p]

/-- The shape for a size, by the three steps of the page: with every extender as few times as the size asks for. `most` is how often that can be at most: a shape whose extenders don't make it
longer, or that has none, is as long as it can be then.
[`math#glyphassembly-table/6,20,25`] -/
def assemble (least : Nat) (parts : List GlyphPart) (size : Rat) (most : Nat := 1000) : List PlacedPart :=
  let count := ((List.range most).find? fun count => size ≤ longest least (repeated parts count)).getD most
  joined least (repeated parts count) size

/-! ## What a glyph becomes -/

/-- A glyph at a size: one glyph, or parts with the italics correction of all of them together. -/
inductive Grown where
  | glyph (id : Nat)
  | parts (all : List PlacedPart) (italicsCorrection : Rat)
deriving Repr, DecidableEq, Inhabited

/-- What to draw for a glyph that is too small for a size (`math#mathglyphconstruction-table`): the first of its variants that is large enough, or else an assembly of its parts, or without
parts the largest variant that there is. A glyph for which the font has nothing stays as it is.
[`math#mathglyphconstruction-table/4,9,10`] -/
def MathVariants.grow (t : MathVariants) (s : Setting) (isVertical : Bool) (glyph : Nat) (size : Rat) : Read Grown := do
  let some c ← t.construction? isVertical glyph | return .glyph glyph
  let ready := (← c.mathGlyphVariantRecords.toArray).toList
  if let some v := ready.find? fun v => size ≤ v.advanceMeasurement then return .glyph v.variantGlyph
  match ← c.glyphAssemblyOffset.get? with
  | some a => return .parts (assemble t.minConnectorOverlap (← a.partRecords.toArray).toList size) (← a.italicsCorrection.across s)
  | none => return .glyph ((ready.foldl (init := (glyph, 0)) fun (g, size) v => if size < v.advanceMeasurement then (v.variantGlyph, v.advanceMeasurement) else (g, size)).1)

/-! ## Sizes -/

theorem given_eq_of_le (each : Rat) : (xs : List Rat) → (∀ x ∈ xs, each ≤ x) → given each xs = each * xs.length
  | [], _ => by simp [given]
  | x :: rest, h => by
    have own := given_eq_of_le each rest fun y hy => h y (List.mem_cons_of_mem _ hy)
    have first := h x List.mem_cons_self
    simp only [given, List.map_cons, List.sum_cons, List.length_cons] at own ⊢
    rw [own]
    grind

theorem given_le (each : Rat) : (xs : List Rat) → given each xs ≤ each * xs.length
  | [] => by simp [given]
  | x :: rest => by
    have own := given_le each rest
    simp only [given, List.map_cons, List.sum_cons, List.length_cons] at own ⊢
    grind

/-- spec 064 FR18: all connections together give what is wanted, when that is no more than they have. -/
theorem given_level : (xs : List Rat) → (wanted : Rat) → xs.Pairwise (· ≤ ·) → (∀ x ∈ xs, 0 ≤ x) → 0 ≤ wanted → wanted ≤ xs.sum → given (level xs wanted) xs = wanted
  | [], wanted, _, _, h0, h => by simp at h; simp [given]; grind
  | x :: rest, wanted, sorted, positive, h0, h => by
    have ⟨first, later⟩ := List.pairwise_cons.mp sorted
    have hx := positive x List.mem_cons_self
    have hn : (0 : Rat) ≤ rest.length := by exact_mod_cast Nat.zero_le _
    have whole : wanted / ((rest.length : Rat) + 1) * ((rest.length : Rat) + 1) = wanted := by grind
    unfold level
    by_cases small : wanted / ((rest.length : Rat) + 1) ≤ x
    · simp only [small, ite_true]
      rw [given_eq_of_le _ _ (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact small
        · have := first y hy; grind)]
      simp only [List.length_cons]
      push_cast
      exact whole
    · simp only [small, ite_false]
      simp only [List.sum_cons] at h
      have none_below : 0 ≤ x * (rest.length : Rat) := Rat.mul_nonneg hx hn
      have above : x * ((rest.length : Rat) + 1) < wanted := by
        have := Rat.mul_lt_mul_of_pos_right (a := x) (b := wanted / ((rest.length : Rat) + 1)) (c := (rest.length : Rat) + 1) (by grind) (by grind)
        grind
      have own := given_level rest (wanted - x) later (fun y hy => positive y (List.mem_cons_of_mem _ hy)) (by grind) (by grind)
      have enough : x ≤ level rest (wanted - x) := by
        have most := given_le (level rest (wanted - x)) rest
        by_cases less : x ≤ level rest (wanted - x)
        · exact less
        · have := Rat.mul_le_mul_of_nonneg_right (a := level rest (wanted - x)) (b := x) (c := (rest.length : Rat)) (by grind) hn
          grind
      simp only [given, List.map_cons, List.sum_cons] at own ⊢
      rw [own]
      grind

private theorem part_nonneg {wanted n : Rat} (h : 0 ≤ wanted) (hn : 0 ≤ n) : 0 ≤ wanted / (n + 1) := by
  by_cases less : 0 ≤ wanted / (n + 1)
  · exact less
  · have whole : wanted / (n + 1) * (n + 1) = wanted := by grind
    have := Rat.mul_lt_mul_of_pos_right (a := wanted / (n + 1)) (b := 0) (c := n + 1) (by grind) (by grind)
    grind

theorem level_nonneg : (xs : List Rat) → (wanted : Rat) → (∀ x ∈ xs, 0 ≤ x) → 0 ≤ wanted → 0 ≤ level xs wanted
  | [], _, _, _ => by simp [level]
  | x :: rest, wanted, positive, h0 => by
    have hn : (0 : Rat) ≤ rest.length := by exact_mod_cast Nat.zero_le _
    have hx := positive x List.mem_cons_self
    unfold level
    by_cases small : wanted / ((rest.length : Rat) + 1) ≤ x
    · simp only [small, ite_true]
      exact part_nonneg h0 hn
    · simp only [small, ite_false]
      refine level_nonneg rest _ (fun y hy => positive y (List.mem_cons_of_mem _ hy)) ?_
      have none_below : 0 ≤ x * (rest.length : Rat) := Rat.mul_nonneg hx hn
      have whole : wanted / ((rest.length : Rat) + 1) * ((rest.length : Rat) + 1) = wanted := by grind
      have := Rat.mul_lt_mul_of_pos_right (a := x) (b := wanted / ((rest.length : Rat) + 1)) (c := (rest.length : Rat) + 1) (by grind) (by grind)
      grind

private theorem given_perm (each : Rat) {xs ys : List Rat} (h : xs.Perm ys) : given each xs = given each ys := by
  induction h with
  | nil => rfl
  | cons x _ own => simp only [given, List.map_cons, List.sum_cons] at own ⊢; rw [own]
  | swap x y _ => simp only [given, List.map_cons, List.sum_cons]; grind
  | trans _ _ one two => exact one.trans two

private theorem sum_perm {xs ys : List Rat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ own => simp only [List.sum_cons]; rw [own]
  | swap x y _ => simp only [List.sum_cons]; grind
  | trans _ _ one two => exact one.trans two

private theorem sum_overlaps (each : Rat) : (all : List Joint) → (all.map fun j => j.most - min each j.extra).sum = (all.map (·.most)).sum - given each (all.map (·.extra))
  | [] => by simp [given]; grind
  | j :: rest => by
    have own := sum_overlaps each rest
    simp only [given, List.map_cons, List.sum_cons] at own ⊢
    rw [own]
    grind

/-- Parts that are put behind each other are as long as all of their advances together, without what they overlap. -/
theorem sizeOf_place : (p : GlyphPart) → (rest : List GlyphPart) → (overlaps : List Rat) → (start : Rat) → overlaps.length = rest.length →
    sizeOf (place (p :: rest) overlaps start) = start + ((p :: rest).map fun p => (p.fullAdvance : Rat)).sum - overlaps.sum
  | p, [], overlaps, start, h => by
    have : overlaps = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    simp [place, sizeOf]
    grind
  | p, q :: rest, [], start, h => by simp at h
  | p, q :: rest, o :: overlaps, start, h => by
    have own := sizeOf_place q rest overlaps (start + p.fullAdvance - o) (by simpa using h)
    have same : sizeOf (place (p :: q :: rest) (o :: overlaps) start) = sizeOf (place (q :: rest) overlaps (start + p.fullAdvance - o)) := by
      simp [place, sizeOf, List.getLast?_cons_cons]
    rw [same, own]
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem length_joints (least : Nat) : (p : GlyphPart) → (rest : List GlyphPart) → (joints least (p :: rest)).length = rest.length
  | _, [] => rfl
  | _, q :: rest => by simp [joints, length_joints least q rest]

theorem extra_nonneg (least : Nat) : (parts : List GlyphPart) → ∀ j ∈ joints least parts, 0 ≤ j.extra
  | [], _, h | [_], _, h => by simp [joints] at h
  | a :: b :: rest, j, h => by
    simp only [joints, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [jointOf]; grind
    · exact extra_nonneg least (b :: rest) j h

/-- What the connections of an assembly are made longer by, for any size: none of them is shorter than it can be, and together they give what is missing of the size, if they can. -/
private theorem given_joined (least : Nat) (parts : List GlyphPart) (size : Rat) :
    let extras := ((joints least parts).map (·.extra)).mergeSort
    let wanted := max 0 (min (size - shortest least parts) extras.sum)
    0 ≤ level extras wanted ∧ given (level extras wanted) ((joints least parts).map (·.extra)) = wanted ∧ extras.sum = ((joints least parts).map (·.extra)).sum := by
  intro extras wanted
  have perm : extras.Perm ((joints least parts).map (·.extra)) := List.mergeSort_perm _ _
  have sorted : extras.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Rat => decide (a ≤ b)) (fun a b c => by simp; grind) (fun a b => by simp; grind) ((joints least parts).map (·.extra))
    simpa using this
  have positive : ∀ x ∈ extras, 0 ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    exact extra_nonneg least parts j hj
  have total : 0 ≤ extras.sum := by
    clear_value extras
    clear perm sorted wanted
    induction extras with
    | nil => simp
    | cons x rest own =>
      have := own fun y hy => positive y (List.mem_cons_of_mem _ hy)
      have := positive x List.mem_cons_self
      simp only [List.sum_cons]
      grind
  have h0 : 0 ≤ wanted := by grind
  have h1 : wanted ≤ extras.sum := by grind
  exact ⟨level_nonneg _ _ positive h0, (given_perm _ perm.symm).trans (given_level _ _ sorted positive h0 h1), sum_perm perm⟩

/-- spec 064 FR18: an assembly has exactly the size that is asked for, if its parts can have it, and otherwise the one of their shortest and their longest size that is nearer
(`math#glyphassembly-table`, steps 1 and 2). -/
theorem sizeOf_joined (least : Nat) (parts : List GlyphPart) (size : Rat) : sizeOf (joined least parts size) = max (shortest least parts) (min size (longest least parts)) := by
  have ⟨_, gives, all⟩ := given_joined least parts size
  match parts with
  | [] => simp [joined, place, sizeOf, joints, shortest, longest]; grind
  | p :: rest =>
    have sum := sum_overlaps (level ((joints least (p :: rest)).map (·.extra)).mergeSort
      (max 0 (min (size - shortest least (p :: rest)) ((joints least (p :: rest)).map (·.extra)).mergeSort.sum))) (joints least (p :: rest))
    unfold joined
    simp only
    rw [sizeOf_place p rest _ 0 (by simp [length_joints]), sum, gives, all]
    simp only [longest, shortest]
    grind

/-- spec 064 FR18: two parts overlap by no more than the connector of either end that meets there, and by no less than the font wants or, where a connector is shorter than that, by all of it
(`math#glyphassembly-table/13`). -/
theorem overlaps_of_joined (least : Nat) (parts : List GlyphPart) (size : Rat) :
    let extras := ((joints least parts).map (·.extra)).mergeSort
    let each := level extras (max 0 (min (size - shortest least parts) extras.sum))
    ∀ j ∈ joints least parts, j.most - j.extra ≤ j.most - min each j.extra ∧ j.most - min each j.extra ≤ j.most := by
  intro extras each j hj
  have := (given_joined least parts size).1
  have := extra_nonneg least parts j hj
  grind

/-- spec 064 FR18: an assembly is no shorter than what is asked for, if its extenders make it long enough at all (`math#glyphassembly-table`, step 3). -/
theorem size_le_assemble (least : Nat) (parts : List GlyphPart) (size : Rat) (most : Nat) (h : ∃ count < most, size ≤ longest least (repeated parts count)) :
    size ≤ sizeOf (assemble least parts size most) := by
  obtain ⟨count, small, enough⟩ := h
  have found : ((List.range most).find? fun count => decide (size ≤ longest least (repeated parts count))).isSome := by
    simp only [List.find?_isSome, List.mem_range, decide_eq_true_eq]
    exact ⟨count, small, enough⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp found
  have enough : size ≤ longest least (repeated parts n) := by simpa using List.find?_some hn
  unfold assemble
  simp only [hn, Option.getD_some]
  rw [sizeOf_joined]
  grind

end Fonts.MathTable
