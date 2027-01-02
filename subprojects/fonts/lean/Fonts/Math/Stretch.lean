import Fonts.Math.Grow

/-!
# How a web page stretches a glyph

MathML Core, 5.3.1 and 5.3.2, by which browsers set formulas: a glyph is put together from parts that all overlap by the same amount, with every extender as often as the others, and not by the steps
that the page `math` proposes (`Fonts.Math.Grow`). What the sections take from a font is the same: its variants, and its parts with their connectors.
-/

namespace Fonts.MathTable

open Layout Common

/-! ## Assemblies (5.3.1) -/

/-- [`math#glyphassembly-table/18`, `math/GlyphPart record/5`] -/
def isExtender (p : GlyphPart) : Bool := Fonts.has p.partFlags EXTENDER_FLAG

/-- The parts that are repeated, and those that are there once; and the sum of the advances of some parts. -/
def extenders (parts : List GlyphPart) : List GlyphPart := parts.filter isExtender
def others (parts : List GlyphPart) : List GlyphPart := parts.filter fun p => !isExtender p
def advances (parts : List GlyphPart) : Rat := (parts.map fun p => (p.fullAdvance : Rat)).sum

/-- How much longer an assembly is at least with every extender once more: their advances without the least overlaps. -/
def growth (least : Nat) (parts : List GlyphPart) : Rat := advances (extenders parts) - (least : Rat) * ((extenders parts).length : Rat)

/-- The connectors at which parts meet: both of an extender, which can stand beside itself, and of the others all but the start of the first part and the end of the last one. MathML Core leaves out the
start of the last part and the end of the first one instead, and asks both outer ends to be long enough, where no part is (`docs/spec-issues/mathml-core-connectors.md`). -/
def connectors (parts : List GlyphPart) : List Rat :=
  ((parts.zipIdx.filter fun (p, k) => isExtender p || k ≠ 0).map fun (p, _) => (p.startConnectorLength : Rat)) ++
    (parts.zipIdx.filter fun (p, k) => isExtender p || k + 1 ≠ parts.length).map fun (p, _) => (p.endConnectorLength : Rat)

/-- Whether an assembly is used at all: it has extenders, it gets longer with them, and its connectors are long enough for the least overlap. -/
def isValid (least : Nat) (parts : List GlyphPart) : Bool := parts.any isExtender && 0 < growth least parts && (connectors parts).all ((least : Rat) ≤ ·)

/-- How many glyphs there are with every extender `count` times, and how long they are with an overlap. -/
def glyphCount (parts : List GlyphPart) (count : Nat) : Nat := (others parts).length + count * (extenders parts).length
def sizeWith (parts : List GlyphPart) (overlap : Rat) (count : Nat) : Rat :=
  advances (others parts) + (count : Rat) * advances (extenders parts) - overlap * ((glyphCount parts count : Rat) - 1)

/-- How often every extender is there for a size: the least number with which the assembly is long enough with the least overlap. -/
def repetitions (least : Nat) (parts : List GlyphPart) (size : Rat) : Nat :=
  ((size - advances (others parts) + (least : Rat) * ((others parts).length - 1)) / growth least parts).ceil.toNat

/-- The overlap of all connections: what makes the assembly as long as the size, but no more than any connector. With one glyph there is none. -/
def overlapFor (least : Nat) (parts : List GlyphPart) (size : Rat) : Rat :=
  let count := repetitions least parts size
  if glyphCount parts count ≤ 1 then 0 else (connectors parts).foldl min ((sizeWith parts 0 count - size) / ((glyphCount parts count : Rat) - 1))

/-- The glyphs of an assembly in their places, from the left or from the bottom. -/
def stretched (least : Nat) (parts : List GlyphPart) (size : Rat) : List PlacedPart :=
  let all := repeated parts (repetitions least parts size)
  place all (List.replicate (all.length - 1) (overlapFor least parts size)) 0

/-! ## Glyphs (5.3.2) -/

/-- What a glyph becomes, and its italics correction. -/
def Source.stretch (m : Source) (isVertical : Bool) (glyph : Nat) (own size : Rat) : Read (Option Grown) := do
  let some t := m.variants? | return none
  let some c ← t.construction? isVertical glyph | return none
  if size ≤ own then return some (.glyph glyph)
  let ready := (← c.mathGlyphVariantRecords.toArray).toList
  if let some v := ready.find? fun v => size ≤ v.advanceMeasurement then return some (.glyph v.variantGlyph)
  if let some a ← c.glyphAssemblyOffset.get? then
    let parts := (← a.partRecords.toArray).toList
    if isValid t.minConnectorOverlap parts then return some (.parts (stretched t.minConnectorOverlap parts size) (← a.italicsCorrection.across m.setting))
  -- the last one that was tried
  return some (.glyph ((ready.getLast?.map (·.variantGlyph)).getD glyph))

/-- How wide a glyph that is stretched upwards can become at most: the widest of the glyph, of its variants and of its parts. `widthOf` is the advance of a glyph. -/
def Source.stretchedWidth (m : Source) (glyph : Nat) (widthOf : Nat → Read Rat) : Read Rat := do
  let own ← widthOf glyph
  let some t := m.variants? | return own
  let some c ← t.construction? true glyph | return own
  let ready ← (← c.mathGlyphVariantRecords.toArray).toList.mapM fun v => widthOf v.variantGlyph
  let parts ← match ← c.glyphAssemblyOffset.get? with
    | some a => do
      let parts := (← a.partRecords.toArray).toList
      if isValid t.minConnectorOverlap parts then parts.mapM fun p => widthOf p.glyphID else pure []
    | none => pure []
  return (ready ++ parts).foldl max own

/-! ## Sizes -/

theorem sizeWith_zero (parts : List GlyphPart) (overlap : Rat) (count : Nat) :
    sizeWith parts overlap count = sizeWith parts 0 count - overlap * ((glyphCount parts count : Rat) - 1) := by
  simp only [sizeWith]
  grind

/-- With the least overlap an assembly is `growth` longer for every time that its extenders are there. -/
theorem sizeWith_least (least : Nat) (parts : List GlyphPart) (count : Nat) :
    sizeWith parts least count = advances (others parts) - (least : Rat) * (((others parts).length : Rat) - 1) + (count : Rat) * growth least parts := by
  simp only [sizeWith, glyphCount, growth]
  push_cast
  grind

/-- spec 064 FR18: with the least overlap an assembly is as long as what is asked for, or longer (MathML Core, 5.3.1). -/
theorem size_le_repetitions (least : Nat) (parts : List GlyphPart) (size : Rat) (grows : 0 < growth least parts) : size ≤ sizeWith parts least (repetitions least parts size) := by
  rw [sizeWith_least]
  unfold repetitions
  generalize hq : (size - advances (others parts) + (least : Rat) * ((others parts).length - 1)) / growth least parts = q
  have whole : q * growth least parts = size - advances (others parts) + (least : Rat) * ((others parts).length - 1) := by rw [← hq]; grind
  have above : q ≤ ((q.ceil.toNat : Nat) : Rat) := by
    have one : q ≤ (q.ceil : Rat) := Rat.le_ceil
    have two : (q.ceil : Rat) ≤ ((q.ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
    rw [Rat.intCast_natCast] at two
    exact Rat.le_trans one two
  have := Rat.mul_le_mul_of_nonneg_right above (Rat.le_of_lt grows)
  grind

/-- spec 064 FR18: and no fewer repetitions would do. -/
theorem repetitions_least (least : Nat) (parts : List GlyphPart) (size : Rat) (grows : 0 < growth least parts) (count : Nat) (few : count < repetitions least parts size) :
    sizeWith parts least count < size := by
  rw [sizeWith_least]
  unfold repetitions at few
  generalize hq : (size - advances (others parts) + (least : Rat) * ((others parts).length - 1)) / growth least parts = q at few
  have whole : q * growth least parts = size - advances (others parts) + (least : Rat) * ((others parts).length - 1) := by rw [← hq]; grind
  have below : (count : Int) < q.ceil := by omega
  have below := Rat.lt_ceil_iff.mp below
  rw [Rat.intCast_natCast] at below
  have := Rat.mul_lt_mul_of_pos_right below grows
  grind

private theorem foldl_min_le (all : List Rat) : ∀ x : Rat, all.foldl min x ≤ x := by
  induction all with
  | nil => intro x; exact Rat.le_refl
  | cons y rest own => intro x; simp only [List.foldl_cons]; have := own (min x y); grind

private theorem le_foldl_min (least : Rat) (all : List Rat) : ∀ x : Rat, least ≤ x → (∀ y ∈ all, least ≤ y) → least ≤ all.foldl min x := by
  induction all with
  | nil => intro x h _; exact h
  | cons y rest own =>
    intro x h hall
    simp only [List.foldl_cons]
    exact own (min x y) (by have := hall y List.mem_cons_self; grind) fun z hz => hall z (List.mem_cons_of_mem _ hz)

/-- spec 064 FR18: an assembly is as long as what is asked for, or longer where its connectors are too short for more, and its parts overlap by no less than the font wants (MathML Core, 5.3.1). It has
to have a glyph: for a size below 0 and parts that are all extenders there is none. -/
theorem size_le_stretched (least : Nat) (parts : List GlyphPart) (size : Rat) (valid : isValid least parts) (some_ : 1 ≤ glyphCount parts (repetitions least parts size)) :
    size ≤ sizeWith parts (overlapFor least parts size) (repetitions least parts size) ∧
      (1 < glyphCount parts (repetitions least parts size) → (least : Rat) ≤ overlapFor least parts size) := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨_, grows⟩, long⟩ := valid
  have enough := size_le_repetitions least parts size grows
  rw [sizeWith_zero] at enough ⊢
  unfold overlapFor
  simp only
  generalize hn : glyphCount parts (repetitions least parts size) = n at some_ enough ⊢
  generalize hs : sizeWith parts 0 (repetitions least parts size) = whole at enough ⊢
  by_cases one : n ≤ 1
  · have : n = 1 := by omega
    subst this
    simp only [Nat.le_refl, ite_true]
    constructor
    · grind
    · omega
  · simp only [one, ite_false]
    have many : (0 : Rat) < (n : Rat) - 1 := by
      have : (1 : Rat) < (n : Rat) := by exact_mod_cast Nat.lt_of_not_le one
      grind
    have part : (whole - size) / ((n : Rat) - 1) * ((n : Rat) - 1) = whole - size := by grind
    have most := foldl_min_le (connectors parts) ((whole - size) / ((n : Rat) - 1))
    constructor
    · have := Rat.mul_le_mul_of_nonneg_right most (Rat.le_of_lt many)
      grind
    · intro _
      refine le_foldl_min _ _ _ ?_ fun y hy => by simpa using long y hy
      by_cases less : (least : Rat) ≤ (whole - size) / ((n : Rat) - 1)
      · exact less
      · have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp less) many
        grind

private theorem length_repeated (count : Nat) : (parts : List GlyphPart) → (repeated parts count).length = glyphCount parts count
  | [] => by simp [repeated, glyphCount, others, extenders]
  | p :: rest => by
    have own := length_repeated count rest
    simp only [repeated, glyphCount, others, extenders, List.flatMap_cons, List.length_append, List.filter_cons, isExtender] at own ⊢
    by_cases h : Fonts.has p.partFlags EXTENDER_FLAG
    · simp only [h, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.length_replicate, List.length_cons, own]
      rw [Nat.mul_add]
      omega
    · simp only [h, ite_false, Bool.not_false, ite_true, List.length_cons, List.length_nil, own, Bool.false_eq_true]
      omega

private theorem sum_replicate (x : Rat) : (n : Nat) → (List.replicate n x).sum = (n : Rat) * x
  | 0 => by simp
  | n + 1 => by rw [List.replicate_succ, List.sum_cons, sum_replicate x n]; push_cast; grind

private theorem advances_repeated (count : Nat) : (parts : List GlyphPart) → advances (repeated parts count) = advances (others parts) + (count : Rat) * advances (extenders parts)
  | [] => by simp [repeated, advances, others, extenders]; grind
  | p :: rest => by
    have own := advances_repeated count rest
    simp only [repeated, advances, others, extenders, List.flatMap_cons, List.map_append, List.sum_append, List.filter_cons, isExtender] at own ⊢
    by_cases h : Fonts.has p.partFlags EXTENDER_FLAG
    · simp only [h, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.map_replicate, List.map_cons, List.sum_cons, own, sum_replicate]
      grind
    · simp only [h, ite_false, Bool.not_false, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, own, Bool.false_eq_true]
      grind

/-- spec 064 FR18: the glyphs in their places are as long as the formula of MathML Core says, and so no shorter than what is asked for (`size_le_stretched`). -/
theorem sizeOf_stretched (least : Nat) (parts : List GlyphPart) (size : Rat) (some_ : 1 ≤ glyphCount parts (repetitions least parts size)) :
    sizeOf (stretched least parts size) = sizeWith parts (overlapFor least parts size) (repetitions least parts size) := by
  have length := length_repeated (repetitions least parts size) parts
  have sum := advances_repeated (repetitions least parts size) parts
  unfold stretched
  simp only
  generalize repeated parts (repetitions least parts size) = all at length sum ⊢
  match all with
  | [] => simp at length; omega
  | p :: rest =>
    rw [sizeOf_place p rest _ 0 (by simp), sum_replicate]
    simp only [sizeWith, ← length, List.length_cons, Nat.add_sub_cancel] at sum ⊢
    simp only [advances] at sum ⊢
    rw [sum]
    push_cast
    grind

end Fonts.MathTable
