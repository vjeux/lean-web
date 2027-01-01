import Pdf.Graphics.Text

/-!
# Proofs over PDF text state and positioning (ISO 32000-2, 9.2–9.4)

Domain theorems over `Pdf.Graphics.Text` covering the text rendering matrix `Trm`, line and text
matrix updates (`moved`, `nextLine`, `Td`, `TD`, `Tm`, `T*`), horizontal and vertical glyph
advances (`Tc`, `Tw`, `Tz`), `TJ` numeric adjustments, text rendering modes (`Tr` 0–7), string
layout (`glyphsAt`), text object termination (`endText`), and operator dispatch (`setText`).
-/

namespace Pdf.Machine

open Raster (Point Transform)

/-! ## Helpers -/

private theorem translation_zero_eq : Matrix.translation 0 0 = ({} : Transform) := rfl

private theorem translation_concat_translation (tx₁ ty₁ tx₂ ty₂ : Rat) :
    Matrix.concatenated (Matrix.translation tx₂ ty₂) (Matrix.translation tx₁ ty₁) =
    Matrix.translation (tx₁ + tx₂) (ty₁ + ty₂) := by
  simp only [Matrix.concatenated, Matrix.translation, Transform.after, Transform.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem concatenated_assoc (t u v : Transform) :
    Matrix.concatenated t (Matrix.concatenated u v) =
    Matrix.concatenated (Matrix.concatenated t u) v := by
  simp only [Matrix.concatenated, Transform.after, Transform.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem concatenated_id_left (t : Transform) :
    Matrix.concatenated {} t = t := by
  cases t
  simp only [Matrix.concatenated, Transform.after, Transform.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem concatenated_id_right (t : Transform) :
    Matrix.concatenated t {} = t := by
  cases t
  simp only [Matrix.concatenated, Transform.after, Transform.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem concatenated_translation_apply (tx ty : Rat) (t : Transform) (p : Point) :
    (Matrix.concatenated (Matrix.translation tx ty) t).apply p =
    t.apply ⟨p.x + tx, p.y + ty⟩ := by
  rw [Matrix.apply_concatenated]
  simp only [Matrix.translation, Transform.apply]
  grind

private theorem textParamMatrix_eq_scale_then_rise (text : TextState) :
    (⟨text.size * text.scaling, 0, 0, text.size, 0, text.rise⟩ : Transform) =
    Matrix.concatenated (Matrix.scaling (text.size * text.scaling) text.size)
      (Matrix.translation 0 text.rise) := by
  simp only [Matrix.concatenated, Matrix.scaling, Matrix.translation, Transform.after,
    Transform.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem number_filterMap_one {o : Object} {x : Rat} (h : o.number? = some x) :
    [o].filterMap Object.number? = [x] := by
  simp [List.filterMap, h]

private theorem number_filterMap_two {o₁ o₂ : Object} {x₁ x₂ : Rat}
    (h₁ : o₁.number? = some x₁) (h₂ : o₂.number? = some x₂) :
    [o₁, o₂].filterMap Object.number? = [x₁, x₂] := by
  simp [List.filterMap, h₁, h₂]

private theorem number_filterMap_six {o₁ o₂ o₃ o₄ o₅ o₆ : Object} {a b c d e f : Rat}
    (h₁ : o₁.number? = some a) (h₂ : o₂.number? = some b) (h₃ : o₃.number? = some c)
    (h₄ : o₄.number? = some d) (h₅ : o₅.number? = some e) (h₆ : o₆.number? = some f) :
    [o₁, o₂, o₃, o₄, o₅, o₆].filterMap Object.number? = [a, b, c, d, e, f] := by
  simp [List.filterMap, h₁, h₂, h₃, h₄, h₅, h₆]

/-! ## Text rendering matrix `Trm` (ISO 32000-2, 9.4.4) -/

/-- spec 070 FR10: `Trm` factors as horizontal/vertical scaling by `Tfs * Th` and `Tfs`, followed by vertical rise
`Trise`, followed by `Tm`, followed by `CTM`. -/
theorem renderingMatrix_factorization (machine : Machine) :
    machine.renderingMatrix =
    Matrix.concatenated
      (Matrix.scaling (machine.state.text.size * machine.state.text.scaling) machine.state.text.size)
      (Matrix.concatenated (Matrix.translation 0 machine.state.text.rise)
        (Matrix.concatenated machine.textMatrix machine.state.matrix)) := by
  unfold renderingMatrix
  dsimp only
  rw [textParamMatrix_eq_scale_then_rise, ← concatenated_assoc]

/-- Action of `Trm` on a point in unscaled glyph/text coordinates. -/
theorem renderingMatrix_apply (machine : Machine) (p : Point) :
    machine.renderingMatrix.apply p =
    machine.state.matrix.apply
      (machine.textMatrix.apply
        ⟨p.x * (machine.state.text.size * machine.state.text.scaling),
         p.y * machine.state.text.size + machine.state.text.rise⟩) := by
  unfold renderingMatrix
  dsimp only
  rw [Matrix.apply_concatenated, Matrix.apply_concatenated]
  congr 1
  congr 1
  simp only [Transform.apply, Point.mk.injEq]
  constructor <;> grind

/-- The text-space origin maps to `(0, Trise)` transformed by `Tm` then `CTM`. -/
theorem renderingMatrix_origin (machine : Machine) :
    machine.renderingMatrix.apply ⟨0, 0⟩ =
    machine.state.matrix.apply (machine.textMatrix.apply ⟨0, machine.state.text.rise⟩) := by
  rw [renderingMatrix_apply]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-- At unit size, unit horizontal scale, and zero rise, `Trm` reduces to `Tm` followed by `CTM`. -/
theorem renderingMatrix_unit_params (machine : Machine)
    (hsize : machine.state.text.size = 1)
    (hscale : machine.state.text.scaling = 1)
    (hrise : machine.state.text.rise = 0) :
    machine.renderingMatrix = Matrix.concatenated machine.textMatrix machine.state.matrix := by
  unfold renderingMatrix
  dsimp only
  rw [hsize, hscale, hrise]
  have hid : (⟨(1 : Rat) * 1, 0, 0, 1, 0, 0⟩ : Transform) = {} := by
    simp only [Transform.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  rw [hid, concatenated_id_left]

/-- With zero font size, `Trm` collapses every point to the baseline-shifted origin. -/
theorem renderingMatrix_zero_size (machine : Machine)
    (hsize : machine.state.text.size = 0) (p : Point) :
    machine.renderingMatrix.apply p =
    machine.state.matrix.apply (machine.textMatrix.apply ⟨0, machine.state.text.rise⟩) := by
  rw [renderingMatrix_apply, hsize]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-- Changing `Tc`, `Tw`, `TL`, `Tr`, `Tf` (font object only), or `TK` leaves `Trm` unchanged. -/
theorem renderingMatrix_independent_of_non_geometric_text_state
    (machine : Machine) (tc tw tl : Rat) (mode : Nat) (font : Option Object) (knockout : Bool) :
    (machine.withState fun s => { s with text := { s.text with
      charSpacing := tc, wordSpacing := tw, leading := tl, mode, font, knockout } }).renderingMatrix =
    machine.renderingMatrix := rfl

/-- Moving `Tm` by `(tx, ty)` shifts the input point inside `Tm` by `(tx, ty)`. -/
theorem renderingMatrix_after_moved (machine : Machine) (tx ty : Rat) (p : Point) :
    (machine.moved tx ty).renderingMatrix.apply p =
    machine.state.matrix.apply
      (machine.textMatrix.apply
        ⟨p.x * (machine.state.text.size * machine.state.text.scaling) + tx,
         p.y * machine.state.text.size + machine.state.text.rise + ty⟩) := by
  rw [renderingMatrix_apply]
  change machine.state.matrix.apply
    ((Matrix.concatenated (Matrix.translation tx ty) machine.textMatrix).apply _) = _
  rw [concatenated_translation_apply]
  rfl

/-- Translating horizontally by `w * Tfs * Th` shifts the `Trm` input x-coordinate by `w`. -/
theorem renderingMatrix_moved_horizontal_scaled (machine : Machine) (w : Rat) (p : Point) :
    (machine.moved (w * machine.state.text.size * machine.state.text.scaling) 0).renderingMatrix.apply p =
    machine.renderingMatrix.apply ⟨p.x + w, p.y⟩ := by
  rw [renderingMatrix_after_moved, renderingMatrix_apply]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-- Translating vertically by `w * Tfs` shifts the `Trm` input y-coordinate by `w`. -/
theorem renderingMatrix_moved_vertical_scaled (machine : Machine) (w : Rat) (p : Point) :
    (machine.moved 0 (w * machine.state.text.size)).renderingMatrix.apply p =
    machine.renderingMatrix.apply ⟨p.x, p.y + w⟩ := by
  rw [renderingMatrix_after_moved, renderingMatrix_apply]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-- Horizontal scaling `Th` acts as a pure x-axis scale in text space prior to `Tm`. -/
theorem renderingMatrix_scaling_factor (machine : Machine) (k : Rat) (p : Point) :
    (machine.withState fun s =>
      { s with text := { s.text with scaling := k * s.text.scaling } }).renderingMatrix.apply p =
    machine.renderingMatrix.apply ⟨k * p.x, p.y⟩ := by
  simp only [withState, renderingMatrix_apply]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-- Text rise `Trise` acts as a pure y-axis shift prior to `Tm` and `CTM`. -/
theorem renderingMatrix_rise_shifts_y (machine : Machine) (r : Rat) (p : Point) :
    (machine.withState fun s =>
      { s with text := { s.text with rise := s.text.rise + r } }).renderingMatrix.apply p =
    (machine.moved 0 r).renderingMatrix.apply p := by
  rw [renderingMatrix_apply, renderingMatrix_after_moved]
  simp only [withState]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-! ## `moved` and `nextLine` (matrix updates and `Tlm` sync) -/

theorem moved_zero (machine : Machine) : machine.moved 0 0 = machine := by
  cases machine
  simp only [moved, translation_zero_eq, concatenated_id_left]

theorem moved_add (machine : Machine) (tx₁ ty₁ tx₂ ty₂ : Rat) :
    (machine.moved tx₁ ty₁).moved tx₂ ty₂ = machine.moved (tx₁ + tx₂) (ty₁ + ty₂) := by
  cases machine
  simp only [moved, concatenated_assoc, translation_concat_translation]

theorem moved_comm (machine : Machine) (tx₁ ty₁ tx₂ ty₂ : Rat) :
    (machine.moved tx₁ ty₁).moved tx₂ ty₂ = (machine.moved tx₂ ty₂).moved tx₁ ty₁ := by
  rw [moved_add, moved_add]
  have hx : tx₁ + tx₂ = tx₂ + tx₁ := by grind
  have hy : ty₁ + ty₂ = ty₂ + ty₁ := by grind
  rw [hx, hy]

theorem moved_inverse (machine : Machine) (tx ty : Rat) :
    (machine.moved tx ty).moved (-tx) (-ty) = machine := by
  rw [moved_add]
  have hx : tx + -tx = 0 := by grind
  have hy : ty + -ty = 0 := by grind
  rw [hx, hy, moved_zero]

theorem moved_preserves_lineMatrix (machine : Machine) (tx ty : Rat) :
    (machine.moved tx ty).lineMatrix = machine.lineMatrix := rfl

theorem moved_preserves_state (machine : Machine) (tx ty : Rat) :
    (machine.moved tx ty).state = machine.state := rfl

theorem moved_preserves_marks (machine : Machine) (tx ty : Rat) :
    (machine.moved tx ty).marks = machine.marks := rfl

theorem moved_apply_textMatrix (machine : Machine) (tx ty : Rat) (p : Point) :
    (machine.moved tx ty).textMatrix.apply p = machine.textMatrix.apply ⟨p.x + tx, p.y + ty⟩ :=
  concatenated_translation_apply tx ty machine.textMatrix p

/-- `Td` always leaves `Tm` and `Tlm` synchronized. -/
theorem nextLine_syncs_matrices (machine : Machine) (tx ty : Rat) :
    (machine.nextLine tx ty).textMatrix = (machine.nextLine tx ty).lineMatrix := rfl

theorem nextLine_zero_of_synced (machine : Machine) (h : machine.textMatrix = machine.lineMatrix) :
    machine.nextLine 0 0 = machine := by
  cases machine
  simp only [nextLine, translation_zero_eq, concatenated_id_left] at h ⊢
  subst h
  rfl

theorem nextLine_add (machine : Machine) (tx₁ ty₁ tx₂ ty₂ : Rat) :
    (machine.nextLine tx₁ ty₁).nextLine tx₂ ty₂ = machine.nextLine (tx₁ + tx₂) (ty₁ + ty₂) := by
  cases machine
  simp only [nextLine, concatenated_assoc, translation_concat_translation]

theorem nextLine_comm (machine : Machine) (tx₁ ty₁ tx₂ ty₂ : Rat) :
    (machine.nextLine tx₁ ty₁).nextLine tx₂ ty₂ = (machine.nextLine tx₂ ty₂).nextLine tx₁ ty₁ := by
  rw [nextLine_add, nextLine_add]
  have hx : tx₁ + tx₂ = tx₂ + tx₁ := by grind
  have hy : ty₁ + ty₂ = ty₂ + ty₁ := by grind
  rw [hx, hy]

theorem nextLine_inverse (machine : Machine) (tx ty : Rat) :
    (machine.nextLine tx ty).nextLine (-tx) (-ty) =
    { machine with textMatrix := machine.lineMatrix } := by
  rw [nextLine_add]
  have hx : tx + -tx = 0 := by grind
  have hy : ty + -ty = 0 := by grind
  rw [hx, hy]
  cases machine
  simp only [nextLine, translation_zero_eq, concatenated_id_left]

/-- `nextLine` ignores prior glyph advances stored in `Tm` and moves relative to `Tlm`. -/
theorem nextLine_after_moved (machine : Machine) (dx dy tx ty : Rat) :
    (machine.moved dx dy).nextLine tx ty = machine.nextLine tx ty := rfl

theorem nextLine_preserves_state (machine : Machine) (tx ty : Rat) :
    (machine.nextLine tx ty).state = machine.state := rfl

theorem nextLine_preserves_marks (machine : Machine) (tx ty : Rat) :
    (machine.nextLine tx ty).marks = machine.marks := rfl

theorem nextLine_apply_lineMatrix (machine : Machine) (tx ty : Rat) (p : Point) :
    (machine.nextLine tx ty).lineMatrix.apply p = machine.lineMatrix.apply ⟨p.x + tx, p.y + ty⟩ :=
  concatenated_translation_apply tx ty machine.lineMatrix p

/-! ## Horizontal and vertical glyph advance (ISO 32000-2, 9.4.4, 9.3.2–9.3.4) -/

theorem advance_horizontal (text : TextState) (isSpace : Bool) (width : Rat) :
    advance text false isSpace width =
    ((width * text.size + text.charSpacing + (if isSpace then text.wordSpacing else 0)) *
      text.scaling, 0) := rfl

theorem advance_vertical (text : TextState) (isSpace : Bool) (width : Rat) :
    advance text true isSpace width =
    (0, width * text.size + text.charSpacing + (if isSpace then text.wordSpacing else 0)) := rfl

theorem advance_horizontal_no_dy (text : TextState) (isSpace : Bool) (width : Rat) :
    (advance text false isSpace width).2 = 0 := rfl

theorem advance_vertical_no_dx (text : TextState) (isSpace : Bool) (width : Rat) :
    (advance text true isSpace width).1 = 0 := rfl

/-- `Tw` (word spacing) has no effect on non-space codes in either writing mode. -/
theorem advance_wordSpacing_nonspace (text : TextState) (isVertical : Bool) (tw width : Rat) :
    advance { text with wordSpacing := tw } isVertical false width =
    advance text isVertical false width := by
  cases isVertical <;> simp [advance]

/-- Difference between space and non-space horizontal advance is `Tw * Th`. -/
theorem advance_wordSpacing_diff_horizontal (text : TextState) (width : Rat) :
    (advance text false true width).1 - (advance text false false width).1 =
    text.wordSpacing * text.scaling := by
  simp only [advance, Bool.false_eq_true, ↓reduceIte]
  grind

/-- Difference between space and non-space vertical advance is `Tw`. -/
theorem advance_wordSpacing_diff_vertical (text : TextState) (width : Rat) :
    (advance text true true width).2 - (advance text true false width).2 =
    text.wordSpacing := by
  simp only [advance, ↓reduceIte]
  grind

/-- In vertical writing mode, horizontal scaling `Th` (`Tz`) does not affect advance. -/
theorem advance_vertical_independent_of_scaling (text : TextState) (isSpace : Bool)
    (s width : Rat) :
    advance { text with scaling := s } true isSpace width =
    advance text true isSpace width := by
  simp [advance]

/-- In horizontal writing mode, `Th` (`Tz`) scales the entire advance linearly. -/
theorem advance_horizontal_scaling_factor (text : TextState) (isSpace : Bool) (s width : Rat) :
    (advance { text with scaling := s } false isSpace width).1 =
    (advance { text with scaling := 1 } false isSpace width).1 * s := by
  simp only [advance, Bool.false_eq_true, ↓reduceIte]
  grind

/-- Zero horizontal scaling zeroes out horizontal glyph advance. -/
theorem advance_horizontal_zero_scaling (text : TextState) (isSpace : Bool) (width : Rat)
    (h : text.scaling = 0) :
    advance text false isSpace width = (0, 0) := by
  simp [advance, h]

/-- Adding `Tc` shifts horizontal advance by `Tc * Th`. -/
theorem advance_charSpacing_shift_horizontal (text : TextState) (isSpace : Bool)
    (tc width : Rat) :
    (advance { text with charSpacing := text.charSpacing + tc } false isSpace width).1 =
    (advance text false isSpace width).1 + tc * text.scaling := by
  simp only [advance]
  grind

/-- Adding `Tc` shifts vertical advance by `Tc`. -/
theorem advance_charSpacing_shift_vertical (text : TextState) (isSpace : Bool)
    (tc width : Rat) :
    (advance { text with charSpacing := text.charSpacing + tc } true isSpace width).2 =
    (advance text true isSpace width).2 + tc := by
  simp only [advance]
  grind

/-- Changing the glyph width by `dw` shifts horizontal advance by `dw * Tfs * Th`. -/
theorem advance_horizontal_width_delta (text : TextState) (isSpace : Bool) (w dw : Rat) :
    (advance text false isSpace (w + dw)).1 - (advance text false isSpace w).1 =
    dw * text.size * text.scaling := by
  simp only [advance, Bool.false_eq_true, ↓reduceIte]
  grind

/-- Changing the glyph width by `dw` shifts vertical advance by `dw * Tfs`. -/
theorem advance_vertical_width_delta (text : TextState) (isSpace : Bool) (w dw : Rat) :
    (advance text true isSpace (w + dw)).2 - (advance text true isSpace w).2 =
    dw * text.size := by
  simp only [advance, ↓reduceIte]
  grind

/-- Advance does not depend on `leading`, `rise`, `mode`, `font`, or `knockout`. -/
theorem advance_independent_of_other_fields (text : TextState) (isVertical isSpace : Bool)
    (width tl r : Rat) (mode : Nat) (font : Option Object) (knockout : Bool) :
    advance { text with leading := tl, rise := r, mode, font, knockout } isVertical isSpace width =
    advance text isVertical isSpace width := by
  cases isVertical <;> simp [advance]

/-- Advancing a machine by a horizontal glyph shifts the `Trm` origin along scaled x. -/
theorem renderingMatrix_after_advance_horizontal (machine : Machine) (isSpace : Bool)
    (width : Rat) :
    let (tx, ty) := advance machine.state.text false isSpace width
    (machine.moved tx ty).renderingMatrix.apply ⟨0, 0⟩ =
    machine.state.matrix.apply (machine.textMatrix.apply
      ⟨(width * machine.state.text.size + machine.state.text.charSpacing +
          (if isSpace then machine.state.text.wordSpacing else 0)) * machine.state.text.scaling,
       machine.state.text.rise⟩) := by
  simp only [advance, Bool.false_eq_true, ↓reduceIte, renderingMatrix_after_moved]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-- Advancing a machine by a vertical glyph shifts the `Trm` origin along y. -/
theorem renderingMatrix_after_advance_vertical (machine : Machine) (isSpace : Bool)
    (width : Rat) :
    let (tx, ty) := advance machine.state.text true isSpace width
    (machine.moved tx ty).renderingMatrix.apply ⟨0, 0⟩ =
    machine.state.matrix.apply (machine.textMatrix.apply
      ⟨0,
       machine.state.text.rise +
         (width * machine.state.text.size + machine.state.text.charSpacing +
           (if isSpace then machine.state.text.wordSpacing else 0))⟩) := by
  simp only [advance, ↓reduceIte, renderingMatrix_after_moved]
  congr 1
  congr 1
  simp only [Point.mk.injEq]
  constructor <;> grind

/-! ## `TJ` numeric adjustments (`adjusted`, table 107) -/

theorem adjusted_horizontal (machine : Machine) (amount : Rat) :
    machine.adjusted false amount =
    machine.moved (-amount / 1000 * machine.state.text.size * machine.state.text.scaling) 0 := rfl

theorem adjusted_vertical (machine : Machine) (amount : Rat) :
    machine.adjusted true amount =
    machine.moved 0 (-amount / 1000 * machine.state.text.size) := rfl

theorem adjusted_zero (machine : Machine) (isVertical : Bool) :
    machine.adjusted isVertical 0 = machine := by
  cases isVertical
  · simp only [adjusted, Bool.false_eq_true, ↓reduceIte]
    have h0 : -(0 : Rat) / 1000 * machine.state.text.size * machine.state.text.scaling = 0 := by
      grind
    rw [h0, moved_zero]
  · simp only [adjusted, ↓reduceIte]
    have h0 : -(0 : Rat) / 1000 * machine.state.text.size = 0 := by grind
    rw [h0, moved_zero]

/-- Consecutive `TJ` adjustments combine additively. -/
theorem adjusted_add (machine : Machine) (isVertical : Bool) (a b : Rat) :
    (machine.adjusted isVertical a).adjusted isVertical b =
    machine.adjusted isVertical (a + b) := by
  cases isVertical
  · simp only [adjusted, moved_preserves_state, moved_add, Bool.false_eq_true, ↓reduceIte]
    have hx : -a / 1000 * machine.state.text.size * machine.state.text.scaling +
        -b / 1000 * machine.state.text.size * machine.state.text.scaling =
        -(a + b) / 1000 * machine.state.text.size * machine.state.text.scaling := by grind
    have hy : (0 : Rat) + 0 = 0 := by grind
    rw [hx, hy]
  · simp only [adjusted, moved_preserves_state, moved_add, ↓reduceIte]
    have hx : (0 : Rat) + 0 = 0 := by grind
    have hy : -a / 1000 * machine.state.text.size + -b / 1000 * machine.state.text.size =
        -(a + b) / 1000 * machine.state.text.size := by grind
    rw [hx, hy]

theorem adjusted_neg_inverse (machine : Machine) (isVertical : Bool) (a : Rat) :
    (machine.adjusted isVertical a).adjusted isVertical (-a) = machine := by
  rw [adjusted_add]
  have h : a + -a = 0 := by grind
  rw [h, adjusted_zero]

theorem adjusted_zero_size (machine : Machine) (isVertical : Bool) (amount : Rat)
    (hsize : machine.state.text.size = 0) :
    machine.adjusted isVertical amount = machine := by
  cases isVertical <;> simp [adjusted, hsize, moved_zero]

theorem adjusted_preserves_lineMatrix (machine : Machine) (isVertical : Bool) (amount : Rat) :
    (machine.adjusted isVertical amount).lineMatrix = machine.lineMatrix := by
  cases isVertical <;> rfl

theorem adjusted_preserves_state (machine : Machine) (isVertical : Bool) (amount : Rat) :
    (machine.adjusted isVertical amount).state = machine.state := by
  cases isVertical <;> rfl

/-- In vertical writing mode, `TJ` adjustment is unaffected by horizontal scaling `Tz`. -/
theorem adjusted_vertical_independent_of_scaling (machine : Machine) (s amount : Rat) :
    ((machine.withState fun st =>
      { st with text := { st.text with scaling := s } }).adjusted true amount).textMatrix =
    (machine.adjusted true amount).textMatrix := rfl

/-- Positive `TJ` numbers move backward (negative x) in horizontal mode when `Tfs > 0` and `Th > 0`. -/
theorem adjusted_sign_horizontal_pos (text : TextState) (amount : Rat)
    (hsize : 0 < text.size) (hscale : 0 < text.scaling) (hamt : 0 < amount) :
    -amount / 1000 * text.size * text.scaling < 0 := by
  have h1 : 0 < amount / 1000 := by grind
  have h2 : 0 < amount / 1000 * text.size := Rat.mul_pos h1 hsize
  have h3 : 0 < amount / 1000 * text.size * text.scaling := Rat.mul_pos h2 hscale
  grind

/-- Negative `TJ` numbers move forward (positive x) in horizontal mode when `Tfs > 0` and `Th > 0`. -/
theorem adjusted_sign_horizontal_neg (text : TextState) (amount : Rat)
    (hsize : 0 < text.size) (hscale : 0 < text.scaling) (hamt : amount < 0) :
    0 < -amount / 1000 * text.size * text.scaling := by
  have h1 : 0 < -amount / 1000 := by grind
  have h2 : 0 < -amount / 1000 * text.size := Rat.mul_pos h1 hsize
  exact Rat.mul_pos h2 hscale

/-- Positive `TJ` numbers move negatively along y in vertical mode when `Tfs > 0`. -/
theorem adjusted_sign_vertical_pos (text : TextState) (amount : Rat)
    (hsize : 0 < text.size) (hamt : 0 < amount) :
    -amount / 1000 * text.size < 0 := by
  have h1 : 0 < amount / 1000 := by grind
  have h2 : 0 < amount / 1000 * text.size := Rat.mul_pos h1 hsize
  grind

/-- Negative `TJ` numbers move positively along y in vertical mode when `Tfs > 0`. -/
theorem adjusted_sign_vertical_neg (text : TextState) (amount : Rat)
    (hsize : 0 < text.size) (hamt : amount < 0) :
    0 < -amount / 1000 * text.size := by
  have h1 : 0 < -amount / 1000 := by grind
  exact Rat.mul_pos h1 hsize

/-- A `TJ` adjustment by `amount` matches advancing a zero-spacing non-space glyph of width `-amount / 1000`. -/
theorem adjusted_matches_advance (machine : Machine) (isVertical : Bool) (amount : Rat)
    (hchar : machine.state.text.charSpacing = 0) :
    let (tx, ty) := advance machine.state.text isVertical false (-amount / 1000)
    machine.adjusted isVertical amount = machine.moved tx ty := by
  cases isVertical
  · simp only [adjusted, advance, Bool.false_eq_true, ↓reduceIte, hchar]
    have h0 : -amount / 1000 * machine.state.text.size + 0 + 0 =
        -amount / 1000 * machine.state.text.size := by grind
    rw [h0]
  · simp only [adjusted, advance, Bool.false_eq_true, ↓reduceIte, hchar]
    have h0 : -amount / 1000 * machine.state.text.size + 0 + 0 =
        -amount / 1000 * machine.state.text.size := by grind
    rw [h0]

/-- In horizontal mode, a `TJ` adjustment shifts the `Trm` input x-coordinate by `-amount / 1000`. -/
theorem renderingMatrix_after_adjusted_horizontal (machine : Machine) (amount : Rat) (p : Point) :
    (machine.adjusted false amount).renderingMatrix.apply p =
    machine.renderingMatrix.apply ⟨p.x - amount / 1000, p.y⟩ := by
  rw [adjusted_horizontal]
  have h := renderingMatrix_moved_horizontal_scaled machine (-amount / 1000) p
  have hx : p.x + -amount / 1000 = p.x - amount / 1000 := by grind
  rw [hx] at h
  exact h

/-- In vertical mode, a `TJ` adjustment shifts the `Trm` input y-coordinate by `-amount / 1000`. -/
theorem renderingMatrix_after_adjusted_vertical (machine : Machine) (amount : Rat) (p : Point) :
    (machine.adjusted true amount).renderingMatrix.apply p =
    machine.renderingMatrix.apply ⟨p.x, p.y - amount / 1000⟩ := by
  rw [adjusted_vertical]
  have h := renderingMatrix_moved_vertical_scaled machine (-amount / 1000) p
  have hy : p.y + -amount / 1000 = p.y - amount / 1000 := by grind
  rw [hy] at h
  exact h

/-! ## Text rendering modes `Tr` and `markOf` (ISO 32000-2, 9.3.6, table 104) -/

theorem fills_mode_iff (m : Nat) :
    [0, 2, 4, 6].contains m = true ↔ m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 := by
  simp [List.contains_eq_mem]

theorem strokes_mode_iff (m : Nat) :
    [1, 2, 5, 6].contains m = true ↔ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 6 := by
  simp [List.contains_eq_mem]

theorem markOf_mode0_fill (overprints : Bool) (profile : Profile) (state : GraphicsState) (fp : Paint) (stroke : Option Paint)
    (path : Raster.Path) (h : state.text.mode = 0) :
    markOf overprints profile state (some fp) stroke path = [Mark.object (.fill .nonzero path) fp state.look] := by
  simp [markOf, h]

theorem markOf_mode1_stroke (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill : Option Paint) (sp : Paint)
    (path : Raster.Path) (h : state.text.mode = 1) :
    markOf overprints profile state fill (some sp) path =
    [Mark.object (.stroke state.pen state.matrix path) sp (state.look true)] := by
  simp [markOf, h]

theorem markOf_mode2_fill_stroke (overprints : Bool) (profile : Profile) (state : GraphicsState) (fp sp : Paint) (path : Raster.Path)
    (h : state.text.mode = 2) :
    markOf overprints profile state (some fp) (some sp) path =
    [paintPath.both overprints profile state
      (Mark.object (.fill .nonzero path) fp state.look)
      (Mark.object (.stroke state.pen state.matrix path) sp (state.look true))] := by
  simp [markOf, h]

/-- Mode 2 with no stroke paint falls back to just the fill mark. -/
theorem markOf_mode2_fill_only (overprints : Bool) (profile : Profile) (state : GraphicsState) (fp : Paint) (path : Raster.Path)
    (h : state.text.mode = 2) :
    markOf overprints profile state (some fp) none path = [Mark.object (.fill .nonzero path) fp state.look] := by
  simp [markOf, h]

/-- Mode 2 with no fill paint falls back to just the stroke mark. -/
theorem markOf_mode2_stroke_only (overprints : Bool) (profile : Profile) (state : GraphicsState) (sp : Paint) (path : Raster.Path)
    (h : state.text.mode = 2) :
    markOf overprints profile state none (some sp) path =
    [Mark.object (.stroke state.pen state.matrix path) sp (state.look true)] := by
  simp [markOf, h]

/-- Mode 3 (invisible) produces no painted marks regardless of fill and stroke paints. -/
theorem markOf_mode3_invisible (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Option Paint)
    (path : Raster.Path) (h : state.text.mode = 3) :
    markOf overprints profile state fill stroke path = [] := by
  simp [markOf, h]

/-- Mode 7 (clip-only) produces no painted marks regardless of fill and stroke paints. -/
theorem markOf_mode7_invisible (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Option Paint)
    (path : Raster.Path) (h : state.text.mode = 7) :
    markOf overprints profile state fill stroke path = [] := by
  simp [markOf, h]

/-- Any mode outside 0–7 produces no painted marks. -/
theorem markOf_invalid_mode_empty (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Option Paint)
    (path : Raster.Path) (h : 7 < state.text.mode) :
    markOf overprints profile state fill stroke path = [] := by
  have hf : [0, 2, 4, 6].contains state.text.mode = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have := (fills_mode_iff state.text.mode).mp hc
    omega
  have hs : [1, 2, 5, 6].contains state.text.mode = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have := (strokes_mode_iff state.text.mode).mp hc
    omega
  unfold markOf
  simp only [hf, hs, Bool.false_eq_true, ↓reduceIte]

/-- Clipping modes 4–7 emit the exact same painted marks as non-clipping modes 0–3. -/
theorem markOf_mode_add_four (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Option Paint)
    (path : Raster.Path) (h : state.text.mode < 4) :
    markOf overprints profile { state with text := { state.text with mode := state.text.mode + 4 } }
      fill stroke path =
    markOf overprints profile state fill stroke path := by
  have hm : state.text.mode = 0 ∨ state.text.mode = 1 ∨ state.text.mode = 2 ∨ state.text.mode = 3 :=
    by omega
  rcases hm with h0 | h1 | h2 | h3
  · simp only [markOf, h0]; rfl
  · simp only [markOf, h1]; rfl
  · simp only [markOf, h2]; rfl
  · simp only [markOf, h3]; rfl

/-- Without fill or stroke paint, `markOf` emits no marks in any mode. -/
theorem markOf_none_none (overprints : Bool) (profile : Profile) (state : GraphicsState) (path : Raster.Path) :
    markOf overprints profile state none none path = [] := by
  simp [markOf]

/-- Every glyph outline emits at most one top-level mark in any rendering mode. -/
theorem markOf_length_le_one (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Option Paint)
    (path : Raster.Path) :
    (markOf overprints profile state fill stroke path).length ≤ 1 := by
  unfold markOf
  dsimp only
  split <;> simp

/-! ## String layout (`glyphsAt`) -/

theorem glyphsAt_nil (machine : Machine) (font : Font) (program : Program) :
    glyphsAt machine font program [] = ([], [], machine) := rfl

private def glyphsAtStep (font : Font) (program : Program)
    (acc : List ShownGlyph × List ShownText × Machine) (one : Font.Shown) :
    List ShownGlyph × List ShownText × Machine :=
  let (before, texts, machine) := acc
  let base := Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2))
    machine.renderingMatrix
  let glyph : Option ShownGlyph := match font, one.glyph with
    | .type3 matrix .., some (.inr stream) => some (.content stream (Matrix.concatenated matrix base))
    | _, some (.inl glyph) => match program.outline? glyph with
      | .ok path => path.map fun path => .outline (path.transform (Matrix.concatenated program.matrix base))
      | .error stop => some (.unread stop)
    | _, _ => none
  let (tx, ty) := advance machine.state.text font.isVertical one.isSpace one.advance
  (glyph.toList ++ before, ⟨one.code, one.text, machine.renderingMatrix, one.advance⟩ :: texts,
    machine.moved tx ty)

private theorem glyphsAt_eq_foldl (machine : Machine) (font : Font) (program : Program)
    (shown : List Font.Shown) :
    glyphsAt machine font program shown =
    let (gs, ts, m) := shown.foldl (glyphsAtStep font program) ([], [], machine)
    (gs.reverse, ts.reverse, m) := rfl

private theorem foldl_glyphsAtStep_acc (font : Font) (program : Program)
    (shown : List Font.Shown) (gs : List ShownGlyph) (ts : List ShownText) (m : Machine) :
    let (gs', ts', m') := shown.foldl (glyphsAtStep font program) (gs, ts, m)
    let (gs0, ts0, m0) := shown.foldl (glyphsAtStep font program) ([], [], m)
    gs' = gs0 ++ gs ∧ ts' = ts0 ++ ts ∧ m' = m0 := by
  induction shown generalizing gs ts m with
  | nil => simp
  | cons one rest ih =>
    simp only [List.foldl_cons, glyphsAtStep]
    have h1 := ih ((match font, one.glyph with
      | .type3 matrix .., some (.inr stream) =>
        some (ShownGlyph.content stream (Matrix.concatenated matrix
          (Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2)) m.renderingMatrix)))
      | _, some (.inl glyph) => match program.outline? glyph with
        | .ok path => path.map fun (path : Raster.Path) =>
          ShownGlyph.outline (path.transform (Matrix.concatenated program.matrix
            (Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2)) m.renderingMatrix)))
        | .error stop => some (.unread stop)
      | _, _ => none).toList ++ gs)
      (⟨one.code, one.text, m.renderingMatrix, one.advance⟩ :: ts)
      (m.moved (advance m.state.text font.isVertical one.isSpace one.advance).1
        (advance m.state.text font.isVertical one.isSpace one.advance).2)
    have h2 := ih ((match font, one.glyph with
      | .type3 matrix .., some (.inr stream) =>
        some (ShownGlyph.content stream (Matrix.concatenated matrix
          (Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2)) m.renderingMatrix)))
      | _, some (.inl glyph) => match program.outline? glyph with
        | .ok path => path.map fun (path : Raster.Path) =>
          ShownGlyph.outline (path.transform (Matrix.concatenated program.matrix
            (Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2)) m.renderingMatrix)))
        | .error stop => some (.unread stop)
      | _, _ => none).toList ++ [])
      (⟨one.code, one.text, m.renderingMatrix, one.advance⟩ :: [])
      (m.moved (advance m.state.text font.isVertical one.isSpace one.advance).1
        (advance m.state.text font.isVertical one.isSpace one.advance).2)
    dsimp only at h1 h2 ⊢
    obtain ⟨h1g, h1t, h1m⟩ := h1
    obtain ⟨h2g, h2t, h2m⟩ := h2
    refine ⟨?_, ?_, ?_⟩
    · rw [h1g, h2g]; simp [List.append_assoc]
    · rw [h1t, h2t]; simp [List.append_assoc]
    · rw [h1m, h2m]

/-- spec 070 FR10: `glyphsAt` is a homomorphism over string concatenation (`++`). -/
theorem glyphsAt_append (machine : Machine) (font : Font) (program : Program)
    (xs ys : List Font.Shown) :
    let (gx, tx, m1) := glyphsAt machine font program xs
    let (gy, ty, m2) := glyphsAt m1 font program ys
    glyphsAt machine font program (xs ++ ys) = (gx ++ gy, tx ++ ty, m2) := by
  simp only [glyphsAt_eq_foldl, List.foldl_append]
  have hacc := foldl_glyphsAtStep_acc font program ys
    (xs.foldl (glyphsAtStep font program) ([], [], machine)).1
    (xs.foldl (glyphsAtStep font program) ([], [], machine)).2.1
    (xs.foldl (glyphsAtStep font program) ([], [], machine)).2.2
  rcases hxs : xs.foldl (glyphsAtStep font program) ([], [], machine) with ⟨gs1, ts1, m1⟩
  rcases hys : ys.foldl (glyphsAtStep font program) ([], [], m1) with ⟨gs2, ts2, m2⟩
  rw [hxs] at hacc
  dsimp only at hacc
  rw [hys] at hacc
  dsimp only at hacc
  obtain ⟨hg, ht, hm⟩ := hacc
  rcases hyfull : ys.foldl (glyphsAtStep font program) (gs1, ts1, m1) with ⟨gsf, tsf, mf⟩
  rw [hyfull] at hg ht hm
  dsimp only at hg ht hm
  simp only [hg, ht, hm, List.reverse_append]

/-- Every input glyph entry produces exactly one `ShownText` record. -/
theorem glyphsAt_texts_length (machine : Machine) (font : Font) (program : Program)
    (shown : List Font.Shown) :
    (glyphsAt machine font program shown).2.1.length = shown.length := by
  induction shown generalizing machine with
  | nil => rfl
  | cons one rest ih =>
    have happ := glyphsAt_append machine font program [one] rest
    rcases h1 : glyphsAt machine font program [one] with ⟨g1, t1, m1⟩
    rw [h1] at happ
    dsimp only at happ
    rcases h2 : glyphsAt m1 font program rest with ⟨g2, t2, m2⟩
    rw [h2] at happ
    dsimp only at happ
    change (glyphsAt machine font program ([one] ++ rest)).2.1.length = (one :: rest).length
    rw [happ]
    have ht1 : t1.length = 1 := by
      have : (glyphsAt machine font program [one]).2.1.length = 1 := by simp [glyphsAt]
      rw [h1] at this
      exact this
    have ht2 : t2.length = rest.length := by
      have := ih m1
      rw [h2] at this
      exact this
    simp [ht1, ht2]
    omega

/-- At most one `ShownGlyph` is emitted per input glyph entry. -/
theorem glyphsAt_glyphs_length_le (machine : Machine) (font : Font) (program : Program)
    (shown : List Font.Shown) :
    (glyphsAt machine font program shown).1.length ≤ shown.length := by
  induction shown generalizing machine with
  | nil => simp [glyphsAt]
  | cons one rest ih =>
    have happ := glyphsAt_append machine font program [one] rest
    rcases h1 : glyphsAt machine font program [one] with ⟨g1, t1, m1⟩
    rw [h1] at happ
    dsimp only at happ
    rcases h2 : glyphsAt m1 font program rest with ⟨g2, t2, m2⟩
    rw [h2] at happ
    dsimp only at happ
    change (glyphsAt machine font program ([one] ++ rest)).1.length ≤ (one :: rest).length
    rw [happ]
    have hg1 : g1.length ≤ 1 := by
      have : (glyphsAt machine font program [one]).1.length ≤ 1 := by
        simp only [glyphsAt, List.foldl_cons, List.foldl_nil, List.append_nil, List.length_reverse]
        cases font <;> cases one.glyph with
        | none => simp
        | some s => cases s with
          | inl g => cases program.outline? g with
            | error stop => simp
            | ok path => cases path <;> simp
          | inr o => simp
      rw [h1] at this
      exact this
    have hg2 : g2.length ≤ rest.length := by
      have := ih m1
      rw [h2] at this
      exact this
    simp only [List.length_append, List.length_cons]
    omega

/-- `glyphsAt` records each glyph at the current `Trm` and advances the machine by `advance`. -/
theorem glyphsAt_singleton_texts_and_machine (machine : Machine) (font : Font) (program : Program)
    (one : Font.Shown) :
    let (_, texts, next) := glyphsAt machine font program [one]
    let (tx, ty) := advance machine.state.text font.isVertical one.isSpace one.advance
    texts = [⟨one.code, one.text, machine.renderingMatrix, one.advance⟩] ∧
    next = machine.moved tx ty := by
  simp [glyphsAt]

/-- For a Type 3 glyph stream, `glyphsAt` applies the font matrix composed with shifted `Trm`. -/
theorem glyphsAt_singleton_type3_content (machine : Machine) (matrix : Transform)
    (glyphs : Dictionary) (encoding : List (Nat × String)) (firstChar : Nat)
    (widths : List Rat) (resources : Option Dictionary) (toUnicode : Option CMap)
    (program : Program) (one : Font.Shown) (stream : Object) (h : one.glyph = some (.inr stream)) :
    (glyphsAt machine (.type3 matrix glyphs encoding firstChar widths resources toUnicode)
      program [one]).1 =
    [.content stream (Matrix.concatenated matrix
      (Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2))
        machine.renderingMatrix))] := by
  simp [glyphsAt, h]

/-- `glyphsAt` preserves the graphics state, `Tlm`, and previously painted marks. -/
theorem glyphsAt_preserves_state_and_lineMatrix (machine : Machine) (font : Font)
    (program : Program) (shown : List Font.Shown) :
    let (_, _, next) := glyphsAt machine font program shown
    next.state = machine.state ∧
    next.lineMatrix = machine.lineMatrix ∧
    next.marks = machine.marks := by
  induction shown generalizing machine with
  | nil => simp [glyphsAt]
  | cons one rest ih =>
    have happ := glyphsAt_append machine font program [one] rest
    rcases h1 : glyphsAt machine font program [one] with ⟨g1, t1, m1⟩
    rw [h1] at happ
    dsimp only at happ
    rcases h2 : glyphsAt m1 font program rest with ⟨g2, t2, m2⟩
    rw [h2] at happ
    dsimp only at happ
    change let (_, _, next) := glyphsAt machine font program ([one] ++ rest)
      next.state = machine.state ∧ next.lineMatrix = machine.lineMatrix ∧ next.marks = machine.marks
    rw [happ]
    have hm1 : m1 = machine.moved
        (advance machine.state.text font.isVertical one.isSpace one.advance).1
        (advance machine.state.text font.isVertical one.isSpace one.advance).2 := by
      have h := congrArg (·.2.2) h1
      simp only [glyphsAt, List.foldl_cons, List.foldl_nil] at h
      exact h.symm
    have hrest := ih m1
    rw [h2] at hrest
    dsimp only at hrest
    rw [hm1] at hrest
    simpa [moved_preserves_state, moved_preserves_lineMatrix, moved_preserves_marks] using hrest

/-- spec 070 FR10: The final machine of `glyphsAt` equals moving by the sum of all per-glyph horizontal advances
when writing horizontally. -/
theorem glyphsAt_total_displacement_horizontal (machine : Machine) (font : Font)
    (program : Program) (shown : List Font.Shown) (hvert : font.isVertical = false) :
    (glyphsAt machine font program shown).2.2 =
    machine.moved
      (shown.map fun one => (advance machine.state.text false one.isSpace one.advance).1).sum 0 := by
  induction shown generalizing machine with
  | nil => simp [glyphsAt, moved_zero]
  | cons one rest ih =>
    have happ := glyphsAt_append machine font program [one] rest
    rcases h1 : glyphsAt machine font program [one] with ⟨g1, t1, m1⟩
    rw [h1] at happ
    dsimp only at happ
    rcases h2 : glyphsAt m1 font program rest with ⟨g2, t2, m2⟩
    rw [h2] at happ
    dsimp only at happ
    change (glyphsAt machine font program ([one] ++ rest)).2.2 = _
    rw [happ]
    have hm1 : m1 = machine.moved
        (advance machine.state.text false one.isSpace one.advance).1 0 := by
      have h := congrArg (·.2.2) h1
      simp only [glyphsAt, List.foldl_cons, List.foldl_nil] at h
      rw [hvert, advance_horizontal_no_dy] at h
      exact h.symm
    have hrest := ih m1
    rw [h2] at hrest
    dsimp only at hrest ⊢
    rw [hrest, hm1, moved_preserves_state, moved_add]
    simp only [List.map_cons, List.sum_cons]
    have hy : (0 : Rat) + 0 = 0 := by grind
    rw [hy]

/-- spec 070 FR10: The final machine of `glyphsAt` equals moving by the sum of all per-glyph vertical advances
when writing vertically. -/
theorem glyphsAt_total_displacement_vertical (machine : Machine) (font : Font)
    (program : Program) (shown : List Font.Shown) (hvert : font.isVertical = true) :
    (glyphsAt machine font program shown).2.2 =
    machine.moved 0
      (shown.map fun one => (advance machine.state.text true one.isSpace one.advance).2).sum := by
  induction shown generalizing machine with
  | nil => simp [glyphsAt, moved_zero]
  | cons one rest ih =>
    have happ := glyphsAt_append machine font program [one] rest
    rcases h1 : glyphsAt machine font program [one] with ⟨g1, t1, m1⟩
    rw [h1] at happ
    dsimp only at happ
    rcases h2 : glyphsAt m1 font program rest with ⟨g2, t2, m2⟩
    rw [h2] at happ
    dsimp only at happ
    change (glyphsAt machine font program ([one] ++ rest)).2.2 = _
    rw [happ]
    have hm1 : m1 = machine.moved 0
        (advance machine.state.text true one.isSpace one.advance).2 := by
      have h := congrArg (·.2.2) h1
      simp only [glyphsAt, List.foldl_cons, List.foldl_nil] at h
      rw [hvert, advance_vertical_no_dx] at h
      exact h.symm
    have hrest := ih m1
    rw [h2] at hrest
    dsimp only at hrest ⊢
    rw [hrest, hm1, moved_preserves_state, moved_add]
    simp only [List.map_cons, List.sum_cons]
    have hx : (0 : Rat) + 0 = 0 := by grind
    rw [hx]

/-- Text rendering mode (including invisible modes 3 and 7) does not affect glyph positioning. -/
theorem glyphsAt_position_independent_of_mode (machine : Machine) (font : Font)
    (program : Program) (shown : List Font.Shown) (mode : Nat) :
    ((glyphsAt (machine.withState fun s => { s with text := { s.text with mode } })
      font program shown).2.2).textMatrix =
    (glyphsAt machine font program shown).2.2.textMatrix := by
  cases hvert : font.isVertical
  · rw [glyphsAt_total_displacement_horizontal _ _ _ _ hvert,
        glyphsAt_total_displacement_horizontal _ _ _ _ hvert]
    rfl
  · rw [glyphsAt_total_displacement_vertical _ _ _ _ hvert,
        glyphsAt_total_displacement_vertical _ _ _ _ hvert]
    rfl

/-! ## Text object end (`endText`, `ET`, ISO 32000-2, 9.3.6, 9.3.8, table 105) -/

theorem endText_resets_matrices (machine : Machine) (before : List Mark) :
    (endText machine before).textMatrix = {} ∧ (endText machine before).lineMatrix = {} := by
  unfold endText
  dsimp only
  cases machine.textClip.isEmpty <;> cases machine.marks <;> simp [withState]

theorem endText_clears_textClip (machine : Machine) (before : List Mark) :
    (endText machine before).textClip = [] := by
  unfold endText
  dsimp only
  cases machine.textClip.isEmpty <;> cases machine.marks <;> simp [withState]

theorem endText_empty_marks (machine : Machine) (before : List Mark)
    (h : machine.marks = []) :
    (endText machine before).marks = before := by
  unfold endText
  dsimp only
  cases machine.textClip.isEmpty <;> simp [h, withState]

theorem endText_knockout_true_wraps_group (machine : Machine) (before : List Mark)
    (m : Mark) (ms : List Mark)
    (hmarks : machine.marks = m :: ms) (hk : machine.state.text.knockout = true) :
    (endText machine before).marks =
    .group false true none (m :: ms).reverse
      { machine.state.look with clip := [], alpha := 1, blend := .normal,
                                softMask := none, alphaIsShape := false, overprint := false }
      :: before := by
  unfold endText
  dsimp only
  cases machine.textClip.isEmpty <;> simp [hmarks, hk, withState]

theorem endText_knockout_false_prepends (machine : Machine) (before : List Mark)
    (m : Mark) (ms : List Mark)
    (hmarks : machine.marks = m :: ms) (hk : machine.state.text.knockout = false) :
    (endText machine before).marks = (m :: ms) ++ before := by
  unfold endText
  dsimp only
  cases machine.textClip.isEmpty <;> simp [hmarks, hk, withState]

theorem endText_empty_textClip_preserves_state (machine : Machine) (before : List Mark)
    (h : machine.textClip = []) :
    (endText machine before).state = machine.state := by
  simp [endText, h]

theorem endText_nonempty_textClip_clips (machine : Machine) (before : List Mark)
    (h : machine.textClip ≠ []) :
    (endText machine before).state = machine.state.clipped .nonzero machine.textClip := by
  have he : machine.textClip.isEmpty = false := by
    cases htc : machine.textClip with
    | nil => exact absurd htc h
    | cons _ _ => rfl
  simp [endText, he, withState]

/-- Text state parameters persist across `ET`. -/
theorem endText_preserves_text_state (machine : Machine) (before : List Mark) :
    (endText machine before).state.text = machine.state.text := by
  unfold endText
  dsimp only
  cases machine.textClip.isEmpty <;> cases machine.marks <;> simp [withState, GraphicsState.clipped]

/-! ## Text state and positioning operators (`setText`, tables 103 & 106) -/

theorem setText_Tc (context : Context) (machine : Machine) (o : Object) (x : Rat)
    (h : o.number? = some x) :
    setText context machine "Tc" [o] =
    .ok (machine.withState fun s => { s with text := { s.text with charSpacing := x } }) := by
  simp [setText, number_filterMap_one h]
  rfl

theorem setText_Tw (context : Context) (machine : Machine) (o : Object) (x : Rat)
    (h : o.number? = some x) :
    setText context machine "Tw" [o] =
    .ok (machine.withState fun s => { s with text := { s.text with wordSpacing := x } }) := by
  simp [setText, number_filterMap_one h]
  rfl

theorem setText_Tz (context : Context) (machine : Machine) (o : Object) (x : Rat)
    (h : o.number? = some x) :
    setText context machine "Tz" [o] =
    .ok (machine.withState fun s => { s with text := { s.text with scaling := x / 100 } }) := by
  simp [setText, number_filterMap_one h]
  rfl

theorem setText_Tz_hundred (context : Context) (machine : Machine) :
    setText context machine "Tz" [.integer 100] =
    .ok (machine.withState fun s => { s with text := { s.text with scaling := 1 } }) := by
  have h := setText_Tz context machine (.integer 100) 100 rfl
  have hdiv : ((100 : Rat) / 100) = 1 := by grind
  rw [hdiv] at h
  exact h

theorem setText_TL (context : Context) (machine : Machine) (o : Object) (x : Rat)
    (h : o.number? = some x) :
    setText context machine "TL" [o] =
    .ok (machine.withState fun s => { s with text := { s.text with leading := x } }) := by
  simp [setText, number_filterMap_one h]
  rfl

theorem setText_Ts (context : Context) (machine : Machine) (o : Object) (x : Rat)
    (h : o.number? = some x) :
    setText context machine "Ts" [o] =
    .ok (machine.withState fun s => { s with text := { s.text with rise := x } }) := by
  simp [setText, number_filterMap_one h]
  rfl

theorem setText_Tf_ok (context : Context) (machine : Machine) (name : String) (o : Object)
    (size : Rat) (font : Object) (ho : o.number? = some size)
    (hf : context.resource "Font" name = .ok font) :
    setText context machine "Tf" [.name name, o] =
    .ok (machine.withState fun s => { s with text := { s.text with font := some font, size } }) := by
  have hnums : List.filterMap Object.number? [.name name, o] = [size] := by
    simp only [List.filterMap_cons, List.filterMap_nil, ho]
    rfl
  unfold setText
  dsimp only
  rw [hnums]
  simp only [hf, bind, Except.bind, pure, Except.pure]

theorem setText_Tf_error (context : Context) (machine : Machine) (name : String) (o : Object)
    (size : Rat) (err : Stop) (ho : o.number? = some size)
    (hf : context.resource "Font" name = .error err) :
    setText context machine "Tf" [.name name, o] = .error err := by
  have hnums : List.filterMap Object.number? [.name name, o] = [size] := by
    simp only [List.filterMap_cons, List.filterMap_nil, ho]
    rfl
  unfold setText
  dsimp only
  rw [hnums]
  simp only [hf, bind, Except.bind]

theorem setText_Tr_valid (context : Context) (machine : Machine) (mode : Int)
    (h0 : 0 ≤ mode) (h7 : mode ≤ 7) :
    setText context machine "Tr" [.integer mode] =
    .ok (machine.withState fun s => { s with text := { s.text with mode := mode.toNat } }) := by
  simp [setText, h0, h7]
  rfl

theorem setText_Tr_invalid_neg (context : Context) (machine : Machine) (mode : Int)
    (h : mode < 0) :
    setText context machine "Tr" [.integer mode] = .error (wrong "Tr") := by
  have hnot : ¬ (0 ≤ mode) := by omega
  simp [setText, hnot]
  rfl

theorem setText_Tr_invalid_gt7 (context : Context) (machine : Machine) (mode : Int)
    (h : 7 < mode) :
    setText context machine "Tr" [.integer mode] = .error (wrong "Tr") := by
  have hnot : ¬ (mode ≤ 7) := by omega
  simp [setText, hnot]
  rfl

theorem setText_Tr_non_integer (context : Context) (machine : Machine) (x : Rat) :
    setText context machine "Tr" [.real x] = .error (wrong "Tr") := by
  simp [setText]
  rfl

theorem setText_Td (context : Context) (machine : Machine) (ox oy : Object) (tx ty : Rat)
    (hx : ox.number? = some tx) (hy : oy.number? = some ty) :
    setText context machine "Td" [ox, oy] = .ok (machine.nextLine tx ty) := by
  simp [setText, number_filterMap_two hx hy]
  rfl

theorem setText_TD (context : Context) (machine : Machine) (ox oy : Object) (tx ty : Rat)
    (hx : ox.number? = some tx) (hy : oy.number? = some ty) :
    setText context machine "TD" [ox, oy] =
    .ok ((machine.withState fun s => { s with text := { s.text with leading := -ty } }).nextLine tx ty) := by
  simp [setText, number_filterMap_two hx hy]
  rfl

/-- `TD tx ty` sets leading to `-ty` so a subsequent `T*` moves down by `ty` (i.e., `TL = -ty`). -/
theorem setText_TD_then_Tstar (context : Context) (machine : Machine) (ox oy : Object) (tx ty : Rat)
    (hx : ox.number? = some tx) (hy : oy.number? = some ty) :
    (do
      let m₁ ← setText context machine "TD" [ox, oy]
      setText context m₁ "T*" []) =
    .ok ((machine.withState fun s => { s with text := { s.text with leading := -ty } }).nextLine tx (ty + ty)) := by
  rw [setText_TD context machine ox oy tx ty hx hy]
  dsimp only [bind, Except.bind]
  rw [next_line_with_leading]
  simp only [nextLine_preserves_state, withState, nextLine_add]
  have hzero : tx + 0 = tx := by grind
  have hy' : ty + - -ty = ty + ty := by grind
  rw [hzero, hy']

theorem setText_Tm (context : Context) (machine : Machine)
    (oa ob oc od oe of_ : Object) (a b c d e f : Rat)
    (ha : oa.number? = some a) (hb : ob.number? = some b) (hc : oc.number? = some c)
    (hd : od.number? = some d) (he : oe.number? = some e) (hf : of_.number? = some f) :
    setText context machine "Tm" [oa, ob, oc, od, oe, of_] =
    .ok { machine with textMatrix := ⟨a, b, c, d, e, f⟩, lineMatrix := ⟨a, b, c, d, e, f⟩ } := by
  simp [setText, number_filterMap_six ha hb hc hd he hf]
  rfl

theorem setText_Tm_preserves_state (context : Context) (machine : Machine)
    (oa ob oc od oe of_ : Object) (a b c d e f : Rat)
    (ha : oa.number? = some a) (hb : ob.number? = some b) (hc : oc.number? = some c)
    (hd : od.number? = some d) (he : oe.number? = some e) (hf : of_.number? = some f) :
    (setText context machine "Tm" [oa, ob, oc, od, oe, of_]).map (·.state) =
    .ok machine.state := by
  rw [setText_Tm context machine oa ob oc od oe of_ a b c d e f ha hb hc hd he hf]
  rfl

theorem setText_Tm_syncs_matrices (context : Context) (machine : Machine)
    (oa ob oc od oe of_ : Object) (a b c d e f : Rat)
    (ha : oa.number? = some a) (hb : ob.number? = some b) (hc : oc.number? = some c)
    (hd : od.number? = some d) (he : oe.number? = some e) (hf : of_.number? = some f) :
    (setText context machine "Tm" [oa, ob, oc, od, oe, of_]).map
      (fun m => m.textMatrix == m.lineMatrix) = .ok true := by
  rw [setText_Tm context machine oa ob oc od oe of_ a b c d e f ha hb hc hd he hf]
  change Except.ok (({ a, b, c, d, e, f } : Transform) == ({ a, b, c, d, e, f } : Transform)) =
    .ok true
  simp only [beq_self_eq_true]

/-- Setting `Tm` to `[1 0 0 1 tx ty]` matches `Td tx ty` from an identity `Tlm`. -/
theorem setText_Tm_translation_eq_Td (context : Context) (machine : Machine)
    (tx ty : Rat) (h : machine.lineMatrix = {}) :
    setText context machine "Tm" [.real 1, .real 0, .real 0, .real 1, .real tx, .real ty] =
    setText context machine "Td" [.real tx, .real ty] := by
  rw [setText_Tm context machine (.real 1) (.real 0) (.real 0) (.real 1) (.real tx) (.real ty)
        1 0 0 1 tx ty rfl rfl rfl rfl rfl rfl,
      setText_Td context machine (.real tx) (.real ty) tx ty rfl rfl]
  simp only [nextLine, h, concatenated_id_right]
  rfl

theorem setText_Tstar_wrong_arity (context : Context) (machine : Machine)
    (o : Object) (rest : List Object) :
    setText context machine "T*" (o :: rest) = .error (wrong "T*") := by
  simp [setText]
  rfl

theorem setText_unknown_operator (context : Context) (machine : Machine) (op : String)
    (operands : List Object)
    (h : op ∉ ["Tc", "Tw", "Tz", "TL", "Tf", "Tr", "Ts", "Td", "TD", "Tm", "T*"]) :
    setText context machine op operands = .error (wrong op) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  unfold setText
  dsimp only
  split <;> simp_all <;> rfl

end Pdf.Machine
