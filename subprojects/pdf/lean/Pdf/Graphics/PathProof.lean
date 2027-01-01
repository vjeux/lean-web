import Pdf.Graphics.Stroke

/-!
# Proofs for paths and strokes (ISO 32000-2, Clauses 8.4.3 and 8.5)

Machine-checked domain theorems for `Pdf.Graphics.Path` and `Pdf.Graphics.Stroke` (spec 070 FR12, FR22):
1. Path construction (`m`, `l`, `c`, `v`, `y`, `h`, `re`): current-point tracking, subpath closure and idempotence,
   contour invariants, rectangle equivalence to a closed 4-edge cycle, cubic Bézier properties (constant curve,
   de Casteljau midpoint agreement, affine invariance, reversal), and flattening (`pointsOf`) invariants.
2. Strokes: vector/Lagrange/Cauchy-Schwarz identities, exact rational comparisons (`rootsAtMost`, `quotientAtLeast`),
   line cap and join tables/invariants (butt, round, square, bevel, miter fallback), miter-limit geometry
   (impossibility below 1, monotonicity, symmetry, right-angle threshold, hairpin rejection), dash-pattern
   validity, phase periodicity, minimum turn count, non-negative turn lengths, `cut` non-emptiness,
   and `Pen` / `Pen.strokes` / `Pen.pieces?` invariants including zero-width hairline behavior.
-/

namespace Pdf.PathProof

open Pdf
open Pdf.Stroke
open Raster (Point Transform Segment Contour)

/-! ## Private `Rat` helpers (stdlib only) -/

section RatHelpers

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hneg hneg
    simpa [Rat.neg_mul, Rat.mul_neg] using hmul

private theorem rat_pow_two (x : Rat) : x ^ 2 = x * x := by
  change x ^ (1 + 1) = x * x
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

private theorem rat_pow_two_nonneg (x : Rat) : 0 ≤ x ^ 2 := by
  rw [rat_pow_two]
  exact rat_sq_nonneg x

private theorem rat_sq_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · exfalso
    have hinv : x⁻¹ * (x * x) = 0 := by rw [h, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel x hx, Rat.one_mul] at hinv
    exact hx hinv

private theorem rat_sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hle : a ≤ b) :
    a * a ≤ b * b := by
  have hb : 0 ≤ b := Rat.le_trans ha hle
  have h1 : a * a ≤ a * b := Rat.mul_le_mul_of_nonneg_left hle ha
  have h2 : a * b ≤ b * b := Rat.mul_le_mul_of_nonneg_right hle hb
  exact Rat.le_trans h1 h2

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  grind

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  grind

private theorem rat_sq_lt_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hlt : a < b) :
    a * a < b * b := by
  have hb : 0 < b := rat_lt_of_le_of_lt ha hlt
  have h1 : a * a ≤ a * b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) ha
  have h2 : a * b < b * b := Rat.mul_lt_mul_of_pos_right hlt hb
  exact rat_lt_of_le_of_lt h1 h2

private theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem rat_mul_div_cancel_right {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem rat_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  simp only [Rat.div_def, Rat.add_mul]

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := Rat.ne_of_gt hb
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [rat_div_mul_cancel hne] at this
  · intro h
    have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hne, Rat.mul_one] at this
    rwa [Rat.div_def]

private theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := Rat.ne_of_gt hc
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [rat_div_mul_cancel hne] at this
  · intro h
    have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one] at this
    rwa [Rat.div_def]

private theorem rat_div_lt_iff {a b c : Rat} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := Rat.ne_of_gt hb
  constructor
  · intro h
    have := Rat.mul_lt_mul_of_pos_right h hb
    rwa [rat_div_mul_cancel hne] at this
  · intro h
    have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
    have := Rat.mul_lt_mul_of_pos_right h hinv
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hne, Rat.mul_one] at this
    rwa [Rat.div_def]

private theorem rat_lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := Rat.ne_of_gt hc
  constructor
  · intro h
    have := Rat.mul_lt_mul_of_pos_right h hc
    rwa [rat_div_mul_cancel hne] at this
  · intro h
    have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
    have := Rat.mul_lt_mul_of_pos_right h hinv
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one] at this
    rwa [Rat.div_def]

private theorem rat_floor_eq_of_bounds {x : Rat} {z : Int}
    (h1 : (z : Rat) ≤ x) (h2 : x < (z + 1 : Int)) : x.floor = z := by
  have hfl1 : (x.floor : Rat) ≤ x := Rat.floor_le x
  have hfl2 : x < (x.floor + 1 : Int) := Rat.lt_floor_add_one x
  have hlt1 : (z : Rat) < (x.floor + 1 : Int) := rat_lt_of_le_of_lt h1 hfl2
  have hlt2 : (x.floor : Rat) < (z + 1 : Int) := rat_lt_of_le_of_lt hfl1 h2
  have hi1 : z < x.floor + 1 := by exact_mod_cast hlt1
  have hi2 : x.floor < z + 1 := by exact_mod_cast hlt2
  omega

private theorem rat_floor_add_int (x : Rat) (k : Int) :
    (x + (k : Rat)).floor = x.floor + k := by
  apply rat_floor_eq_of_bounds
  · have h1 : (x.floor : Rat) ≤ x := Rat.floor_le x
    have hc : ((x.floor + k : Int) : Rat) = (x.floor : Rat) + (k : Rat) := by
      exact Rat.intCast_add x.floor k
    rw [hc]; grind
  · have h2 : x < (x.floor + 1 : Int) := Rat.lt_floor_add_one x
    have hc1 : ((x.floor + 1 : Int) : Rat) = (x.floor : Rat) + 1 := by
      simp [Rat.intCast_add]
    have hc2 : ((x.floor + k + 1 : Int) : Rat) = (x.floor : Rat) + (k : Rat) + 1 := by
      rw [Rat.intCast_add, Rat.intCast_add]; rfl
    rw [hc1] at h2
    rw [hc2]
    grind

private theorem rat_lt_of_le_of_ne' {a b : Rat} (h : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.lt_of_le_of_ne h hne

private theorem rat_ne_of_gt' {a b : Rat} (h : a < b) : b ≠ a :=
  Rat.ne_of_gt h

private theorem rat_inv_transform_id : Matrix.inverse? ({} : Transform) = some ({} : Transform) := by
  simp only [Matrix.inverse?]
  decide +kernel

private theorem rat_transform_id_apply (p : Point) : ({} : Transform).apply p = p := by
  cases p
  simp only [Transform.apply, Point.mk.injEq]
  constructor <;> grind

private theorem rat_transform_id_path (path : Raster.Path) :
    path.transform ({} : Transform) = path := by
  unfold Raster.Path.transform
  have hseg : ∀ s : Segment, s.map ({} : Transform).apply = s := by
    intro s; cases s <;> simp [Segment.map, rat_transform_id_apply]
  induction path with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih⟩
    cases c
    simp [rat_transform_id_apply, hseg]

end RatHelpers

/-! ## 1. Path construction (ISO 32000-2, Clause 8.5.1 and 8.5.2; spec 070 FR12, FR22) -/

section PathConstruction

theorem empty_point? : ({} : CurrentPath).point? = none := rfl

theorem empty_contours : ({} : CurrentPath).contours = [] := rfl

theorem add_eq_none_iff (path : CurrentPath) (seg : Point → Segment) :
    path.add seg = none ↔ path.last = .nothing := by
  cases h : path.last <;> simp [CurrentPath.add, CurrentPath.point?, h]

theorem add_eq_none_iff_point?_none (path : CurrentPath) (seg : Point → Segment) :
    path.add seg = none ↔ path.point? = none := by
  cases h : path.last <;> simp [CurrentPath.add, CurrentPath.point?, h]

theorem add_isSome_iff (path : CurrentPath) (seg : Point → Segment) :
    (path.add seg).isSome = path.point?.isSome := by
  cases h : path.last <;> simp [CurrentPath.add, CurrentPath.point?, h]

theorem line_empty (p : Point) : ({} : CurrentPath).line p = none := rfl

theorem curve_empty (p₁ p₂ p₃ : Point) : ({} : CurrentPath).curve p₁ p₂ p₃ = none := rfl

theorem curveFromCurrent_empty (p₂ p₃ : Point) : ({} : CurrentPath).curveFromCurrent p₂ p₃ = none := rfl

theorem curveToFinal_empty (p₁ p₃ : Point) : ({} : CurrentPath).curveToFinal p₁ p₃ = none := rfl

theorem close_nothing (path : CurrentPath) (h : path.last = .nothing) :
    path.close = path := by
  simp [CurrentPath.close, h]

theorem close_ended (path : CurrentPath) (start : Point) (h : path.last = .ended start) :
    path.close = path := by
  simp [CurrentPath.close, h]

theorem close_idempotent (path : CurrentPath) : path.close.close = path.close := by
  cases h : path.last <;> simp [CurrentPath.close, h]

theorem point?_move (path : CurrentPath) (p : Point) :
    (path.move p).point? = some p := rfl

theorem point?_add {path path' : CurrentPath} {seg : Point → Segment} {p₀ : Point}
    (hadd : path.add seg = some path') (hp : path.point? = some p₀) :
    path'.point? = some (seg p₀).stop := by
  cases h : path.last <;> simp [CurrentPath.add, CurrentPath.point?, h] at hadd hp
  · subst hadd hp
    simp [CurrentPath.point?]
  · subst hadd hp
    simp [CurrentPath.point?]

theorem point?_line {path path' : CurrentPath} {p : Point} (h : path.line p = some path') :
    path'.point? = some p := by
  have hp : path.point?.isSome = true := by
    have := add_isSome_iff path (fun _ => .line p)
    simp [CurrentPath.line] at h
    rw [h] at this
    simpa using this.symm
  cases hp' : path.point? with
  | none => simp [hp'] at hp
  | some p₀ => exact point?_add h hp'

theorem point?_curve {path path' : CurrentPath} {p₁ p₂ p₃ : Point}
    (h : path.curve p₁ p₂ p₃ = some path') : path'.point? = some p₃ := by
  have hp : path.point?.isSome = true := by
    have := add_isSome_iff path (fun _ => .cubic p₁ p₂ p₃)
    simp [CurrentPath.curve] at h
    rw [h] at this
    simpa using this.symm
  cases hp' : path.point? with
  | none => simp [hp'] at hp
  | some p₀ => exact point?_add h hp'

theorem point?_curveFromCurrent {path path' : CurrentPath} {p₂ p₃ : Point}
    (h : path.curveFromCurrent p₂ p₃ = some path') : path'.point? = some p₃ := by
  have hp : path.point?.isSome = true := by
    have := add_isSome_iff path (fun p₀ => .cubic p₀ p₂ p₃)
    simp [CurrentPath.curveFromCurrent] at h
    rw [h] at this
    simpa using this.symm
  cases hp' : path.point? with
  | none => simp [hp'] at hp
  | some p₀ => exact point?_add h hp'

theorem point?_curveToFinal {path path' : CurrentPath} {p₁ p₃ : Point}
    (h : path.curveToFinal p₁ p₃ = some path') : path'.point? = some p₃ := by
  have hp : path.point?.isSome = true := by
    have := add_isSome_iff path (fun _ => .cubic p₁ p₃ p₃)
    simp [CurrentPath.curveToFinal] at h
    rw [h] at this
    simpa using this.symm
  cases hp' : path.point? with
  | none => simp [hp'] at hp
  | some p₀ => exact point?_add h hp'

theorem point?_close (path : CurrentPath) :
    path.close.point? = match path.last with
      | .nothing => none
      | .going start _ => some start
      | .ended start => some start := by
  cases h : path.last <;> simp [CurrentPath.close, CurrentPath.point?, h]

theorem close_leaves_start (path : CurrentPath) (start : Point) (segs : List Segment)
    (h : path.last = .going start segs) : path.close.point? = some start := by
  simp [point?_close, h]

theorem point?_rectangle (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    (path.rectangle p₁ p₂ p₃ p₄).point? = some p₁ := rfl

theorem contours_move (path : CurrentPath) (p : Point) :
    (path.move p).contours = path.contours := by
  simp [CurrentPath.move, CurrentPath.contours]

theorem move_move (path : CurrentPath) (p q : Point) :
    (path.move p).move q = path.move q := by
  simp [CurrentPath.move, CurrentPath.contours]

theorem add_after_ended (path : CurrentPath) (start : Point) (seg : Point → Segment)
    (h : path.last = .ended start) :
    path.add seg = some { path with last := .going start [seg start] } := by
  simp [CurrentPath.add, CurrentPath.point?, h]

theorem add_after_close_preserves_done {path path' : CurrentPath} {seg : Point → Segment}
    (h : path.close.add seg = some path') : path'.done = path.close.done := by
  cases hl : path.last with
  | nothing => simp [CurrentPath.close, CurrentPath.add, CurrentPath.point?, hl] at h
  | going start segs =>
    simp [CurrentPath.close, CurrentPath.add, CurrentPath.point?, hl] at h
    subst h
    simp [CurrentPath.close, hl]
  | ended start =>
    simp [CurrentPath.close, CurrentPath.add, CurrentPath.point?, hl] at h
    subst h
    simp [CurrentPath.close, hl]

theorem contours_add_from_empty_going {path path' : CurrentPath} {start : Point}
    {seg : Point → Segment} (hl : path.last = .going start []) (hadd : path.add seg = some path') :
    path'.contours = path.contours ++ [⟨start, [seg start], false⟩] := by
  simp [CurrentPath.add, CurrentPath.point?, hl] at hadd
  subst hadd
  simp [CurrentPath.contours, hl]

theorem contours_add_from_nonempty_going_length {path path' : CurrentPath} {start : Point}
    {s₀ : Segment} {segs : List Segment} {seg : Point → Segment}
    (hl : path.last = .going start (s₀ :: segs)) (hadd : path.add seg = some path') :
    path'.contours.length = path.contours.length := by
  simp [CurrentPath.add, CurrentPath.point?, hl] at hadd
  subst hadd
  simp [CurrentPath.contours, hl]

theorem contours_add_from_ended {path path' : CurrentPath} {start : Point}
    {seg : Point → Segment} (hl : path.last = .ended start) (hadd : path.add seg = some path') :
    path'.contours = path.contours ++ [⟨start, [seg start], false⟩] := by
  simp [CurrentPath.add, CurrentPath.point?, hl] at hadd
  subst hadd
  simp [CurrentPath.contours, hl]

theorem contours_close_going (path : CurrentPath) (start : Point) (segs : List Segment)
    (h : path.last = .going start segs) :
    path.close.contours = path.done.reverse ++ [⟨start, segs.reverse, true⟩] := by
  simp [CurrentPath.close, CurrentPath.contours, h]

theorem contours_close_nonempty_length (path : CurrentPath) (start : Point)
    (s : Segment) (segs : List Segment) (h : path.last = .going start (s :: segs)) :
    path.close.contours.length = path.contours.length := by
  simp [CurrentPath.close, CurrentPath.contours, h]

theorem contours_close_preserves_non_going (path : CurrentPath)
    (h : ∀ start segs, path.last ≠ .going start segs) :
    path.close.contours = path.contours := by
  cases hl : path.last with
  | nothing => simp [CurrentPath.close, hl]
  | going start segs => exact absurd hl (h start segs)
  | ended start => simp [CurrentPath.close, hl]

theorem contours_close_last (path : CurrentPath) (start : Point) (segs : List Segment)
    (h : path.last = .going start segs) :
    path.close.contours.getLast? = some ⟨start, segs.reverse, true⟩ := by
  rw [contours_close_going path start segs h]
  simp

theorem contours_done_prefix (path : CurrentPath) :
    path.done.reverse <+: path.contours := by
  unfold CurrentPath.contours
  cases path.last with
  | nothing => exact List.prefix_rfl
  | ended _ => exact List.prefix_rfl
  | going start segs =>
    cases segs with
    | nil => exact List.prefix_rfl
    | cons s rest =>
      simp only [List.reverse_cons]
      exact List.prefix_append _ _

theorem contours_add_last_open {path path' : CurrentPath} {seg : Point → Segment} {c : Contour}
    (hadd : path.add seg = some path') (hlast : path'.contours.getLast? = some c) :
    c.closed = false := by
  cases hl : path.last with
  | nothing => simp [CurrentPath.add, CurrentPath.point?, hl] at hadd
  | going start segs =>
    simp [CurrentPath.add, CurrentPath.point?, hl] at hadd
    subst hadd
    simp [CurrentPath.contours] at hlast
    rw [← hlast]
  | ended start =>
    simp [CurrentPath.add, CurrentPath.point?, hl] at hadd
    subst hadd
    simp [CurrentPath.contours] at hlast
    rw [← hlast]

/-- spec 070 FR12: a rectangle is one closed contour of its own with three lines behind its first corner. -/
theorem contours_rectangle (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    (path.rectangle p₁ p₂ p₃ p₄).contours =
      path.contours ++ [{ start := p₁, segments := [.line p₂, .line p₃, .line p₄], closed := true }] := by
  simp [CurrentPath.rectangle, CurrentPath.contours]

theorem rectangle_appends_one (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    (path.rectangle p₁ p₂ p₃ p₄).contours.length = path.contours.length + 1 := by
  rw [contours_rectangle]; simp

theorem rectangle_last_contour (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    (path.rectangle p₁ p₂ p₃ p₄).contours.getLast? =
      some { start := p₁, segments := [.line p₂, .line p₃, .line p₄], closed := true } := by
  rw [contours_rectangle]; simp

theorem rectangle_close_noop (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    (path.rectangle p₁ p₂ p₃ p₄).close = path.rectangle p₁ p₂ p₃ p₄ := rfl

theorem rectangle_after_move (path : CurrentPath) (q p₁ p₂ p₃ p₄ : Point) :
    (path.move q).rectangle p₁ p₂ p₃ p₄ = path.rectangle p₁ p₂ p₃ p₄ := by
  simp [CurrentPath.rectangle, contours_move]

/-- A rectangle contour produced by `re` decomposes into a closed 4-edge rectangular cycle returning to `p₁`. -/
theorem rectangle_pieces_four_lines (p₁ p₂ p₃ p₄ : Point) :
    Raster.piecesFrom p₁ p₁ [.line p₂, .line p₃, .line p₄] =
      [.line ⟨p₁, p₂⟩, .line ⟨p₂, p₃⟩, .line ⟨p₃, p₄⟩, .line ⟨p₄, p₁⟩] := rfl

theorem rectangle_path_pieces_length (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    Raster.Path.pieces (path.rectangle p₁ p₂ p₃ p₄).contours =
      Raster.Path.pieces path.contours ++
        [.line ⟨p₁, p₂⟩, .line ⟨p₂, p₃⟩, .line ⟨p₃, p₄⟩, .line ⟨p₄, p₁⟩] := by
  simp [contours_rectangle, Raster.Path.pieces, rectangle_pieces_four_lines]

end PathConstruction

/-! ## 2. Cubic Bézier curves and flattening (ISO 32000-2, Clause 8.5.2.2; spec 070 FR12) -/

section CurvesAndFlattening

theorem cubicAt_const (p : Point) (t : Rat) : cubicAt p p p p t = p := by
  cases p
  simp only [cubicAt, Point.mk.injEq]
  constructor <;> grind

/-- `cubicAt` at `t = 1/2` agrees identically with de Casteljau's midpoint in `Raster.Cubic`. -/
theorem cubicAt_midpoint (p₀ p₁ p₂ p₃ : Point) :
    cubicAt p₀ p₁ p₂ p₃ (1 / 2) = ({ p₀, p₁, p₂, p₃ } : Raster.Cubic).middle := by
  cases p₀; cases p₁; cases p₂; cases p₃
  simp only [cubicAt, Raster.Cubic.middle, Point.middle, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR12: the point of a curve whose four points are transformed is the point of the curve, transformed. -/
theorem cubicAt_affine (m : Transform) (p₀ p₁ p₂ p₃ : Point) (t : Rat) :
    cubicAt (m.apply p₀) (m.apply p₁) (m.apply p₂) (m.apply p₃) t =
      m.apply (cubicAt p₀ p₁ p₂ p₃ t) := by
  cases p₀; cases p₁; cases p₂; cases p₃
  simp only [cubicAt, Transform.apply, Point.mk.injEq]
  constructor <;> grind

/-- Reversing control points corresponds to reparameterizing `t ↦ 1 - t`. -/
theorem cubicAt_reverse (p₀ p₁ p₂ p₃ : Point) (t : Rat) :
    cubicAt p₃ p₂ p₁ p₀ t = cubicAt p₀ p₁ p₂ p₃ (1 - t) := by
  cases p₀; cases p₁; cases p₂; cases p₃
  simp only [cubicAt, Point.mk.injEq]
  constructor <;> grind

/-- Placing control points at 1/3 and 2/3 reproduces exact linear interpolation. -/
theorem cubicAt_linear (p q : Point) (t : Rat) :
    let p₁ : Point := ⟨p.x + (q.x - p.x) / 3, p.y + (q.y - p.y) / 3⟩
    let p₂ : Point := ⟨p.x + 2 * (q.x - p.x) / 3, p.y + 2 * (q.y - p.y) / 3⟩
    cubicAt p p₁ p₂ q t = ⟨p.x + t * (q.x - p.x), p.y + t * (q.y - p.y)⟩ := by
  cases p; cases q
  simp only [cubicAt, Point.mk.injEq]
  constructor <;> grind

private def dedupPush (before : List (Point × Bool)) (item : Point × Bool) : List (Point × Bool) :=
  if before.head?.map (·.1) = some item.1 then before else item :: before

private theorem dedupPush_nonempty (xs : List (Point × Bool)) (item : Point × Bool) (hxs : xs ≠ []) :
    dedupPush xs item ≠ [] := by
  unfold dedupPush
  split
  · exact hxs
  · simp

private theorem dedup_foldl_nonempty (news : List (Point × Bool)) :
    ∀ acc : List (Point × Bool), acc ≠ [] → news.foldl dedupPush acc ≠ [] := by
  induction news with
  | nil => intro acc h; exact h
  | cons hd tl ih =>
    intro acc h
    exact ih _ (dedupPush_nonempty acc hd h)

private theorem dedup_foldl_getLast (news : List (Point × Bool)) :
    ∀ acc : List (Point × Bool), acc ≠ [] →
      (news.foldl dedupPush acc).getLast? = acc.getLast? := by
  induction news with
  | nil => intro acc _; rfl
  | cons hd tl ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [ih _ (dedupPush_nonempty acc hd h)]
    unfold dedupPush
    split
    · rfl
    · cases acc with
      | nil => contradiction
      | cons a as => rfl

private def segmentStep (matrix : Transform) (start : Point) (before : List (Point × Bool)) (segment : Segment) :
    List (Point × Bool) :=
  let p₀ := (before.head?.map (·.1)).getD start
  let inner (c : Raster.Cubic) : List (Point × Bool) :=
    let n := parts matrix c
    (List.range (n - 1)).map fun (i : Nat) => (cubicAt c.p₀ c.p₁ c.p₂ c.p₃ (((i : Rat) + 1) / n), true)
  let new := match segment with
    | .line p => [(p, false)]
    | .quad c p => inner (.ofQuad p₀ c p) ++ [(p, false)]
    | .cubic p₁ p₂ p₃ => inner ⟨p₀, p₁, p₂, p₃⟩ ++ [(p₃, false)]
  new.foldl dedupPush before

private theorem pointsOf_eq_foldl (matrix : Transform) (contour : Contour) :
    Stroke.pointsOf matrix contour = (contour.segments.foldl (segmentStep matrix contour.start) [(contour.start, false)]).reverse := by
  rfl

/-- `pointsOf` always contains at least the contour's starting point. -/
theorem pointsOf_nonempty (matrix : Transform) (contour : Contour) : Stroke.pointsOf matrix contour ≠ [] := by
  rw [pointsOf_eq_foldl]
  have hfold : ∀ (segs : List Segment) (acc : List (Point × Bool)), acc ≠ [] →
      segs.foldl (segmentStep matrix contour.start) acc ≠ [] := by
    intro segs
    induction segs with
    | nil => intro acc h; exact h
    | cons seg rest ih =>
      intro acc h
      exact ih _ (dedup_foldl_nonempty _ acc h)
  intro hrev
  have := List.reverse_eq_nil_iff.mp hrev
  exact hfold contour.segments [(contour.start, false)] (by simp) this

/-- The first point of `pointsOf matrix contour` is always `contour.start` with `isInCurve = false`. -/
theorem pointsOf_head (matrix : Transform) (contour : Contour) :
    (Stroke.pointsOf matrix contour).head? = some (contour.start, false) := by
  rw [pointsOf_eq_foldl, List.head?_reverse]
  have hfold : ∀ (segs : List Segment) (acc : List (Point × Bool)), acc ≠ [] →
      (segs.foldl (segmentStep matrix contour.start) acc).getLast? = acc.getLast? := by
    intro segs
    induction segs with
    | nil => intro acc _; rfl
    | cons seg rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      have hne : segmentStep matrix contour.start acc seg ≠ [] := by
        unfold segmentStep; exact dedup_foldl_nonempty _ acc h
      rw [ih _ hne]
      unfold segmentStep
      exact dedup_foldl_getLast _ acc h
  exact hfold contour.segments [(contour.start, false)] (by simp)

theorem pointsOf_no_segments (matrix : Transform) (contour : Contour) (h : contour.segments = []) :
    Stroke.pointsOf matrix contour = [(contour.start, false)] := by
  simp [Stroke.pointsOf, h]

private def NoAdjDup : List (Point × Bool) → Prop
  | [] => True
  | [_] => True
  | (p, _) :: (q, b) :: rest => p ≠ q ∧ NoAdjDup ((q, b) :: rest)

private theorem noAdjDup_append_singleton (xs : List (Point × Bool)) (a : Point × Bool)
    (h : NoAdjDup xs) (hlast : ∀ b, xs.getLast? = some b → b.1 ≠ a.1) :
    NoAdjDup (xs ++ [a]) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact ⟨hlast x rfl, trivial⟩
    | cons y ys =>
      refine ⟨h.1, ih h.2 ?_⟩
      intro b hb
      apply hlast b
      simpa using hb

private theorem noAdjDup_reverse : ∀ xs : List (Point × Bool), NoAdjDup xs → NoAdjDup xs.reverse := by
  intro xs h
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [NoAdjDup]
    | cons b bs =>
      have hrest : NoAdjDup (b :: bs) := h.2
      have hrev := ih hrest
      have happ := noAdjDup_append_singleton (b :: bs).reverse a hrev (by
        intro c hc
        rw [List.getLast?_reverse] at hc
        simp only [List.head?_cons, Option.some.injEq] at hc
        subst hc
        exact Ne.symm h.1)
      simpa [List.reverse_cons] using happ

private theorem dedupPush_noAdjDup (acc : List (Point × Bool)) (item : Point × Bool)
    (h : NoAdjDup acc) : NoAdjDup (dedupPush acc item) := by
  unfold dedupPush
  split
  · exact h
  · rename_i hne
    cases acc with
    | nil => trivial
    | cons a as =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hne
      exact ⟨Ne.symm hne, h⟩

private theorem dedup_foldl_noAdjDup (news : List (Point × Bool)) :
    ∀ acc : List (Point × Bool), NoAdjDup acc → NoAdjDup (news.foldl dedupPush acc) := by
  induction news with
  | nil => intro acc h; exact h
  | cons hd tl ih =>
    intro acc h
    exact ih _ (dedupPush_noAdjDup acc hd h)

/-- Flattening never emits two consecutive points at the same coordinates. -/
theorem pointsOf_noAdjDup (matrix : Transform) (contour : Contour) :
    ∀ i (hi : i + 1 < (Stroke.pointsOf matrix contour).length),
      ((Stroke.pointsOf matrix contour)[i]'(by omega)).1 ≠ ((Stroke.pointsOf matrix contour)[i + 1]'hi).1 := by
  have hnodup : NoAdjDup (Stroke.pointsOf matrix contour) := by
    rw [pointsOf_eq_foldl]
    apply noAdjDup_reverse
    have hfold : ∀ (segs : List Segment) (acc : List (Point × Bool)), NoAdjDup acc →
        NoAdjDup (segs.foldl (segmentStep matrix contour.start) acc) := by
      intro segs
      induction segs with
      | nil => intro acc h; exact h
      | cons seg rest ih =>
        intro acc h
        exact ih _ (dedup_foldl_noAdjDup _ acc h)
    exact hfold contour.segments [(contour.start, false)] trivial
  intro i hi
  have extract : ∀ (xs : List (Point × Bool)), NoAdjDup xs →
      ∀ j (hj : j + 1 < xs.length), (xs[j]'(by omega)).1 ≠ (xs[j + 1]'hj).1 := by
    intro xs hxs
    induction xs with
    | nil => intro j hj; simp at hj
    | cons a rest ih =>
      cases rest with
      | nil => intro j hj; simp at hj
      | cons b bs =>
        intro j hj
        cases j with
        | zero => exact hxs.1
        | succ k => exact ih hxs.2 k (by simpa using hj)
  exact extract _ hnodup i hi

end CurvesAndFlattening

/-! ## 3. Stroke geometry and exact comparisons (ISO 32000-2, Clause 8.4.3; spec 070 FR12, FR22) -/

section StrokeGeometry

theorem minus_self (p : Point) : minus p p = ⟨0, 0⟩ := by
  cases p
  simp only [minus, Point.mk.injEq]
  exact ⟨Rat.sub_self, Rat.sub_self⟩

theorem dot_comm (p q : Point) : dot p q = dot q p := by
  simp only [dot]; grind

theorem dot_self_nonneg (p : Point) : 0 ≤ dot p p := by
  simp only [dot]
  have hx := rat_sq_nonneg p.x
  have hy := rat_sq_nonneg p.y
  grind

theorem dot_self_eq_zero (p : Point) : dot p p = 0 ↔ p = ⟨0, 0⟩ := by
  cases p with | mk x y =>
  simp only [dot, Point.mk.injEq]
  constructor
  · intro h
    have hx := rat_sq_nonneg x
    have hy := rat_sq_nonneg y
    have hxx : x * x = 0 := by grind
    have hyy : y * y = 0 := by grind
    exact ⟨rat_sq_eq_zero hxx, rat_sq_eq_zero hyy⟩
  · rintro ⟨rfl, rfl⟩
    simp only [Rat.mul_zero, Rat.add_zero]

theorem cross_self (p : Point) : cross p p = 0 := by
  simp only [cross]; grind

theorem cross_anticomm (p q : Point) : cross p q = -cross q p := by
  simp only [cross]; grind

/-- Lagrange's identity relating `cross`, `dot`, and squared norms. -/
theorem lagrange_identity (p q : Point) :
    cross p q ^ 2 + dot p q ^ 2 = dot p p * dot q q := by
  simp only [cross, dot, rat_pow_two]; grind

theorem cauchy_schwarz (p q : Point) :
    dot p q ^ 2 ≤ dot p p * dot q q := by
  have h := lagrange_identity p q
  have hcs : 0 ≤ cross p q ^ 2 := rat_pow_two_nonneg (cross p q)
  grind

theorem rootsAtMost_symm (a b c : Rat) : rootsAtMost a b c = rootsAtMost b a c := by
  simp only [rootsAtMost]
  have h1 : c * c - a - b = c * c - b - a := by grind
  have h2 : 4 * a * b = 4 * b * a := by grind
  rw [h1, h2]

theorem rootsAtMost_zero_left (b c : Rat) :
    rootsAtMost 0 b c = true ↔ b ≤ c * c := by
  simp only [rootsAtMost, Bool.and_eq_true, decide_eq_true_eq]
  have hsq : 0 ≤ (c * c - 0 - b) * (c * c - 0 - b) := rat_sq_nonneg _
  constructor
  · rintro ⟨h1, _⟩; grind
  · intro h; refine ⟨by grind, ?_⟩; simpa using hsq

theorem rootsAtMost_zero_right (a c : Rat) :
    rootsAtMost a 0 c = true ↔ a ≤ c * c := by
  rw [rootsAtMost_symm]
  exact rootsAtMost_zero_left a c

theorem rootsAtMost_sum_le_sq {a b c : Rat} (h : rootsAtMost a b c = true) :
    a + b ≤ c * c := by
  simp only [rootsAtMost, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

theorem quotientAtLeast_zero_num {n : Rat} (hn : 0 < n) (k : Rat) :
    quotientAtLeast 0 n k = true ↔ k ≤ 0 := by
  simp only [quotientAtLeast, Rat.le_refl, ↓reduceIte, Rat.mul_zero, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (hk | hsq)
    · exact hk
    · by_cases hk : k ≤ 0
      · exact hk
      · exfalso
        have hkpos : 0 < k := by grind
        have hpos : 0 < k * k * n := Rat.mul_pos (Rat.mul_pos hkpos hkpos) hn
        grind
  · intro hk; exact Or.inl hk

theorem quotientAtLeast_zero_bound (m n : Rat) :
    quotientAtLeast m n 0 = true ↔ 0 ≤ m := by
  unfold quotientAtLeast
  by_cases hm : 0 ≤ m <;> simp [hm]

theorem quotientAtLeast_mono_bound {m n k₁ k₂ : Rat} (hn : 0 ≤ n) (hk : k₁ ≤ k₂)
    (h : quotientAtLeast m n k₂ = true) : quotientAtLeast m n k₁ = true := by
  unfold quotientAtLeast at h ⊢
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h2 | h2
    · left; grind
    · by_cases hk1 : k₁ ≤ 0
      · left; exact hk1
      · right
        have hsq : k₁ * k₁ ≤ k₂ * k₂ := rat_sq_le_sq_of_nonneg (by grind) hk
        have hmul := Rat.mul_le_mul_of_nonneg_right hsq hn
        exact Rat.le_trans hmul h2
  · simp only [hm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨hk2, hm2⟩
    refine ⟨by grind, ?_⟩
    have hneg1 : 0 ≤ -k₂ := by grind
    have hneg_le : -k₂ ≤ -k₁ := by grind
    have hsq : k₂ * k₂ ≤ k₁ * k₁ := by
      have := rat_sq_le_sq_of_nonneg hneg1 hneg_le
      simpa [Rat.neg_mul, Rat.mul_neg] using this
    have hmul := Rat.mul_le_mul_of_nonneg_right hsq hn
    exact Rat.le_trans hm2 hmul

end StrokeGeometry

/-! ## 4. Caps, joins, and miter limit (ISO 32000-2, Clauses 8.4.3.3–8.4.3.5; spec 070 FR12, FR22) -/

section CapsJoinsMiter

theorem LineCap.of?_values :
    LineCap.of? (.integer 0) = some .butt ∧
    LineCap.of? (.integer 1) = some .round ∧
    LineCap.of? (.integer 2) = some .square := ⟨rfl, rfl, rfl⟩

theorem LineCap.of?_invalid (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    LineCap.of? (.integer n) = none := by
  unfold LineCap.of?
  split <;> simp_all

theorem LineJoin.of?_values :
    LineJoin.of? (.integer 0) = some .miter ∧
    LineJoin.of? (.integer 1) = some .round ∧
    LineJoin.of? (.integer 2) = some .bevel := ⟨rfl, rfl, rfl⟩

theorem LineJoin.of?_invalid (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    LineJoin.of? (.integer n) = none := by
  unfold LineJoin.of?
  split <;> simp_all

theorem isInCap_butt (half : Rat) (p dir x : Point) :
    isInCap .butt half p dir x = false := rfl

theorem isInCap_round (half : Rat) (p dir x : Point) :
    isInCap .round half p dir x = (isNear half p x && decide (dot (minus x p) dir ≤ 0)) := rfl

theorem isNear_self (half : Rat) (p : Point) : isNear half p p = true := by
  simp only [isNear, minus_self, dot, decide_eq_true_eq, Rat.mul_zero, Rat.add_zero]
  exact rat_pow_two_nonneg half

theorem isNear_symm (half : Rat) (p x : Point) : isNear half p x = isNear half x p := by
  simp only [isNear, minus, dot]
  have heq : (x.x - p.x) * (x.x - p.x) + (x.y - p.y) * (x.y - p.y) =
      (p.x - x.x) * (p.x - x.x) + (p.y - x.y) * (p.y - x.y) := by grind
  exact decide_eq_decide.mpr (by rw [heq])

theorem isNear_mono {h₁ h₂ : Rat} (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂) (p x : Point)
    (h : isNear h₁ p x = true) : isNear h₂ p x = true := by
  simp only [isNear, decide_eq_true_eq] at h ⊢
  have hsq : h₁ ^ 2 ≤ h₂ ^ 2 := by
    rw [rat_pow_two, rat_pow_two]
    exact rat_sq_le_sq_of_nonneg hh₁ hle
  exact Rat.le_trans h hsq

theorem isInCap_square_self (half : Rat) (p dir : Point) :
    isInCap .square half p dir p = true := by
  have hnn : 0 ≤ half ^ 2 * dot dir dir :=
    Rat.mul_nonneg (rat_pow_two_nonneg half) (dot_self_nonneg dir)
  have h0 : (0 : Rat) ^ 2 = 0 := by rw [rat_pow_two, Rat.mul_zero]
  simp only [isInCap, minus_self, dot, cross, Bool.and_eq_true, decide_eq_true_eq,
    Rat.zero_mul, Rat.add_zero, Rat.sub_self, h0]
  exact ⟨⟨Rat.le_refl, by simpa [dot] using hnn⟩, by simpa [dot] using hnn⟩

theorem isInCap_mono {cap : LineCap} {h₁ h₂ : Rat} (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂)
    (p dir x : Point) (h : isInCap cap h₁ p dir x = true) : isInCap cap h₂ p dir x = true := by
  cases cap with
  | butt => simp [isInCap] at h
  | round =>
    simp only [isInCap, Bool.and_eq_true] at h ⊢
    exact ⟨isNear_mono hh₁ hle p x h.1, h.2⟩
  | square =>
    simp only [isInCap, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    have hsq : h₁ ^ 2 ≤ h₂ ^ 2 := by
      rw [rat_pow_two, rat_pow_two]
      exact rat_sq_le_sq_of_nonneg hh₁ hle
    have hdd : 0 ≤ dot dir dir := dot_self_nonneg dir
    exact ⟨⟨h1, Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_right hsq hdd)⟩,
      Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_right hsq hdd)⟩

theorem isAlong_self_start (half : Rat) (p q : Point) :
    isAlong half p q p = true := by
  have hdd : 0 ≤ dot (minus q p) (minus q p) := dot_self_nonneg (minus q p)
  have hnn : 0 ≤ half ^ 2 * dot (minus q p) (minus q p) :=
    Rat.mul_nonneg (rat_pow_two_nonneg half) hdd
  have h0 : (0 : Rat) ^ 2 = 0 := by rw [rat_pow_two, Rat.mul_zero]
  simp only [isAlong, minus_self, Bool.and_eq_true, decide_eq_true_eq]
  have hd0 : dot ⟨0, 0⟩ (minus q p) = 0 := by simp [dot, Rat.zero_mul, Rat.add_zero]
  have hc0 : cross ⟨0, 0⟩ (minus q p) = 0 := by simp [cross, Rat.zero_mul, Rat.sub_self]
  rw [hd0, hc0, h0]
  exact ⟨⟨Rat.le_refl, hdd⟩, hnn⟩

theorem isAlong_self_end (half : Rat) (p q : Point) :
    isAlong half p q q = true := by
  simp only [isAlong, Bool.and_eq_true, decide_eq_true_eq]
  have hdd : 0 ≤ dot (minus q p) (minus q p) := dot_self_nonneg (minus q p)
  have hnn : 0 ≤ half ^ 2 * dot (minus q p) (minus q p) :=
    Rat.mul_nonneg (rat_pow_two_nonneg half) hdd
  have h0 : (0 : Rat) ^ 2 = 0 := by rw [rat_pow_two, Rat.mul_zero]
  refine ⟨⟨hdd, Rat.le_refl⟩, ?_⟩
  rw [cross_self, h0]
  exact hnn

theorem isAlong_symm (half : Rat) (p q x : Point) :
    isAlong half p q x = isAlong half q p x := by
  have h1 : dot (minus x p) (minus q p) ≤ dot (minus q p) (minus q p) ↔
      0 ≤ dot (minus x q) (minus p q) := by simp only [minus, dot]; grind
  have h2 : 0 ≤ dot (minus x p) (minus q p) ↔
      dot (minus x q) (minus p q) ≤ dot (minus p q) (minus p q) := by simp only [minus, dot]; grind
  have h3 : cross (minus x p) (minus q p) ^ 2 = cross (minus x q) (minus p q) ^ 2 := by
    simp only [minus, cross, rat_pow_two]; grind
  have h4 : dot (minus q p) (minus q p) = dot (minus p q) (minus p q) := by
    simp only [minus, dot]; grind
  apply Bool.eq_iff_iff.mpr
  simp only [isAlong, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    refine ⟨⟨h1.mp hb, h2.mp ha⟩, ?_⟩
    rw [← h3, ← h4]; exact hc
  · rintro ⟨⟨ha, hb⟩, hc⟩
    refine ⟨⟨h2.mpr hb, h1.mpr ha⟩, ?_⟩
    rw [h3, h4]; exact hc

theorem isAlong_mono {h₁ h₂ : Rat} (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂) (p q x : Point)
    (h : isAlong h₁ p q x = true) : isAlong h₂ p q x = true := by
  simp only [isAlong, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨h1, h2⟩, ?_⟩
  have hsq : h₁ ^ 2 ≤ h₂ ^ 2 := by
    rw [rat_pow_two, rat_pow_two]
    exact rat_sq_le_sq_of_nonneg hh₁ hle
  exact Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_right hsq (dot_self_nonneg (minus q p)))

/-- Degenerate zero-length segments satisfy `isAlong` vacuously, which is why `pointsOf` deduplicates adjacent equal points. -/
theorem isAlong_degenerate (half : Rat) (p x : Point) : isAlong half p p x = true := by
  have h0 : (0 : Rat) ^ 2 = 0 := by rw [rat_pow_two, Rat.mul_zero]
  simp only [isAlong, minus_self, Bool.and_eq_true, decide_eq_true_eq]
  have hd1 : dot (minus x p) ⟨0, 0⟩ = 0 := by simp [dot, Rat.mul_zero, Rat.add_zero]
  have hd2 : dot ⟨0, 0⟩ ⟨0, 0⟩ = 0 := by simp [dot, Rat.mul_zero, Rat.add_zero]
  have hc0 : cross (minus x p) ⟨0, 0⟩ = 0 := by simp [cross, Rat.mul_zero, Rat.sub_self]
  rw [hd1, hd2, hc0, h0, Rat.mul_zero]
  exact ⟨⟨Rat.le_refl, Rat.le_refl⟩, Rat.le_refl⟩

theorem isInJoin_round (limit half : Rat) (p comes goes x : Point) : isInJoin .round limit half p comes goes x =
    (isNear half p x && decide (0 ≤ dot (minus x p) comes) && decide (dot (minus x p) goes ≤ 0)) := rfl

/-- spec 070 FR12: a round corner, a slice of a disk, has nothing behind the place where the first segment ends nor ahead of where the
second one begins, so a short line before it has nothing beside its flat end but what the line itself has there. -/
theorem isInJoin_round_within (limit half : Rat) (p comes goes x : Point) (h : isInJoin .round limit half p comes goes x = true) :
    isNear half p x = true ∧ 0 ≤ dot (minus x p) comes ∧ dot (minus x p) goes ≤ 0 := by
  simpa [isInJoin_round, Bool.and_eq_true, and_assoc] using h

theorem isInJoin_bevel_implies_miter (limit half : Rat) (p comes goes x : Point)
    (h : isInJoin .bevel limit half p comes goes x = true) :
    isInJoin .miter limit half p comes goes x = true := by
  unfold isInJoin at h ⊢
  dsimp only at h ⊢
  rw [h]; rfl

theorem isInJoin_bevel_collinear (limit half : Rat) (p comes goes x : Point)
    (h : cross comes goes = 0) :
    isInJoin .bevel limit half p comes goes x = false := by
  simp [isInJoin, h]

theorem isInJoin_miter_collinear (limit half : Rat) (p comes goes x : Point)
    (h : cross comes goes = 0) :
    isInJoin .miter limit half p comes goes x = false := by
  simp [isInJoin, h]

/-- When the miter ratio exceeds `miterLimit`, a miter join falls back identically to a bevel join (Clause 8.4.3.5). -/
theorem isInJoin_miter_fallback_bevel (limit half : Rat) (p comes goes x : Point)
    (h : hasMiter limit comes goes = false) :
    isInJoin .miter limit half p comes goes x = isInJoin .bevel limit half p comes goes x := by
  simp [isInJoin, h]

theorem hasMiter_nonpos_limit (limit : Rat) (comes goes : Point) (h : limit ≤ 0) :
    hasMiter limit comes goes = false := by
  have : ¬ (0 < limit) := by grind
  simp [hasMiter, this]

theorem hasMiter_symm (limit : Rat) (comes goes : Point) :
    hasMiter limit comes goes = hasMiter limit goes comes := by
  simp only [hasMiter, dot_comm comes goes]
  have : dot comes comes * dot goes goes = dot goes goes * dot comes comes := by grind
  rw [this]

/-- Increasing the miter limit never rejects a previously accepted miter corner. -/
theorem hasMiter_mono {l₁ l₂ : Rat} (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂) (comes goes : Point)
    (h : hasMiter l₁ comes goes = true) : hasMiter l₂ comes goes = true := by
  simp only [hasMiter, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hl2 : 0 < l₂ := rat_lt_of_lt_of_le hl₁ hle
  refine ⟨hl2, ?_⟩
  have hsq : l₁ * l₁ ≤ l₂ * l₂ := rat_sq_le_sq_of_nonneg (Rat.le_of_lt hl₁) hle
  have hl1sq : 0 < l₁ * l₁ := Rat.mul_pos hl₁ hl₁
  have hl2sq : 0 < l₂ * l₂ := Rat.mul_pos hl2 hl2
  have hdiv : 2 / (l₂ * l₂) ≤ 2 / (l₁ * l₁) := by
    rw [rat_div_le_iff hl2sq]
    have hcancel : 2 / (l₁ * l₁) * (l₁ * l₁) = 2 := rat_div_mul_cancel (Rat.ne_of_gt hl1sq)
    have hnonneg : 0 ≤ 2 / (l₁ * l₁) := rat_div_nonneg (by decide) hl1sq
    calc (2 : Rat) = 2 / (l₁ * l₁) * (l₁ * l₁) := hcancel.symm
      _ ≤ 2 / (l₁ * l₁) * (l₂ * l₂) := Rat.mul_le_mul_of_nonneg_left hsq hnonneg
  have hn : 0 ≤ dot comes comes * dot goes goes :=
    Rat.mul_nonneg (dot_self_nonneg comes) (dot_self_nonneg goes)
  exact quotientAtLeast_mono_bound hn (by grind) h.2

/-- The miter ratio is always at least 1, so no pair of non-degenerate segments satisfies `miterLimit < 1`. -/
theorem hasMiter_lt_one_false {limit : Rat} (hpos : 0 < limit) (hlt : limit < 1)
    {comes goes : Point} (hc : comes ≠ ⟨0, 0⟩) (hg : goes ≠ ⟨0, 0⟩) :
    hasMiter limit comes goes = false := by
  have hcc : 0 < dot comes comes :=
    rat_lt_of_le_of_ne' (dot_self_nonneg comes) (Ne.symm (mt (dot_self_eq_zero comes).mp hc))
  have hgg : 0 < dot goes goes :=
    rat_lt_of_le_of_ne' (dot_self_nonneg goes) (Ne.symm (mt (dot_self_eq_zero goes).mp hg))
  have hprod : 0 < dot comes comes * dot goes goes := Rat.mul_pos hcc hgg
  have hcs : dot comes goes * dot comes goes ≤ dot comes comes * dot goes goes := by
    simpa [rat_pow_two] using cauchy_schwarz comes goes
  have hlsq_pos : 0 < limit * limit := Rat.mul_pos hpos hpos
  have hlsq_lt : limit * limit < 1 := by
    simpa using rat_sq_lt_sq_of_nonneg (Rat.le_of_lt hpos) hlt
  have hk_gt_one : 1 < 2 / (limit * limit) - 1 := by
    have h2 : 2 < 2 / (limit * limit) := by
      rw [rat_lt_div_iff hlsq_pos]
      grind
    grind
  unfold hasMiter quotientAtLeast
  by_cases hm : 0 ≤ dot comes goes
  · simp only [hpos, decide_true, Bool.true_and, hm, ↓reduceIte, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    refine ⟨by grind, ?_⟩
    have hksq_gt : 1 < (2 / (limit * limit) - 1) * (2 / (limit * limit) - 1) := by
      simpa using rat_sq_lt_sq_of_nonneg (by decide) hk_gt_one
    have hmul : dot comes comes * dot goes goes <
        (2 / (limit * limit) - 1) * (2 / (limit * limit) - 1) * (dot comes comes * dot goes goes) := by
      have := Rat.mul_lt_mul_of_pos_right hksq_gt hprod
      simpa using this
    grind
  · simp [hpos, hm, show ¬ (2 / (limit * limit) - 1 < 0) by grind]

/-- A straight continuation (`goes = comes`) passes every miter limit `≥ 1`. -/
theorem hasMiter_straight {limit : Rat} (hlim : 1 ≤ limit) (comes : Point) :
    hasMiter limit comes comes = true := by
  have hpos : 0 < limit := rat_lt_of_lt_of_le (by decide) hlim
  have hlsq : 1 ≤ limit * limit := by
    simpa using rat_sq_le_sq_of_nonneg (by decide) hlim
  have hdiv : 2 / (limit * limit) ≤ 2 := by
    rw [rat_div_le_iff (Rat.mul_pos hpos hpos)]
    grind
  have hk_le_one : 2 / (limit * limit) - 1 ≤ 1 := by grind
  have hcc : 0 ≤ dot comes comes := dot_self_nonneg comes
  simp only [hasMiter, hpos, decide_true, Bool.true_and, quotientAtLeast, hcc, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases hk : 2 / (limit * limit) - 1 ≤ 0
  · exact Or.inl hk
  · right
    have hksq : (2 / (limit * limit) - 1) * (2 / (limit * limit) - 1) ≤ 1 := by
      simpa using rat_sq_le_sq_of_nonneg (by grind) hk_le_one
    have hmul := Rat.mul_le_mul_of_nonneg_right hksq (Rat.mul_nonneg hcc hcc)
    simpa [Rat.mul_assoc] using hmul

/-- A 90° corner passes the miter limit iff `limit > 0` and `limit² ≥ 2`. -/
theorem hasMiter_right_angle {limit : Rat} {comes goes : Point}
    (horth : dot comes goes = 0) (hc : comes ≠ ⟨0, 0⟩) (hg : goes ≠ ⟨0, 0⟩) :
    hasMiter limit comes goes = true ↔ 0 < limit ∧ 2 ≤ limit * limit := by
  have hcc : 0 < dot comes comes :=
    rat_lt_of_le_of_ne' (dot_self_nonneg comes) (Ne.symm (mt (dot_self_eq_zero comes).mp hc))
  have hgg : 0 < dot goes goes :=
    rat_lt_of_le_of_ne' (dot_self_nonneg goes) (Ne.symm (mt (dot_self_eq_zero goes).mp hg))
  have hprod : 0 < dot comes comes * dot goes goes := Rat.mul_pos hcc hgg
  simp only [hasMiter, horth, quotientAtLeast_zero_num hprod, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hpos, hk⟩
    refine ⟨hpos, ?_⟩
    have hlsq : 0 < limit * limit := Rat.mul_pos hpos hpos
    have hle : 2 / (limit * limit) ≤ 1 := by grind
    rw [rat_div_le_iff hlsq] at hle
    simpa using hle
  · rintro ⟨hpos, h2⟩
    refine ⟨hpos, ?_⟩
    have hlsq : 0 < limit * limit := Rat.mul_pos hpos hpos
    have hle : 2 / (limit * limit) ≤ 1 := by
      rw [rat_div_le_iff hlsq]
      simpa using h2
    grind

/-- A 180° hairpin reversal fails every finite miter limit. -/
theorem hasMiter_hairpin_false (limit : Rat) {comes : Point} (hc : comes ≠ ⟨0, 0⟩) :
    hasMiter limit comes ⟨-comes.x, -comes.y⟩ = false := by
  by_cases hpos : 0 < limit
  · have hcc : 0 < dot comes comes :=
      rat_lt_of_le_of_ne' (dot_self_nonneg comes) (Ne.symm (mt (dot_self_eq_zero comes).mp hc))
    have hdot : dot comes ⟨-comes.x, -comes.y⟩ = -dot comes comes := by
      simp only [dot]; grind
    have hgg : dot ⟨-comes.x, -comes.y⟩ ⟨-comes.x, -comes.y⟩ = dot comes comes := by
      simp only [dot]; grind
    have hneg : ¬ (0 ≤ dot comes ⟨-comes.x, -comes.y⟩) := by grind
    unfold hasMiter quotientAtLeast
    simp only [hpos, decide_true, Bool.true_and, hneg, ↓reduceIte, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hk : 2 / (limit * limit) - 1 < 0
    · right
      have hlsq : 0 < limit * limit := Rat.mul_pos hpos hpos
      have h2pos : 0 < 2 / (limit * limit) := rat_div_pos (by decide) hlsq
      have hneg_k_pos : 0 ≤ -(2 / (limit * limit) - 1) := by grind
      have hneg_k_lt : -(2 / (limit * limit) - 1) < 1 := by grind
      have hksq_lt : (2 / (limit * limit) - 1) * (2 / (limit * limit) - 1) < 1 := by
        have := rat_sq_lt_sq_of_nonneg hneg_k_pos hneg_k_lt
        simpa [Rat.neg_mul, Rat.mul_neg] using this
      rw [hdot, hgg]
      have hprod : 0 < dot comes comes * dot comes comes := Rat.mul_pos hcc hcc
      have hmul := Rat.mul_lt_mul_of_pos_right hksq_lt hprod
      have hsq : (-dot comes comes) * (-dot comes comes) = dot comes comes * dot comes comes := by
        simp [Rat.neg_mul, Rat.mul_neg]
      rw [hsq]
      intro hle
      have hlt : (2 / (limit * limit) - 1) * (2 / (limit * limit) - 1) *
          (dot comes comes * dot comes comes) < dot comes comes * dot comes comes := by
        simpa using hmul
      grind
    · left; exact hk
  · exact hasMiter_nonpos_limit limit _ _ (by grind)

end CapsJoinsMiter

/-! ## 5. Dash pattern normalization and periodicity (ISO 32000-2, Clause 8.4.3.6; spec 070 FR12, FR22) -/

section DashPatterns

theorem Pen.areDashes_nil : Pen.areDashes [] = true := rfl

theorem Pen.areDashes_nonempty_iff {dashes : List Rat} (h : dashes ≠ []) :
    Pen.areDashes dashes = true ↔ (∀ d ∈ dashes, 0 ≤ d) ∧ (∃ d ∈ dashes, 0 < d) := by
  have hne : dashes.isEmpty = false := by cases dashes <;> simp_all
  simp [Pen.areDashes, hne]

private theorem sum_nonneg_of_nonneg :
    ∀ {xs : List Rat}, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum
  | [], _ => by simp
  | x :: xs, hnn => by
    simp only [List.sum_cons]
    have hx : 0 ≤ x := hnn x (by simp)
    have hrest : 0 ≤ xs.sum := sum_nonneg_of_nonneg (fun w hw => hnn w (by simp [hw]))
    grind

private theorem sum_pos_of_nonneg_and_exists_pos :
    ∀ {xs : List Rat}, (∀ x ∈ xs, 0 ≤ x) → (∃ x ∈ xs, 0 < x) → 0 < xs.sum
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: xs, hnn, ⟨y, hmem, hpos⟩ => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hrest : 0 ≤ xs.sum := sum_nonneg_of_nonneg (fun w hw => hnn w (by simp [hw]))
      grind
    · have hx : 0 ≤ x := hnn x (by simp)
      have hrest : 0 < xs.sum :=
        sum_pos_of_nonneg_and_exists_pos (fun w hw => hnn w (by simp [hw])) ⟨y, hmem', hpos⟩
      grind

theorem Pen.areDashes_sum_pos {dashes : List Rat} (hne : dashes ≠ [])
    (h : Pen.areDashes dashes = true) : 0 < dashes.sum := by
  rcases (Pen.areDashes_nonempty_iff hne).mp h with ⟨hnn, hex⟩
  exact sum_pos_of_nonneg_and_exists_pos hnn hex

theorem turns_nonpos_sum {dashes : List Rat} (phase : Rat) (count : Nat)
    (h : dashes.sum ≤ 0) : Stroke.turns dashes phase count = [] := by
  simp [Stroke.turns, h]

theorem turns_nil (phase : Rat) (count : Nat) : Stroke.turns [] phase count = [] := by
  simp [Stroke.turns]

private theorem phase_mod_shift_int (period phase : Rat) (hpos : 0 < period) (k : Int) :
    let p' := phase + (k : Rat) * period
    p' - period * (p' / period).floor = phase - period * (phase / period).floor := by
  have hne : period ≠ 0 := Rat.ne_of_gt hpos
  have hdiv : (phase + (k : Rat) * period) / period = phase / period + (k : Rat) := by
    rw [rat_add_div, rat_mul_div_cancel_right hne]
  simp only [hdiv, rat_floor_add_int, Rat.intCast_add]
  grind

/-- Shifting the dash phase by any integer multiple of the full period `2 * dashes.sum` leaves `Stroke.turns` unchanged. -/
theorem turns_periodic_in_phase_int {dashes : List Rat} (hpos : 0 < dashes.sum)
    (phase : Rat) (k : Int) (count : Nat) :
    Stroke.turns dashes (phase + (k : Rat) * (2 * dashes.sum)) count = Stroke.turns dashes phase count := by
  have hnotle : ¬ (dashes.sum ≤ 0) := by grind
  have hper : 0 < 2 * dashes.sum := by grind
  unfold Stroke.turns
  simp only [hnotle, ↓reduceIte]
  rw [phase_mod_shift_int (2 * dashes.sum) phase hper k]

/-- spec 070 FR12: a pattern of dashes begins again after twice its length, so a phase counts only up to there. -/
theorem turns_periodic_in_phase {dashes : List Rat} (hpos : 0 < dashes.sum)
    (phase : Rat) (count : Nat) :
    Stroke.turns dashes (phase + 2 * dashes.sum) count = Stroke.turns dashes phase count := by
  have h := turns_periodic_in_phase_int hpos phase 1 count
  simpa using h

/-- Every dash phase normalizes to an equivalent phase in `[0, 2 * dashes.sum)`. -/
theorem turns_phase_normalized {dashes : List Rat} (hpos : 0 < dashes.sum)
    (phase : Rat) (count : Nat) :
    ∃ p : Rat, 0 ≤ p ∧ p < 2 * dashes.sum ∧ Stroke.turns dashes phase count = Stroke.turns dashes p count := by
  let period := 2 * dashes.sum
  have hper : 0 < period := by grind
  let k : Int := (phase / period).floor
  let p : Rat := phase - period * (k : Rat)
  have hfl1 : (k : Rat) ≤ phase / period := Rat.floor_le (phase / period)
  have hfl2 : phase / period < (k : Rat) + 1 := by
    have := Rat.lt_floor_add_one (phase / period)
    have hc : ((k + 1 : Int) : Rat) = (k : Rat) + 1 := by simp [Rat.intCast_add]
    simpa [k, hc] using this
  have hp_nonneg : 0 ≤ p := by
    have := (rat_le_div_iff hper).mp hfl1
    grind
  have hp_lt : p < period := by
    have := (rat_div_lt_iff hper).mp hfl2
    grind
  refine ⟨p, hp_nonneg, hp_lt, ?_⟩
  have hshift := turns_periodic_in_phase_int hpos p k count
  have heq : p + (k : Rat) * period = phase := by simp only [p]; grind
  rw [heq] at hshift
  exact hshift

/-- When `dashes.sum > 0`, `Stroke.turns` always emits strictly more than `count` turns. -/
theorem turns_length_gt_count {dashes : List Rat} (hpos : 0 < dashes.sum)
    (phase : Rat) (count : Nat) :
    count < (Stroke.turns dashes phase count).length := by
  have hnotle : ¬ (dashes.sum ≤ 0) := by grind
  have hne : dashes ≠ [] := by
    rintro rfl; simp at hpos
  unfold Stroke.turns
  simp only [hnotle, ↓reduceIte, List.length_append]
  have hround_len : ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length =
      2 * dashes.length := by
    simp [Nat.two_mul]
  have hround_pos : 0 < ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length := by
    rw [hround_len]
    cases dashes with
    | nil => contradiction
    | cons _ _ => simp
  have hrep : (List.replicate (count / ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length + 1)
      ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0))).flatten.length =
      (count / ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length + 1) *
        ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length := by
    simp [List.length_flatten, List.map_replicate]
  rw [hrep]
  have hlt := Nat.lt_mul_div_succ count hround_pos
  have hcomm : (count / ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length + 1) *
      ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length =
      ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length *
        (count / ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)).length + 1) :=
    Nat.mul_comm _ _
  omega

private def turnsStep (acc : Rat × List (Rat × Bool)) (item : Rat × Bool) : Rat × List (Rat × Bool) :=
  let (left, out) := acc
  let (length, isDash) := item
  if left ≤ 0 then (0, (length, isDash) :: out)
  else if length ≤ left then (left - length, out)
  else (0, (length - left, isDash) :: out)

private theorem turns_first_nonneg (round : List (Rat × Bool))
    (hround : ∀ t ∈ round, 0 ≤ t.1) :
    ∀ (left : Rat) (out : List (Rat × Bool)), (∀ t ∈ out, 0 ≤ t.1) →
      ∀ t ∈ (round.foldl turnsStep (left, out)).2, 0 ≤ t.1 := by
  induction round with
  | nil => intro left out hout t ht; exact hout t ht
  | cons hd tl ih =>
    intro left out hout
    simp only [List.foldl_cons]
    have hhd : 0 ≤ hd.1 := hround hd (by simp)
    apply ih (fun t ht => hround t (by simp [ht]))
    have hstep : ∀ t ∈ (turnsStep (left, out) hd).2, 0 ≤ t.1 := by
      unfold turnsStep
      by_cases h1 : left ≤ 0
      · simp only [h1, ↓reduceIte]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hhd
        · exact hout t ht'
      · by_cases h2 : hd.1 ≤ left
        · simp only [h1, h2, ↓reduceIte]
          exact hout
        · simp only [h1, h2, ↓reduceIte]
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · grind
          · exact hout t ht'
    exact hstep

/-- Every turn produced by `Stroke.turns` from a non-negative dash array has non-negative length. -/
theorem turns_all_nonneg {dashes : List Rat} (hnn : ∀ d ∈ dashes, 0 ≤ d)
    (hpos : 0 < dashes.sum) (phase : Rat) (count : Nat) :
    ∀ t ∈ Stroke.turns dashes phase count, 0 ≤ t.1 := by
  have hnotle : ¬ (dashes.sum ≤ 0) := by grind
  unfold Stroke.turns
  simp only [hnotle, ↓reduceIte]
  have hround : ∀ t ∈ ((dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)), 0 ≤ t.1 := by
    intro t ht
    rw [List.mem_mapIdx] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hmem : (dashes ++ dashes)[i] ∈ dashes ++ dashes := List.getElem_mem hi
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnn _ h1
    · exact hnn _ h2
  intro t ht
  rcases List.mem_append.mp ht with hfirst | hrep
  · rw [List.mem_reverse] at hfirst
    exact turns_first_nonneg _ hround _ [] (by simp) t hfirst
  · rw [List.mem_flatten] at hrep
    rcases hrep with ⟨xs, hxs, htxs⟩
    rw [List.mem_replicate] at hxs
    rw [hxs.2] at htxs
    exact hround t htxs

end DashPatterns

/-! ## 6. `cut`, `Pen`, and stroke evaluation (ISO 32000-2, Clauses 8.4.3.2 and 8.5.3.2; spec 070 FR12, FR22) -/

section CutAndPen

theorem cut_zero_fuel (p : Point) (rest : List (Point × Bool)) (ts : List (Rat × Bool))
    (open' : Option Dash) (done : List Dash) :
    cut 0 p rest ts open' done = open'.toList ++ done := rfl

theorem cut_nil_rest (fuel : Nat) (p : Point) (ts : List (Rat × Bool))
    (open' : Option Dash) (done : List Dash) :
    cut fuel p [] ts open' done = open'.toList ++ done := by
  cases fuel <;> rfl

theorem cut_nil_turns (fuel : Nat) (p : Point) (rest : List (Point × Bool))
    (open' : Option Dash) (done : List Dash) :
    cut fuel p rest [] open' done = open'.toList ++ done := by
  cases fuel with
  | zero => rfl
  | succ _ => cases rest <;> rfl

/-- Every dash returned by `cut` has at least one point when its accumulators satisfy the same invariant. -/
theorem cut_points_nonempty :
    ∀ (fuel : Nat) (p : Point) (rest : List (Point × Bool)) (ts : List (Rat × Bool))
      (open' : Option Dash) (done : List Dash),
      (∀ d ∈ open'.toList, d.points ≠ []) →
      (∀ d ∈ done, d.points ≠ []) →
      ∀ d ∈ cut fuel p rest ts open' done, d.points ≠ []
  | 0, _, _, _, open', done, ho, hd, d, hmem => by
    simp only [cut, List.mem_append] at hmem
    exact hmem.elim (ho d) (hd d)
  | _ + 1, _, [], _, open', done, ho, hd, d, hmem => by
    simp only [cut, List.mem_append] at hmem
    exact hmem.elim (ho d) (hd d)
  | _ + 1, _, _ :: _, [], open', done, ho, hd, d, hmem => by
    simp only [cut, List.mem_append] at hmem
    exact hmem.elim (ho d) (hd d)
  | fuel + 1, p, (q, isInCurve) :: rest, (left, isDash) :: ts, open', done, ho, hd, d, hmem => by
    unfold cut at hmem
    dsimp only at hmem
    have hgoing_ne : ∀ g ∈ (if isDash then some (open'.getD { points := [(p, false)], direction := minus q p }) else none).toList,
        g.points ≠ [] := by
      intro g hg
      by_cases hdash : isDash = true
      · simp only [hdash, ↓reduceIte] at hg
        cases open' with
        | none =>
          simp only [Option.getD_none, Option.toList_some, List.mem_singleton] at hg
          subst hg; simp
        | some o =>
          simp only [Option.getD_some, Option.toList_some, List.mem_singleton] at hg
          rw [hg]; exact ho o (by simp)
      · simp [hdash] at hg
    split at hmem
    · apply cut_points_nonempty fuel q rest ((left - distance p q, isDash) :: ts) _ done _ hd d hmem
      intro g hg
      cases hgo : (if isDash then some (open'.getD { points := [(p, false)], direction := minus q p }) else none) with
      | none => simp [hgo] at hg
      | some o =>
        simp only [hgo, Option.map_some, Option.toList_some, List.mem_singleton] at hg
        subst hg; simp
    · apply cut_points_nonempty fuel _ ((q, isInCurve) :: rest) ts none _ (by simp) _ d hmem
      intro g hg
      simp only [List.mem_append] at hg
      rcases hg with hge | hgd
      · cases hgo : (if isDash then some (open'.getD { points := [(p, false)], direction := minus q p }) else none) with
        | none => simp [hgo] at hge
        | some o =>
          simp only [hgo, Option.map_some, Option.toList_some, List.mem_singleton] at hge
          subst hge
          split
          · exact hgoing_ne o (by simp [hgo])
          · simp
      · exact hd g hgd

theorem default_pen_values :
    ({} : Pen).width = 1 ∧
    ({} : Pen).cap = .butt ∧
    ({} : Pen).join = .miter ∧
    ({} : Pen).miterLimit = 10 ∧
    ({} : Pen).dashes = [] ∧
    ({} : Pen).phase = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem strokes_empty_path (pen : Pen) (matrix : Transform) (x : Point) :
    pen.strokes matrix [] x = false := by
  have nothing : ∀ own, pen.traced? matrix [] = some own → own.2.2.2 = [] := by
    intro own h
    simp only [Pen.traced?, Option.map_eq_some_iff] at h
    obtain ⟨back, _, rfl⟩ := h
    dsimp only
    split <;> simp [Raster.Path.transform]
  unfold Pen.strokes
  split
  · rfl
  · rename_i h
    have none' := nothing _ h
    dsimp only at none' ⊢
    rw [none']
    rfl

theorem strokes_singular_matrix_pos_width (pen : Pen) (matrix : Transform)
    (path : Raster.Path) (x : Point) (hw : pen.width ≠ 0) (hm : Matrix.inverse? matrix = none) :
    pen.strokes matrix path x = false := by
  have none' : Matrix.inverse? (pen.inOwnSpace matrix).2 = none := by
    have flat : matrix.a * matrix.d - matrix.b * matrix.c = 0 := by
      simp only [Matrix.inverse?] at hm
      split at hm
      · assumption
      · cases hm
    simp only [Pen.inOwnSpace, hw, ite_false, Matrix.inverse?]
    rw [ite_eq_left]
    grind
  simp [Pen.strokes, Pen.traced?, none']

/-- What a pen without a width and without dashes follows: it is one pixel wide in the space of the device itself. -/
private theorem traced?_zero_width (pen : Pen) (matrix : Transform) (path : Raster.Path) (hw : pen.width = 0) (hd : pen.dashes = []) :
    pen.traced? matrix path = some (pen.hairline, {}, {}, path.flatMap (Stroke.traces pen.hairline {})) := by
  have none' : pen.hairline.dashes = [] := hd
  simp [Pen.traced?, Pen.inOwnSpace, hw, none', rat_inv_transform_id, rat_transform_id_path]

/-- A zero-width pen without dashes strokes as a 1-pixel device hairline independently of the CTM (Clause 8.4.3.2), whose corners have no miter
(8.4.3.5, 0xf92533e8). -/
theorem strokes_zero_width_eq_unit (pen : Pen) (matrix : Transform) (path : Raster.Path)
    (x : Point) (hw : pen.width = 0) (hd : pen.dashes = []) (hs : pen.stretch = (1, 1)) :
    pen.strokes matrix path x = pen.hairline.strokes {} path x := by
  have own : pen.hairline.traced? {} path = some (pen.hairline, {}, {}, path.flatMap (Stroke.traces pen.hairline {})) := by
    have same : ({ a := 1 * 1, b := 1 * 0, c := 1 * 0, d := 1 * 1, e := 0, f := 0 } : Transform) = {} := by decide +kernel
    have one : pen.hairline.width ≠ 0 := by simp [Pen.hairline]
    have none' : pen.hairline.dashes = [] := hd
    have stretch : pen.hairline.stretch = (1, 1) := hs
    simp [Pen.traced?, Pen.inOwnSpace, none', stretch, one, rat_inv_transform_id, rat_transform_id_path]
  simp only [Pen.strokes, traced?_zero_width pen matrix path hw hd, own]

/-- spec 070 FR12: a line of the width 0 is as thin on every page, whatever its transformation is. Its dashes are another matter: these are
lengths of user space. -/
theorem strokes_zero_width_ignores_matrix (pen : Pen) (m₁ m₂ : Transform)
    (path : Raster.Path) (x : Point) (hw : pen.width = 0) (hd : pen.dashes = []) :
    pen.strokes m₁ path x = pen.strokes m₂ path x := by
  simp only [Pen.strokes, traced?_zero_width pen _ path hw hd]

theorem pieces?_zero_width_eq_unit (pen : Pen) (matrix : Transform) (path : Raster.Path)
    (hw : pen.width = 0) (hd : pen.dashes = []) :
    pen.pieces? matrix path =
      some (pen.hairline, {}, path.flatMap (Stroke.contourPieces pen.hairline {})) := by
  simp only [Pen.pieces?, traced?_zero_width pen matrix path hw hd, Option.map_some, List.flatMap_assoc]
  rfl

theorem contourHas_single_point_open (pen : Pen) (matrix : Transform) (p : Point) (x : Point) :
    contourHas pen matrix { start := p, segments := [], closed := false } x = false := by
  simp [contourHas, traces, Trace.has, pointsOf_no_segments]

theorem contourHas_single_point_closed (pen : Pen) (matrix : Transform) (p : Point) (x : Point) :
    contourHas pen matrix { start := p, segments := [], closed := true } x =
      (pen.cap == .round && isNear (pen.width / 2) p x) := by
  simp [contourHas, traces, Trace.has, pointsOf_no_segments]

theorem contourPieces_single_point_open (pen : Pen) (matrix : Transform) (p : Point) :
    contourPieces pen matrix { start := p, segments := [], closed := false } = [] := by
  simp [contourPieces, traces, pointsOf_no_segments]

theorem contourPieces_single_point_closed_round (pen : Pen) (matrix : Transform) (p : Point) (hcap : pen.cap = .round) :
    contourPieces pen matrix { start := p, segments := [], closed := true } = [.disk p []] := by
  simp [contourPieces, traces, Trace.pieces, pointsOf_no_segments, hcap]

theorem contourPieces_single_point_closed_nonround (pen : Pen) (matrix : Transform) (p : Point) (hcap : pen.cap ≠ .round) :
    contourPieces pen matrix { start := p, segments := [], closed := true } = [] := by
  simp [contourPieces, traces, Trace.pieces, pointsOf_no_segments, hcap]

theorem capPieces_butt (half : Rat) (p outwards : Point) :
    capPieces .butt half p outwards = [] := rfl

theorem capPieces_round (half : Rat) (p outwards : Point) :
    capPieces .round half p outwards = [.disk p [outwards]] := rfl

theorem capPieces_square_length (half : Rat) (p outwards : Point) :
    (capPieces .square half p outwards).length = 1 := rfl

theorem joinPieces_round (limit half : Rat) (p comes goes : Point) :
    joinPieces .round limit half p comes goes = [.disk p [comes, ⟨-goes.x, -goes.y⟩]] := rfl

theorem joinPieces_collinear_nonround {join : LineJoin} (hjoin : join ≠ .round)
    (limit half : Rat) (p comes goes : Point) (hturn : cross comes goes = 0) :
    joinPieces join limit half p comes goes = [] := by
  simp [joinPieces, hjoin, hturn]

theorem unit_zero : unit ⟨0, 0⟩ = ⟨0, 0⟩ := by
  unfold unit
  have hroot0 : Function.root 0 = 0 := by decide +kernel
  have hl : distance ⟨0, 0⟩ ⟨0, 0⟩ = 0 := by
    simp only [distance, minus_self, dot, Rat.mul_zero, Rat.add_zero]
    exact hroot0
  simp [hl]

theorem band_is_quad (half : Rat) (p q dir : Point) :
    ∃ a b c d : Point, band half p q dir = .polygon [a, b, c, d] :=
  ⟨_, _, _, _, rfl⟩

end CutAndPen

end Pdf.PathProof
