import Pdf.Graphics.Shading

/-!
Proofs for PDF shading evaluation and coordinate geometry (ISO 32000-2 Clause 8.3 & Clause 8.7.4; spec 070 FR13, FR22).
-/

namespace Pdf

open Raster (Point Transform)

namespace Shading

/-! ## Helper lemmas for rational bounds -/

private theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

private theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  have h : 0 ≤ a * (c - b) := Rat.mul_nonneg ha (by grind)
  grind

private theorem convex_pair_bounds {t a b : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ max a b := by
  have h1mt : 0 ≤ 1 - t := by grind
  constructor
  · have ha : (1 - t) * min a b ≤ (1 - t) * a := rat_mul_le_mul_of_nonneg_left h1mt (by grind)
    have hb : t * min a b ≤ t * b := rat_mul_le_mul_of_nonneg_left h0 (by grind)
    grind
  · have ha : (1 - t) * a ≤ (1 - t) * max a b := rat_mul_le_mul_of_nonneg_left h1mt (by grind)
    have hb : t * b ≤ t * max a b := rat_mul_le_mul_of_nonneg_left h0 (by grind)
    grind

private theorem convex_triple_bounds {α β γ a b c : Rat}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    min (min a b) c ≤ α * a + β * b + γ * c ∧ α * a + β * b + γ * c ≤ max (max a b) c := by
  let lo := min (min a b) c
  let hi := max (max a b) c
  have hlo_sum : α * lo + β * lo + γ * lo = lo := by
    have : (α + β + γ) * lo = lo := by rw [hsum]; grind
    grind
  have hhi_sum : α * hi + β * hi + γ * hi = hi := by
    have : (α + β + γ) * hi = hi := by rw [hsum]; grind
    grind
  constructor
  · have ha : α * lo ≤ α * a := rat_mul_le_mul_of_nonneg_left hα (by grind)
    have hb : β * lo ≤ β * b := rat_mul_le_mul_of_nonneg_left hβ (by grind)
    have hc : γ * lo ≤ γ * c := rat_mul_le_mul_of_nonneg_left hγ (by grind)
    grind
  · have ha : α * a ≤ α * hi := rat_mul_le_mul_of_nonneg_left hα (by grind)
    have hb : β * b ≤ β * hi := rat_mul_le_mul_of_nonneg_left hβ (by grind)
    have hc : γ * c ≤ γ * hi := rat_mul_le_mul_of_nonneg_left hγ (by grind)
    grind

private theorem sum_squares_eq_zero {x y : Rat} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx : 0 ≤ x * x := by
    by_cases h0 : 0 ≤ x
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind
  have hy : 0 ≤ y * y := by
    by_cases h0 : 0 ≤ y
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ -y by grind); grind
  have hx0 : x * x = 0 := by grind
  have hy0 : y * y = 0 := by grind
  grind

/-! ## Parameter clamping and extension (ISO 32000-2 Clause 8.7.4.5.3, 8.7.4.5.4) -/

/-- spec 070 FR13, FR22: below `0` without start extension, `parameter?` yields `none`. -/
theorem parameter?_of_neg_false {domain : Range} {isExtended : Bool × Bool} {s : Rat}
    (hs : s < 0) (he : isExtended.1 = false) :
    parameter? domain isExtended s = none := by
  simp [parameter?, hs, he]

/-- spec 070 FR13, FR22: below `0` with start extension, `parameter?` clamps to `domain.1`. -/
theorem parameter?_of_neg_true {domain : Range} {isExtended : Bool × Bool} {s : Rat}
    (hs : s < 0) (he : isExtended.1 = true) :
    parameter? domain isExtended s = some domain.1 := by
  simp [parameter?, hs, he]

/-- spec 070 FR13, FR22: above `1` without end extension, `parameter?` yields `none`. -/
theorem parameter?_of_gt_one_false {domain : Range} {isExtended : Bool × Bool} {s : Rat}
    (hs : 1 < s) (he : isExtended.2 = false) :
    parameter? domain isExtended s = none := by
  have hnotneg : ¬ s < 0 := by grind
  simp [parameter?, hnotneg, hs, he]

/-- spec 070 FR13, FR22: above `1` with end extension, `parameter?` clamps to `domain.2`. -/
theorem parameter?_of_gt_one_true {domain : Range} {isExtended : Bool × Bool} {s : Rat}
    (hs : 1 < s) (he : isExtended.2 = true) :
    parameter? domain isExtended s = some domain.2 := by
  have hnotneg : ¬ s < 0 := by grind
  simp [parameter?, hnotneg, hs, he]

/-- spec 070 FR13, FR22: `s = 0` maps to the start of the domain. -/
theorem parameter?_zero (domain : Range) (isExtended : Bool × Bool) :
    parameter? domain isExtended 0 = some domain.1 := by
  simp [parameter?]
  grind

/-- spec 070 FR13, FR22: `s = 1` maps to the end of the domain. -/
theorem parameter?_one (domain : Range) (isExtended : Bool × Bool) :
    parameter? domain isExtended 1 = some domain.2 := by
  simp [parameter?]
  grind

/-- spec 070 FR13, FR22: inside `[0, 1]`, `parameter?` linearly maps `s` to `domain`. -/
theorem parameter?_in_unit {domain : Range} {isExtended : Bool × Bool} {s : Rat}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    parameter? domain isExtended s = some (domain.1 + s * (domain.2 - domain.1)) := by
  have hn0 : ¬ s < 0 := by grind
  have hn1 : ¬ 1 < s := by grind
  simp [parameter?, hn0, hn1]

/-- spec 070 FR13, FR22: exact characterization of when `parameter?` returns `none`. -/
theorem parameter?_eq_none_iff (domain : Range) (isExtended : Bool × Bool) (s : Rat) :
    parameter? domain isExtended s = none ↔
      (s < 0 ∧ isExtended.1 = false) ∨ (1 < s ∧ isExtended.2 = false) := by
  unfold parameter?
  split
  · rename_i hs
    have hnot1 : ¬ 1 < s := by grind
    cases he : isExtended.1 <;> simp [hs, hnot1]
  · rename_i hs
    split
    · rename_i hs1
      cases he : isExtended.2 <;> simp [hs, hs1]
    · rename_i hs1
      simp [hs, hs1]

/-- spec 070 FR13, FR22: with both ends extended, `parameter?` is defined everywhere. -/
theorem parameter?_extend_both_isSome (domain : Range) (s : Rat) :
    (parameter? domain (true, true) s).isSome = true := by
  cases h : parameter? domain (true, true) s with
  | none =>
    have := (parameter?_eq_none_iff domain (true, true) s).mp h
    simp at this
  | some _ => rfl

/-- spec 070 FR13, FR22: every output of `parameter?` stays within an ordered domain. -/
theorem parameter?_mem_domain {domain : Range} {isExtended : Bool × Bool} {s t : Rat}
    (hdom : domain.1 ≤ domain.2) (h : parameter? domain isExtended s = some t) :
    domain.1 ≤ t ∧ t ≤ domain.2 := by
  unfold parameter? at h
  split at h
  · split at h
    · cases h; exact ⟨Rat.le_refl, hdom⟩
    · cases h
  · split at h
    · split at h
      · cases h; exact ⟨hdom, Rat.le_refl⟩
      · cases h
    · cases h
      have hs0 : 0 ≤ s := by grind
      have hs1 : s ≤ 1 := by grind
      have hdiff : 0 ≤ domain.2 - domain.1 := by grind
      have hm0 : 0 ≤ s * (domain.2 - domain.1) := rat_mul_nonneg hs0 hdiff
      have hm1 : 0 ≤ (1 - s) * (domain.2 - domain.1) := rat_mul_nonneg (by grind) hdiff
      constructor <;> grind

/-! ## Axial shadings (Type 2, ISO 32000-2 Clause 8.7.4.5.3) -/

/-- spec 070 FR13, FR22: a degenerate zero-length axis yields `none`. -/
theorem axialPlace?_degenerate (start p : Point) :
    axialPlace? start start p = none := by
  unfold axialPlace?
  dsimp only
  have h0 : (start.x - start.x) * (start.x - start.x) + (start.y - start.y) * (start.y - start.y) = 0 := by grind
  rw [ite_eq_left h0]

/-- spec 070 FR13, FR22: `axialPlace?` is `none` exactly when the axis endpoints coincide. -/
theorem axialPlace?_eq_none_iff (start stop p : Point) :
    axialPlace? start stop p = none ↔ start = stop := by
  unfold axialPlace?
  dsimp only
  split
  · rename_i hlen
    obtain ⟨hx, hy⟩ := sum_squares_eq_zero hlen
    cases start; cases stop
    simp only [true_iff, Point.mk.injEq]
    constructor <;> grind
  · rename_i hlen
    simp only [reduceCtorEq, false_iff]
    intro heq
    subst heq
    exact hlen (by grind)

/-- spec 070 FR13, FR22: any point along the axis line at parameter `s` projects back to `s`. -/
theorem axialPlace?_lerp {start stop : Point} (h : start ≠ stop) (s : Rat) :
    axialPlace? start stop ⟨start.x + s * (stop.x - start.x), start.y + s * (stop.y - start.y)⟩ = some s := by
  have hlen : (stop.x - start.x) * (stop.x - start.x) + (stop.y - start.y) * (stop.y - start.y) ≠ 0 := by
    intro hz
    obtain ⟨hx, hy⟩ := sum_squares_eq_zero hz
    apply h
    cases start; cases stop
    simp only [Point.mk.injEq]
    constructor <;> grind
  unfold axialPlace?
  dsimp only
  rw [ite_eq_right hlen]
  congr 1
  grind

/-- spec 070 FR13, FR22: the axial start endpoint maps to parameter `0`. -/
theorem axialPlace?_start {start stop : Point} (h : start ≠ stop) :
    axialPlace? start stop start = some 0 := by
  have := axialPlace?_lerp h 0
  have hp : (⟨start.x + 0 * (stop.x - start.x), start.y + 0 * (stop.y - start.y)⟩ : Point) = start := by
    cases start; simp only [Point.mk.injEq]; constructor <;> grind
  rwa [hp] at this

/-- spec 070 FR13, FR22: the axial stop endpoint maps to parameter `1`. -/
theorem axialPlace?_stop {start stop : Point} (h : start ≠ stop) :
    axialPlace? start stop stop = some 1 := by
  have := axialPlace?_lerp h 1
  have hp : (⟨start.x + 1 * (stop.x - start.x), start.y + 1 * (stop.y - start.y)⟩ : Point) = stop := by
    cases start; cases stop; simp only [Point.mk.injEq]; constructor <;> grind
  rwa [hp] at this

/-- spec 070 FR13, FR22: offsetting perpendicular to the axis leaves `axialPlace?` unchanged. -/
theorem axialPlace?_perp_invariant (start stop p : Point) (k : Rat) :
    axialPlace? start stop ⟨p.x + k * (start.y - stop.y), p.y + k * (stop.x - start.x)⟩ =
      axialPlace? start stop p := by
  unfold axialPlace?
  dsimp only
  split
  · rfl
  · congr 1
    grind

/-- spec 070 FR13, FR22: an axial shading maps its start point to `domain.1`. -/
theorem axial_parameter_start {start stop : Point} (h : start ≠ stop) (domain : Range) (isExtended : Bool × Bool) :
    (axialPlace? start stop start).bind (parameter? domain isExtended) = some domain.1 := by
  rw [axialPlace?_start h]
  exact parameter?_zero domain isExtended

/-- spec 070 FR13, FR22: an axial shading maps its stop point to `domain.2`. -/
theorem axial_parameter_stop {start stop : Point} (h : start ≠ stop) (domain : Range) (isExtended : Bool × Bool) :
    (axialPlace? start stop stop).bind (parameter? domain isExtended) = some domain.2 := by
  rw [axialPlace?_stop h]
  exact parameter?_one domain isExtended

/-- spec 070 FR13, FR22: a degenerate axial shading produces no parameter. -/
theorem axial_parameter_degenerate (start p : Point) (domain : Range) (isExtended : Bool × Bool) :
    (axialPlace? start start p).bind (parameter? domain isExtended) = none := by
  simp [axialPlace?_degenerate]

/-- spec 070 FR13, FR22: any produced axial parameter lies within an ordered domain. -/
theorem axial_parameter_mem_domain {start stop p : Point} {domain : Range} {isExtended : Bool × Bool} {t : Rat}
    (hdom : domain.1 ≤ domain.2) (h : (axialPlace? start stop p).bind (parameter? domain isExtended) = some t) :
    domain.1 ≤ t ∧ t ≤ domain.2 := by
  cases hp : axialPlace? start stop p with
  | none => rw [hp] at h; cases h
  | some s =>
    rw [hp] at h
    exact parameter?_mem_domain hdom h

/-! ## Radial shadings (Type 3, ISO 32000-2 Clause 8.7.4.5.4) -/

/-- spec 070 FR13, FR22: a radial cone yields at most two candidate circle parameters. -/
theorem circlesThrough_length_le_two (start : Point) (r₀ : Rat) (stop : Point) (r₁ : Rat) (p : Point) :
    (circlesThrough start r₀ stop r₁ p).length ≤ 2 := by
  unfold circlesThrough
  dsimp only
  split
  · split
    · split <;> simp
    · simp
  · split
    · simp
    · split <;> simp

/-- spec 070 FR13, FR22: when two circle parameters are found, the larger root comes first. -/
theorem circlesThrough_sorted_desc {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat} {p : Point} {s₁ s₂ : Rat}
    (h : circlesThrough start r₀ stop r₁ p = [s₁, s₂]) : s₂ ≤ s₁ := by
  unfold circlesThrough at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h; grind
      · cases h; grind

/-- spec 070 FR13, FR22: in the linear degenerate case (`a = 0`, `b ≠ 0`), the returned root satisfies the circle equation. -/
theorem circlesThrough_linear_satisfies {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat} {p : Point} {s : Rat}
    (hlin : (stop.x - start.x) * (stop.x - start.x) + (stop.y - start.y) * (stop.y - start.y) - (r₁ - r₀) * (r₁ - r₀) = 0)
    (h : circlesThrough start r₀ stop r₁ p = [s]) :
    ((p.x - (start.x + s * (stop.x - start.x))) * (p.x - (start.x + s * (stop.x - start.x))) +
     (p.y - (start.y + s * (stop.y - start.y))) * (p.y - (start.y + s * (stop.y - start.y)))) =
      (r₀ + s * (r₁ - r₀)) * (r₀ + s * (r₁ - r₀)) := by
  unfold circlesThrough at h
  dsimp only at h
  rw [ite_eq_left hlin] at h
  split at h
  · rename_i hb
    split at h
    · rename_i hc
      cases h
      grind
    · cases h
  · rename_i hb
    cases h
    have h2b : 2 * ((p.x - start.x) * (stop.x - start.x) + (p.y - start.y) * (stop.y - start.y) + r₀ * (r₁ - r₀)) ≠ 0 := by grind
    have hlin_s :
        (p.x - start.x) * (p.x - start.x) + (p.y - start.y) * (p.y - start.y) - r₀ * r₀ =
          2 * ((p.x - start.x) * (stop.x - start.x) + (p.y - start.y) * (stop.y - start.y) + r₀ * (r₁ - r₀)) *
            (((p.x - start.x) * (p.x - start.x) + (p.y - start.y) * (p.y - start.y) - r₀ * r₀) /
              (2 * ((p.x - start.x) * (stop.x - start.x) + (p.y - start.y) * (stop.y - start.y) + r₀ * (r₁ - r₀)))) := by
      grind
    generalize
      ((p.x - start.x) * (p.x - start.x) + (p.y - start.y) * (p.y - start.y) - r₀ * r₀) /
        (2 * ((p.x - start.x) * (stop.x - start.x) + (p.y - start.y) * (stop.y - start.y) + r₀ * (r₁ - r₀))) = s at hlin_s ⊢
    grind

/-- spec 070 FR13, FR22: two zero-radius circles paint nothing. -/
theorem radialParameter?_both_zero (start stop : Point) (domain : Range) (isExtended : Bool × Bool) (p : Point) :
    radialParameter? start 0 stop 0 domain isExtended p = none := by
  simp [radialParameter?]

/-- Helper for `List.findSome?`: returns the first matching element with no earlier matching element. -/
private theorem findSome?_eq_some_exists {α β : Type} (f : α → Option β) (xs : List α) (b : β)
    (h : xs.findSome? f = some b) :
    ∃ x ∈ xs, f x = some b ∧ ∀ x' ∈ xs, f x' = none ∨ (∃ x_pre ∈ xs, x_pre = x) := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.findSome?_cons] at h
    cases ha : f a with
    | some y =>
      rw [ha] at h; cases h
      exact ⟨a, List.mem_cons_self .., ha, fun _ _ => Or.inr ⟨a, List.mem_cons_self .., rfl⟩⟩
    | none =>
      rw [ha] at h
      obtain ⟨x, hx, hfx, _⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx, fun _ _ => Or.inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩⟩

private theorem findSome?_eq_none_of_all {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = none) : xs.findSome? f = none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons, h a (List.mem_cons_self ..)]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- spec 070 FR13, FR22: a selected radial parameter comes from a candidate circle with non-negative radius and in-range domain value. -/
theorem radialParameter?_selects_valid {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat}
    {domain : Range} {isExtended : Bool × Bool} {p : Point} {t : Rat}
    (h : radialParameter? start r₀ stop r₁ domain isExtended p = some t) :
    ∃ s ∈ circlesThrough start r₀ stop r₁ p,
      0 ≤ r₀ + s * (r₁ - r₀) ∧ parameter? domain isExtended s = some t := by
  unfold radialParameter? at h
  split at h
  · cases h
  · obtain ⟨s, hs, hfs, _⟩ := findSome?_eq_some_exists _ _ _ h
    split at hfs
    · cases hfs
    · rename_i hnotneg
      exact ⟨s, hs, by grind, hfs⟩

/-- spec 070 FR13, FR22: larger-root priority — the chosen candidate `s` is at least as large as every other valid candidate. -/
theorem radialParameter?_selects_largest_valid {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat}
    {domain : Range} {isExtended : Bool × Bool} {p : Point} {t : Rat}
    (h : radialParameter? start r₀ stop r₁ domain isExtended p = some t) :
    ∃ s ∈ circlesThrough start r₀ stop r₁ p,
      0 ≤ r₀ + s * (r₁ - r₀) ∧
      parameter? domain isExtended s = some t ∧
      ∀ s' ∈ circlesThrough start r₀ stop r₁ p,
        0 ≤ r₀ + s' * (r₁ - r₀) → (parameter? domain isExtended s').isSome = true → s' ≤ s := by
  unfold radialParameter? at h
  split at h
  · cases h
  · cases hlist : circlesThrough start r₀ stop r₁ p with
    | nil => simp [hlist] at h
    | cons s₁ rest =>
      rw [hlist] at h
      cases rest with
      | nil =>
        simp only [List.findSome?_cons, List.findSome?_nil] at h
        cases hf₁ : (if r₀ + s₁ * (r₁ - r₀) < 0 then none else parameter? domain isExtended s₁) with
        | none => rw [hf₁] at h; cases h
        | some v =>
          rw [hf₁] at h; cases h
          split at hf₁
          · cases hf₁
          · rename_i hnn₁
            refine ⟨s₁, by simp, by grind, hf₁, ?_⟩
            intro s' hs' _ _
            simp at hs'
            subst hs'
            exact Rat.le_refl
      | cons s₂ rest₂ =>
        have hlen := circlesThrough_length_le_two start r₀ stop r₁ p
        rw [hlist] at hlen
        cases rest₂ with
        | cons _ _ => simp at hlen
        | nil =>
          have hdesc : s₂ ≤ s₁ := circlesThrough_sorted_desc hlist
          simp only [List.findSome?_cons, List.findSome?_nil] at h
          cases hf₁ : (if r₀ + s₁ * (r₁ - r₀) < 0 then none else parameter? domain isExtended s₁) with
          | some v =>
            rw [hf₁] at h; cases h
            split at hf₁
            · cases hf₁
            · rename_i hnn₁
              refine ⟨s₁, by simp, by grind, hf₁, ?_⟩
              intro s' hs' _ _
              simp at hs'
              rcases hs' with rfl | rfl
              · exact Rat.le_refl
              · exact hdesc
          | none =>
            rw [hf₁] at h
            cases hf₂ : (if r₀ + s₂ * (r₁ - r₀) < 0 then none else parameter? domain isExtended s₂) with
            | none => rw [hf₂] at h; cases h
            | some v =>
              rw [hf₂] at h; cases h
              split at hf₂
              · cases hf₂
              · rename_i hnn₂
                refine ⟨s₂, by simp, by grind, hf₂, ?_⟩
                intro s' hs' hnn' hsome'
                simp at hs'
                rcases hs' with rfl | rfl
                · have hnotlt : ¬ r₀ + s' * (r₁ - r₀) < 0 := by grind
                  rw [ite_eq_right hnotlt] at hf₁
                  rw [hf₁] at hsome'
                  cases hsome'
                · exact Rat.le_refl

/-- spec 070 FR13, FR22: negative-radius circles are always rejected. -/
theorem radialParameter?_neg_radius_all {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat}
    {domain : Range} {isExtended : Bool × Bool} {p : Point}
    (hall : ∀ s ∈ circlesThrough start r₀ stop r₁ p, r₀ + s * (r₁ - r₀) < 0) :
    radialParameter? start r₀ stop r₁ domain isExtended p = none := by
  unfold radialParameter?
  split
  · rfl
  · apply findSome?_eq_none_of_all
    intro s hs
    rw [ite_eq_left (hall s hs)]

/-- spec 070 FR13, FR22: without extension, parameters strictly outside `[0, 1]` are rejected. -/
theorem radialParameter?_not_extended_outside {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat}
    {domain : Range} {p : Point}
    (hall : ∀ s ∈ circlesThrough start r₀ stop r₁ p, s < 0 ∨ 1 < s) :
    radialParameter? start r₀ stop r₁ domain (false, false) p = none := by
  unfold radialParameter?
  split
  · rfl
  · apply findSome?_eq_none_of_all
    intro s hs
    split
    · rfl
    · rcases hall s hs with hlt | hgt
      · exact parameter?_of_neg_false hlt rfl
      · exact parameter?_of_gt_one_false hgt rfl

/-- spec 070 FR13, FR22: every produced radial parameter lies within an ordered domain. -/
theorem radialParameter?_mem_domain {start : Point} {r₀ : Rat} {stop : Point} {r₁ : Rat}
    {domain : Range} {isExtended : Bool × Bool} {p : Point} {t : Rat}
    (hdom : domain.1 ≤ domain.2) (h : radialParameter? start r₀ stop r₁ domain isExtended p = some t) :
    domain.1 ≤ t ∧ t ≤ domain.2 := by
  obtain ⟨_, _, _, ht⟩ := radialParameter?_selects_valid h
  exact parameter?_mem_domain hdom ht

/-! ## Triangle / barycentric shadings (Types 4 & 5, ISO 32000-2 Clause 8.7.4.5.5, 8.7.4.5.6) -/

/-- Signed double area of the triangle `(p, q, r)`. -/
def triCross (p q r : Point) : Rat :=
  (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- Barycentric partition-of-unity identity on signed areas. -/
theorem triCross_partition (a b c p : Point) :
    triCross p b c + triCross a p c + triCross a b p = triCross a b c := by
  simp only [triCross]
  grind

/-- spec 070 FR13, FR22: a degenerate (collinear) triangle yields `none`. -/
theorem inTriangle?_degenerate {a b c : Vertex} {p : Point}
    (h : triCross a.point b.point c.point = 0) :
    inTriangle? a b c p = none := by
  simp only [triCross] at h
  simp [inTriangle?, h]

private theorem zip3_map_100 (xs ys zs : List Rat) (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    (((xs.zip ys).zip zs).map fun ((x, y), z) => (1 : Rat) * x + 0 * y + 0 * z) = xs := by
  induction xs generalizing ys zs with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hyz
      | cons z zs =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
        refine ⟨by grind, ih ys zs (by simpa using hxy) (by simpa using hyz)⟩

private theorem zip3_map_010 (xs ys zs : List Rat) (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    (((xs.zip ys).zip zs).map fun ((x, y), z) => (0 : Rat) * x + 1 * y + 0 * z) = ys := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hyz
      | cons z zs =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
        refine ⟨by grind, ih ys zs (by simpa using hxy) (by simpa using hyz)⟩

private theorem zip3_map_001 (xs ys zs : List Rat) (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    (((xs.zip ys).zip zs).map fun ((x, y), z) => (0 : Rat) * x + 0 * y + 1 * z) = zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil =>
      cases zs with
      | nil => rfl
      | cons _ _ => simp at hyz
    | cons _ _ => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hyz
      | cons z zs =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
        refine ⟨by grind, ih ys zs (by simpa using hxy) (by simpa using hyz)⟩

/-- spec 070 FR13, FR22: vertex `a` maps to barycentric coordinates `(1, 0, 0)` and recovers `a.values`. -/
theorem inTriangle?_vertex_a {a b c : Vertex}
    (harea : triCross a.point b.point c.point ≠ 0)
    (hxy : a.values.length = b.values.length) (hyz : b.values.length = c.values.length) :
    inTriangle? a b c a.point = some a.values := by
  have harea' : (b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x) ≠ 0 := harea
  unfold inTriangle?
  dsimp only
  rw [ite_eq_right harea']
  have hα : ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) /
            ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) = 1 :=
    by grind
  have hβ : ((a.point.x - a.point.x) * (c.point.y - a.point.y) - (a.point.y - a.point.y) * (c.point.x - a.point.x)) /
            ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) = 0 :=
    by grind
  rw [hα, hβ]
  simp only [show (1 : Rat) - 1 - 0 = 0 by grind, show ¬ (1 : Rat) < 0 by grind, show ¬ (0 : Rat) < 0 by grind,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact congrArg some (zip3_map_100 a.values b.values c.values hxy hyz)

/-- spec 070 FR13, FR22: vertex `b` maps to barycentric coordinates `(0, 1, 0)` and recovers `b.values`. -/
theorem inTriangle?_vertex_b {a b c : Vertex}
    (harea : triCross a.point b.point c.point ≠ 0)
    (hxy : a.values.length = b.values.length) (hyz : b.values.length = c.values.length) :
    inTriangle? a b c b.point = some b.values := by
  have harea' : (b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x) ≠ 0 := harea
  unfold inTriangle?
  dsimp only
  rw [ite_eq_right harea']
  have hα : ((b.point.x - b.point.x) * (c.point.y - b.point.y) - (b.point.y - b.point.y) * (c.point.x - b.point.x)) /
            ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) = 0 :=
    by grind
  have hβ : ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) /
            ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) = 1 :=
    by grind
  rw [hα, hβ]
  simp only [show (1 : Rat) - 0 - 1 = 0 by grind, show ¬ (1 : Rat) < 0 by grind, show ¬ (0 : Rat) < 0 by grind,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact congrArg some (zip3_map_010 a.values b.values c.values hxy hyz)

/-- spec 070 FR13, FR22: vertex `c` maps to barycentric coordinates `(0, 0, 1)` and recovers `c.values`. -/
theorem inTriangle?_vertex_c {a b c : Vertex}
    (harea : triCross a.point b.point c.point ≠ 0)
    (hxy : a.values.length = b.values.length) (hyz : b.values.length = c.values.length) :
    inTriangle? a b c c.point = some c.values := by
  have harea' : (b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x) ≠ 0 := harea
  unfold inTriangle?
  dsimp only
  rw [ite_eq_right harea']
  have hα : ((b.point.x - c.point.x) * (c.point.y - c.point.y) - (b.point.y - c.point.y) * (c.point.x - c.point.x)) /
            ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) = 0 :=
    by grind
  have hβ : ((c.point.x - a.point.x) * (c.point.y - a.point.y) - (c.point.y - a.point.y) * (c.point.x - a.point.x)) /
            ((b.point.x - a.point.x) * (c.point.y - a.point.y) - (b.point.y - a.point.y) * (c.point.x - a.point.x)) = 0 :=
    by grind
  rw [hα, hβ]
  simp only [show (1 : Rat) - 0 - 0 = 1 by grind, show ¬ (1 : Rat) < 0 by grind, show ¬ (0 : Rat) < 0 by grind,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact congrArg some (zip3_map_001 a.values b.values c.values hxy hyz)

/-- spec 070 FR13, FR22: inside a triangle, barycentric weights are in `[0, 1]`, sum to `1`, and match signed-area ratios. -/
theorem inTriangle?_weights_valid {a b c : Vertex} {p : Point} {out : List Rat}
    (h : inTriangle? a b c p = some out) :
    let area := triCross a.point b.point c.point
    let α := triCross p b.point c.point / area
    let β := triCross a.point p c.point / area
    let γ := triCross a.point b.point p / area
    area ≠ 0 ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧ α + β + γ = 1 := by
  unfold inTriangle? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i harea
    split at h
    · cases h
    · rename_i hnonneg
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnonneg
      have hα : 0 ≤ triCross p b.point c.point / triCross a.point b.point c.point := by
        simp only [triCross]; grind
      have hβ : 0 ≤ triCross a.point p c.point / triCross a.point b.point c.point := by
        simp only [triCross]; grind
      have hγ_def : 1 - triCross p b.point c.point / triCross a.point b.point c.point -
          triCross a.point p c.point / triCross a.point b.point c.point =
          triCross a.point b.point p / triCross a.point b.point c.point := by
        have hpart := triCross_partition a.point b.point c.point p
        have hne : triCross a.point b.point c.point ≠ 0 := harea
        have hsum_num : triCross p b.point c.point + triCross a.point p c.point + triCross a.point b.point p =
            triCross a.point b.point c.point := hpart
        simp only [triCross] at hne hsum_num ⊢
        grind
      have hγ : 0 ≤ triCross a.point b.point p / triCross a.point b.point c.point := by
        rw [← hγ_def]
        simp only [triCross]; grind
      have hsum : triCross p b.point c.point / triCross a.point b.point c.point +
          triCross a.point p c.point / triCross a.point b.point c.point +
          triCross a.point b.point p / triCross a.point b.point c.point = 1 := by grind
      exact ⟨harea, hα, hβ, hγ, by grind, by grind, by grind, hsum⟩

/-- spec 070 FR13, FR22: interpolated triangle output length equals the minimum vertex color length. -/
theorem inTriangle?_length {a b c : Vertex} {p : Point} {out : List Rat}
    (h : inTriangle? a b c p = some out) :
    out.length = min (min a.values.length b.values.length) c.values.length := by
  unfold inTriangle? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp [List.length_zip]

/-- spec 070 FR13, FR22: every interpolated component inside a triangle stays within the min/max of the three corner values. -/
theorem inTriangle?_component_bounds {a b c : Vertex} {p : Point} {out : List Rat}
    (h : inTriangle? a b c p = some out)
    (i : Nat) (hi : i < out.length)
    (ha : i < a.values.length) (hb : i < b.values.length) (hc : i < c.values.length) :
    min (min a.values[i] b.values[i]) c.values[i] ≤ out[i] ∧
      out[i] ≤ max (max a.values[i] b.values[i]) c.values[i] := by
  have hw := inTriangle?_weights_valid h
  unfold inTriangle? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hnonneg
      cases h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnonneg
      simp only [List.getElem_map, List.getElem_zip]
      exact convex_triple_bounds (by grind) (by grind) (by grind) (by grind)

/-! ## Coons and tensor-product patches (Types 6 & 7, ISO 32000-2 Clause 8.7.4.5.7, 8.7.4.5.8) -/

/-- spec 070 FR13, FR22: cubic Bernstein basis polynomials form a partition of unity. -/
theorem bernstein_sum_one (t : Rat) :
    bernstein 0 t + bernstein 1 t + bernstein 2 t + bernstein 3 t = 1 := by
  simp only [bernstein]
  grind

/-- spec 070 FR13, FR22: cubic Bernstein basis polynomials are non-negative on `[0, 1]`. -/
theorem bernstein_nonneg (i : Fin 4) {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ bernstein i t := by
  have hs : 0 ≤ 1 - t := by grind
  match i with
  | ⟨0, _⟩ => exact rat_mul_nonneg (rat_mul_nonneg hs hs) hs
  | ⟨1, _⟩ => exact rat_mul_nonneg (rat_mul_nonneg (by grind) h0) (rat_mul_nonneg hs hs)
  | ⟨2, _⟩ => exact rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_mul_nonneg h0 h0)) hs
  | ⟨3, _⟩ => exact rat_mul_nonneg (rat_mul_nonneg h0 h0) h0

/-- spec 070 FR13, FR22: Bernstein basis values at `t = 0`. -/
theorem bernstein_zero :
    bernstein 0 0 = 1 ∧ bernstein 1 0 = 0 ∧ bernstein 2 0 = 0 ∧ bernstein 3 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [bernstein]; grind)

/-- spec 070 FR13, FR22: Bernstein basis values at `t = 1`. -/
theorem bernstein_one :
    bernstein 0 1 = 0 ∧ bernstein 1 1 = 0 ∧ bernstein 2 1 = 0 ∧ bernstein 3 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [bernstein]; grind)

/-- spec 070 FR13, FR22: tensor-product patch evaluates to corner `p 0 0` at `(0, 0)`. -/
theorem patch_at_00 (patch : Patch) : patch.at 0 0 = patch.point 0 0 := by
  cases h : patch.point 0 0
  simp only [Patch.at, List.foldl_cons, List.foldl_nil, bernstein_zero, h, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR13, FR22: tensor-product patch evaluates to corner `p 0 3` at `(0, 1)`. -/
theorem patch_at_01 (patch : Patch) : patch.at 0 1 = patch.point 0 3 := by
  cases h : patch.point 0 3
  simp only [Patch.at, List.foldl_cons, List.foldl_nil, bernstein_zero, bernstein_one, h, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR13, FR22: tensor-product patch evaluates to corner `p 3 0` at `(1, 0)`. -/
theorem patch_at_10 (patch : Patch) : patch.at 1 0 = patch.point 3 0 := by
  cases h : patch.point 3 0
  simp only [Patch.at, List.foldl_cons, List.foldl_nil, bernstein_zero, bernstein_one, h, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR13, FR22: tensor-product patch evaluates to corner `p 3 3` at `(1, 1)`. -/
theorem patch_at_11 (patch : Patch) : patch.at 1 1 = patch.point 3 3 := by
  cases h : patch.point 3 3
  simp only [Patch.at, List.foldl_cons, List.foldl_nil, bernstein_one, h, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR13, FR22: Coons patch matches the bottom boundary Bézier curve at `v = 0`. -/
theorem coons_v0 (p : Fin 4 → Fin 4 → Rat) (u : Rat) :
    coons p u 0 =
      p 0 0 * bernstein 0 u + p 1 0 * bernstein 1 u + p 2 0 * bernstein 2 u + p 3 0 * bernstein 3 u := by
  simp only [coons, bernstein]
  grind

/-- spec 070 FR13, FR22: Coons patch matches the top boundary Bézier curve at `v = 1`. -/
theorem coons_v1 (p : Fin 4 → Fin 4 → Rat) (u : Rat) :
    coons p u 1 =
      p 0 3 * bernstein 0 u + p 1 3 * bernstein 1 u + p 2 3 * bernstein 2 u + p 3 3 * bernstein 3 u := by
  simp only [coons, bernstein]
  grind

/-- spec 070 FR13, FR22: Coons patch matches the left boundary Bézier curve at `u = 0`. -/
theorem coons_u0 (p : Fin 4 → Fin 4 → Rat) (v : Rat) :
    coons p 0 v =
      p 0 0 * bernstein 0 v + p 0 1 * bernstein 1 v + p 0 2 * bernstein 2 v + p 0 3 * bernstein 3 v := by
  simp only [coons, bernstein]
  grind

/-- spec 070 FR13, FR22: Coons patch matches the right boundary Bézier curve at `u = 1`. -/
theorem coons_u1 (p : Fin 4 → Fin 4 → Rat) (v : Rat) :
    coons p 1 v =
      p 3 0 * bernstein 0 v + p 3 1 * bernstein 1 v + p 3 2 * bernstein 2 v + p 3 3 * bernstein 3 v := by
  simp only [coons, bernstein]
  grind

/-- spec 070 FR13, FR22: Coons patch corner values match `p 0 0`, `p 0 3`, `p 3 0`, `p 3 3`. -/
theorem coons_corners (p : Fin 4 → Fin 4 → Rat) :
    coons p 0 0 = p 0 0 ∧ coons p 0 1 = p 0 3 ∧ coons p 1 0 = p 3 0 ∧ coons p 1 1 = p 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coons_v0, bernstein_zero]; grind
  · simp [coons_v1, bernstein_zero]; grind
  · simp [coons_v0, bernstein_one]; grind
  · simp [coons_v1, bernstein_one]; grind

/-- spec 070 FR13: a patch of type 6 has only the points of its four sides in the file (8.7.4.5.7). With the four inner ones that 8.7.4.5.8
computes of them its surface is the one of 8.7.4.5.7 at every place: `S = S_C + S_D - S_B`. -/
theorem patch_of_sides_is_coons (patch : Patch) (inner : ∀ i ∈ ([1, 2] : List (Fin 4)), ∀ j ∈ ([1, 2] : List (Fin 4)),
      patch.point i j = innerPoint patch.point i j) (u v : Rat) :
    patch.at u v = ⟨coons (fun i j => (patch.point i j).x) u v, coons (fun i j => (patch.point i j).y) u v⟩ := by
  have a := inner 1 (by simp) 1 (by simp)
  have b := inner 1 (by simp) 2 (by simp)
  have c := inner 2 (by simp) 1 (by simp)
  have d := inner 2 (by simp) 2 (by simp)
  simp only [innerPoint] at a b c d
  simp only [Patch.at, List.foldl_cons, List.foldl_nil, a, b, c, d, coons, bernstein, Point.mk.injEq]
  constructor <;> simp <;> grind

/-- spec 070 FR13, FR22: `Patch.valuesAt` returns `[]` if `corners` does not have four entries. -/
theorem patch_valuesAt_non4 {patch : Patch} (h : patch.corners.length ≠ 4) (u v : Rat) :
    patch.valuesAt u v = [] := by
  unfold Patch.valuesAt
  cases hc : patch.corners with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil => rfl
      | cons c rest =>
        cases rest with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | nil => simp [hc] at h
          | cons _ _ => rfl

private theorem zip4_map_sel (c₀₀ c₀₃ c₃₃ c₃₀ : List Rat)
    (h01 : c₀₀.length = c₀₃.length) (h12 : c₀₃.length = c₃₃.length) (h23 : c₃₃.length = c₃₀.length)
    (f : Rat → Rat → Rat → Rat → Rat) (sel : Nat)
    (hsel : ∀ a b c d, f a b c d = match sel with | 0 => a | 1 => b | 2 => c | _ => d) :
    ((((c₀₀.zip c₀₃).zip c₃₃).zip c₃₀).map fun (((a, b), c), d) => f a b c d) =
      match sel with | 0 => c₀₀ | 1 => c₀₃ | 2 => c₃₃ | _ => c₃₀ := by
  induction c₀₀ generalizing c₀₃ c₃₃ c₃₀ with
  | nil =>
    cases c₀₃ with
    | nil =>
      cases c₃₃ with
      | nil =>
        cases c₃₀ with
        | nil => match sel with | 0 | 1 | 2 | _ + 3 => rfl
        | cons _ _ => simp at h23
      | cons _ _ => simp at h12
    | cons _ _ => simp at h01
  | cons a rest₀ ih =>
    cases c₀₃ with
    | nil => simp at h01
    | cons b rest₁ =>
      cases c₃₃ with
      | nil => simp at h12
      | cons c rest₂ =>
        cases c₃₀ with
        | nil => simp at h23
        | cons d rest₃ =>
          have h := ih rest₁ rest₂ rest₃ (by simpa using h01) (by simpa using h12) (by simpa using h23)
          simp only [List.zip_cons_cons, List.map_cons]
          rw [hsel a b c d, h]
          match sel with
          | 0 | 1 | 2 | _ + 3 => rfl

/-- spec 070 FR13, FR22: bilinear color interpolation recovers the four corner colors at `(u, v) ∈ {0, 1}²`. -/
theorem patch_valuesAt_corners {patch : Patch} {c₀₀ c₀₃ c₃₃ c₃₀ : List Rat}
    (hc : patch.corners = [c₀₀, c₀₃, c₃₃, c₃₀])
    (h01 : c₀₀.length = c₀₃.length) (h12 : c₀₃.length = c₃₃.length) (h23 : c₃₃.length = c₃₀.length) :
    patch.valuesAt 0 0 = c₀₀ ∧
    patch.valuesAt 0 1 = c₀₃ ∧
    patch.valuesAt 1 1 = c₃₃ ∧
    patch.valuesAt 1 0 = c₃₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Patch.valuesAt, hc]
    exact zip4_map_sel c₀₀ c₀₃ c₃₃ c₃₀ h01 h12 h23
      (fun a b c d => (1 - 0) * ((1 - 0) * a + 0 * b) + 0 * (0 * c + (1 - 0) * d)) 0
      fun a b c d => by grind
  · simp only [Patch.valuesAt, hc]
    exact zip4_map_sel c₀₀ c₀₃ c₃₃ c₃₀ h01 h12 h23
      (fun a b c d => (1 - 0) * ((1 - 1) * a + 1 * b) + 0 * (1 * c + (1 - 1) * d)) 1
      fun a b c d => by grind
  · simp only [Patch.valuesAt, hc]
    exact zip4_map_sel c₀₀ c₀₃ c₃₃ c₃₀ h01 h12 h23
      (fun a b c d => (1 - 1) * ((1 - 1) * a + 1 * b) + 1 * (1 * c + (1 - 1) * d)) 2
      fun a b c d => by grind
  · simp only [Patch.valuesAt, hc]
    exact zip4_map_sel c₀₀ c₀₃ c₃₃ c₃₀ h01 h12 h23
      (fun a b c d => (1 - 1) * ((1 - 0) * a + 0 * b) + 1 * (0 * c + (1 - 0) * d)) 3
      fun a b c d => by grind

/-- spec 070 FR13, FR22: bilinear color interpolation on `[0, 1]²` stays within the min/max of the four corner components. -/
theorem patch_valuesAt_component_bounds {patch : Patch} {c₀₀ c₀₃ c₃₃ c₃₀ : List Rat}
    {u v : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hc : patch.corners = [c₀₀, c₀₃, c₃₃, c₃₀])
    (i : Nat) (hi : i < (patch.valuesAt u v).length)
    (h0 : i < c₀₀.length) (h1 : i < c₀₃.length) (h2 : i < c₃₃.length) (h3 : i < c₃₀.length) :
    min (min c₀₀[i] c₀₃[i]) (min c₃₃[i] c₃₀[i]) ≤ (patch.valuesAt u v)[i] ∧
      (patch.valuesAt u v)[i] ≤ max (max c₀₀[i] c₀₃[i]) (max c₃₃[i] c₃₀[i]) := by
  have hb₁ := convex_pair_bounds (t := v) (a := c₀₀[i]) (b := c₀₃[i]) hv0 hv1
  have hb₂ := convex_pair_bounds (t := v) (a := c₃₀[i]) (b := c₃₃[i]) hv0 hv1
  have hb := convex_pair_bounds (t := u)
    (a := (1 - v) * c₀₀[i] + v * c₀₃[i])
    (b := v * c₃₃[i] + (1 - v) * c₃₀[i]) hu0 hu1
  have heq : (patch.valuesAt u v)[i] =
      (1 - u) * ((1 - v) * c₀₀[i] + v * c₀₃[i]) + u * (v * c₃₃[i] + (1 - v) * c₃₀[i]) := by
    simp [Patch.valuesAt, hc, List.getElem_map, List.getElem_zip]
  rw [heq]
  constructor <;> grind

/-- spec 070 FR13, FR22: the Coons inner control point formula reproduces the exact interior point of any bilinear grid. -/
theorem innerPoint_bilinear (p : Fin 4 → Fin 4 → Point) (x₀ x₁ y₀ y₁ : Rat)
    (hb : ∀ i j : Fin 4, p i j = ⟨x₀ + (i.val : Rat) / 3 * (x₁ - x₀), y₀ + (j.val : Rat) / 3 * (y₁ - y₀)⟩)
    (i j : Fin 4) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
    innerPoint p i j = p i j := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [innerPoint, hb, Point.mk.injEq] <;>
    constructor <;> grind

/-! ## `colorAt?` and bounding box (`BBox`) clipping (ISO 32000-2 Clause 8.7.4, Table 77) -/

/-- spec 070 FR13, FR22: any point outside `BBox` returns `none` regardless of shading shape. -/
theorem colorAt?_outside_box {shading : Shading} {r : Rectangle} {p : Point}
    (hbox : shading.box = some r) (hout : r.has p = false) :
    shading.colorAt? p = .ok none := by
  simp [colorAt?, hbox, hout]

/-- spec 070 FR13, FR22: a degenerate axial shading paints nothing at any point. -/
theorem colorAt?_axial_degenerate {shading : Shading} {start p : Point} {domain : Range} {isExtended : Bool × Bool}
    (hshape : shading.shape = .axial start start domain isExtended) :
    shading.colorAt? p = .ok none := by
  unfold colorAt?
  split
  · rfl
  · simp [hshape, axialPlace?_degenerate]

/-- spec 070 FR13, FR22: a radial shading with both radii zero paints nothing at any point. -/
theorem colorAt?_radial_both_zero {shading : Shading} {start stop p : Point} {domain : Range} {isExtended : Bool × Bool}
    (hshape : shading.shape = .radial start 0 stop 0 domain isExtended) :
    shading.colorAt? p = .ok none := by
  unfold colorAt?
  split
  · rfl
  · simp [hshape, radialParameter?_both_zero]

/-- spec 070 FR13, FR22: an empty triangle mesh paints nothing at any point. -/
theorem colorAt?_triangles_nil {shading : Shading} {p : Point}
    (hshape : shading.shape = .triangles []) :
    shading.colorAt? p = .ok none := by
  unfold colorAt?
  split
  · rfl
  · simp [hshape]

/-- spec 070 FR13, FR22: an empty patch mesh paints nothing at any point. -/
theorem colorAt?_patches_nil {shading : Shading} {p : Point}
    (hshape : shading.shape = .patches []) :
    shading.colorAt? p = .ok none := by
  unfold colorAt?
  split
  · rfl
  · simp [hshape]

/-- spec 070 FR13, FR22: a Type 1 function shading with a singular matrix paints nothing. -/
theorem colorAt?_function_singular {shading : Shading} {x y : Range} {matrix : Transform} {p : Point}
    (hshape : shading.shape = .function x y matrix) (hsing : Matrix.inverse? matrix = none) :
    shading.colorAt? p = .ok none := by
  unfold colorAt?
  split
  · rfl
  · simp [hshape, hsing]

/-- spec 070 FR13, FR22: a Type 1 function shading leaves points outside its transformed domain unpainted. -/
theorem colorAt?_function_outside_domain {shading : Shading} {x y : Range} {matrix inv : Transform} {p : Point}
    (hshape : shading.shape = .function x y matrix) (hinv : Matrix.inverse? matrix = some inv)
    (hout : ¬ (x.1 ≤ (inv.apply p).x ∧ (inv.apply p).x ≤ x.2 ∧ y.1 ≤ (inv.apply p).y ∧ (inv.apply p).y ≤ y.2)) :
    shading.colorAt? p = .ok none := by
  unfold colorAt?
  split
  · rfl
  · simp only [hshape, hinv, Option.map_some]
    have hcond : (decide (x.1 ≤ (inv.apply p).x) && decide ((inv.apply p).x ≤ x.2) &&
                  decide (y.1 ≤ (inv.apply p).y) && decide ((inv.apply p).y ≤ y.2)) = false := by
      cases h1 : decide (x.1 ≤ (inv.apply p).x) <;>
      cases h2 : decide ((inv.apply p).x ≤ x.2) <;>
      cases h3 : decide (y.1 ≤ (inv.apply p).y) <;>
      cases h4 : decide ((inv.apply p).y ≤ y.2) <;>
      simp_all
    simp [hcond]

end Shading

end Pdf
