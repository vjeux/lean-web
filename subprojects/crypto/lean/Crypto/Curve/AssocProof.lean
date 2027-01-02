import Crypto.Curve.Point

/-!
# Associativity of the elliptic curve group law

Elementary proof of `Crypto.Point.add_assoc` for short Weierstrass curves `y² = x³ + ax + b`
over a prime field `Field c.p` with `p % 4 = 3` and `4a³ + 27b² ≠ 0`.

After eliminating identity, inverse, equal-end (`P = R`), and collinear (`P + Q = -R` /
`Q + R = -P`) cases, the remaining affine cases compare the two monic quadratics
`Q₁(x) = (f(x) + p₁(x) p₂(x)) / (x - x_S)` and `Q₂(x) = (f(x) + p₃(x) p₄(x)) / (x - x_T)`
associated with the two pairs of chord/tangent lines.
-/

namespace Crypto.Point

section Helpers

variable {c : Curve}

private theorem two_ne_zero : (2 : Field c.p) ≠ 0 := by
  intro h
  have hv := congrArg Field.val h
  have hp : c.p % 4 = 3 := c.three_mod_four
  have h2 : (2 : Field c.p).val = 2 % c.p := rfl
  rw [h2, Field.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem neg_eq_self_iff (y : Field c.p) : y = -y ↔ y = 0 := by
  constructor
  · intro h
    have : (2 : Field c.p) * y = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with h2 | hy
    · exact absurd h2 two_ne_zero
    · exact hy
  · intro h; rw [h]; grind

private theorem eq_or_neg_of_sq_eq {y1 y2 : Field c.p} (h : y1 * y1 = y2 * y2) :
    y1 = y2 ∨ y1 = -y2 := by
  have : (y1 - y2) * (y1 + y2) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero this with h1 | h2
  · left; grind
  · right; grind

private theorem not_double_root
    (smooth : 4 * c.a * c.a * c.a + 27 * c.b * c.b ≠ 0)
    {x : Field c.p}
    (h0 : x * x * x + c.a * x + c.b = 0)
    (h1 : 3 * x * x + c.a = 0) : False := by
  apply smooth
  grind

/-! ## Basic properties of `add` and `neg` -/

/-- [SEC 1: 2.2.1/29] -/
theorem zero_add (P : Point c) : .infinity + P = P := rfl

theorem add_zero (P : Point c) : P + .infinity = P := by
  cases P <;> rfl

theorem neg_neg (P : Point c) : -(-P) = P := by
  cases P with
  | infinity => rfl
  | affine x y h =>
    show Point.affine x (- -y) _ = Point.affine x y h
    congr 1; grind

private theorem add_affine_eq {x1 y1 x2 y2 : Field c.p}
    (h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b)
    (h2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b) :
    add (.affine x1 y1 h1) (.affine x2 y2 h2) =
      if hx : x1 = x2 then
        if hy : y1 = -y2 then .infinity
        else
          let l := (3 * x1 * x1 + c.a) / (2 * y1)
          let x3 := l * l - 2 * x1
          .affine x3 (l * (x1 - x3) - y1) (double_on_curve h1 (hx ▸ h2) hy)
      else
        let l := (y2 - y1) / (x2 - x1)
        let x3 := l * l - x1 - x2
        .affine x3 (l * (x1 - x3) - y1) (add_on_curve h1 h2 hx) := rfl

private theorem affine_eq {x1 y1 x2 y2 : Field c.p}
    {h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b}
    {h2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b}
    (hx : x1 = x2) (hy : y1 = y2) :
    (Point.affine x1 y1 h1 : Point c) = Point.affine x2 y2 h2 := by
  subst hx; subst hy; rfl

/-- spec 063 FR5: the order in which two points are added makes no difference. [SEC 1: 2.2.1/30] -/
theorem add_comm (P Q : Point c) : P + Q = Q + P := by
  cases P with
  | infinity => exact (add_zero Q).symm
  | affine x1 y1 h1 =>
    cases Q with
    | infinity => exact add_zero _
    | affine x2 y2 h2 =>
      change add (.affine x1 y1 h1) (.affine x2 y2 h2) = add (.affine x2 y2 h2) (.affine x1 y1 h1)
      rw [add_affine_eq, add_affine_eq]
      by_cases hx : x1 = x2
      · subst hx
        rw [dite_eq_left rfl, dite_eq_left rfl]
        by_cases hy : y1 = -y2
        · have hy' : y2 = -y1 := by grind
          rw [dite_eq_left hy, dite_eq_left hy']
        · have hy' : y2 ≠ -y1 := fun h => hy (by grind)
          have heq : y1 = y2 := by
            rcases eq_or_neg_of_sq_eq (h1.trans h2.symm) with h | h
            · exact h
            · exact absurd h hy
          rw [dite_eq_right hy, dite_eq_right hy']
          apply affine_eq <;> (subst heq; rfl)
      · have hx' : x2 ≠ x1 := fun h => hx h.symm
        rw [dite_eq_right hx, dite_eq_right hx']
        have hd1 : x2 - x1 ≠ 0 := fun h => hx (by grind)
        have hd2 : x1 - x2 ≠ 0 := fun h => hx (by grind)
        have hl : (y2 - y1) / (x2 - x1) = (y1 - y2) / (x1 - x2) := by
          have hsub1 : y1 - y2 = -(y2 - y1) := by grind
          have hsub2 : x1 - x2 = -(x2 - x1) := by grind
          rw [hsub1, hsub2]
          have : (x2 - x1) * ((y2 - y1) / (x2 - x1) - (-(y2 - y1)) / (-(x2 - x1))) = 0 := by
            have hnd : -(x2 - x1) ≠ 0 := fun h => hd1 (by grind)
            grind
          rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
          · exact absurd hz hd1
          · grind
        apply affine_eq
        · change (y2 - y1) / (x2 - x1) * ((y2 - y1) / (x2 - x1)) - x1 - x2 =
            (y1 - y2) / (x1 - x2) * ((y1 - y2) / (x1 - x2)) - x2 - x1
          rw [hl]; grind
        · change (y2 - y1) / (x2 - x1) * (x1 - ((y2 - y1) / (x2 - x1) * ((y2 - y1) / (x2 - x1)) - x1 - x2)) - y1 =
            (y1 - y2) / (x1 - x2) * (x2 - ((y1 - y2) / (x1 - x2) * ((y1 - y2) / (x1 - x2)) - x2 - x1)) - y2
          rw [hl]
          let m := (y1 - y2) / (x1 - x2)
          have hm : m * (x1 - x2) = y1 - y2 := by
            show ((y1 - y2) / (x1 - x2)) * (x1 - x2) = y1 - y2
            grind
          grind

/-- spec 063 FR5: a point and its negative give the point at infinity. [GB/T 32918.1: Part 1, 3.2.3.1/4; SEC 1: 2.2.1/29] -/
theorem add_neg_self (P : Point c) : P + (-P) = .infinity := by
  cases P with
  | infinity => rfl
  | affine x y h =>
    change add (.affine x y h) (.affine x (-y) _) = .infinity
    rw [add_affine_eq, dite_eq_left rfl, dite_eq_left (by grind)]

theorem neg_add_self (P : Point c) : (-P) + P = .infinity := by
  rw [add_comm, add_neg_self]

theorem neg_add (P Q : Point c) : -(P + Q) = (-P) + (-Q) := by
  cases P with
  | infinity => rfl
  | affine x1 y1 h1 =>
    cases Q with
    | infinity => rfl
    | affine x2 y2 h2 =>
      change neg (add (.affine x1 y1 h1) (.affine x2 y2 h2)) =
        add (.affine x1 (-y1) _) (.affine x2 (-y2) _)
      rw [add_affine_eq, add_affine_eq]
      by_cases hx : x1 = x2
      · subst hx
        rw [dite_eq_left rfl, dite_eq_left rfl]
        by_cases hy : y1 = -y2
        · have hy' : -y1 = -(-y2) := by grind
          rw [dite_eq_left hy, dite_eq_left hy']
          rfl
        · have hy' : -y1 ≠ -(-y2) := fun h => hy (by grind)
          rw [dite_eq_right hy, dite_eq_right hy']
          change Point.affine _ _ _ = Point.affine _ _ _
          have hy1 : 2 * y1 ≠ 0 := fun h => by
            have heq : y1 = y2 := by
              rcases eq_or_neg_of_sq_eq (h1.trans h2.symm) with h' | h'
              · exact h'
              · exact absurd h' hy
            exact hy (by grind)
          have hl : (3 * x1 * x1 + c.a) / (2 * (-y1)) = -((3 * x1 * x1 + c.a) / (2 * y1)) := by
            have h2yn : 2 * (-y1) = -(2 * y1) := by grind
            have hneg_div : ∀ a b : Field c.p, a / (-b) = -(a / b) := by
              intro a b
              by_cases hb : b = 0
              · subst hb; grind
              · have hnb : -b ≠ 0 := fun h => hb (by grind)
                have : (-b) * (a / (-b) + a / b) = 0 := by grind
                rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
                · exact absurd hz hnb
                · grind
            rw [h2yn, hneg_div]
          apply affine_eq
          · simp only [hl]; grind
          · simp only [hl]; grind
      · rw [dite_eq_right hx, dite_eq_right hx]
        change Point.affine _ _ _ = Point.affine _ _ _
        have hd : x2 - x1 ≠ 0 := fun h => hx (by grind)
        have hl : (-y2 - -y1) / (x2 - x1) = -((y2 - y1) / (x2 - x1)) := by grind
        apply affine_eq
        · simp only [hl]; grind
        · simp only [hl]; grind

/-! ## Line specification for affine addition -/

private structure LineSpec (c : Curve) (x1 y1 x2 y2 xs ys l d : Field c.p) : Prop where
  on1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b
  on2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b
  p1 : l * x1 + d = y1
  p2 : l * x2 + d = y2
  ps : l * xs + d = -ys
  sum_x : x1 + x2 + xs = l * l
  factor : ∀ x, x * x * x + c.a * x + c.b - (l * x + d) * (l * x + d) =
    (x - x1) * (x - x2) * (x - xs)
  deriv : x1 = x2 → 3 * x1 * x1 + c.a = 2 * y1 * l

private theorem LineSpec.ons {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) :
    ys * ys = xs * xs * xs + c.a * xs + c.b := by
  have hf := h.factor xs
  have hp := h.ps
  grind

private theorem LineSpec.vieta_x {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) :
    c.a - 2 * l * d = x1 * x2 + x2 * xs + xs * x1 := by
  have f1 := h.factor 1
  have fn1 := h.factor (-1)
  have h2 : (2 : Field c.p) ≠ 0 := two_ne_zero
  have : 2 * (c.a - 2 * l * d) = 2 * (x1 * x2 + x2 * xs + xs * x1) := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero (show (2 : Field c.p) *
      ((c.a - 2 * l * d) - (x1 * x2 + x2 * xs + xs * x1)) = 0 by grind) with hz | hz
  · exact absurd hz h2
  · grind

private theorem LineSpec.deriv_diff_s {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) :
    3 * xs * xs + c.a - 2 * (-ys) * l = (xs - x1) * (xs - x2) := by
  have hv := h.vieta_x
  have hs := h.sum_x
  have hp := h.ps
  grind

private theorem LineSpec.deriv_at_eq {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) (hx : x1 = xs) :
    3 * x1 * x1 + c.a = 2 * y1 * l := by
  have hv := h.vieta_x
  have hs := h.sum_x
  have hp := h.p1
  grind

private theorem LineSpec.deriv_at_eq2 {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) (hx : x2 = xs) :
    3 * x2 * x2 + c.a = 2 * y2 * l := by
  have hv := h.vieta_x
  have hs := h.sum_x
  have hp := h.p2
  grind

private theorem LineSpec.deriv_at_eqs {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) (hx : xs = x1) :
    3 * xs * xs + c.a = 2 * (-ys) * l := by
  have := h.deriv_diff_s
  grind

private theorem LineSpec.deriv_at_eqs2 {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) (hx : xs = x2) :
    3 * xs * xs + c.a = 2 * (-ys) * l := by
  have := h.deriv_diff_s
  grind

private theorem LineSpec.det_add_eq {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d)
    {xs' ys' : Field c.p}
    {h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b}
    {h2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b}
    {hs' : ys' * ys' = xs' * xs' * xs' + c.a * xs' + c.b}
    (hne : add (.affine x1 y1 h1) (.affine x2 y2 h2) = .affine xs' ys' hs') :
    xs' = xs ∧ ys' = ys := by
  rw [add_affine_eq] at hne
  by_cases hx : x1 = x2
  · subst hx
    rw [dite_eq_left rfl] at hne
    by_cases hy : y1 = -y2
    · rw [dite_eq_left hy] at hne; cases hne
    · rw [dite_eq_right hy] at hne
      have heq : y1 = y2 := by
        rcases eq_or_neg_of_sq_eq (h1.trans h2.symm) with h' | h'
        · exact h'
        · exact absurd h' hy
      have h2y : 2 * y1 ≠ 0 := fun h0 => hy (by grind)
      have hl : l = (3 * x1 * x1 + c.a) / (2 * y1) := by
        have hd := h.deriv rfl
        grind
      have hxs : l * l - 2 * x1 = xs := by have := h.sum_x; grind
      have hys : l * (x1 - xs) - y1 = ys := by have := h.p1; have := h.ps; grind
      injection hne with ex ey
      constructor <;> grind
  · simp only [hx, dite_false] at hne
    have hdx : x2 - x1 ≠ 0 := fun h0 => hx (by grind)
    have hl : l = (y2 - y1) / (x2 - x1) := by
      have hp1 := h.p1; have hp2 := h.p2; grind
    have hxs : l * l - x1 - x2 = xs := by have := h.sum_x; grind
    have hys : l * (x1 - xs) - y1 = ys := by have := h.p1; have := h.ps; grind
    injection hne with ex ey
    constructor <;> grind

private theorem add_gives_lineSpec {x1 y1 x2 y2 xs ys : Field c.p}
    {h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b}
    {h2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b}
    {hs : ys * ys = xs * xs * xs + c.a * xs + c.b}
    (hadd : Point.affine x1 y1 h1 + Point.affine x2 y2 h2 = Point.affine xs ys hs) :
    ∃ l d, LineSpec c x1 y1 x2 y2 xs ys l d := by
  change add (.affine x1 y1 h1) (.affine x2 y2 h2) = .affine xs ys hs at hadd
  rw [add_affine_eq] at hadd
  by_cases hx : x1 = x2
  · subst hx
    rw [dite_eq_left rfl] at hadd
    by_cases hy : y1 = -y2
    · rw [dite_eq_left hy] at hadd; cases hadd
    · rw [dite_eq_right hy] at hadd
      injection hadd with ex ey
      subst ex; subst ey
      have heq : y1 = y2 := by
        rcases eq_or_neg_of_sq_eq (h1.trans h2.symm) with h' | h'
        · exact h'
        · exact absurd h' hy
      have h2y : 2 * y1 ≠ 0 := fun h0 => hy (by grind)
      let l := (3 * x1 * x1 + c.a) / (2 * y1)
      let d := y1 - l * x1
      refine ⟨l, d, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · grind
      · grind
      · grind
      · grind
      · intro x
        have hd : 3 * x1 * x1 + c.a = 2 * y1 * l := by grind
        have hvieta : c.a - 2 * l * d =
            x1 * x1 + x1 * (l * l - 2 * x1) + (l * l - 2 * x1) * x1 := by grind
        have hconst : c.b - d * d = -(x1 * x1 * (l * l - 2 * x1)) := by grind
        grind
      · intro _; grind
  · simp only [hx, dite_false] at hadd
    injection hadd with ex ey
    subst ex; subst ey
    have hdx : x2 - x1 ≠ 0 := fun h0 => hx (by grind)
    let l := (y2 - y1) / (x2 - x1)
    let d := y1 - l * x1
    refine ⟨l, d, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind
    · grind
    · grind
    · grind
    · intro x
      have hp1 : l * x1 + d = y1 := by grind
      have hp2 : l * x2 + d = y2 := by grind
      have hvieta : c.a - 2 * l * d =
          x1 * x2 + x2 * (l * l - x1 - x2) + (l * l - x1 - x2) * x1 := by
        have : (x1 - x2) *
            (c.a - 2 * l * d - (x1 * x2 + x2 * (l * l - x1 - x2) + (l * l - x1 - x2) * x1)) = 0 := by
          grind
        rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
        · exact absurd (by grind) hdx
        · grind
      have hconst : c.b - d * d = -(x1 * x2 * (l * l - x1 - x2)) := by grind
      grind
    · intro heq; exact absurd heq hx

private theorem LineSpec.swap12 {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) :
    LineSpec c x2 y2 x1 y1 xs ys l d where
  on1 := h.on2
  on2 := h.on1
  p1 := h.p2
  p2 := h.p1
  ps := h.ps
  sum_x := by have := h.sum_x; grind
  factor x := by have := h.factor x; grind
  deriv hx := by
    have := h.deriv hx.symm
    have hpy : y1 = y2 := by
      have hp1 := h.p1; have hp2 := h.p2; grind
    grind

private theorem LineSpec.flip_23 {x1 y1 x2 y2 xs ys l d : Field c.p}
    (h : LineSpec c x1 y1 x2 y2 xs ys l d) :
    LineSpec c x2 y2 xs (-ys) x1 (-y1) l d where
  on1 := h.on2
  on2 := by have := h.ons; grind
  p1 := h.p2
  p2 := h.ps
  ps := by have := h.p1; grind
  sum_x := by have := h.sum_x; grind
  factor x := by have := h.factor x; grind
  deriv hx := h.deriv_at_eq2 hx

/-! ## Cancellation and collinearity symmetry -/

private theorem add_eq_infinity_iff {P Q : Point c} : P + Q = .infinity ↔ P = -Q := by
  constructor
  · intro h
    cases P with
    | infinity =>
      cases Q with
      | infinity => rfl
      | affine _ _ _ => cases h
    | affine x1 y1 h1 =>
      cases Q with
      | infinity => cases h
      | affine x2 y2 h2 =>
        change add (.affine x1 y1 h1) (.affine x2 y2 h2) = .infinity at h
        rw [add_affine_eq] at h
        by_cases hx : x1 = x2
        · simp only [hx, dite_true] at h
          by_cases hy : y1 = -y2
          · exact affine_eq hx hy
          · simp [hy] at h
        · simp [hx] at h
  · intro h; subst h; exact neg_add_self Q

private theorem add_neg_cancel_left
    (smooth : 4 * c.a * c.a * c.a + 27 * c.b * c.b ≠ 0)
    (P R : Point c) : P + ((-P) + R) = R := by
  cases P with
  | infinity => rfl
  | affine x1 y1 h1 =>
    cases R with
    | infinity =>
      change Point.affine x1 y1 h1 + (-(Point.affine x1 y1 h1) + .infinity) = .infinity
      rw [add_zero, add_neg_self]
    | affine x3 y3 h3 =>
      have hn1 : (-y1) * (-y1) = x1 * x1 * x1 + c.a * x1 + c.b := by grind
      have hneg : -(Point.affine x1 y1 h1 : Point c) = Point.affine x1 (-y1) hn1 := rfl
      rw [hneg]
      cases hadd : Point.affine x1 (-y1) hn1 + Point.affine x3 y3 h3 with
      | infinity =>
        have heq : Point.affine x1 (-y1) hn1 = -(Point.affine x3 y3 h3) :=
          add_eq_infinity_iff.mp hadd
        injection heq with hx hy
        have hPR : Point.affine x1 y1 h1 = Point.affine x3 y3 h3 := affine_eq hx (by grind)
        rw [add_zero, hPR]
      | affine xs ys hs =>
        obtain ⟨l, d, hL⟩ := add_gives_lineSpec hadd
        have hL' : LineSpec c x1 y1 xs ys x3 y3 (-l) (-d) :=
          { on1 := h1
            on2 := hs
            p1 := by have := hL.p1; grind
            p2 := by have := hL.ps; grind
            ps := by have := hL.p2; grind
            sum_x := by have := hL.sum_x; grind
            factor := fun x => by have := hL.factor x; grind
            deriv := fun hx => by
              have := hL.deriv_at_eq hx
              grind }
        change add (.affine x1 y1 h1) (.affine xs ys hs) = .affine x3 y3 h3
        cases hout : add (.affine x1 y1 h1) (.affine xs ys hs) with
        | infinity =>
          have heq : Point.affine x1 y1 h1 = -(Point.affine xs ys hs) :=
            add_eq_infinity_iff.mp hout
          injection heq with hx hy
          have hd := hL.deriv_at_eq hx
          have hps := hL.ps
          have hy1_zero : y1 = 0 := by
            have : y1 = -y1 := by
              calc y1 = -(l * x1 + d) := by have := hL.p1; grind
                _ = -(l * xs + d) := by rw [hx]
                _ = ys := by rw [hL.ps]; grind
                _ = -y1 := by grind
            exact (neg_eq_self_iff y1).mp this
          have h30 : x1 * x1 * x1 + c.a * x1 + c.b = 0 := by rw [← h1, hy1_zero]; grind
          have h31 : 3 * x1 * x1 + c.a = 0 := by rw [hd, hy1_zero]; grind
          exact absurd (not_double_root smooth h30 h31) id
        | affine xr yr hr =>
          obtain ⟨ex, ey⟩ := hL'.det_add_eq hout
          exact affine_eq ex ey

private theorem add_eq_neg_symm
    (smooth : 4 * c.a * c.a * c.a + 27 * c.b * c.b ≠ 0)
    {P Q R : Point c} (h : P + Q = -R) : Q + R = -P := by
  cases P with
  | infinity =>
    have hQ : Q = -R := by simpa [zero_add] using h
    subst hQ; exact neg_add_self R
  | affine x1 y1 h1 =>
    cases Q with
    | infinity =>
      have hP : Point.affine x1 y1 h1 = -R := by simpa [add_zero] using h
      have hR : R = -(Point.affine x1 y1 h1) := by
        have := congrArg Neg.neg hP
        simpa [neg_neg] using this.symm
      rw [zero_add, hR]
    | affine x2 y2 h2 =>
      cases R with
      | infinity =>
        have : Point.affine x1 y1 h1 + Point.affine x2 y2 h2 = .infinity := h
        have heq := add_eq_infinity_iff.mp this
        have hQ : Point.affine x2 y2 h2 = -(Point.affine x1 y1 h1) := by
          have := congrArg Neg.neg heq
          simpa [neg_neg] using this.symm
        rw [add_zero, hQ]
      | affine x3 y3 h3 =>
        have hn3 : (-y3) * (-y3) = x3 * x3 * x3 + c.a * x3 + c.b := by grind
        obtain ⟨l, d, hL⟩ := add_gives_lineSpec (hs := hn3) h
        have hL' : LineSpec c x2 y2 x3 y3 x1 (-y1) l d := by
          have := hL.flip_23
          have hny : - -y3 = y3 := by grind
          rw [hny] at this
          exact this
        change add (.affine x2 y2 h2) (.affine x3 y3 h3) = .affine x1 (-y1) _
        cases hout : add (.affine x2 y2 h2) (.affine x3 y3 h3) with
        | infinity =>
          have heq : Point.affine x2 y2 h2 = -(Point.affine x3 y3 h3) :=
            add_eq_infinity_iff.mp hout
          injection heq with hx hy
          have hps := hL.ps
          have hp2 := hL.p2
          have hy2_zero : y2 = 0 := by
            have : y2 = -y2 := by grind
            exact (neg_eq_self_iff y2).mp this
          have hd := hL.deriv_at_eq2 hx
          have h30 : x2 * x2 * x2 + c.a * x2 + c.b = 0 := by grind
          have h31 : 3 * x2 * x2 + c.a = 0 := by grind
          exact absurd (not_double_root smooth h30 h31) id
        | affine xr yr hr =>
          obtain ⟨ex, ey⟩ := hL'.det_add_eq hout
          exact affine_eq ex ey

private theorem add_eq_left_imp_inf
    (smooth : 4 * c.a * c.a * c.a + 27 * c.b * c.b ≠ 0)
    {P Q : Point c} (h : P + Q = P) : Q = .infinity := by
  have h1 := congrArg (fun p => (-P) + p) h
  have hc := add_neg_cancel_left smooth (-P) Q
  rw [neg_neg] at hc
  simpa [hc, neg_add_self] using h1

/-! ## Quadratic comparison for pairs of consecutive lines -/

private theorem pair_factor
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2) :
    let q1 := xs + l1 * l2
    let q0 := c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2)
    ∀ x, (x - xs) * (x * x + q1 * x + q0) =
      x * x * x + c.a * x + c.b + (l1 * x + d1) * (l2 * x + d2) := by
  intro q1 q0 x
  have hc : xs * q0 + c.b + d1 * d2 = 0 := by
    have hons := h1.ons
    have hp1 := h1.ps
    have hp2 := h2.p1
    have hxs : xs * xs * xs + c.a * xs + c.b + (l1 * xs + d1) * (l2 * xs + d2) = 0 := by grind
    grind
  grind

private theorem pair_eval_p1
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 x y : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (hp : l1 * x + d1 = y)
    (hon : y * y = x * x * x + c.a * x + c.b)
    (hderiv : x = xs → 3 * x * x + c.a = 2 * y * l1) :
    let q1 := xs + l1 * l2
    let q0 := c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2)
    x * x + q1 * x + q0 = (l1 + l2) * y := by
  intro q1 q0
  by_cases hx : x = xs
  · subst hx
    have hps := h1.ps
    have h2p := h2.p1
    have hd := hderiv rfl
    grind
  · have hpf := pair_factor h1 h2 x
    have hdx : x - xs ≠ 0 := fun hz => hx (by grind)
    have hp1s := h1.ps; have hp2s := h2.p1
    have hsum : (l1 * x + d1) + (l2 * x + d2) = (l1 + l2) * (x - xs) := by grind
    have hmul' : (x - xs) * (x * x + q1 * x + q0) = (l1 + l2) * y * (x - xs) := by
      calc (x - xs) * (x * x + q1 * x + q0)
          = x * x * x + c.a * x + c.b + (l1 * x + d1) * (l2 * x + d2) := hpf
        _ = (l1 * x + d1) * ((l1 * x + d1) + (l2 * x + d2)) := by rw [← hon, ← hp]; grind
        _ = (l1 + l2) * y * (x - xs) := by rw [hsum, hp]; grind
    have : (x - xs) * (x * x + q1 * x + q0 - (l1 + l2) * y) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
    · exact absurd (by grind) hdx
    · grind

private theorem pair_eval_p2
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 x y : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (hp : l2 * x + d2 = y)
    (hon : y * y = x * x * x + c.a * x + c.b)
    (hderiv : x = xs → 3 * x * x + c.a = 2 * y * l2) :
    let q1 := xs + l1 * l2
    let q0 := c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2)
    x * x + q1 * x + q0 = (l1 + l2) * y := by
  intro q1 q0
  by_cases hx : x = xs
  · subst hx
    have hps := h1.ps
    have h2p := h2.p1
    have hd := hderiv rfl
    grind
  · have hpf := pair_factor h1 h2 x
    have hdx : x - xs ≠ 0 := fun hz => hx (by grind)
    have hp1s := h1.ps; have hp2s := h2.p1
    have hsum : (l1 * x + d1) + (l2 * x + d2) = (l1 + l2) * (x - xs) := by grind
    have hmul' : (x - xs) * (x * x + q1 * x + q0) = (l1 + l2) * y * (x - xs) := by
      calc (x - xs) * (x * x + q1 * x + q0)
          = x * x * x + c.a * x + c.b + (l1 * x + d1) * (l2 * x + d2) := hpf
        _ = (l2 * x + d2) * ((l1 * x + d1) + (l2 * x + d2)) := by rw [← hon, ← hp]; grind
        _ = (l1 + l2) * y * (x - xs) := by rw [hsum, hp]; grind
    have : (x - xs) * (x * x + q1 * x + q0 - (l1 + l2) * y) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
    · exact absurd (by grind) hdx
    · grind

private theorem pair_sum_x
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2) :
    x1 + x2 + x3 + xu = (l1 + l2) * (l1 + l2) - 2 * (xs + l1 * l2) := by
  have s1 := h1.sum_x
  have s2 := h2.sum_x
  grind

private theorem pair_deriv_eq_left
    {x1 y1 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    (h1 : LineSpec c x1 y1 x1 y1 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (hy1 : y1 ≠ 0) (hx1s : x1 ≠ xs)
    (heq : x1 * x1 + (xs + l1 * l2) * x1 + (c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2)) =
      (l1 + l2) * y1) :
    2 * x1 + (xs + l1 * l2) = (l1 + l2) * l1 := by
  let q1 := xs + l1 * l2
  let q0 := c.a + l1 * d2 + l2 * d1 + xs * q1
  have hpf := pair_factor h1 h2
  have hd1 : 3 * x1 * x1 + c.a = 2 * y1 * l1 := h1.deriv rfl
  have hcoeff : (x1 * x1 + q1 * x1 + q0) + (x1 - xs) * (2 * x1 + q1) =
      3 * x1 * x1 + c.a + l1 * (l2 * x1 + d2) + l2 * (l1 * x1 + d1) := by
    have f1 := hpf (x1 + 1); have fm1 := hpf (x1 - 1); have f0 := hpf x1
    have h2 := two_ne_zero (c := c)
    rcases Lean.Grind.Field.of_mul_eq_zero (show (2 : Field c.p) *
        (((x1 * x1 + q1 * x1 + q0) + (x1 - xs) * (2 * x1 + q1)) -
         (3 * x1 * x1 + c.a + l1 * (l2 * x1 + d2) + l2 * (l1 * x1 + d1))) = 0 by grind)
      with hz | hz
    · exact absurd hz h2
    · grind
  have hprod : (x1 - xs) * (x1 * x1 + q1 * x1 + q0) = y1 * (y1 + (l2 * x1 + d2)) := by
    have f0 := hpf x1; have hp1 := h1.p1; have ho1 := h1.on1; grind
  have hdx : x1 - xs ≠ 0 := fun h => hx1s (by grind)
  have h1' : (x1 - xs) * (2 * x1 + q1) = l1 * (y1 + (l2 * x1 + d2)) := by
    have hp1 := h1.p1; grind
  have h2' : y1 * (x1 - xs) * (2 * x1 + q1) = l1 * (x1 - xs) * ((l1 + l2) * y1) := by
    calc y1 * (x1 - xs) * (2 * x1 + q1)
        = y1 * ((x1 - xs) * (2 * x1 + q1)) := by grind
      _ = y1 * (l1 * (y1 + (l2 * x1 + d2))) := by rw [h1']
      _ = l1 * (y1 * (y1 + (l2 * x1 + d2))) := by grind
      _ = l1 * ((x1 - xs) * (x1 * x1 + q1 * x1 + q0)) := by rw [hprod]
      _ = l1 * (x1 - xs) * ((l1 + l2) * y1) := by rw [heq]; grind
  have : y1 * (x1 - xs) * ((2 * x1 + q1) - (l1 + l2) * l1) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero this with h12 | h0
  · rcases Lean.Grind.Field.of_mul_eq_zero h12 with hy | hx
    · exact absurd hy hy1
    · exact absurd (by grind) hdx
  · grind

private theorem pair_deriv_eq_right
    {x1 y1 x3 y3 xt yt xv yv l3 d3 l4 d4 l1 : Field c.p}
    (h3 : LineSpec c x1 y1 x3 y3 xt yt l3 d3)
    (h4 : LineSpec c x1 y1 xt yt xv yv l4 d4)
    (hd1 : 3 * x1 * x1 + c.a = 2 * y1 * l1)
    (hy1 : y1 ≠ 0) (hxt1 : xt ≠ x1)
    (heq : x1 * x1 + (xt + l3 * l4) * x1 + (c.a + l3 * d4 + l4 * d3 + xt * (xt + l3 * l4)) =
      (l3 + l4) * y1) :
    2 * x1 + (xt + l3 * l4) = (l3 + l4) * l1 := by
  let q1 := xt + l3 * l4
  let q0 := c.a + l3 * d4 + l4 * d3 + xt * q1
  have hpf := pair_factor h3 h4.swap12
  have hcoeff : (x1 * x1 + q1 * x1 + q0) + (x1 - xt) * (2 * x1 + q1) =
      3 * x1 * x1 + c.a + l3 * (l4 * x1 + d4) + l4 * (l3 * x1 + d3) := by
    have f1 := hpf (x1 + 1); have fm1 := hpf (x1 - 1); have f0 := hpf x1
    have h2 := two_ne_zero (c := c)
    rcases Lean.Grind.Field.of_mul_eq_zero (show (2 : Field c.p) *
        (((x1 * x1 + q1 * x1 + q0) + (x1 - xt) * (2 * x1 + q1)) -
         (3 * x1 * x1 + c.a + l3 * (l4 * x1 + d4) + l4 * (l3 * x1 + d3))) = 0 by grind)
      with hz | hz
    · exact absurd hz h2
    · grind
  have hprod : (x1 - xt) * (x1 * x1 + q1 * x1 + q0) = 2 * y1 * y1 := by
    have f0 := hpf x1
    have hp3 := h3.p1; have hp4 := h4.p1; have ho1 := h3.on1
    calc (x1 - xt) * (x1 * x1 + q1 * x1 + q0)
        = x1 * x1 * x1 + c.a * x1 + c.b + (l3 * x1 + d3) * (l4 * x1 + d4) := f0
      _ = y1 * y1 + y1 * y1 := by rw [← ho1, hp3, hp4]
      _ = 2 * y1 * y1 := by grind
  have hdx : x1 - xt ≠ 0 := fun h => hxt1 (by grind)
  have h1' : (x1 - xt) * (2 * x1 + q1) = 2 * y1 * l1 := by
    have hp3 := h3.p1; have hp4 := h4.p1; grind
  have h2' : y1 * (x1 - xt) * (2 * x1 + q1) = y1 * ((x1 - xt) * ((l3 + l4) * l1)) := by
    calc y1 * (x1 - xt) * (2 * x1 + q1)
        = y1 * ((x1 - xt) * (2 * x1 + q1)) := by grind
      _ = y1 * (2 * y1 * l1) := by rw [h1']
      _ = l1 * (2 * y1 * y1) := by grind
      _ = l1 * ((x1 - xt) * (x1 * x1 + q1 * x1 + q0)) := by rw [hprod]
      _ = l1 * ((x1 - xt) * ((l3 + l4) * y1)) := by rw [heq]
      _ = y1 * ((x1 - xt) * ((l3 + l4) * l1)) := by grind
  have : y1 * (x1 - xt) * ((2 * x1 + q1) - (l3 + l4) * l1) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero this with h12 | h0
  · rcases Lean.Grind.Field.of_mul_eq_zero h12 with hy | hx
    · exact absurd hy hy1
    · exact absurd (by grind) hdx
  · grind

private theorem pair_slope_sum_ne_zero_of_ne
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3) (hxs3 : xs ≠ x3) :
    l1 + l2 ≠ 0 := by
  intro hz
  have hd : d1 + d2 = 0 := by have p1 := h1.ps; have p2 := h2.p1; grind
  have hp3 : l1 * x3 + d1 = -y3 := by have p2 := h2.p2; grind
  have hf := h1.factor x3
  have hzero : (x3 - x1) * (x3 - x2) * (x3 - xs) = 0 := by have h3 := h2.on2; grind
  rcases Lean.Grind.Field.of_mul_eq_zero hzero with h12 | h3s
  · rcases Lean.Grind.Field.of_mul_eq_zero h12 with h1' | h2'
    · exact hx13 (by grind)
    · exact hx23 (by grind)
  · exact hxs3 (by grind)

private theorem pair_slope_sum_ne_zero_of_eq_R
    {x1 y1 x2 y2 x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 x3 y3 l1 d1)
    (h2 : LineSpec c x3 y3 x3 y3 xu yu l2 d2)
    (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3) :
    l1 + l2 ≠ 0 := by
  intro hz
  have hd1 := h1.deriv_diff_s
  have hd2 := h2.deriv rfl
  have hzero : (x3 - x1) * (x3 - x2) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero hzero with h1' | h2'
  · exact hx13 (by grind)
  · exact hx23 (by grind)

private theorem pair_conclude_y
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    {x1' y1' x2' y2' xt yt xv yv l3 d3 l4 d4 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (_h3 : LineSpec c x1' y1' x2' y2' xt yt l3 d3)
    (_h4 : LineSpec c x1 y1 xt yt xv yv l4 d4)
    (hsum_eq : x1' + x2' + x1 = x1 + x2 + x3)
    (hne : l1 + l2 ≠ 0)
    (hl : l1 + l2 = l3 + l4)
    (hq1 : xs + l1 * l2 = xt + l3 * l4)
    (hq0 : c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2) =
      c.a + l3 * d4 + l4 * d3 + xt * (xt + l3 * l4))
    (hs2 : x1' + x2' + x1 + xv = (l3 + l4) * (l3 + l4) - 2 * (xt + l3 * l4))
    (hev : xv * xv + (xt + l3 * l4) * xv + (c.a + l3 * d4 + l4 * d3 + xt * (xt + l3 * l4)) =
      (l3 + l4) * (-yv)) :
    xu = xv ∧ yu = yv := by
  have hs1 := pair_sum_x h1 h2
  have hx : xu = xv := by
    have hl' : (l1 + l2) * (l1 + l2) = (l3 + l4) * (l3 + l4) := by rw [hl]
    calc xu = (x1 + x2 + x3 + xu) - (x1 + x2 + x3) := by grind
      _ = ((l1 + l2) * (l1 + l2) - 2 * (xs + l1 * l2)) - (x1 + x2 + x3) := by rw [hs1]
      _ = (l3 + l4) * (l3 + l4) - 2 * (xt + l3 * l4) - (x1' + x2' + x1) := by rw [hl', hq1, hsum_eq]
      _ = (x1' + x2' + x1 + xv) - (x1' + x2' + x1) := by rw [← hs2]
      _ = xv := by grind
  refine ⟨hx, ?_⟩
  have heu : xu * xu + (xs + l1 * l2) * xu + (c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2)) =
      (l1 + l2) * (-yu) :=
    pair_eval_p2 h1 h2 h2.ps (by have := h2.ons; grind) h2.deriv_at_eqs
  have heq_y : (l1 + l2) * (-yu) = (l1 + l2) * (-yv) := by
    calc (l1 + l2) * (-yu)
        = xu * xu + (xs + l1 * l2) * xu + (c.a + l1 * d2 + l2 * d1 + xs * (xs + l1 * l2)) := heu.symm
      _ = xv * xv + (xt + l3 * l4) * xv + (c.a + l3 * d4 + l4 * d3 + xt * (xt + l3 * l4)) := by
          rw [hq0, hq1, hx]
      _ = (l3 + l4) * (-yv) := hev
      _ = (l1 + l2) * (-yv) := by rw [← hl]
  have : (l1 + l2) * (yu - yv) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
  · exact absurd hz hne
  · grind

/-! ## The four quadratic comparison cases -/

/-- Double case `P = Q`, `x₁ ≠ x₃`, `x_S ≠ x₃`, `x_T ≠ x₁`. -/
private theorem double_case_eq
    {x1 y1 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    {xt yt xv yv l3 d3 l4 d4 : Field c.p}
    (h1 : LineSpec c x1 y1 x1 y1 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (h3 : LineSpec c x1 y1 x3 y3 xt yt l3 d3)
    (h4 : LineSpec c x1 y1 xt yt xv yv l4 d4)
    (hy1 : y1 ≠ 0) (hx13 : x1 ≠ x3) (hxs3 : xs ≠ x3) (hxt1 : xt ≠ x1) :
    xu = xv ∧ yu = yv := by
  let q1L := xs + l1 * l2
  let q0L := c.a + l1 * d2 + l2 * d1 + xs * q1L
  let q1R := xt + l3 * l4
  let q0R := c.a + l3 * d4 + l4 * d3 + xt * q1R
  have hx1s_or : x1 ≠ xs ∨ x1 = xs := by
    by_cases h : x1 = xs
    · right; exact h
    · left; exact h
  have eL1 : x1 * x1 + q1L * x1 + q0L = (l1 + l2) * y1 :=
    pair_eval_p1 h1 h2 h1.p1 h1.on1 (fun _ => h1.deriv rfl)
  have eL3 : x3 * x3 + q1L * x3 + q0L = (l1 + l2) * y3 :=
    pair_eval_p2 h1 h2 h2.p2 h2.on2 (fun h => absurd h.symm hxs3)
  have eR1 : x1 * x1 + q1R * x1 + q0R = (l3 + l4) * y1 :=
    pair_eval_p1 h3 h4.swap12 h3.p1 h3.on1 (fun h => absurd h hxt1.symm)
  have eR3 : x3 * x3 + q1R * x3 + q0R = (l3 + l4) * y3 :=
    pair_eval_p1 h3 h4.swap12 h3.p2 h3.on2 h3.deriv_at_eq2
  have dL : 2 * x1 + q1L = (l1 + l2) * l1 := by
    rcases hx1s_or with hx1s | hx1s
    · exact pair_deriv_eq_left h1 h2 hy1 hx1s eL1
    · -- Order-3 flex point: x1 = xs, so sum_x gives 3*x1 = l1^2, hence 2*x1 + q1L = (l1 + l2)*l1!
      have hs := h1.sum_x
      grind
  have dR : 2 * x1 + q1R = (l3 + l4) * l1 := pair_deriv_eq_right h3 h4 (h1.deriv rfl) hy1 hxt1 eR1
  have hnot_on : y3 - (l1 * x3 + d1) ≠ 0 := by
    intro h0
    have hf := h1.factor x3
    have hz : (x3 - x1) * (x3 - x1) * (x3 - xs) = 0 := by have ho3 := h2.on2; grind
    rcases Lean.Grind.Field.of_mul_eq_zero hz with h11 | h3s
    · rcases Lean.Grind.Field.of_mul_eq_zero h11 with hx | hx <;> exact hx13 (by grind)
    · exact hxs3 (by grind)
  have hl : l1 + l2 = l3 + l4 := by
    have hp1 := h1.p1
    have : ((l1 + l2) - (l3 + l4)) * (y3 - (l1 * x3 + d1)) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
    · grind
    · exact absurd hz hnot_on
  have hq1 : q1L = q1R := by grind
  have hq0 : q0L = q0R := by grind
  have hs2 : x1 + x3 + x1 + xv = (l3 + l4) * (l3 + l4) - 2 * q1R := by
    have s3 := h3.sum_x; have s4 := h4.sum_x; grind
  have hev : xv * xv + q1R * xv + q0R = (l3 + l4) * (-yv) :=
    pair_eval_p2 h3 h4.swap12 h4.ps (by have := h4.ons; grind) h4.swap12.deriv_at_eqs
  have hne := pair_slope_sum_ne_zero_of_ne h1 h2 hx13 hx13 hxs3
  exact pair_conclude_y h1 h2 h3 h4 (by grind) hne hl hq1 hq0 hs2 hev

/-- Double case when `P + P = R`: `x₁ ≠ x₃`, `y₁ ≠ 0`, `y₃ ≠ 0`, `x_T ≠ x₁`. -/
private theorem double_eq_R_case
    {x1 y1 x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    {xt yt xv yv l3 d3 l4 d4 : Field c.p}
    (h1 : LineSpec c x1 y1 x1 y1 x3 y3 l1 d1)
    (h2 : LineSpec c x3 y3 x3 y3 xu yu l2 d2)
    (h3 : LineSpec c x1 y1 x3 y3 xt yt l3 d3)
    (h4 : LineSpec c x1 y1 xt yt xv yv l4 d4)
    (hy1 : y1 ≠ 0) (hy3 : y3 ≠ 0) (hx13 : x1 ≠ x3) (hxt1 : xt ≠ x1) :
    xu = xv ∧ yu = yv := by
  let q1L := x3 + l1 * l2
  let q0L := c.a + l1 * d2 + l2 * d1 + x3 * q1L
  let q1R := xt + l3 * l4
  let q0R := c.a + l3 * d4 + l4 * d3 + xt * q1R
  have eL1 : x1 * x1 + q1L * x1 + q0L = (l1 + l2) * y1 :=
    pair_eval_p1 h1 h2 h1.p1 h1.on1 (fun h => absurd h hx13)
  have eL3 : x3 * x3 + q1L * x3 + q0L = (l1 + l2) * y3 :=
    pair_eval_p2 h1 h2 h2.p1 h2.on1 (fun _ => h2.deriv rfl)
  have eR1 : x1 * x1 + q1R * x1 + q0R = (l3 + l4) * y1 :=
    pair_eval_p1 h3 h4.swap12 h3.p1 h3.on1 (fun h => absurd h hxt1.symm)
  have eR3 : x3 * x3 + q1R * x3 + q0R = (l3 + l4) * y3 :=
    pair_eval_p1 h3 h4.swap12 h3.p2 h3.on2 h3.deriv_at_eq2
  have dL : 2 * x1 + q1L = (l1 + l2) * l1 := pair_deriv_eq_left h1 h2 hy1 hx13 eL1
  have dR : 2 * x1 + q1R = (l3 + l4) * l1 := pair_deriv_eq_right h3 h4 (h1.deriv rfl) hy1 hxt1 eR1
  have hnot_on : y3 - (l1 * x3 + d1) ≠ 0 := by
    have hps := h1.ps
    intro h0
    rcases Lean.Grind.Field.of_mul_eq_zero (show (2 : Field c.p) * y3 = 0 by grind) with h2' | hy
    · exact two_ne_zero h2'
    · exact hy3 hy
  have hl : l1 + l2 = l3 + l4 := by
    have hp1 := h1.p1
    have : ((l1 + l2) - (l3 + l4)) * (y3 - (l1 * x3 + d1)) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
    · grind
    · exact absurd hz hnot_on
  have hq1 : q1L = q1R := by grind
  have hq0 : q0L = q0R := by grind
  have hs2 : x1 + x3 + x1 + xv = (l3 + l4) * (l3 + l4) - 2 * q1R := by
    have s3 := h3.sum_x; have s4 := h4.sum_x; grind
  have hev : xv * xv + q1R * xv + q0R = (l3 + l4) * (-yv) :=
    pair_eval_p2 h3 h4.swap12 h4.ps (by have := h4.ons; grind) h4.swap12.deriv_at_eqs
  have hne := pair_slope_sum_ne_zero_of_eq_R h1 h2 hx13 hx13
  exact pair_conclude_y h1 h2 h3 h4 (by grind) hne hl hq1 hq0 hs2 hev

/-- Generic distinct case: `x₁, x₂, x₃` pairwise distinct, `x_S ≠ x₃`, `x_T ≠ x₁`. -/
private theorem distinct_case_eq
    {x1 y1 x2 y2 xs ys x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    {xt yt xv yv l3 d3 l4 d4 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 xs ys l1 d1)
    (h2 : LineSpec c xs ys x3 y3 xu yu l2 d2)
    (h3 : LineSpec c x2 y2 x3 y3 xt yt l3 d3)
    (h4 : LineSpec c x1 y1 xt yt xv yv l4 d4)
    (hx12 : x1 ≠ x2) (hx23 : x2 ≠ x3) (hx13 : x1 ≠ x3)
    (hxs3 : xs ≠ x3) (hxt1 : xt ≠ x1) :
    xu = xv ∧ yu = yv := by
  let q1L := xs + l1 * l2
  let q0L := c.a + l1 * d2 + l2 * d1 + xs * q1L
  let q1R := xt + l3 * l4
  let q0R := c.a + l3 * d4 + l4 * d3 + xt * q1R
  have eL1 : x1 * x1 + q1L * x1 + q0L = (l1 + l2) * y1 :=
    pair_eval_p1 h1 h2 h1.p1 h1.on1 h1.deriv_at_eq
  have eL2 : x2 * x2 + q1L * x2 + q0L = (l1 + l2) * y2 :=
    pair_eval_p1 h1 h2 h1.p2 h1.on2 h1.deriv_at_eq2
  have eL3 : x3 * x3 + q1L * x3 + q0L = (l1 + l2) * y3 :=
    pair_eval_p2 h1 h2 h2.p2 h2.on2 (fun h => absurd h.symm hxs3)
  have eR1 : x1 * x1 + q1R * x1 + q0R = (l3 + l4) * y1 :=
    pair_eval_p2 h3 h4.swap12 h4.p1 h4.on1 (fun h => absurd h hxt1.symm)
  have eR2 : x2 * x2 + q1R * x2 + q0R = (l3 + l4) * y2 :=
    pair_eval_p1 h3 h4.swap12 h3.p1 h3.on1 h3.deriv_at_eq
  have eR3 : x3 * x3 + q1R * x3 + q0R = (l3 + l4) * y3 :=
    pair_eval_p1 h3 h4.swap12 h3.p2 h3.on2 h3.deriv_at_eq2
  have hnot_on : y3 - (l1 * x3 + d1) ≠ 0 := by
    intro h0
    have hf := h1.factor x3
    have hz : (x3 - x1) * (x3 - x2) * (x3 - xs) = 0 := by have ho3 := h2.on2; grind
    rcases Lean.Grind.Field.of_mul_eq_zero hz with h12 | h3s
    · rcases Lean.Grind.Field.of_mul_eq_zero h12 with hx | hx
      · exact hx13 (by grind)
      · exact hx23 (by grind)
    · exact hxs3 (by grind)
  have hl : l1 + l2 = l3 + l4 := by
    have hp1 := h1.p1; have hp2 := h1.p2
    have hslope : (y2 - y1) = l1 * (x2 - x1) := by grind
    have hd1 : (l1 + l2 - (l3 + l4)) * (y2 - y1) = (q1L - q1R) * (x2 - x1) := by
      have : (q1L - q1R) * (x2 - x1) =
          ((x2 * x2 + q1L * x2 + q0L) - (x2 * x2 + q1R * x2 + q0R)) -
          ((x1 * x1 + q1L * x1 + q0L) - (x1 * x1 + q1R * x1 + q0R)) -
          (x2 * x2 - x1 * x1 - (x2 * x2 - x1 * x1)) := by grind
      rw [eL2, eR2, eL1, eR1] at this
      grind
    have hd2 : (l1 + l2 - (l3 + l4)) * (y3 - y1) = (q1L - q1R) * (x3 - x1) := by
      have : (q1L - q1R) * (x3 - x1) =
          ((x3 * x3 + q1L * x3 + q0L) - (x3 * x3 + q1R * x3 + q0R)) -
          ((x1 * x1 + q1L * x1 + q0L) - (x1 * x1 + q1R * x1 + q0R)) := by grind
      rw [eL3, eR3, eL1, eR1] at this
      grind
    have : ((l1 + l2) - (l3 + l4)) * (y3 - (l1 * x3 + d1)) * (x2 - x1) = 0 := by
      have hdiff : y3 - (l1 * x3 + d1) = (y3 - y1) - l1 * (x3 - x1) := by rw [← hp1]; grind
      calc ((l1 + l2) - (l3 + l4)) * (y3 - (l1 * x3 + d1)) * (x2 - x1)
          = (l1 + l2 - (l3 + l4)) * (y3 - y1) * (x2 - x1) -
            (l1 + l2 - (l3 + l4)) * (l1 * (x2 - x1)) * (x3 - x1) := by rw [hdiff]; grind
        _ = (q1L - q1R) * (x3 - x1) * (x2 - x1) -
            (l1 + l2 - (l3 + l4)) * (y2 - y1) * (x3 - x1) := by rw [hd2, hslope]
        _ = (q1L - q1R) * (x3 - x1) * (x2 - x1) -
            (q1L - q1R) * (x2 - x1) * (x3 - x1) := by rw [hd1]
        _ = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with h12 | hdx
    · rcases Lean.Grind.Field.of_mul_eq_zero h12 with hz | hz
      · grind
      · exact absurd hz hnot_on
    · exact absurd (by grind) hx12
  have hq1 : q1L = q1R := by
    have : (q1L - q1R) * (x2 - x1) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
    · grind
    · exact absurd (by grind) hx12
  have hq0 : q0L = q0R := by grind
  have hs2 : x2 + x3 + x1 + xv = (l3 + l4) * (l3 + l4) - 2 * q1R := by
    have s3 := h3.sum_x; have s4 := h4.sum_x; grind
  have hev : xv * xv + q1R * xv + q0R = (l3 + l4) * (-yv) :=
    pair_eval_p2 h3 h4.swap12 h4.ps (by have := h4.ons; grind) h4.swap12.deriv_at_eqs
  have hne := pair_slope_sum_ne_zero_of_ne h1 h2 hx13 hx23 hxs3
  exact pair_conclude_y h1 h2 h3 h4 (by grind) hne hl hq1 hq0 hs2 hev

/-- Distinct case when `P + Q = R`: `x₁, x₂, x₃` pairwise distinct, `y₃ ≠ 0`. Works even if `x_T = x₁`. -/
private theorem distinct_eq_R_case
    {x1 y1 x2 y2 x3 y3 xu yu l1 d1 l2 d2 : Field c.p}
    {xt yt xv yv l3 d3 l4 d4 : Field c.p}
    (h1 : LineSpec c x1 y1 x2 y2 x3 y3 l1 d1)
    (h2 : LineSpec c x3 y3 x3 y3 xu yu l2 d2)
    (h3 : LineSpec c x2 y2 x3 y3 xt yt l3 d3)
    (h4 : LineSpec c x1 y1 xt yt xv yv l4 d4)
    (hx12 : x1 ≠ x2) (hx23 : x2 ≠ x3) (hx13 : x1 ≠ x3) (hy3 : y3 ≠ 0) :
    xu = xv ∧ yu = yv := by
  let q1L := x3 + l1 * l2
  let q0L := c.a + l1 * d2 + l2 * d1 + x3 * q1L
  let q1R := xt + l3 * l4
  let q0R := c.a + l3 * d4 + l4 * d3 + xt * q1R
  have eL1 : x1 * x1 + q1L * x1 + q0L = (l1 + l2) * y1 :=
    pair_eval_p1 h1 h2 h1.p1 h1.on1 (fun h => absurd h hx13)
  have eL2 : x2 * x2 + q1L * x2 + q0L = (l1 + l2) * y2 :=
    pair_eval_p1 h1 h2 h1.p2 h1.on2 (fun h => absurd h hx23)
  have eL3 : x3 * x3 + q1L * x3 + q0L = (l1 + l2) * y3 :=
    pair_eval_p2 h1 h2 h2.p1 h2.on1 (fun _ => h2.deriv rfl)
  have eR1 : x1 * x1 + q1R * x1 + q0R = (l3 + l4) * y1 :=
    pair_eval_p2 h3 h4.swap12 h4.p1 h4.on1 (fun hx => h4.deriv hx)
  have eR2 : x2 * x2 + q1R * x2 + q0R = (l3 + l4) * y2 :=
    pair_eval_p1 h3 h4.swap12 h3.p1 h3.on1 h3.deriv_at_eq
  have eR3 : x3 * x3 + q1R * x3 + q0R = (l3 + l4) * y3 :=
    pair_eval_p1 h3 h4.swap12 h3.p2 h3.on2 h3.deriv_at_eq2
  have hnot_on : y3 - (l1 * x3 + d1) ≠ 0 := by
    have hps := h1.ps
    intro h0
    rcases Lean.Grind.Field.of_mul_eq_zero (show (2 : Field c.p) * y3 = 0 by grind) with h2' | hy
    · exact two_ne_zero h2'
    · exact hy3 hy
  have hl : l1 + l2 = l3 + l4 := by
    have hp1 := h1.p1; have hp2 := h1.p2
    have hslope : (y2 - y1) = l1 * (x2 - x1) := by grind
    have hd1 : (l1 + l2 - (l3 + l4)) * (y2 - y1) = (q1L - q1R) * (x2 - x1) := by
      have : (q1L - q1R) * (x2 - x1) =
          ((x2 * x2 + q1L * x2 + q0L) - (x2 * x2 + q1R * x2 + q0R)) -
          ((x1 * x1 + q1L * x1 + q0L) - (x1 * x1 + q1R * x1 + q0R)) := by grind
      rw [eL2, eR2, eL1, eR1] at this
      grind
    have hd2 : (l1 + l2 - (l3 + l4)) * (y3 - y1) = (q1L - q1R) * (x3 - x1) := by
      have : (q1L - q1R) * (x3 - x1) =
          ((x3 * x3 + q1L * x3 + q0L) - (x3 * x3 + q1R * x3 + q0R)) -
          ((x1 * x1 + q1L * x1 + q0L) - (x1 * x1 + q1R * x1 + q0R)) := by grind
      rw [eL3, eR3, eL1, eR1] at this
      grind
    have : ((l1 + l2) - (l3 + l4)) * (y3 - (l1 * x3 + d1)) * (x2 - x1) = 0 := by
      have hdiff : y3 - (l1 * x3 + d1) = (y3 - y1) - l1 * (x3 - x1) := by rw [← hp1]; grind
      calc ((l1 + l2) - (l3 + l4)) * (y3 - (l1 * x3 + d1)) * (x2 - x1)
          = (l1 + l2 - (l3 + l4)) * (y3 - y1) * (x2 - x1) -
            (l1 + l2 - (l3 + l4)) * (l1 * (x2 - x1)) * (x3 - x1) := by rw [hdiff]; grind
        _ = (q1L - q1R) * (x3 - x1) * (x2 - x1) -
            (l1 + l2 - (l3 + l4)) * (y2 - y1) * (x3 - x1) := by rw [hd2, hslope]
        _ = (q1L - q1R) * (x3 - x1) * (x2 - x1) -
            (q1L - q1R) * (x2 - x1) * (x3 - x1) := by rw [hd1]
        _ = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with h12 | hdx
    · rcases Lean.Grind.Field.of_mul_eq_zero h12 with hz | hz
      · grind
      · exact absurd hz hnot_on
    · exact absurd (by grind) hx12
  have hq1 : q1L = q1R := by
    have : (q1L - q1R) * (x2 - x1) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with hz | hz
    · grind
    · exact absurd (by grind) hx12
  have hq0 : q0L = q0R := by grind
  have hs2 : x2 + x3 + x1 + xv = (l3 + l4) * (l3 + l4) - 2 * q1R := by
    have s3 := h3.sum_x; have s4 := h4.sum_x; grind
  have hev : xv * xv + q1R * xv + q0R = (l3 + l4) * (-yv) :=
    pair_eval_p2 h3 h4.swap12 h4.ps (by have := h4.ons; grind) h4.swap12.deriv_at_eqs
  have hne := pair_slope_sum_ne_zero_of_eq_R h1 h2 hx13 hx23
  exact pair_conclude_y h1 h2 h3 h4 (by grind) hne hl hq1 hq0 hs2 hev

/-! ## Case dispatcher for affine points -/

private theorem assoc_affine
    (smooth : 4 * c.a * c.a * c.a + 27 * c.b * c.b ≠ 0)
    {x1 y1 x2 y2 x3 y3 : Field c.p}
    (h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b)
    (h2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b)
    (h3 : y3 * y3 = x3 * x3 * x3 + c.a * x3 + c.b) :
    (Point.affine x1 y1 h1 + Point.affine x2 y2 h2) + Point.affine x3 y3 h3 =
      Point.affine x1 y1 h1 + (Point.affine x2 y2 h2 + Point.affine x3 y3 h3) := by
  -- P = R
  by_cases hPR : Point.affine x1 y1 h1 = Point.affine x3 y3 h3
  · rw [hPR, add_comm (Point.affine x3 y3 h3 + Point.affine x2 y2 h2) (Point.affine x3 y3 h3),
      add_comm (Point.affine x3 y3 h3) (Point.affine x2 y2 h2)]
  -- P = -Q
  by_cases hPQ_neg : Point.affine x1 y1 h1 = -(Point.affine x2 y2 h2)
  · rw [hPQ_neg, neg_add_self, zero_add]
    have := add_neg_cancel_left smooth (-(Point.affine x2 y2 h2)) (Point.affine x3 y3 h3)
    rw [neg_neg] at this
    exact this.symm
  -- Q = -R
  by_cases hQR_neg : Point.affine x2 y2 h2 = -(Point.affine x3 y3 h3)
  · rw [hQR_neg, neg_add_self, add_zero, add_comm (Point.affine x1 y1 h1) (-(Point.affine x3 y3 h3)),
      add_comm (-(Point.affine x3 y3 h3) + Point.affine x1 y1 h1) (Point.affine x3 y3 h3),
      add_neg_cancel_left smooth]
  -- P = -R
  by_cases hPR_neg : Point.affine x1 y1 h1 = -(Point.affine x3 y3 h3)
  · rw [hPR_neg]
    have lhs : (-(Point.affine x3 y3 h3) + Point.affine x2 y2 h2) + Point.affine x3 y3 h3 =
        Point.affine x2 y2 h2 := by
      rw [add_comm (-(Point.affine x3 y3 h3) + Point.affine x2 y2 h2) (Point.affine x3 y3 h3),
        add_neg_cancel_left smooth]
    have rhs : -(Point.affine x3 y3 h3) + (Point.affine x2 y2 h2 + Point.affine x3 y3 h3) =
        Point.affine x2 y2 h2 := by
      rw [add_comm (Point.affine x2 y2 h2) (Point.affine x3 y3 h3)]
      have := add_neg_cancel_left smooth (-(Point.affine x3 y3 h3)) (Point.affine x2 y2 h2)
      rwa [neg_neg] at this
    rw [lhs, rhs]
  -- Collinear cases: P + Q = -R and Q + R = -P
  by_cases hPQR : Point.affine x1 y1 h1 + Point.affine x2 y2 h2 = -(Point.affine x3 y3 h3)
  · rw [hPQR, neg_add_self, add_eq_neg_symm smooth hPQR, add_neg_self]
  by_cases hQRP : Point.affine x2 y2 h2 + Point.affine x3 y3 h3 = -(Point.affine x1 y1 h1)
  · have hPQR' : Point.affine x1 y1 h1 + Point.affine x2 y2 h2 = -(Point.affine x3 y3 h3) := by
      rw [add_comm (Point.affine x1 y1 h1) (Point.affine x2 y2 h2)]
      exact add_eq_neg_symm smooth (by rw [add_comm (Point.affine x2 y2 h2) (Point.affine x3 y3 h3)] at hQRP; exact hQRP)
    rw [hPQR', neg_add_self, hQRP, add_neg_self]
  -- x1 ≠ x3
  have hx13 : x1 ≠ x3 := fun hx => by
    rcases eq_or_neg_of_sq_eq (by rw [h1, h3, hx] : y1 * y1 = y3 * y3) with hy | hy
    · exact hPR (affine_eq hx hy)
    · exact hPR_neg (affine_eq hx hy)
  -- S = P + Q and T = Q + R are affine
  cases hS : Point.affine x1 y1 h1 + Point.affine x2 y2 h2 with
  | infinity => exact absurd (add_eq_infinity_iff.mp hS) hPQ_neg
  | affine xs ys hs =>
    cases hT : Point.affine x2 y2 h2 + Point.affine x3 y3 h3 with
    | infinity => exact absurd (add_eq_infinity_iff.mp hT) hQR_neg
    | affine xt yt ht =>
      -- U = S + R and V = P + T are affine
      cases hU : Point.affine xs ys hs + Point.affine x3 y3 h3 with
      | infinity =>
        exact absurd (by rw [hS]; exact add_eq_infinity_iff.mp hU) hPQR
      | affine xu yu hu =>
        cases hV : Point.affine x1 y1 h1 + Point.affine xt yt ht with
        | infinity =>
          have hTP : Point.affine xt yt ht = -(Point.affine x1 y1 h1) := by
            have := congrArg Neg.neg (add_eq_infinity_iff.mp hV)
            simpa [neg_neg] using this.symm
          exact absurd (by rw [hT]; exact hTP) hQRP
        | affine xv yv hv =>
          -- Handle x_T = x1 (which means T = P, since T ≠ -P)
          have hxt1_or : xt ≠ x1 ∨ (xt = x1 ∧ yt = y1) := by
            by_cases hx : xt = x1
            · rcases eq_or_neg_of_sq_eq (by rw [ht, h1, hx] : yt * yt = y1 * y1) with hy | hy
              · right; exact ⟨hx, hy⟩
              · exact absurd (by rw [hT]; exact affine_eq hx hy) hQRP
            · left; exact hx
          -- Handle x_S = x3 (which means S = R, since S ≠ -R)
          have hxs3_or : xs ≠ x3 ∨ (xs = x3 ∧ ys = y3) := by
            by_cases hx : xs = x3
            · rcases eq_or_neg_of_sq_eq (by rw [hs, h3, hx] : ys * ys = y3 * y3) with hy | hy
              · right; exact ⟨hx, hy⟩
              · exact absurd (by rw [hS]; exact affine_eq hx hy) hPQR
            · left; exact hx
          -- Now split on x1 = x2 (P = Q), x2 = x3 (Q = R), or all distinct.
          by_cases hx12 : x1 = x2
          · -- P = Q (since P ≠ -Q)
            have hy12 : y1 = y2 := by
              rcases eq_or_neg_of_sq_eq (by rw [h1, h2, hx12] : y1 * y1 = y2 * y2) with hy | hy
              · exact hy
              · exact absurd (affine_eq hx12 hy) hPQ_neg
            have hPQ : Point.affine x1 y1 h1 = Point.affine x2 y2 h2 := affine_eq hx12 hy12
            have hy1 : y1 ≠ 0 := fun hz => hPQ_neg (by
              rw [hPQ]; exact affine_eq rfl (by rw [← hy12, hz]; grind))
            -- Here T = P + R cannot equal P (since R ≠ ∞)
            have hxt1 : xt ≠ x1 := by
              rcases hxt1_or with h | ⟨hx, hy⟩
              · exact h
              · have hTP : Point.affine x1 y1 h1 + Point.affine x3 y3 h3 = Point.affine x1 y1 h1 := by
                  rw [hPQ, hT]; exact affine_eq (by rw [hx, hx12]) (by rw [hy, hy12])
                have hinf := add_eq_left_imp_inf smooth hTP
                cases hinf
            have hS' : Point.affine x1 y1 h1 + Point.affine x1 y1 h1 = Point.affine xs ys hs := by
              calc Point.affine x1 y1 h1 + Point.affine x1 y1 h1
                  = Point.affine x1 y1 h1 + Point.affine x2 y2 h2 := by rw [← hPQ]
                _ = Point.affine xs ys hs := hS
            have hT' : Point.affine x1 y1 h1 + Point.affine x3 y3 h3 = Point.affine xt yt ht := by
              rw [hPQ]; exact hT
            obtain ⟨l1, d1, H1⟩ := add_gives_lineSpec hS'
            obtain ⟨l2, d2, H2⟩ := add_gives_lineSpec hU
            obtain ⟨l3, d3, H3⟩ := add_gives_lineSpec hT'
            obtain ⟨l4, d4, H4⟩ := add_gives_lineSpec hV
            rcases hxs3_or with hxs3 | ⟨hxs, hys⟩
            · obtain ⟨ex, ey⟩ := double_case_eq H1 H2 H3 H4 hy1 hx13 hxs3 hxt1
              exact affine_eq ex ey
            · subst hxs; subst hys
              have hy3 : ys ≠ 0 := fun hz => hPQR (by
                rw [hS]; exact affine_eq rfl (by rw [hz]; grind))
              obtain ⟨ex, ey⟩ := double_eq_R_case H1 H2 H3 H4 hy1 hy3 hx13 hxt1
              exact affine_eq ex ey
          · by_cases hx23 : x2 = x3
            · -- Q = R: mirror of P = Q via `add_comm`!
              have hy23 : y2 = y3 := by
                rcases eq_or_neg_of_sq_eq (by rw [h2, h3, hx23] : y2 * y2 = y3 * y3) with hy | hy
                · exact hy
                · exact absurd (affine_eq hx23 hy) hQR_neg
              have hQR : Point.affine x2 y2 h2 = Point.affine x3 y3 h3 := affine_eq hx23 hy23
              have hy3 : y3 ≠ 0 := fun hz => hQR_neg (by
                rw [hQR]; exact affine_eq rfl (by rw [hz]; grind))
              have hxs3 : xs ≠ x3 := by
                rcases hxs3_or with h | ⟨hx, hy⟩
                · exact h
                · have hSR : Point.affine x3 y3 h3 + Point.affine x1 y1 h1 = Point.affine x3 y3 h3 := by
                    rw [add_comm, ← hQR, hS]; exact affine_eq (by rw [hx, hx23]) (by rw [hy, hy23])
                  have hinf := add_eq_left_imp_inf smooth hSR
                  cases hinf
              have hT' : Point.affine x3 y3 h3 + Point.affine x3 y3 h3 = Point.affine xt yt ht := by
                calc Point.affine x3 y3 h3 + Point.affine x3 y3 h3
                    = Point.affine x2 y2 h2 + Point.affine x3 y3 h3 := by rw [hQR]
                  _ = Point.affine xt yt ht := hT
              have hS' : Point.affine x3 y3 h3 + Point.affine x1 y1 h1 = Point.affine xs ys hs := by
                rw [add_comm, ← hQR]; exact hS
              have hU' : Point.affine x3 y3 h3 + Point.affine xs ys hs = Point.affine xu yu hu := by
                rw [add_comm]; exact hU
              have hV' : Point.affine xt yt ht + Point.affine x1 y1 h1 = Point.affine xv yv hv := by
                rw [add_comm]; exact hV
              obtain ⟨l1, d1, H1⟩ := add_gives_lineSpec hT'
              obtain ⟨l2, d2, H2⟩ := add_gives_lineSpec hV'
              obtain ⟨l3, d3, H3⟩ := add_gives_lineSpec hS'
              obtain ⟨l4, d4, H4⟩ := add_gives_lineSpec hU'
              rcases hxt1_or with hxt1 | ⟨hxt, hyt⟩
              · obtain ⟨ex, ey⟩ := double_case_eq H1 H2 H3 H4 hy3 hx13.symm hxt1 hxs3
                exact affine_eq ex.symm ey.symm
              · subst hxt; subst hyt
                have hy1 : yt ≠ 0 := fun hz => hQRP (by
                  rw [hT]; exact affine_eq rfl (by rw [hz]; grind))
                obtain ⟨ex, ey⟩ := double_eq_R_case H1 H2 H3 H4 hy3 hy1 hx13.symm hxs3
                exact affine_eq ex.symm ey.symm
            · -- x1, x2, x3 pairwise distinct!
              obtain ⟨l1, d1, H1⟩ := add_gives_lineSpec hS
              obtain ⟨l2, d2, H2⟩ := add_gives_lineSpec hU
              obtain ⟨l3, d3, H3⟩ := add_gives_lineSpec hT
              obtain ⟨l4, d4, H4⟩ := add_gives_lineSpec hV
              rcases hxs3_or with hxs3 | ⟨hxs, hys⟩
              · rcases hxt1_or with hxt1 | ⟨hxt, hyt⟩
                · obtain ⟨ex, ey⟩ := distinct_case_eq H1 H2 H3 H4 hx12 hx23 hx13 hxs3 hxt1
                  exact affine_eq ex ey
                · -- T = P (Q + R = P): mirror of S = R!
                  subst hxt; subst hyt
                  have hy1 : yt ≠ 0 := fun hz => hQRP (by
                    rw [hT]; exact affine_eq rfl (by rw [hz]; grind))
                  have hT' : Point.affine x3 y3 h3 + Point.affine x2 y2 h2 = Point.affine xt yt ht := by
                    rw [add_comm]; exact hT
                  have hV' : Point.affine xt yt ht + Point.affine xt yt ht = Point.affine xv yv hv := hV
                  have hS' : Point.affine x2 y2 h2 + Point.affine xt yt ht = Point.affine xs ys hs := by
                    rw [add_comm]; exact hS
                  have hU' : Point.affine x3 y3 h3 + Point.affine xs ys hs = Point.affine xu yu hu := by
                    rw [add_comm]; exact hU
                  obtain ⟨l1', d1', H1'⟩ := add_gives_lineSpec hT'
                  obtain ⟨l2', d2', H2'⟩ := add_gives_lineSpec hV'
                  obtain ⟨l3', d3', H3'⟩ := add_gives_lineSpec hS'
                  obtain ⟨l4', d4', H4'⟩ := add_gives_lineSpec hU'
                  obtain ⟨ex, ey⟩ := distinct_eq_R_case H1' H2' H3' H4'
                    (fun h => hx23 h.symm) (fun h => hx12 h.symm) (fun h => hx13 h.symm) hy1
                  exact affine_eq ex.symm ey.symm
              · -- S = R (P + Q = R)
                subst hxs; subst hys
                have hy3 : ys ≠ 0 := fun hz => hPQR (by
                  rw [hS]; exact affine_eq rfl (by rw [hz]; grind))
                obtain ⟨ex, ey⟩ := distinct_eq_R_case H1 H2 H3 H4 hx12 hx23 hx13 hy3
                exact affine_eq ex ey

end Helpers

/-- spec 063 FR5: three points give the same sum whichever two are added first. -/
theorem add_assoc {c : Curve} (smooth : 4 * c.a * c.a * c.a + 27 * c.b * c.b ≠ 0) (P Q R : Point c) :
    -- [SEC 1: 2.2.1/29]
    P + Q + R = P + (Q + R) := by
  cases P with
  | infinity => rfl
  | affine x1 y1 h1 =>
    cases Q with
    | infinity =>
      change Point.affine x1 y1 h1 + .infinity + R = Point.affine x1 y1 h1 + (.infinity + R)
      rw [add_zero, zero_add]
    | affine x2 y2 h2 =>
      cases R with
      | infinity =>
        change (Point.affine x1 y1 h1 + Point.affine x2 y2 h2) + .infinity =
          Point.affine x1 y1 h1 + (Point.affine x2 y2 h2 + .infinity)
        rw [add_zero, add_zero]
      | affine x3 y3 h3 =>
        exact assoc_affine smooth h1 h2 h3

end Crypto.Point
