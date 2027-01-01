import Crypto.Lattice.MlDsa

/-!
# High bits, low bits and hints

FIPS 204, 7.4: a verifier does not have all of t, so it finds the high bits of w only with a hint. `useHint_makeHint` says that the hint
gives them, and `highBits_add` that the high bits do not change with a small number, when the low bits are far enough from their ends.
Both are for every number modulo q.
-/

namespace Crypto.MlDsa

/-- The two values of γ₂ (4, Table 1). -/
def IsGamma2 (g : Nat) : Prop := g = 95232 ∨ g = 261888

theorem val_add_int (r : Field q) (n : Int) : (((r + (n : Field q)).val : Nat) : Int) = ((r.val : Int) + n) % q := by
  have cast : (((n : Field q).val : Nat) : Int) = n % q := by
    show (((n % (q : Int)).toNat : Nat) : Int) = _
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [Field.val_add, Int.natCast_emod, Int.natCast_add, cast, Int.add_emod_emod]

/-- What Decompose gives (Algorithm 36): r is r₁ (2 γ₂) + r₀, or that and q, with 0 ≤ r₁ < (q - 1) / (2 γ₂) and r₀ from -γ₂ to γ₂. -/
theorem decompose_spec {g : Nat} (hg : IsGamma2 g) (r : Field q) :
    0 ≤ (decompose g r).1 ∧ (decompose g r).1 < (q - 1) / (2 * g) ∧ -(g : Int) ≤ (decompose g r).2 ∧ (decompose g r).2 ≤ g ∧
      ((r.val : Int) = (decompose g r).1 * (2 * g) + (decompose g r).2 ∧ -(g : Int) < (decompose g r).2 ∨
        (r.val : Int) = (decompose g r).1 * (2 * g) + (decompose g r).2 + q ∧ (decompose g r).1 = 0) := by
  have hr := r.lt
  unfold decompose modPm
  generalize r.val = u at *
  rcases hg with rfl | rfl
  · simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceDiv, show (2 : Int) * ((95232 : Nat) : Int) = 190464 from rfl] at *
    by_cases low : u % 190464 ≤ 95232
    · simp only [ite_eq_left low]
      by_cases top : ((u : Int) - ((u % 190464 : Nat) : Int)) = ((8380417 : Nat) : Int) - 1
      · simp only [ite_eq_left top]; exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, trivial⟩⟩
      · simp only [ite_eq_right top]; exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · simp only [ite_eq_right low]
      by_cases top : ((u : Int) - (((u % 190464 : Nat) : Int) - ((190464 : Nat) : Int))) = ((8380417 : Nat) : Int) - 1
      · simp only [ite_eq_left top]; exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, trivial⟩⟩
      · simp only [ite_eq_right top]; exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceDiv, show (2 : Int) * ((261888 : Nat) : Int) = 523776 from rfl] at *
    by_cases low : u % 523776 ≤ 261888
    · simp only [ite_eq_left low]
      by_cases top : ((u : Int) - ((u % 523776 : Nat) : Int)) = ((8380417 : Nat) : Int) - 1
      · simp only [ite_eq_left top]; exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, trivial⟩⟩
      · simp only [ite_eq_right top]; exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · simp only [ite_eq_right low]
      by_cases top : ((u : Int) - (((u % 523776 : Nat) : Int) - ((523776 : Nat) : Int))) = ((8380417 : Nat) : Int) - 1
      · simp only [ite_eq_left top]; exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, trivial⟩⟩
      · simp only [ite_eq_right top]; exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩

/-- spec 063 FR7: adding a small number does not change the high bits, when the low ones are far enough from the ends. -/
theorem highBits_add {g b : Nat} (hg : IsGamma2 g) {r : Field q} {n : Int} (hn : n.natAbs ≤ b)
    (hl : (lowBits g r).natAbs < g - b) : highBits g (r + (n : Field q)) = highBits g r := by
  have hv := val_add_int r n
  have one := decompose_spec hg r
  have two := decompose_spec hg (r + (n : Field q))
  have hr := r.lt
  have hr' := (r + (n : Field q)).lt
  unfold highBits lowBits at *
  generalize (r + (n : Field q)).val = v at *
  generalize r.val = u at *
  generalize decompose g r = x at *
  generalize decompose g (r + (n : Field q)) = y at *
  obtain ⟨x1, x0⟩ := x
  obtain ⟨y1, y0⟩ := y
  have near : (v : Int) = u + n ∨ (v : Int) = u + n - q ∨ (v : Int) = u + n + q := by
    rcases hg with rfl | rfl <;> simp only [show q = 8380417 from rfl] at * <;> omega
  clear hv
  rcases hg with rfl | rfl
  · simp only [show q = 8380417 from rfl, show (2 : Int) * ((95232 : Nat) : Int) = 190464 from rfl] at *
    rcases one.2.2.2.2 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rcases two.2.2.2.2 with ⟨k, _⟩ | ⟨k, k'⟩ <;> rcases near with near | near | near <;> omega
  · simp only [show q = 8380417 from rfl, show (2 : Int) * ((261888 : Nat) : Int) = 523776 from rfl] at *
    rcases one.2.2.2.2 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rcases two.2.2.2.2 with ⟨k, _⟩ | ⟨k, k'⟩ <;> rcases near with near | near | near <;> omega

/-- spec 063 FR7: what UseHint gives is below (q - 1) / (2 γ₂), so that w1Encode has room for it (Algorithms 28 and 40). -/
theorem useHint_lt {g : Nat} (hg : IsGamma2 g) (h : Bool) (r : Field q) : useHint g h r < (q - 1) / (2 * g) := by
  have one := decompose_spec hg r
  unfold useHint
  rcases hg with rfl | rfl
  · simp only [show ((q - 1) / (2 * 95232) : Nat) = 44 from rfl, show ((q : Int) - 1) / (2 * ((95232 : Nat) : Int)) = 44 from rfl] at *
    split
    · omega
    · split <;> omega
  · simp only [show ((q - 1) / (2 * 261888) : Nat) = 16 from rfl, show ((q : Int) - 1) / (2 * ((261888 : Nat) : Int)) = 16 from rfl] at *
    split
    · omega
    · split <;> omega

/-- spec 063 FR7: **a hint gives back the high bits of the sum** (Algorithms 39 and 40): what UseHint makes of r and the hint for z
and r is HighBits(r + z), for every r and every z of size up to γ₂. -/
theorem useHint_makeHint {g : Nat} (hg : IsGamma2 g) {r : Field q} {n : Int} (hn : n.natAbs ≤ g) :
    useHint g (makeHint g (n : Field q) r) r = highBits g (r + (n : Field q)) := by
  have hv := val_add_int r n
  have one := decompose_spec hg r
  have two := decompose_spec hg (r + (n : Field q))
  have hr := r.lt
  have hr' := (r + (n : Field q)).lt
  unfold useHint makeHint highBits at *
  generalize (r + (n : Field q)).val = v at *
  generalize r.val = u at *
  generalize decompose g r = x at *
  generalize decompose g (r + (n : Field q)) = y at *
  obtain ⟨x1, x0⟩ := x
  obtain ⟨y1, y0⟩ := y
  have near : (v : Int) = u + n ∨ (v : Int) = u + n - q ∨ (v : Int) = u + n + q := by
    rcases hg with rfl | rfl <;> simp only [show q = 8380417 from rfl] at * <;> omega
  clear hv
  dsimp only at *
  by_cases same : x1.toNat = y1.toNat
  · rw [show (x1.toNat != y1.toNat) = false by simp [same]]
    simp only [Bool.false_eq_true, false_and, ite_false, same]
  · rw [show (x1.toNat != y1.toNat) = true by simp [same]]
    simp only [true_and]
    rcases hg with rfl | rfl
    · simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, show (2 : Int) * ((95232 : Nat) : Int) = 190464 from rfl] at *
      by_cases positive : 0 < x0
      · rw [ite_eq_left positive]
        rcases one.2.2.2.2 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rcases two.2.2.2.2 with ⟨k, _⟩ | ⟨k, k'⟩ <;> rcases near with near | near | near <;> omega
      · rw [ite_eq_right positive, ite_eq_left (by omega)]
        rcases one.2.2.2.2 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rcases two.2.2.2.2 with ⟨k, _⟩ | ⟨k, k'⟩ <;> rcases near with near | near | near <;> omega
    · simp only [show q = 8380417 from rfl, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, show (2 : Int) * ((261888 : Nat) : Int) = 523776 from rfl] at *
      by_cases positive : 0 < x0
      · rw [ite_eq_left positive]
        rcases one.2.2.2.2 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rcases two.2.2.2.2 with ⟨k, _⟩ | ⟨k, k'⟩ <;> rcases near with near | near | near <;> omega
      · rw [ite_eq_right positive, ite_eq_left (by omega)]
        rcases one.2.2.2.2 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rcases two.2.2.2.2 with ⟨k, _⟩ | ⟨k, k'⟩ <;> rcases near with near | near | near <;> omega

/-- Power2Round (Algorithm 35): r is r₁ 2^d + r₀, with r₁ of 10 bits and r₀ of 13, from -2^12 + 1 to 2^12. -/
theorem power2Round_spec (r : Field q) : (r.val : Int) = (power2Round r).1 * 2 ^ d + (power2Round r).2 ∧ 0 ≤ (power2Round r).1 ∧
    (power2Round r).1 < 2 ^ 10 ∧ -(2 ^ 12) < (power2Round r).2 ∧ (power2Round r).2 ≤ 2 ^ 12 := by
  have hr := r.lt
  unfold power2Round modPm d
  generalize r.val = u at *
  simp only [show q = 8380417 from rfl, Nat.reducePow, Nat.reduceDiv, Int.reducePow] at *
  split <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
end Crypto.MlDsa
