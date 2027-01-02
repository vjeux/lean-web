import Crypto.Number.Primality
import Crypto.Number.Prime

/-!
# What the test of Miller and Rabin calls composite is no prime

A base shows that a number is composite when some power of it has the square 1 and is neither 1 nor -1, or when its power w - 1 isn't 1: of a prime neither is so. The other answer, that it may be a prime, stays one with a probability.
-/

namespace Crypto.Number

/-- Every number is its power of 2 times the rest. -/
theorem split_mul (n : Nat) : 2 ^ (split n).1 * (split n).2 = n := by
  fun_induction split n with
  | case1 n h e q hs ih =>
    simp only [hs] at ih ⊢
    rw [Nat.pow_succ, Nat.mul_right_comm, ih]
    omega
  | case2 => simp

/-- Modulo a prime only 1 and -1 have the square 1. -/
theorem one_or_last {w z : Nat} (prime : Prime w) (small : z < w) (square : z * z % w = 1) : z = 1 ∨ z = w - 1 := by
  have two := prime.two_le
  have pos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with zero | pos
    · rw [zero] at square; simp at square
    · exact pos
  have product : (z - 1) * (z + 1) = z * z - 1 := by
    obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
    have : (y + 1) * (y + 1) = y * (y + 1 + 1) + 1 := by grind
    rw [this]; simp
  have dvd : w ∣ (z - 1) * (z + 1) := by
    rw [product]
    have whole := Nat.div_add_mod (z * z) w
    rw [square] at whole
    exact ⟨z * z / w, by omega⟩
  rcases prime.dvd_mul dvd with one | last
  · left
    have := Nat.eq_zero_of_dvd_of_lt one (by omega)
    omega
  · right
    have := Nat.le_of_dvd (by omega) last
    omega

/-- No number whose power 2^(rounds + 1) is 1 shows that a prime is composite. -/
theorem not_isWitnessBySquares {w : Nat} (prime : Prime w) (rounds : Nat) : ∀ {z : Nat}, z < w → z ≠ 1 → z ≠ w - 1 → z ^ 2 ^ (rounds + 1) % w = 1 → isWitnessBySquares w rounds z = false := by
  induction rounds with
  | zero =>
    intro z small one last power
    rw [Nat.zero_add, Nat.pow_one, Nat.pow_two] at power
    exact absurd (one_or_last prime small power) (by simp [one, last])
  | succ rounds ih =>
    intro z small one last power
    have pos : 0 < w := prime.pos
    unfold isWitnessBySquares
    simp only
    split
    · rfl
    · next other =>
      split
      · next square => exact absurd (one_or_last prime small square) (by simp [one, last])
      · next notOne =>
        refine ih (Nat.mod_lt _ pos) notOne other ?_
        rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ', power]

/-- No base shows that an odd prime is composite. -/
theorem not_isWitness {w b : Nat} (prime : Prime w) (odd : w % 2 = 1) (low : 1 < b) (high : b < w) : isWitness w (split (w - 1)).1 (split (w - 1)).2 b = false := by
  have pos : 0 < w := prime.pos
  have whole := split_mul (w - 1)
  -- w - 1 is even.
  have some_ : 0 < (split (w - 1)).1 := by
    rcases Nat.eq_zero_or_pos (split (w - 1)).1 with zero | some_
    · unfold split at zero
      rw [ite_eq_left (by omega)] at zero
      simp at zero
    · exact some_
  unfold isWitness
  simp only [Nat.powMod_def]
  split
  · rfl
  · next h =>
    refine not_isWitnessBySquares prime _ (Nat.mod_lt _ pos) (fun one => h (.inl one)) (fun last => h (.inr last)) ?_
    rw [show (split (w - 1)).1 - 1 + 1 = (split (w - 1)).1 by omega, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, whole]
    exact prime.pow_sub_one_mod fun dvd => by have := Nat.le_of_dvd (by omega) dvd; omega

/-- What is drawn with a condition has it. -/
theorem bitsWith_holds {count : Nat} {holds : Nat → Bool} {n : Nat} {draws rest : List Nat} (h : Draws.bitsWith count holds draws = some (n, rest)) : holds n = true := by
  unfold Draws.bitsWith Draws.again at h
  generalize draws.length + 1 = fuel at h
  induction fuel generalizing draws with
  | zero => simp [Draws.againWithin] at h
  | succ fuel ih =>
    unfold Draws.againWithin at h
    cases own : Draws.bits count draws with
    | none => simp [bind, StateT.bind, own] at h
    | some pair =>
      obtain ⟨m, left⟩ := pair
      by_cases good : holds m = true
      · simp [bind, StateT.bind, pure, StateT.pure, own, good] at h
        rw [← h.1]; exact good
      · simp [bind, StateT.bind, pure, StateT.pure, own, good] at h
        exact ih h

/-- spec 063 FR7: an odd number that the test of Miller and Rabin calls composite is no prime, whatever the bases are. -/
theorem millerRabin_composite {w : Nat} (odd : w % 2 = 1) {iterations : Nat} {draws rest : List Nat} (h : millerRabin w iterations draws = some (false, rest)) : ¬Prime w := by
  intro prime
  induction iterations generalizing draws with
  | zero => simp [millerRabin, pure, StateT.pure] at h
  | succ iterations ih =>
    unfold millerRabin at h
    cases own : Draws.bitsWith (len w) (fun b => 1 < b && b < w - 1) draws with
    | none => simp [bind, StateT.bind, own] at h
    | some pair =>
      obtain ⟨b, left⟩ := pair
      have range := bitsWith_holds own
      simp only [Bool.and_eq_true, decide_eq_true_eq] at range
      have none_ := not_isWitness prime odd range.1 (by omega)
      simp [bind, StateT.bind, own, none_] at h
      exact ih h

end Crypto.Number
