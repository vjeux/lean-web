import Ecma.Terms
import EcmaEngine.Reads
import EcmaEngine.Strings
import EcmaEngine.UntilCorrect

/-!
# The texts of indices

Number::toString writes an index as its decimal digits, without a zero in front (§6.1.6.1.20), and where the parser reads such a text as that number (`ReadsIndices`), it is a canonical numeric string
(§7.1.21). So below 2^32 - 1 the keys that are indices are the array indices (§6.1.7).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest Ecma.Terms

variable {M : Model} {P : Machine.Program} {a : AlgId} {L : Locals M} {σ σ' : M.Store}

/-! ## Decimal digits -/

theorem digitUnit_of {d : Nat} (h : d < 10) : Prim.digitUnit d = 0x30 + d := by
  unfold Prim.digitUnit
  rw [show Nat.blt d 10 = true from Nat.ble_eq_true_of_le h]

/-- What the digits of a number spell, in front of others. -/
theorem digitsOf_spelled : ∀ (fuel n : Nat) (acc : List Nat), n < 2 ^ fuel →
    ((Prim.digitsOf 10 fuel n acc).map Prim.digitUnit).foldl (fun n u => 10 * n + (u - 0x30)) 0 = (acc.map Prim.digitUnit).foldl (fun n u => 10 * n + (u - 0x30)) n
  | 0, n, acc, h => by obtain rfl : n = 0 := by simpa using h
                       rfl
  | fuel + 1, 0, acc, _ => rfl
  | fuel + 1, n + 1, acc, h => by
    have hd : (n + 1) / 10 < 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
    show ((Prim.digitsOf 10 fuel ((n + 1) / 10) ((n + 1) % 10 :: acc)).map Prim.digitUnit).foldl _ 0 = _
    rw [digitsOf_spelled fuel _ _ hd, List.map_cons, List.foldl_cons, digitUnit_of (Nat.mod_lt _ (by decide))]
    congr 1
    omega

/-- The first digit is no zero. -/
theorem digitsOf_head : ∀ (fuel n : Nat) (acc : List Nat), 0 < n → n < 2 ^ fuel → ∃ d ds, Prim.digitsOf 10 fuel n acc = d :: ds ∧ d ≠ 0
  | 0, n, acc, h₀, h => by omega
  | fuel + 1, 0, acc, h₀, _ => by omega
  | fuel + 1, n + 1, acc, _, h => by
    show ∃ d ds, Prim.digitsOf 10 fuel ((n + 1) / 10) ((n + 1) % 10 :: acc) = d :: ds ∧ d ≠ 0
    by_cases hz : (n + 1) / 10 = 0
    · rw [hz]
      refine ⟨(n + 1) % 10, acc, ?_, by omega⟩
      cases fuel <;> rfl
    · exact digitsOf_head fuel _ _ (Nat.pos_of_ne_zero hz) (by rw [Nat.pow_succ] at h; omega)

/-- The digits that the machine writes are the decimal text of a number. -/
theorem isDecimal_digits (n : Nat) : IsDecimal n (Prim.digitUnits 10 n) := by
  cases n with
  | zero => exact ⟨by decide, by decide, fun _ => rfl, rfl⟩
  | succ n =>
    have hf : n + 1 < 2 ^ (log2 (n + 1) + 1) := by rw [log2_eq]; exact Nat.lt_log2_self
    have hl : ∀ d ∈ Prim.digitsOf 10 (log2 (n + 1) + 1) (n + 1) [], d < 10 := Keys.digitsOf_lt (by decide) _ _ _ nofun
    obtain ⟨d, ds, hd, hz⟩ := digitsOf_head _ _ [] (Nat.succ_pos n) hf
    show IsDecimal (n + 1) ((Prim.digitsOf 10 (log2 (n + 1) + 1) (n + 1) []).map Prim.digitUnit)
    refine ⟨fun u hu => ?_, by rw [hd]; exact nofun, fun h => ?_, digitsOf_spelled _ _ [] hf⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
      have := hl d hd
      rw [digitUnit_of this]; omega
    · rw [hd] at h hl
      have h : Prim.digitUnit d = 0x30 := by simpa using h
      rw [digitUnit_of (hl d (.head _))] at h
      omega

theorem spelled_append (us : List Nat) : ∀ (z n : Nat), (us ++ List.replicate z 0x30).foldl (fun n u => 10 * n + (u - 0x30)) n = us.foldl (fun n u => 10 * n + (u - 0x30)) n * 10 ^ z := by
  intro z
  induction z with
  | zero => intro n; simp
  | succ z ih =>
    intro n
    rw [List.replicate_succ', ← List.append_assoc, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.sub_self, Nat.add_zero, Nat.pow_succ]
    rw [Nat.mul_comm 10, Nat.mul_assoc]

/-- Zeros behind it. -/
theorem IsDecimal.zeros {n z : Nat} {us : List Nat} (h : IsDecimal n us) (hn : 0 < n) : IsDecimal (n * 10 ^ z) (us ++ List.replicate z 0x30) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun u hu => ?_, by simp [h₂], fun h => ?_, by rw [spelled_append, h₄]⟩
  · rcases List.mem_append.1 hu with hu | hu
    · exact h₁ u hu
    · rw [List.eq_of_mem_replicate hu]; decide
  · cases us with
    | nil => exact absurd rfl h₂
    | cons u us =>
      have := h₃ h
      rw [this] at h₄
      have : n = 0 := by rw [← h₄]; rfl
      omega

/-- As many digits that spell the same are the same. -/
theorem spelled_inj : ∀ (us vs : List Nat) (n m : Nat), us.length = vs.length → (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) → (∀ u ∈ vs, 0x30 ≤ u ∧ u ≤ 0x39) →
    us.foldl (fun n u => 10 * n + (u - 0x30)) n = vs.foldl (fun n u => 10 * n + (u - 0x30)) m → n = m ∧ us = vs
  | [], [], n, m, _, _, _, h => ⟨h, rfl⟩
  | u :: us, v :: vs, n, m, hl, hu, hv, h => by
    obtain ⟨h₁, h₂⟩ := spelled_inj us vs _ _ (Nat.succ.inj hl) (fun x hx => hu x (.tail _ hx)) (fun x hx => hv x (.tail _ hx)) h
    have h₃ := hu u (.head _)
    have h₄ := hv v (.head _)
    have h₅ : n = m ∧ u = v := by simp only at h₁; omega
    exact ⟨h₅.1, by rw [h₅.2, h₂]⟩
  | [], _ :: _, _, _, hl, _, _, _ => by cases hl
  | _ :: _, [], _, _, hl, _, _, _ => by cases hl

theorem spelled_lt : ∀ (us : List Nat) (n : Nat), (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) → us.foldl (fun n u => 10 * n + (u - 0x30)) n < (n + 1) * 10 ^ us.length
  | [], n, _ => by simp
  | u :: us, n, h => by
    have h₁ := spelled_lt us (10 * n + (u - 0x30)) fun x hx => h x (.tail _ hx)
    have h₂ := h u (.head _)
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ]
    refine Nat.lt_of_lt_of_le h₁ ?_
    rw [Nat.mul_comm (10 ^ us.length) 10, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- A number has one decimal text. -/
theorem IsDecimal.unique {n : Nat} {us vs : List Nat} (h : IsDecimal n us) (h' : IsDecimal n vs) : us = vs := by
  -- by the number of their digits
  have long {us vs : List Nat} (h : IsDecimal n us) (h' : IsDecimal n vs) : ¬us.length < vs.length := by
    intro hl
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := h'
    cases vs with
    | nil => exact h₂' rfl
    | cons v vs =>
      by_cases hz : v = 0x30
      · subst hz
        have := h₃' rfl
        rw [this] at hl
        cases us with
        | nil => exact h₂ rfl
        | cons _ _ => simp at hl
      · have hv := h₁' v (.head _)
        have hlow := spelled_ge vs (10 * 0 + (v - 0x30))
        rw [List.foldl_cons] at h₄'
        rw [h₄'] at hlow
        have hup := spelled_lt us 0 h₁
        rw [h₄] at hup
        have hp : 10 ^ us.length ≤ 10 ^ vs.length := Nat.pow_le_pow_right (by decide) (by simpa using Nat.le_of_lt_succ hl)
        have : 1 * 10 ^ vs.length ≤ (10 * 0 + (v - 0x30)) * 10 ^ vs.length := Nat.mul_le_mul_right _ (by omega)
        omega
  have hl : us.length = vs.length := Nat.le_antisymm (Nat.le_of_not_lt (long h' h)) (Nat.le_of_not_lt (long h h'))
  exact (spelled_inj us vs 0 0 hl h.1 h'.1 (h.2.2.2.trans h'.2.2.2.symm)).2

/-! ## The shortest digits of an index -/

/-- No member of the set lies between a number and the integer that is chosen for it. -/
theorem nothing_between {i : Nat} {x c : Rat} (hx : NumberValueFor x (.real (i : Rat))) (hc : Candidate c) : ¬(x ≤ c ∧ c < (i : Rat)) ∧ ¬(c ≤ x ∧ (i : Rat) < c) := by
  obtain ⟨q, hq, h⟩ := hx
  have hq : Chosen x (i : Rat) := by
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact hq
  have h₁ := hq.closest c hc
  have a₁ := Binary64.abs_cases (x - (i : Rat))
  have a₂ := Binary64.abs_cases (x - c)
  constructor <;> grind

theorem candidate_nat {n : Nat} (h : n ≤ 2 ^ 53) : Candidate (n : Rat) := .inl (Dates.isFinite_int (n := n) (by rw [Int.natAbs_natCast]; exact h))

/-- How many digits a number has. -/
theorem power_below : ∀ i : Nat, 0 < i → ∃ m, 10 ^ m ≤ i ∧ i < 10 ^ (m + 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases hi : i < 10
    · exact ⟨0, h, by simpa using hi⟩
    · obtain ⟨m, h₁, h₂⟩ := ih (i / 10) (by omega) (by omega)
      refine ⟨m + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- An integer is its own value as a Number, in every model. -/
theorem value_self (M : Model) {i : Nat} (hi : i ≤ 2 ^ 53) : NumberValueFor (i : Rat) (.real (i : Rat)) := by
  have h := M.laws.numView_of (.int i) (i : Rat) rfl
  rwa [Dates.view_int (n := i) (by rw [Int.natAbs_natCast]; exact hi)] at h

theorem candidate_near_one : Candidate (15 / 16 : Rat) := by
  refine .inl (.inr ⟨15 * 2 ^ 49, false, -53, ?_, .inl ⟨by decide, by decide, by decide, by decide⟩⟩)
  decide +kernel

/-- A Number that is a positive integer below 2^53 has digits without a decimal point, and they are those of the integer: no other decimal number with as few digits rounds to it. -/
theorem index_digits {i : Nat} (h₀ : 0 < i) (hi : i < 2 ^ 53) (self : NumberValueFor (i : Rat) (.real (i : Rat))) {n : Int} {k s : Nat} (h : ShortestDigits (.real (i : Rat)) 10 (n, k, s)) :
    ∃ z : Nat, n = (k : Int) + z ∧ s * 10 ^ z = i := by
  obtain ⟨⟨hk, hlow, hhigh, hx⟩, short⟩ := h
  simp only at hk hlow hhigh hx short
  have hx : NumberValueFor ((s : Rat) * (10 : Rat) ^ (n - k)) (.real (i : Rat)) := hx
  obtain ⟨m, hm₁, hm₂⟩ := power_below i h₀
  have hp := Binary64.ten_pos (n - k)
  have nat (z : Nat) : ((10 ^ z : Nat) : Rat) = (10 : Rat) ^ (z : Int) := (Binary64.pw_nat (b := 10) z).symm
  -- the value lies between two powers of ten
  have low : (10 : Rat) ^ (n - 1) ≤ (s : Rat) * (10 : Rat) ^ (n - k) := by
    rw [show n - 1 = ((k - 1 : Nat) : Int) + (n - k) by omega, Binary64.ten_add, ← nat]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hlow) (Std.le_of_lt hp)
  have high : (s : Rat) * (10 : Rat) ^ (n - k) < (10 : Rat) ^ n := by
    have : (10 : Rat) ^ n = (10 : Rat) ^ (k : Int) * (10 : Rat) ^ (n - k) := by rw [← Binary64.ten_add]; congr 1; omega
    rw [this, ← nat]
    exact (Rat.mul_lt_mul_right hp).2 (Rat.natCast_lt_natCast.2 hhigh)
  -- it has as many digits in front of the point as the integer
  have same : n = (m : Int) + 1 := by
    rcases Int.lt_trichotomy n (m + 1) with hn | hn | hn
    · exfalso
      have le : (10 : Rat) ^ n ≤ ((10 ^ m : Nat) : Rat) := by rw [nat]; exact Binary64.ten_le (by omega)
      have cand : Candidate ((10 ^ m : Nat) : Rat) := candidate_nat (Nat.le_of_lt (Nat.lt_of_le_of_lt hm₁ hi))
      rcases Nat.lt_or_eq_of_le hm₁ with hlt | he
      · exact (nothing_between hx cand).1 ⟨Std.le_of_lt (Std.lt_of_lt_of_le high le), Rat.natCast_lt_natCast.2 hlt⟩
      · -- a power of ten has one digit, and so has the value
        have one : k ≤ 1 := by
          refine short (m + 1) 1 1 ⟨Nat.le_refl _, by decide, by decide, ?_⟩
          have : ((1 : Nat) : Rat) * ((10 : Nat) : Rat) ^ ((m : Int) + 1 - ((1 : Nat) : Int)) = (i : Rat) := by
            rw [show (m : Int) + 1 - ((1 : Nat) : Int) = (m : Int) by omega, show ((10 : Nat) : Rat) ^ (m : Int) = ((10 ^ m : Nat) : Rat) from (nat m).symm, he, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
          rw [this]; exact self
        obtain rfl : k = 1 := Nat.le_antisymm one hk
        have nine : (s : Rat) ≤ ((9 : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
        have nine := Rat.mul_le_mul_of_nonneg_right nine (Std.le_of_lt hp)
        cases m with
        | zero =>
          have he : i = 1 := he.symm
          subst he
          have small : (10 : Rat) ^ (n - ((1 : Nat) : Int)) ≤ 10 ^ (-1 : Int) := Binary64.ten_le (by omega)
          have tenth : (10 : Rat) ^ (-1 : Int) = 1 / 10 := by decide +kernel
          have h9 : ((9 : Nat) : Rat) = 9 := rfl
          have h1 : ((1 : Nat) : Rat) = 1 := rfl
          refine (nothing_between hx candidate_near_one).1 ⟨?_, ?_⟩
          · rw [h9] at nine; rw [tenth] at small; grind
          · rw [h1]; decide +kernel
        | succ m =>
          have below : 9 * 10 ^ m < i := by rw [← he, Nat.pow_succ]; have : 0 < 10 ^ m := Nat.pow_pos (by decide); omega
          have small : (10 : Rat) ^ (n - ((1 : Nat) : Int)) ≤ ((10 ^ m : Nat) : Rat) := by rw [nat]; exact Binary64.ten_le (by omega)
          refine (nothing_between hx (candidate_nat (n := 9 * 10 ^ m) (by omega))).1 ⟨?_, Rat.natCast_lt_natCast.2 below⟩
          rw [Rat.natCast_mul]
          have : ((9 : Nat) : Rat) * (10 : Rat) ^ (n - ((1 : Nat) : Int)) ≤ ((9 : Nat) : Rat) * ((10 ^ m : Nat) : Rat) := Rat.mul_le_mul_of_nonneg_left small (by decide)
          exact Std.le_trans nine this
    · exact hn
    · exfalso
      have ge : ((10 ^ (m + 1) : Nat) : Rat) ≤ (10 : Rat) ^ (n - 1) := by rw [nat]; exact Binary64.ten_le (by omega)
      have c₁ : min (10 ^ (m + 1)) (2 ^ 53) ≤ 2 ^ 53 := Nat.min_le_right _ _
      have c₂ : min (10 ^ (m + 1)) (2 ^ 53) ≤ 10 ^ (m + 1) := Nat.min_le_left _ _
      have c₃ : i < min (10 ^ (m + 1)) (2 ^ 53) := Nat.lt_min.2 ⟨hm₂, hi⟩
      exact (nothing_between hx (candidate_nat c₁)).2 ⟨Std.le_trans (Rat.natCast_le_natCast.2 c₂) (Std.le_trans ge low), Rat.natCast_lt_natCast.2 c₃⟩
  -- all digits of the integer are digits of it, so there are no more than these
  have few : k ≤ m + 1 := by
    refine short (m + 1) (m + 1) i ⟨by omega, by simpa using hm₁, hm₂, ?_⟩
    have : (i : Rat) * ((10 : Nat) : Rat) ^ ((m : Int) + 1 - ((m + 1 : Nat) : Int)) = i := by rw [show (m : Int) + 1 - ((m + 1 : Nat) : Int) = 0 by omega, Rat.zpow_zero, Rat.mul_one]
    rw [this]; exact self
  refine ⟨m + 1 - k, by omega, ?_⟩
  have value : (s : Rat) * (10 : Rat) ^ (n - k) = ((s * 10 ^ (m + 1 - k) : Nat) : Rat) := by
    rw [Rat.natCast_mul, nat]; congr 2; omega
  rw [value] at hx
  generalize s * 10 ^ (m + 1 - k) = v at hx ⊢
  rcases Nat.lt_trichotomy v i with h | h | h
  · exact ((nothing_between hx (candidate_nat (n := v) (by omega))).1 ⟨Std.le_refl _, Rat.natCast_lt_natCast.2 h⟩).elim
  · exact h
  · exact ((nothing_between hx (candidate_nat (n := min v (2 ^ 53)) (Nat.min_le_right _ _))).2 ⟨Rat.natCast_le_natCast.2 (Nat.min_le_left _ _), Rat.natCast_lt_natCast.2 (Nat.lt_min.2 ⟨h, hi⟩)⟩).elim

/-! ## The text of an index -/

theorem int_small {i : Nat} (hi : i < 4294967295) : ((i : Int).natAbs ≤ 2 ^ 53) := by rw [Int.natAbs_natCast]; exact Nat.le_trans (Nat.le_of_lt hi) (by decide)

/-- How Number::toString writes an index: as its decimal digits. -/
theorem index_text {i : Nat} (hi : i < 4294967295) (room : 21 ≤ M.limits.stringLength) : ∃ s, textOfNumber (M := M) (M.numOf (.int i)) = some s ∧ IsDecimal i (M.strUnits s) := by
  have hv : M.numView (M.numOf (.int i)) = .real (i : Rat) := Dates.view_int (n := i) (int_small hi)
  have view {y : M.Number} {v : NumberView} (hy : M.numView y = v) (hn : NumberView.real (i : Rat) ≠ v) : M.numIs (M.numOf (.int i)) y = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, hv, hy]; exact hn
  have nan : M.numIs (M.numOf (.int i)) M.numNaN = false := view M.laws.numView_nan nofun
  unfold textOfNumber
  rw [nan]
  rcases Nat.eq_zero_or_pos i with rfl | h₀
  · -- zero
    have zero : isZero (M.numOf (.int ((0 : Nat) : Int))) = true := by
      unfold isZero
      rw [show M.numIs (M.numOf (.int ((0 : Nat) : Int))) (M.numOf (.int 0)) = true from (M.laws.numIs_iff _ _).2 rfl]; rfl
    rw [zero]
    exact ⟨_, rfl, by rw [M.laws.strUnits_lit]; exact ⟨by decide, by decide, fun _ => rfl, rfl⟩⟩
  have pos : (0 : Rat) < (i : Rat) := Rat.natCast_lt_natCast.2 h₀
  have zero : isZero (M.numOf (.int i)) = false := by
    unfold isZero
    rw [view (v := .real 0) (Dates.view_int (n := 0) (by decide)) (by intro e; injection e with e; rw [e] at pos; exact absurd pos (by decide)), view M.laws.numView_negZero nofun]; rfl
  have less : (M.numLt (M.numOf (.int i)) M.numNegZero || M.numIs (M.numOf (.int i)) (M.numOf .posInf)) = false := by
    rw [view M.laws.numView_of_inf.1 nofun, Bool.or_false, ← Bool.not_eq_true, M.laws.numLt_iff, hv, M.laws.numView_negZero]
    exact fun h => absurd h (Rat.not_lt.2 (Std.le_of_lt pos))
  rw [zero, less]
  have short := M.laws.numDigits_shortest (M.numOf (.int i)) i 10 hv pos (by decide)
  rw [hv] at short
  have hi' : i < 2 ^ 53 := Nat.lt_trans hi (by decide)
  rcases hd : M.numDigits (M.numOf (.int i)) 10 with ⟨n, k, s⟩
  rw [hd] at short
  obtain ⟨z, rfl, hs⟩ := index_digits h₀ hi' (value_self M (Nat.le_of_lt hi')) short
  obtain ⟨⟨hk, hlow, hhigh, _⟩, _⟩ := short
  simp only at hk hlow hhigh
  have hs₀ : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hs; omega
  -- so it has at most ten digits
  have ten : k + z ≤ 10 := by
    refine Nat.le_of_not_lt fun h => ?_
    have h₁ : 10 ^ (k - 1 + z) ≤ i := by rw [Nat.pow_add, ← hs]; exact Nat.mul_le_mul_right _ hlow
    have h₂ : 10 ^ 10 ≤ 10 ^ (k - 1 + z) := Nat.pow_le_pow_right (by decide) (by omega)
    have : (10 : Nat) ^ 10 = 10000000000 := by decide
    omega
  have decimal := IsDecimal.zeros (z := z) (isDecimal_digits s) hs₀
  rw [hs] at decimal
  have units : ∀ u ∈ Prim.digitUnits 10 s ++ List.replicate z 48, u < 65536 := fun u hu => Nat.lt_of_le_of_lt (decimal.1 u hu).2 (by decide)
  have len : (Prim.digitUnits 10 s ++ List.replicate z 48).length ≤ M.limits.stringLength := by
    refine Nat.le_trans ?_ room
    refine Nat.le_of_not_lt fun h => ?_
    -- a longer text is that of a larger number
    have hz := decimal.2.2.1
    have hsp := decimal.2.2.2
    have hall := decimal.1
    have hne := decimal.2.1
    generalize Prim.digitUnits 10 s ++ List.replicate z 48 = us at *
    cases us with
    | nil => exact hne rfl
    | cons u us =>
      by_cases h0 : u = 0x30
      · subst h0
        have := hz rfl
        rw [this] at h; simp at h
      · have h₁ := spelled_ge us (10 * 0 + (u - 0x30))
        rw [List.foldl_cons] at hsp
        rw [hsp] at h₁
        have h₂ := hall u (.head _)
        have h₃ : 1 * 10 ^ 20 ≤ (10 * 0 + (u - 0x30)) * 10 ^ us.length := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by rw [List.length_cons] at h; omega))
        have : (10 : Nat) ^ 20 = 100000000000000000000 := by decide
        omega
  have small : (Nat.ble k (k + z) && Nat.ble (k + z) 21) = true := by rw [Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)]; rfl
  refine ⟨M.strOfUnits (Prim.digitUnits 10 s ++ List.replicate z 48), ?_, by rw [M.laws.strUnits_of _ units]; exact decimal⟩
  show (match Nat.ble k (k + z) && Nat.ble (k + z) 21 with
    | true => match Prim.tooLong M (Prim.digitUnits 10 s ++ List.replicate (k + z - k) 0x30).length with
      | none => some (M.strOfUnits (Prim.digitUnits 10 s ++ List.replicate (k + z - k) 0x30))
      | some _ => none
    | false => none) = _
  rw [small, Nat.add_sub_cancel_left]
  show (match Prim.tooLong M _ with | none => _ | some _ => _) = _
  rw [StringCorrect.tooLong_none len]

/-! ## Which Number such a text is -/

/-- Steps of which every one is known, of an algorithm that only calculates, have come to what they lead to. -/
theorem Straight.ran {S : AlgId → Prop} (hS : Closed P S) (hc : ∀ g q, S g → P.def? g = some (.proc q) → q.onLimit ≠ .throws) {pc : Nat} {v : Value M} (h : Straight P σ a pc L v σ') (ha : S a) : Ran P σ a pc L v σ' := by
  let E : Env M := ⟨P, [], [], 0⟩
  have hE : E.prog = P := rfl
  induction h with
  | @goes σ a pc L v τ p i pc' L' σ' hf h _ ih =>
    refine .own hf ⟨E, hE, ?_⟩ (ih ha)
    have hi := (hS.steps _ _ _ _ ha hf).1
    cases i with
    | eval d e => obtain ⟨w, he, e₁, e₂⟩ := h; exact ⟨w, he E hE, e₁, e₂⟩
    | branch t skip =>
      obtain ⟨e₁, r, ht, e₂⟩ := h
      refine ⟨e₁, ?_⟩
      cases r with
      | true => exact .inl ⟨ht E hE, e₂⟩
      | false => exact .inr ⟨ht E hE, e₂⟩
    | assert t => obtain ⟨ht, e₁, e₂⟩ := h; exact ⟨ht E hE, e₁, e₂⟩
    | jump skip => exact h
    | _ => first | exact h.elim | (cases hi; done)
  | ret hf h => exact .ret hf hE (h E hE)
  | @call σ a pc L v τ p d f args vs σ₁ g ws q us σ₂ w σ₃ hf he _ hr hd _ hb _ _ _ ih₁ ih₂ =>
    have hg := closed_calls hS hc ha hf rfl hE (hr E hE)
    exact .call hf hE (he E hE) (hr E hE) hd hb (ih₁ (by rw [(hS.ids _ _ hg.1 hd).1]; exact hg.1)) (ih₂ ha)

/-- An array index is a decimal text, and the other way round (§6.1.7). -/
theorem arrayIndex_iff {t : M.Str} {i : Nat} : Prim.arrayIndex? t = some i ↔ IsDecimal i (M.strUnits t) ∧ i < 4294967295 := indexBelow 10 4294967295 t i (by decide) (by decide) (by decide)

section
variable (hr : ReadsNumbers P) (hi : ReadsIndices M P)
include hr hi

/-- Number::toString gives the decimal text of an index. -/
theorem writes_index {i : Nat} (h : i < 4294967295) : ∃ s : M.Str, Writes P (.num (M.numOf (.int i))) (.str s) ∧ Prim.arrayIndex? s = some i := by
  obtain ⟨s, hs, hd⟩ := index_text (M := M) h hi.room
  obtain ⟨q, hq, _, hb, v, τ, hst, rfl, _⟩ := Keys.number_text hi.keys (σ := M.empty) hs
  obtain ⟨S, hS, hin, hc⟩ := hr.steady _ (.head _)
  have hid := (hS.ids _ _ hin hq).1
  exact ⟨s, ⟨M.empty, q, τ, hq, Straight.ran hS hc hst (by rw [hid]; exact hin)⟩, arrayIndex_iff.2 ⟨hd, h⟩⟩

/-- StringToNumber gives the index for its text. -/
theorem reads_index {t : M.Str} {i : Nat} (h : Prim.arrayIndex? t = some i) : Reads P t (.num (M.numOf (.int i))) := by
  obtain ⟨bits, hn, j, root, _, hp, hw⟩ := Keys.parsedIndex_is (hi.index t i h)
  obtain ⟨e₁, e₂⟩ := Keys.encode_digits _ (Keys.digits_of_index h)
  have hs : sourceOf t = t := M.laws.strUnits_inj _ _ (by unfold sourceOf; rw [e₂, e₁, M.laws.strUnits_of _ (M.laws.strUnits_lt t)])
  unfold Reads parsedNumber
  rw [hs, hp]
  -- a store with the tree
  let u := (M.alloc M.empty n%"Source Text" [(n%"Text", .text t)]).1
  let σ := (M.alloc M.empty n%"Source Text" [(n%"Text", .text t)]).2
  have made : M.contents σ u = { Contents.none M.toSorts with kind := some n%"Source Text", fields := present [(n%"Text", .text t)] } := (M.laws.alloc_contents ..).trans (ite_eq_left rfl)
  have there : There σ u := there_of_kind (by rw [show M.kind σ u = _ from congrArg Contents.kind made]; exact nofun)
  have text : M.field σ u n%"Text" = .text t := by rw [M.laws.fields_eq, show M.fields σ u = _ from congrArg Contents.fields made]; rfl
  obtain ⟨_, table, r, n', q, vs, ht, hru, hd, _, _, hb, v, τ, hst, _, rfl⟩ := Keys.whole_gives hi.keys bits hw hn σ u
  obtain ⟨S, hS, hin, hc⟩ := hr.rules _ _ _ _ ht hru
  have hid := (hS.ids _ _ hin hd).1
  exact ⟨σ, u, table, r, n', q, vs, σ, τ, there, text, ht, hru, hd, hb, Straight.ran hS hc hst (by rw [hid]; exact hin)⟩

omit hr hi in
theorem isIndex_num {i : Nat} (h : i < 4294967295) : indexIn (.num (M.numOf (.int i)) : Value M) = some i := by
  have hm : Prim.intOfNum (M.numOf (.int i)) = some (i : Int) := by unfold Prim.intOfNum; rw [Dates.math_int (int_small h)]
  have hz : M.numIs (M.numOf (.int i)) M.numNegZero = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, Dates.view_int (int_small h), M.laws.numView_negZero]; exact nofun
  unfold indexIn
  simp only [hz, hm]

/-- spec 010 FR12 (§6.1.7, §7.1.21): below 2^32 - 1, the index that a text is, as the steps read it, is the array index. -/
theorem index_iff {t : M.Str} {i : Nat} (h : i < 4294967295) : indexIn (canonOf P t) = some i ↔ Prim.arrayIndex? t = some i := by
  obtain ⟨s, hw, hs⟩ := writes_index hr hi h
  constructor
  · intro hc
    -- the value has come from some steps
    have hv : ∃ v, Canonical P t v := Classical.byContradiction fun hn => by unfold canonOf at hc; rw [dite_eq_right hn] at hc; cases hc
    obtain ⟨v, hv⟩ := hv
    obtain rfl := canonOf_eq hr hv
    unfold Canonical at hv
    split at hv
    · next e => rw [hv] at hc; unfold indexIn at hc; rw [show M.numIs M.numNegZero M.numNegZero = true from (M.laws.numIs_iff _ _).2 rfl] at hc; cases hc
    · obtain ⟨x, s', hx, hs', e⟩ := hv
      obtain ⟨y, rfl⟩ := reads_number hr.settled hx
      obtain ⟨t', rfl⟩ := writes_text hr.settled hs'
      cases he : isSame (.str t' : Value M) (.str t) with
      | false => rw [he] at e; rw [e] at hc; cases hc
      | true =>
        rw [he] at e
        have e : canonOf P t = .num y := e
        rw [e] at hc
        obtain rfl : t' = t := M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 he)
        -- it is the Number of the index
        have hy : y = M.numOf (.int i) := by
          refine M.laws.numView_inj _ _ ?_
          rw [Dates.view_int (int_small h)]
          unfold indexIn at hc
          split at hc
          · next hz hn =>
            cases hc
            rcases index_cases hn with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j, e, _, _, _, hm⟩
            · exact absurd h (Int.not_lt.2 (Int.natCast_nonneg i))
            · rw [hz] at h; cases h
            · obtain rfl : i = j := Int.ofNat.inj e
              have hmath := M.laws.numMath_eq y
              rw [hm] at hmath
              cases hv : M.numView y with
              | real q =>
                rw [hv] at hmath
                have := congrArg Math.rat? (Option.some.inj hmath)
                rw [Math.rat?_ofRat] at this
                rw [Option.some.inj this]
              | negZero => exact absurd ((M.laws.numIs_iff _ _).2 (hv.trans M.laws.numView_negZero.symm)) (by rw [hz]; exact nofun)
              | _ => rw [hv] at hmath; cases hmath
          · cases hc
        subst hy
        have := writes_one hr.settled (x := .num (M.numOf (.int i))) rfl hw hs' rfl
        cases this; exact hs
  · intro ht
    obtain rfl : s = t := M.laws.strUnits_inj _ _ (IsDecimal.unique (arrayIndex_iff.1 hs).1 (arrayIndex_iff.1 ht).1)
    have hx := reads_index hr hi ht
    have hm : M.strIs s (M.strLit u%"-0") = false := by
      rw [← Bool.not_eq_true, M.laws.strIs_iff, M.laws.strUnits_lit]
      intro e
      have := (Keys.digits_of_index ht) 0x2D (by rw [e]; exact .head _)
      omega
    have : Canonical P s (.num (M.numOf (.int i))) := by
      unfold Canonical
      rw [hm]
      refine ⟨_, _, hx, hw, ?_⟩
      rw [show isSame (.str s : Value M) (.str s) = true from (M.laws.strIs_iff _ _).2 rfl]; rfl
    rw [← canonOf_eq hr this]
    exact isIndex_num h

end

/-! ## The keys of a String object (§10.4.3.3) -/

/-- What is an index of a String is a key that is one, and the other way round. -/
theorem unitOf_index (hr : ReadsNumbers P) (hi : ReadsIndices M P) {s : M.Str} (hs : M.strLength s ≤ 4294967295) {k : Key M.toSorts} :
    unitOf P s k ≠ none ↔ ∃ t i, k = .str t ∧ Prim.arrayIndex? t = some i ∧ i < M.strLength s := by
  cases k with
  | sym x => exact ⟨fun h => absurd rfl h, fun ⟨_, _, e, _⟩ => by cases e⟩
  | str t =>
    constructor
    · intro h
      cases hx : indexIn (canonOf P t) with
      | none => exact absurd (unit_none hx) h
      | some i =>
        by_cases hlt : i < M.strLength s
        · exact ⟨t, i, rfl, (index_iff hr hi (Nat.lt_of_lt_of_le hlt hs)).1 hx, hlt⟩
        · exact absurd (unitOf_none fun j hj => by rw [hx] at hj; cases hj; exact Nat.le_of_not_lt hlt) h
    · rintro ⟨t', i, e, ht, hlt⟩
      cases e
      rw [unitOf_at ((index_iff hr hi (Nat.lt_of_lt_of_le hlt hs)).2 ht) hlt]; exact nofun

/-- The key that is the text of an index. -/
noncomputable def textOf (P : Machine.Program) (M : Model) (i : Nat) : M.Str := open Classical in if h : ∃ s : M.Str, Writes P (.num (M.numOf (.int i))) (.str s) ∧ Prim.arrayIndex? s = some i then h.choose else M.strLit u%""

theorem textOf_is (hr : ReadsNumbers P) (hi : ReadsIndices M P) {i : Nat} (h : i < 4294967295) : Writes P (.num (M.numOf (.int i)) : Value M) (.str (textOf P M i)) ∧ Prim.arrayIndex? (textOf P M i) = some i := by
  have he := writes_index (M := M) hr hi h
  unfold textOf
  rw [dite_eq_left he]; exact he.choose_spec

/-- A text with this index is that one. -/
theorem textOf_unique (hr : ReadsNumbers P) (hi : ReadsIndices M P) {i : Nat} (h : i < 4294967295) {t : M.Str} (ht : Prim.arrayIndex? t = some i) : t = textOf P M i :=
  M.laws.strUnits_inj _ _ (IsDecimal.unique (arrayIndex_iff.1 ht).1 (arrayIndex_iff.1 (textOf_is hr hi h).2).1)

section
variable {H : HostOps M} (s : Setting M P H) {σ₀ : M.Store} {L₀ : Locals M}
include s

/-- ToIntegerOrInfinity (§7.1.5) of an array index. -/
theorem toIntegerOrInfinity_returns (hl : PassesOn P H (specs P) n%"ToIntegerOrInfinity") : ReturnsWell P H (specs P) n%"ToIntegerOrInfinity" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ToIntegerOrInfinity") (by decide)
  by_cases hv : ReadsNumbers P ∧ ReadsIndices M P ∧ ∃ (t : M.Str) (i : Nat), v = .str t ∧ Prim.arrayIndex? t = some i
  case neg => exact .anything fun r σ' => s.post (a := n%"ToIntegerOrInfinity") (by decide) rfl rfl fun _ _ _ h₁ h₂ t i e ht => absurd ⟨h₁, h₂, t, i, (List.cons.inj e).1, ht⟩ hv
  obtain ⟨hr, hi, t, i, rfl, ht⟩ := hv
  have hlt := (arrayIndex_iff.1 ht).2
  have post_ {r : Value M} {σ' : M.Store} (hk : Keeps σ₀ σ') (h : ∀ x y, r = .completion n%"normal" x y → x = Prim.nat i) : (specs P).post n%"ToIntegerOrInfinity" (initialLocals [.str t] 3) σ₀ r σ' :=
    s.post (a := n%"ToIntegerOrInfinity") (by decide) rfl rfl fun x y e _ _ t' i' e' ht' => by
      cases e'
      rw [ht] at ht'; cases ht'
      exact ⟨h x y e, hk⟩
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c y e => ?_) fun t u x e ht => .inr (s.post (a := n%"ToIntegerOrInfinity") (by decide) rfl rfl fun x' y' e' => by rw [e] at e'; injection e' with e' _ _; exact absurd e' ht)
  subst e
  obtain ⟨hx, hk⟩ : Reads P t c ∧ Keeps σ₀ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl hr t rfl
  obtain rfl := reads_one hr.settled (reads_index hr hi ht) hx rfl
  have hv : M.numView (M.numOf (.int i)) = .real (i : Rat) := Dates.view_int (int_small hlt)
  have hm : M.numMath (M.numOf (.int i)) = some (.int i) := Dates.math_int (int_small hlt)
  have view {y : M.Number} {v : NumberView} (hy : M.numView y = v) (hn : NumberView.real (i : Rat) ≠ v) : M.numIs (M.numOf (.int i)) y = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, hv, hy]; exact hn
  let L : Locals M := setLocal (setLocal (initialLocals [.str t] 3) 2 (.completion n%"normal" (.num (M.numOf (.int i))) y)) 1 (.num (M.numOf (.int i)))
  refine .branch s.answers (at_ 2) (fun E σ₂ _ hb => ?_) fun E σ₂ _ hb => ?_
  · -- it is zero
    have hz : (M.numIs (M.numOf (.int i)) M.numNaN || (M.numIs (M.numOf (.int i)) (M.numOf (.int 0)) || (M.numIs (M.numOf (.int i)) M.numNegZero || false))) = true := by
      have hb : Res.ok (isAmong (.num (M.numOf (.int i))) [.num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero]) σ₁ = .ok true σ₂ := hb
      injection hb with hb
      rw [isAmong_eq] at hb; exact hb
    obtain rfl : σ₂ = σ₁ := by have hb : Res.ok _ σ₁ = Res.ok true σ₂ := hb; injection hb with _ hb; exact hb.symm
    rw [view M.laws.numView_nan nofun, view M.laws.numView_negZero nofun, Bool.false_or, Bool.or_false, Bool.or_false, M.laws.numIs_iff, hv, Dates.view_int (n := 0) (by decide)] at hz
    have h0 : i = 0 := by injection hz with hz; exact Rat.natCast_inj.1 hz
    subst h0
    refine .gives (at_ 3) rfl fun _ r _ he _ _ => post_ hk fun x y e => ?_
    subst e
    have he : toCompletion (.ok (Prim.int 0) σ₂) = .ok (.completion n%"normal" x y) σ₂ := he
    cases he; rfl
  · obtain rfl : σ₂ = σ₁ := by have hb : Res.ok _ σ₁ = Res.ok false σ₂ := hb; injection hb with _ hb; exact hb.symm
    refine .no s.answers (at_ 4) (fun E _ => ?_) (.no s.answers (at_ 6) (fun E _ => ?_) (.ret (at_ 8) fun E r σ₃ _ he _ _ => ?_))
    · show Res.ok (M.numIs (M.numOf (.int i)) (M.numOf .posInf)) σ₂ = _
      rw [view M.laws.numView_of_inf.1 nofun]
    · show Res.ok (M.numIs (M.numOf (.int i)) (M.numOf .negInf)) σ₂ = _
      rw [view M.laws.numView_of_inf.2 nofun]
    · have hy (L : Locals M) (h1 : local? L 1 = .num (M.numOf (.int i))) : Machine.eval E L (.asCompletion (.prim .truncate [.prim .toMath [.var 1]])) σ₂ = .ok (.normal (Prim.nat i)) σ₂ := by
        have h₁ : Machine.eval E L (.prim .toMath [.var 1]) σ₂ = .ok (Prim.nat i) σ₂ := by
          show runPrim .toMath E (prependTo (local? L 1) (.ok [] σ₂)) = _
          rw [h1]
          show Prim.defined (M.numMath (M.numOf (.int i))) σ₂ = _
          rw [hm]; rfl
        show toCompletion (Machine.eval E L (.prim .truncate [.prim .toMath [.var 1]]) σ₂) = _
        rw [Dates.eval_prim (vs := [Prim.nat i]) (Dates.evalArgs_one h₁ rfl)]
        rfl
      rw [hy _ rfl] at he
      cases he
      exact post_ hk fun x y e => by cases e; rfl

/-! ### The loops of [[OwnPropertyKeys]] -/

/-- What the loops don't write: the object, the List of keys, the String and its length. -/
structure Listing (L : Locals M) (o l : Ref) (txt : M.Str) : Prop where
  size : L.size = 8
  object : local? L 0 = .obj o
  keys : local? L 1 = .list l
  text : local? L 2 = .str txt
  length : local? L 3 = Prim.nat (M.strLength txt)

omit s in
theorem Listing.set {L : Locals M} {o l : Ref} {txt : M.Str} (h : Listing L o l txt) (i : Nat) (v : Value M) (hi : 4 ≤ i := by decide) : Listing (setLocal L i v) o l txt :=
  ⟨(size_setLocal _ _ _).trans h.size, (local_set (by omega)).trans h.object, (local_set (by omega)).trans h.keys, (local_set (by omega)).trans h.text, (local_set (by omega)).trans h.length⟩

/-- Step 5: "For each integer _i_ such that 0 ≤ _i_ < _len_, in ascending order, … Append ! ToString(𝔽(_i_)) to _keys_." -/
theorem index_keys (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o l : Ref} {txt : M.Str} (hn : o ≠ l) (hlen : M.strLength txt ≤ 4294967295)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Listing L o l txt → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o →
      M.elems σ' l = (List.range (M.strLength txt)).map (fun i => .str (textOf P M i)) → FineFor P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" False L₀ σ₀ n b 10 L σ') :
    ∀ (n i m : Nat) (b : M.Store) (L : Locals M) σ, i + m = M.strLength txt → Listing L o l txt → local? L 6 = .interval i m false → M.kind σ l ≠ none → M.contents σ o = M.contents σ₀ o →
      There σ₀ o → M.elems σ l = (List.range i).map (fun i => .str (textOf P M i)) → FineFor P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" False L₀ σ₀ n b 5 L σ := by
  have at_ := s.has.fetch (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide)
  intro n
  induction n with
  | zero => intros; exact trivial
  | succ n ih =>
    intro i m b L σ him hL h6 hk ho there he
    refine .next (at_ 5) (fun v rest hv => ?_) fun hv => ?_
    · rw [h6] at hv
      cases m with
      | zero => cases hv
      | succ m =>
        obtain ⟨rfl, rfl⟩ : v = Prim.nat i ∧ rest = .interval ((i : Int) + 1) m false := by cases hv; exact ⟨rfl, rfl⟩
        have hlt : i < 4294967295 := by omega
        have hL₁ := (hL.set 6 (.interval (i + 1) m false)).set 4 (Prim.nat i)
        have hargs (E : Env M) : evalArgs E (setLocal (setLocal L 6 (.interval (i + 1) m false)) 4 (Prim.nat i)) [.prim .toNumber [.var 4]] σ = .ok [.num (M.numOf (.int i))] σ := by
          refine Dates.evalArgs_one ?_ rfl
          show runPrim .toNumber E (prependTo (local? (setLocal (setLocal L 6 (.interval (i + 1) m false)) 4 (Prim.nat i)) 4) (.ok [] σ)) = _
          rw [local?_same _ (by rw [size_setLocal, hL.size]; decide)]; rfl
        refine s.named (at_ 6) (by decide) rfl rfl rfl rfl hargs fun r σ₁ b₁ _ _ h => ?_
        refine .surely s.answers (at_ 7) (v := r) (local?_same _ (Nat.lt_of_lt_of_eq (by decide) hL₁.size.symm)) fun c y e => ?_
        subst e
        obtain ⟨hw, hk₁⟩ : Writes P (.num (M.numOf (.int i))) c ∧ Keeps σ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl hr _ rfl
        have ht := textOf_is (M := M) hr hi hlt
        obtain rfl : c = .str (textOf P M i) := writes_one hr.settled rfl hw ht.1 (by obtain ⟨_, rfl⟩ := writes_text hr.settled hw; rfl)
        have hL₂ := (hL₁.set 7 (.completion n%"normal" (.str (textOf P M i)) y)).set 7 (.str (textOf P M i))
        generalize hL' : setLocal (setLocal (setLocal (setLocal L 6 (.interval (i + 1) m false)) 4 (Prim.nat i)) 7 (.completion n%"normal" (.str (textOf P M i)) y)) 7 (.str (textOf P M i)) = L' at hL₂
        have h7 : local? L' 7 = .str (textOf P M i) := by rw [← hL']; exact local?_same _ (Nat.lt_of_lt_of_eq (by decide) ((size_setLocal _ _ _).trans hL₁.size).symm)
        have h6' : local? L' 6 = .interval (i + 1) m false := by
          rw [← hL', local_set (by decide), local_set (by decide), local_set (by decide)]; exact local?_same _ (by rw [hL.size]; decide)
        refine .acts s.answers (at_ 8) nofun nofun (vs := [.str (textOf P M i), .list l]) (fun E => (args_are [7, 1]).trans (by show Res.ok [local? L' 7, local? L' 1] σ₁ = _; rw [h7, hL₂.keys])) fun E cx σ₂ cx' hr' _ => ?_
        cases hr'
        refine ⟨False.elim, .loop (at_ 9) ?_⟩
        have hc : M.contents σ₁ l = M.contents σ l := hk₁ l (there_of_kind hk)
        have hp := pushed (σ := σ₁) (vs := M.elems σ l) (by rw [show M.kind σ₁ l = M.kind σ l from congrArg Contents.kind hc]; exact hk) (congrArg Contents.elems hc) (.str (textOf P M i))
        refine ih (i + 1) m _ L' _ (by omega) hL₂ h6' hp.1 ((push_other hn).trans ((hk₁ o (fun e => there (ho.symm.trans e))).trans ho)) there ?_
        rw [hp.2, he, List.range_succ, List.map_append]; rfl
    · rw [h6] at hv
      cases m with
      | zero => exact next _ b L σ hL hk ho (by rw [he, ← him, Nat.add_zero])
      | succ _ => cases hv

/-- Step 6: "For each own property key _P_ of _O_ such that _P_ is an array index and ! ToIntegerOrInfinity(_P_) ≥ _len_, … Append _P_ to _keys_." No index below the length is in the store, so these are all. -/
theorem behind_keys (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o l : Ref} {txt : M.Str} {ks : List (Value M)} (hn : o ≠ l)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Listing L o l txt → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o → M.elems σ' l = ks →
      FineFor P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" False L₀ σ₀ n b 18 L σ') :
    ∀ (n : Nat) (rest done : List (Value M)) (b : M.Store) (L : Locals M) σ, done ++ rest = ks → (∀ v ∈ rest, ∃ (t : M.Str) (i : Nat), v = .str t ∧ Prim.arrayIndex? t = some i ∧ M.strLength txt ≤ i) → Listing L o l txt →
      local? L 6 = .rest rest → M.kind σ l ≠ none → M.contents σ o = M.contents σ₀ o → There σ₀ o → M.elems σ l = done →
      FineFor P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" False L₀ σ₀ n b 11 L σ := by
  have at_ := s.has.fetch (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide)
  intro n
  induction n with
  | zero => intros; exact trivial
  | succ n ih =>
    intro rest done b L σ hks hall hL h6 hk ho there he
    refine .next (at_ 11) (fun v rest' hv => ?_) fun hv => ?_
    · rw [h6] at hv
      cases rest with
      | nil => cases hv
      | cons w rest =>
        cases hv
        obtain ⟨t, i, rfl, ht, hle⟩ := hall _ (.head _)
        have hL₁ := (hL.set 6 (.rest rest)).set 5 (.str t)
        have hargs (E : Env M) : evalArgs E (setLocal (setLocal L 6 (.rest rest)) 5 (.str t)) [.var 5] σ = .ok [.str t] σ := by
          refine (args_are [5]).trans ?_
          show Res.ok [local? (setLocal (setLocal L 6 (.rest rest)) 5 (.str t)) 5] σ = _
          rw [local?_same _ (by rw [size_setLocal, hL.size]; decide)]
        refine s.named (at_ 12) (by decide) rfl rfl rfl rfl hargs fun r σ₁ b₁ _ _ h => ?_
        refine .surely s.answers (at_ 13) (v := r) (local?_same _ (Nat.lt_of_lt_of_eq (by decide) hL₁.size.symm)) fun c y e => ?_
        subst e
        obtain ⟨rfl, hk₁⟩ : c = Prim.nat i ∧ Keeps σ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl hr hi t i rfl ht
        have hL₂ := (hL₁.set 7 (.completion n%"normal" (Prim.nat i) y)).set 7 (Prim.nat i)
        generalize hL' : setLocal (setLocal (setLocal (setLocal L 6 (.rest rest)) 5 (.str t)) 7 (.completion n%"normal" (Prim.nat i) y)) 7 (Prim.nat i) = L' at hL₂
        have h7 : local? L' 7 = Prim.nat i := by rw [← hL']; exact local?_same _ (Nat.lt_of_lt_of_eq (by decide) ((size_setLocal _ _ _).trans hL₁.size).symm)
        have h5 : local? L' 5 = .str t := by
          rw [← hL', local_set (by decide), local_set (by decide)]; exact local?_same _ (by rw [size_setLocal, hL.size]; decide)
        have h6' : local? L' 6 = .rest rest := by
          rw [← hL', local_set (by decide), local_set (by decide), local_set (by decide)]; exact local?_same _ (by rw [hL.size]; decide)
        refine .no s.answers (at_ 14) (fun E _ => ?_) ?_
        · show negate (test E L' (.compare .ge (.var 7) (.var 3)) σ₁) = _
          rw [compare_is (v := Prim.nat i) (w := Prim.nat (M.strLength txt)) (r := true) ?_ ?_ ?_]
          · rfl
          · show readLocal (local? L' 7) σ₁ = _; rw [h7]; rfl
          · show readLocal (local? L' 3) σ₁ = _; rw [hL₂.length]; rfl
          · show Except.ok (!Math.lt (.int i) (.int (M.strLength txt))) = _
            rw [intLt_nat, decide_eq_false (Nat.not_lt.2 hle)]; rfl
        refine .acts s.answers (at_ 16) nofun nofun (vs := [.str t, .list l]) (fun E => (args_are [5, 1]).trans (by show Res.ok [local? L' 5, local? L' 1] σ₁ = _; rw [h5, hL₂.keys])) fun E cx σ₂ cx' hr' _ => ?_
        cases hr'
        refine ⟨False.elim, .loop (at_ 17) ?_⟩
        have hc : M.contents σ₁ l = M.contents σ l := hk₁ l (there_of_kind hk)
        have hp := pushed (σ := σ₁) (vs := M.elems σ l) (by rw [show M.kind σ₁ l = M.kind σ l from congrArg Contents.kind hc]; exact hk) (congrArg Contents.elems hc) (.str t)
        exact ih rest (done ++ [.str t]) _ L' _ (by rw [List.append_assoc]; exact hks) (fun v hv => hall v (.tail _ hv)) hL₂ h6' hp.1 ((push_other hn).trans ((hk₁ o (fun e => there (ho.symm.trans e))).trans ho)) there
          (by rw [hp.2, he])
    · rw [h6] at hv
      cases rest with
      | nil => exact next _ b L σ hL hk ho (by rw [he, ← hks, List.append_nil])
      | cons _ _ => cases hv

/-! ### The keys together -/

omit s in
/-- What is among the array indices of some keys. -/
theorem indexKeys_mem : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)) (p : Nat × Value M), p ∈ Prim.indexKeys ks acc → p ∈ acc ∨ ∃ t : M.Str, p.2 = .str t ∧ Prim.arrayIndex? t = some p.1 ∧ Key.str t ∈ ks
  | [], _, _, h => .inl h
  | .sym _ :: ks, acc, p, h => (indexKeys_mem ks acc p h).imp id fun ⟨t, h₁, h₂, h₃⟩ => ⟨t, h₁, h₂, .tail _ h₃⟩
  | .str t :: ks, acc, p, h => by
    unfold Prim.indexKeys at h
    split at h
    · next n hn =>
      rcases indexKeys_mem ks _ p h with h | ⟨t', h₁, h₂, h₃⟩
      · rcases List.mem_cons.1 ((perm_insert acc).mem_iff.1 h) with rfl | h
        · exact .inr ⟨t, rfl, hn, .head _⟩
        · exact .inl h
      · exact .inr ⟨t', h₁, h₂, .tail _ h₃⟩
    · exact (indexKeys_mem ks acc p h).imp id fun ⟨t, h₁, h₂, h₃⟩ => ⟨t, h₁, h₂, .tail _ h₃⟩

omit s in
/-- Values that are some keys in another order are keys. -/
theorem keys_of_perm {vs : List (Value M)} {ks : List (Key M.toSorts)} (h : vs.Perm (ks.map Key.val)) : ∃ ks' : List (Key M.toSorts), vs = ks'.map Key.val ∧ ks'.Perm ks := by
  have back : ∀ ks : List (Key M.toSorts), (ks.map Key.val).filterMap Val.key? = ks := fun ks => by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons, List.filterMap_cons, key_key, ih]
  refine ⟨vs.filterMap Val.key?, ?_, by have := h.filterMap Val.key?; rwa [back] at this⟩
  have all : ∀ v ∈ vs, ∃ k : Key M.toSorts, v = k.val := fun v hv => by
    obtain ⟨k, _, e⟩ := List.mem_map.1 (h.mem_iff.1 hv); exact ⟨k, e.symm⟩
  clear h
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨k, rfl⟩ := all v (.head _)
    rw [List.filterMap_cons, key_key, List.map_cons, ← ih fun v hv => all v (.tail _ hv)]

omit s in
/-- The indices of the String and the keys in the store are the keys of a String object, each once. -/
theorem string_keys (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o : Ref} {txt : M.Str} (hm : M.field σ₀ o n%"GetOwnProperty" = .alg n%"String exotic object.[[GetOwnProperty]]")
    (hs : M.field σ₀ o n%"StringData" = .str txt) (hlen : M.strLength txt ≤ 4294967295) (apart : ∀ k, indexOf P σ₀ o k ≠ none → M.prop σ₀ o k = none) (once : (M.propKeys σ₀ o).Nodup) {vs : List (Value M)}
    (hp : vs.Perm ((M.propKeys σ₀ o).map Key.val)) :
    ∃ ks : List (Key M.toSorts), (List.range (M.strLength txt)).map (fun i => .str (textOf P M i)) ++ vs = ks.map Key.val ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ own P σ₀ o k ≠ none := by
  obtain ⟨ks, rfl, hks⟩ := keys_of_perm hp
  have stored (k : Key M.toSorts) : k ∈ ks ↔ M.prop σ₀ o k ≠ none := by
    rw [hks.mem_iff, ← Option.isSome_iff_ne_none, M.laws.prop_isSome, List.any_eq_true]
    exact ⟨fun h => ⟨k, h, key_refl k⟩, fun ⟨k', h, e⟩ => key_eq e ▸ h⟩
  have units (k : Key M.toSorts) : k ∈ (List.range (M.strLength txt)).map (fun i => Key.str (textOf P M i)) ↔ indexOf P σ₀ o k ≠ none := by
    rw [indexOf_string hm hs, unitOf_index hr hi hlen, List.mem_map]
    constructor
    · rintro ⟨i, h, rfl⟩
      have h := List.mem_range.1 h
      exact ⟨_, i, rfl, (textOf_is hr hi (Nat.lt_of_lt_of_le h hlen)).2, h⟩
    · rintro ⟨t, i, rfl, ht, h⟩
      exact ⟨i, List.mem_range.2 h, by rw [textOf_unique hr hi (Nat.lt_of_lt_of_le h hlen) ht]⟩
  refine ⟨(List.range (M.strLength txt)).map (fun i => Key.str (textOf P M i)) ++ ks, by rw [List.map_append, List.map_map]; rfl, List.nodup_append.2 ⟨?_, hks.nodup_iff.2 once, fun k hk k' hk' e => ?_⟩, fun k => ?_⟩
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i j} h₁ h₂ hne e => hne ?_) List.nodup_range)
    have h₁ := (textOf_is (M := M) hr hi (Nat.lt_of_lt_of_le (List.mem_range.1 h₁) hlen)).2
    have h₂ := (textOf_is (M := M) hr hi (Nat.lt_of_lt_of_le (List.mem_range.1 h₂) hlen)).2
    injection e with e
    rw [e, h₂] at h₁
    exact (Option.some.inj h₁).symm
  · subst e; exact (stored k).1 hk' (apart k ((units k).1 hk))
  · rw [List.mem_append, units, stored, ne_eq, ne_eq, ne_eq, own_none, Classical.not_and_iff_not_or_not]; exact or_comm

/-- The [[OwnPropertyKeys]] of String objects (§10.4.3.3). -/
theorem stringOwnPropertyKeys_returns (hl : PassesOn P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]") : ReturnsWell P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  by_cases hv : ∃ (o : Ref) (txt : M.Str), v = .obj o ∧ IsString P σ₀ o ∧ (∀ k, indexOf P σ₀ o k ≠ none → M.prop σ₀ o k = none) ∧ M.field σ₀ o n%"StringData" = .str txt ∧ M.strLength txt ≤ 4294967295 ∧
    ReadsIndices M P ∧ (M.propKeys σ₀ o).Nodup
  case neg => exact .anything fun r σ' => s.post (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide) rfl rfl fun _ _ _ o txt e h₁ h₂ h₃ h₄ h₅ h₆ => absurd ⟨o, txt, (List.cons.inj e).1, h₁, h₂, h₃, h₄, h₅, h₆⟩ hv
  obtain ⟨o, txt, rfl, hstr, apart, hs, hle, hi, once⟩ := hv
  have hr := hstr.1
  have there : There σ₀ o := there_of_field (f := n%"StringData") (by rw [hs]; exact nofun)
  refine .eval s.answers (at_ 0) fun E v σ' _ hv => ?_
  obtain ⟨l, rfl, hnew, hk, hl⟩ : ∃ r, v = .list r ∧ M.contents σ₀ r = .none M.toSorts ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = [] := newList_ok (show Prim.newList [] σ₀ = .ok v σ' from hv)
  have hg : Grows σ₀ σ' := grows_ok newList_adds (show Prim.newList [] σ₀ = .ok _ σ' from hv)
  have hn : o ≠ l := by rintro rfl; exact there hnew
  have hs' : M.field σ' o n%"StringData" = .str txt := (Properties.kept_field hg.keeps there _).trans hs
  refine .read s.answers (at_ 1) rfl fun E v hE he => ?_
  obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) rfl rfl he
  rw [hs']
  refine .sure s.answers (at_ 2) rfl fun _ _ _ => .evals s.answers (at_ 3) (v := Prim.nat (M.strLength txt)) (σ₁ := σ') (fun E _ => rfl)
    (.evals s.answers (at_ 4) (v := .interval 0 (M.strLength txt) false) (σ₁ := σ') (fun E _ => ?_) ?_)
  · have h := Dates.eval_prim (E := E) (L := setLocal (setLocal (setLocal (initialLocals [.obj o] 8) 1 (.list l)) 2 (.str txt)) 3 (Prim.nat (M.strLength txt))) (σ := σ') (p := .integersFromTo)
      (Dates.evalArgs_two (e := .lit (.math 0 1)) (f := .prim .sub [.var 3, .lit (.math 1 1)]) (v := Dates.int 0) rfl (Dates.eval_sub (a := M.strLength txt) (b := 1) rfl rfl))
    refine (congrArg elementsOf h).trans ?_
    show Res.ok (Val.interval 0 ((M.strLength txt : Int) - 1 - 0 + 1).toNat false) σ' = _
    congr 2; omega
  -- what the store has before the first loop
  refine index_keys s hr hi hn hle (next := fun n b L σ₁ hL hk ho he => ?_) n 0 (M.strLength txt) _ _ σ' (Nat.zero_add _) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hk (hg.keeps o there) there hl
  -- the array indices in the store
  refine .eval s.answers (at_ 10) fun E v σ₂ _ hv => ?_
  obtain ⟨rfl, hg₂⟩ := keys_ok (f := fun ks => Prim.reverseKeys (Prim.indexKeys ks []) []) (fun _ _ => rfl) hL.object hv
  have ho₂ : M.contents σ₂ o = M.contents σ₀ o := (hg₂.keeps o (fun e => there (ho.symm.trans e))).trans ho
  have hl₂ : M.contents σ₂ l = M.contents σ₁ l := hg₂.keeps l (there_of_kind hk)
  rw [show M.propKeys σ₁ o = M.propKeys σ₀ o from congrArg Contents.propKeys ho]
  refine behind_keys s hr hi hn (next := fun n b L σ₃ hL hk ho he => ?_) n _ _ b _ σ₂ rfl (fun v hv => ?_) (hL.set 6 _) (local?_same _ (by rw [hL.size]; decide))
    (by rw [show M.kind σ₂ l = M.kind σ₁ l from congrArg Contents.kind hl₂]; exact hk) ho₂ there ((congrArg Contents.elems hl₂).trans he)
  rotate_left
  · -- none of them is an index of the String
    rw [reverseKeys_eq, List.append_nil, List.mem_reverse, List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨t, e, ht, hmem⟩ := (indexKeys_mem _ _ _ hp).resolve_left List.not_mem_nil
    refine ⟨t, p.1, e, ht, Nat.le_of_not_lt fun hlt => ?_⟩
    have := apart (.str t) (by rw [indexOf_string hstr.2.1 hs]; exact (unitOf_index hr hi hle).2 ⟨t, p.1, rfl, ht, hlt⟩)
    have := M.laws.prop_isSome σ₀ o (.str t)
    rw [‹M.prop σ₀ o (.str t) = none›, List.any_eq_true.2 ⟨_, hmem, key_refl _⟩] at this
    cases this
  -- the other keys
  have hw (L : Locals M) (w : Value M) (h : Listing L o l txt) : Listing (setLocal L 6 w) o l txt ∧ local? L 0 = .obj o := ⟨h.set 6 w, h.object⟩
  have hQ (L : Locals M) (v w : Value M) (h : Listing L o l txt) : Listing (setLocal (setLocal L 6 w) 5 v) o l txt ∧ 5 < L.size ∧ 6 < L.size ∧ local? L 1 = .list l :=
    ⟨(h.set 6 w).set 5 v, by rw [h.size]; decide, by rw [h.size]; decide, h.keys⟩
  refine s.parts (y := .ownStringKeys) (f := Prim.stringKeys) (fun _ _ => rfl) (at_ 18) (at_ 19) (at_ 20) (at_ 21) hn there (by decide) hQ hw hL hk ho he fun n b L σ₄ hL hk ho he => ?_
  refine s.parts (y := .ownSymbolKeys) (f := Prim.symbolKeys) (fun _ _ => rfl) (at_ 22) (at_ 23) (at_ 24) (at_ 25) hn there (by decide) hQ hw hL hk ho he fun n b L σ₅ hL hk ho he => ?_
  refine .gives (at_ 26) rfl fun E r _ hr' _ _ => ?_
  have hr' : toCompletion (readLocal (local? L 1) σ₅) = .ok r σ₅ := hr'
  rw [hL.keys] at hr'
  cases hr'
  refine s.post (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide) rfl rfl fun x y e o' txt' e' _ _ hs₁ _ _ _ => ?_
  cases e; cases e'
  rw [hs] at hs₁; cases hs₁
  obtain ⟨ks, hks, h₁, h₂⟩ := string_keys hr hi hstr.2.1 hs hle apart once (((List.reverse_perm _).append_right _).trans (keys_perm (M.propKeys σ₀ o) []))
  refine ⟨l, ks, rfl, ?_, h₁, h₂⟩
  rw [he, reverseKeys_eq, List.append_nil, List.append_assoc, List.append_assoc]
  exact hks

end

end EcmaEngine.Invariants
