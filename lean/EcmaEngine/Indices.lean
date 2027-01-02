import Ecma.Terms
import EcmaEngine.Numerals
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

theorem int_small {i : Nat} (hi : i < 9007199254740992) : ((i : Int).natAbs ≤ 2 ^ 53) := by rw [Int.natAbs_natCast]; exact Nat.le_trans (Nat.le_of_lt hi) (by decide)

/-- How Number::toString writes an integer index: as its decimal digits. -/
theorem index_text {i : Nat} (hi : i < 9007199254740992) (room : 21 ≤ M.limits.stringLength) : ∃ s, textOfNumber (M := M) (M.numOf (.int i)) = some s ∧ IsDecimal i (M.strUnits s) := by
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
  have hi' : i < 2 ^ 53 := hi
  rcases hd : M.numDigits (M.numOf (.int i)) 10 with ⟨n, k, s⟩
  rw [hd] at short
  obtain ⟨z, rfl, hs⟩ := index_digits h₀ hi' (value_self M (Nat.le_of_lt hi')) short
  obtain ⟨⟨hk, hlow, hhigh, _⟩, _⟩ := short
  simp only at hk hlow hhigh
  have hs₀ : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hs; omega
  -- so it has at most 16 digits
  have sixteen : k + z ≤ 16 := by
    refine Nat.le_of_not_lt fun h => ?_
    have h₁ : 10 ^ (k - 1 + z) ≤ i := by rw [Nat.pow_add, ← hs]; exact Nat.mul_le_mul_right _ hlow
    have h₂ : 10 ^ 16 ≤ 10 ^ (k - 1 + z) := Nat.pow_le_pow_right (by decide) (by omega)
    have : (10 : Nat) ^ 16 = 10000000000000000 := by decide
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

/-! ## Numbers that are indices -/

/-- What an integral Number is, and whether it is *-0* or less than that. -/
theorem index_cases {x : M.Number} {i : Int} (hi : Prim.intOfNum x = some i) :
    (i < 0 ∧ M.numLt x M.numNegZero = true ∧ indexIn (.num x) = none) ∨ (M.numIs x M.numNegZero = true ∧ indexIn (.num x) = none) ∨
      ∃ j : Nat, i = j ∧ M.numIs x M.numNegZero = false ∧ M.numLt x M.numNegZero = false ∧ indexIn (.num x) = some j ∧ M.numMath x = some (.int j) := by
  have hm : M.numMath x = some (.int i) := by
    unfold Prim.intOfNum at hi
    split at hi
    · next n h => cases hi; exact h
    · cases hi
  have hlt := M.laws.numLt_iff x M.numNegZero
  rw [M.laws.numView_negZero] at hlt
  have hs := M.laws.numIs_iff x M.numNegZero
  rw [M.laws.numView_negZero] at hs
  have hmath := M.laws.numMath_eq x
  rw [hm] at hmath
  cases hv : M.numView x with
  | nan => rw [hv] at hmath; cases hmath
  | posInf => rw [hv] at hmath; cases hmath
  | negInf => rw [hv] at hmath; cases hmath
  | negZero => exact .inr (.inl ⟨hs.2 hv, by simp only [indexIn, hs.2 hv]⟩)
  | real q =>
    rw [hv] at hmath hlt hs
    have hq : Math.ofRat q = .int i := (Option.some.inj hmath).symm
    have hqi : q = (i : Rat) := by
      have := congrArg Math.rat? hq
      rw [Math.rat?_ofRat] at this
      exact Option.some.inj this
    have hz : M.numIs x M.numNegZero = false := by rw [← Bool.not_eq_true, hs]; exact nofun
    by_cases hneg : i < 0
    · refine .inl ⟨hneg, hlt.2 ?_, ?_⟩
      · show q < 0
        rw [hqi]; exact_mod_cast hneg
      · simp only [indexIn, hz, hi]
        cases i with
        | ofNat j => exact absurd hneg (Int.not_lt.2 (Int.natCast_nonneg j))
        | negSucc j => rfl
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.1 hneg)
      refine .inr (.inr ⟨j, rfl, hz, ?_, by simp only [indexIn, hz, hi], hm⟩)
      rw [← Bool.not_eq_true, hlt]
      show ¬q < 0
      rw [hqi]; exact_mod_cast hneg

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

/-- So is an integer index. -/
theorem integerIndex_iff {t : M.Str} {i : Nat} : Prim.integerIndex? t = some i ↔ IsDecimal i (M.strUnits t) ∧ i < 9007199254740992 := indexBelow 16 9007199254740992 t i (by decide) (by decide) (by decide)

theorem array_integer {t : M.Str} {i : Nat} : Prim.arrayIndex? t = some i ↔ Prim.integerIndex? t = some i ∧ i < 4294967295 := by
  rw [arrayIndex_iff, integerIndex_iff]; exact ⟨fun h => ⟨⟨h.1, Nat.lt_trans h.2 (by decide)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

section
variable (hr : ReadsNumbers P) (hi : ReadsIndices M P)
include hr hi

/-- Number::toString gives the decimal text of an index. -/
theorem writes_integer {i : Nat} (h : i < 9007199254740992) : ∃ s : M.Str, Writes P (.num (M.numOf (.int i))) (.str s) ∧ Prim.integerIndex? s = some i := by
  obtain ⟨s, hs, hd⟩ := index_text (M := M) h hi.room
  obtain ⟨q, hq, _, hb, v, τ, hst, rfl, _⟩ := Keys.number_text hi.keys (σ := M.empty) hs
  obtain ⟨S, hS, hin, hc⟩ := hr.steady _ (.head _)
  have hid := (hS.ids _ _ hin hq).1
  exact ⟨s, ⟨M.empty, q, τ, hq, Straight.ran hS hc hst (by rw [hid]; exact hin)⟩, integerIndex_iff.2 ⟨hd, h⟩⟩

/-- "If _x_ is *NaN*, return *"NaN"*." (§6.1.6.1.20, step 1) -/
theorem writes_nan : Writes P (.num M.numNaN) (.str (M.strLit u%"NaN")) := by
  have at_ := hi.keys.fetch (a := n%"Number::toString") (by decide)
  obtain ⟨q, hq, _, hb, v, τ, hst, rfl⟩ : YieldsIn P M.empty n%"Number::toString" [.num M.numNaN, Prim.nat 10] fun v _ => v = .str (M.strLit u%"NaN") :=
    ⟨_, hi.keys.steps n%"Number::toString" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => (Dates.test_is (v := .num M.numNaN) (w := .num M.numNaN) rfl rfl).trans (congrArg (Res.ok · M.empty) ((M.laws.numIs_iff _ _).2 rfl)))
      (.ret (at_ 1) (fun _ _ => rfl) rfl)⟩
  obtain ⟨S, hS, hin, hc⟩ := hr.steady _ (.head _)
  exact ⟨M.empty, q, τ, hq, Straight.ran hS hc hst (by rw [(hS.ids _ _ hin hq).1]; exact hin)⟩

/-- A String that the parser refuses as a |StringNumericLiteral| is no Number for the steps of CanonicalNumericIndexString (§7.1.21), but for *"-0"* and *"NaN"*. -/
theorem refused_key {t : M.Str} {n : Nat} (h : parsedNumber P t = .error (.syntaxError n)) (h₁ : M.strIs t (M.strLit u%"-0") = false) (h₂ : M.strIs t (M.strLit u%"NaN") = false) {x : M.Number} :
    ¬Canonical P t (.num x) := by
  intro hc
  unfold Canonical at hc
  rw [h₁] at hc
  obtain ⟨y, s, hy, hw, e⟩ := hc
  obtain rfl : y = .num M.numNaN := by unfold Reads at hy; rw [h] at hy; exact hy
  obtain rfl : .str (M.strLit u%"NaN") = s := writes_one hr.settled rfl (writes_nan hr hi) hw rfl
  have : isSame (.str (M.strLit u%"NaN") : Value M) (.str t) = false := by
    rw [← Bool.not_eq_true]; intro hs
    rw [(M.laws.strIs_iff _ _).2 ((M.laws.strIs_iff _ _).1 hs).symm] at h₂; cases h₂
  rw [this] at e; cases e

/-- StringToNumber gives the index for its text, if it gives anything. -/
theorem reads_integer {t : M.Str} {i : Nat} (h : Prim.integerIndex? t = some i) {x : Value M} (hx : Reads P t x) : x = .num (M.numOf (.int i)) := by
  obtain ⟨e₁, e₂⟩ := Keys.encode_digits _ (Keys.digits_below h)
  have hs : sourceOf t = t := M.laws.strUnits_inj _ _ (by unfold sourceOf; rw [e₂, e₁, M.laws.strUnits_of _ (M.laws.strUnits_lt t)])
  have hw := hi.index t i h
  have hn := (integerIndex_iff.1 h).2
  have given := hx
  unfold Reads at given
  split at given
  · next root hp =>
    rw [hp] at hw
    refine (reads_one hr.settled (v := .num (M.numOf (.int i))) ?_ hx rfl).symm
    unfold Reads
    rw [hp]
    show ReadAs P (sourceOf t) root _
    rw [hs]
    -- a store with the tree
    let u := (M.alloc M.empty n%"Source Text" [(n%"Text", .text t)]).1
    let σ := (M.alloc M.empty n%"Source Text" [(n%"Text", .text t)]).2
    have made : M.contents σ u = { Contents.none M.toSorts with kind := some n%"Source Text", fields := present [(n%"Text", .text t)] } := (M.laws.alloc_contents ..).trans (ite_eq_left rfl)
    have there : There σ u := there_of_kind (by rw [show M.kind σ u = _ from congrArg Contents.kind made]; exact nofun)
    have text : M.field σ u n%"Text" = .text t := by rw [M.laws.fields_eq, show M.fields σ u = _ from congrArg Contents.fields made]; rfl
    obtain ⟨_, table, r, n', q, vs, ht, hru, hd, _, _, hb, v, τ, hst, _, rfl⟩ := Keys.whole_gives hi.keys hi.bits hw hn σ u
    obtain ⟨S, hS, hin, hc⟩ := hr.rules _ _ _ _ ht hru
    have hid := (hS.ids _ _ hin hd).1
    exact ⟨σ, u, table, r, n', q, vs, σ, τ, there, text, ht, hru, hd, hb, Straight.ran hS hc hst (by rw [hid]; exact hin)⟩
  · next hp => rw [hp] at hw; exact hw.elim
  · exact given.elim

omit hr hi in
theorem isIndex_num {i : Nat} (h : i < 9007199254740992) : indexIn (.num (M.numOf (.int i)) : Value M) = some i := by
  have hm : Prim.intOfNum (M.numOf (.int i)) = some (i : Int) := by unfold Prim.intOfNum; rw [Dates.math_int (int_small h)]
  have hz : M.numIs (M.numOf (.int i)) M.numNegZero = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, Dates.view_int (int_small h), M.laws.numView_negZero]; exact nofun
  unfold indexIn
  simp only [hz, hm]

omit hr hi in
theorem indexIn_num {x : M.Number} {i : Nat} (h : indexIn (.num x : Value M) = some i) : M.numIs x M.numNegZero = false ∧ Prim.intOfNum x = some (i : Int) := by
  have h : (match M.numIs x M.numNegZero, Prim.intOfNum x with | false, some (.ofNat i) => some i | _, _ => none) = some i := h
  split at h
  · next hz hn => cases h; exact ⟨hz, hn⟩
  · cases h

/-- spec 010 FR12 (§6.1.7, §7.1.21): below 2^53, the index that a text is, as the steps read it, is the integer index. -/
theorem integer_iff {t : M.Str} {v : Value M} (hv : Canonical P t v) {i : Nat} (h : i < 9007199254740992) : indexIn v = some i ↔ Prim.integerIndex? t = some i := by
  obtain ⟨s, hw, hs⟩ := writes_integer hr hi h
  constructor
  · intro hc
    unfold Canonical at hv
    split at hv
    · rw [hv] at hc
      have := (indexIn_num hc).1
      rw [show M.numIs M.numNegZero M.numNegZero = true from (M.laws.numIs_iff _ _).2 rfl] at this; cases this
    · obtain ⟨x, s', hx, hs', e⟩ := hv
      obtain ⟨y, rfl⟩ := reads_number hr.settled hx
      obtain ⟨t', rfl⟩ := writes_text hr.settled hs'
      cases he : isSame (.str t' : Value M) (.str t) with
      | false => rw [he] at e; rw [e] at hc; cases hc
      | true =>
        rw [he] at e
        have e : v = .num y := e
        rw [e] at hc
        obtain rfl : t' = t := M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 he)
        -- it is the Number of the index
        have hy : y = M.numOf (.int i) := by
          refine M.laws.numView_inj _ _ ?_
          rw [Dates.view_int (int_small h)]
          obtain ⟨hz, hn⟩ := indexIn_num hc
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
        subst hy
        have := writes_one hr.settled (x := .num (M.numOf (.int i))) rfl hw hs' rfl
        cases this; exact hs
  · intro ht
    obtain rfl : s = t := M.laws.strUnits_inj _ _ (IsDecimal.unique (integerIndex_iff.1 hs).1 (integerIndex_iff.1 ht).1)
    have hm : M.strIs s (M.strLit u%"-0") = false := by
      rw [← Bool.not_eq_true, M.laws.strIs_iff, M.laws.strUnits_lit]
      intro e
      have := (Keys.digits_below ht) 0x2D (by rw [e]; exact .head _)
      omega
    unfold Canonical at hv
    rw [hm] at hv
    obtain ⟨x, s', hx, hs', e⟩ := hv
    obtain rfl := reads_integer hr hi ht hx
    obtain rfl := writes_one hr.settled (x := .num (M.numOf (.int i))) rfl hw hs' rfl
    rw [show isSame (.str s : Value M) (.str s) = true from (M.laws.strIs_iff _ _).2 rfl] at e
    subst e
    exact isIndex_num h

/-- The same of array indices, which are below 2^32 - 1. -/
theorem index_iff {t : M.Str} {v : Value M} (hv : Canonical P t v) {i : Nat} (h : i < 4294967295) : indexIn v = some i ↔ Prim.arrayIndex? t = some i := by
  rw [integer_iff hr hi hv (Nat.lt_trans h (by decide)), array_integer]; exact ⟨fun h' => ⟨h', h⟩, (·.1)⟩

end

end EcmaEngine.Invariants
