import Codecs.Gen.Av1.Index
import Codecs.Notation.Link
import Codecs.Notation.Signs
import Codecs.Notation.Value

/-!
# AV1 §9.4 Default CDF Tables Validity

Formal proof that all 96 default CDF tables in `Codecs.Av1.tables` (AV1 §9.4 —
89 packed and 7 written tables, 4,011 CDF vectors total) define vectors satisfying
`InitialCdf` (hence `ValidCdf`): 2–16 symbols, strictly increasing cumulative
probabilities ending at `32768`, adaptation count `0`.
-/

namespace Codecs.Av1

open Codecs.Notation

/-! ## CDF Validity Predicates -/

/-- A valid AV1 CDF vector with its trailing adaptation count (`cdf.length = N + 1`, §8.2.6):
- `2 ≤ N ≤ 16` symbols (spec 068 FR20)
- starts strictly above `0` (`0 < cdf[0]`)
- never decreases across symbol probabilities (`cdf[i] ≤ cdf[i + 1]` for `i + 1 < N`)
- ends at `32768` (`cdf[N - 1] = 32768`)
- trailing adaptation count is in `[0, 32]`. -/
structure ValidCdf (cdf : List Int) : Prop where
  symbolCount_ge : 2 ≤ cdf.length - 1
  symbolCount_le : cdf.length - 1 ≤ 16
  first_pos : 0 < cdf.getD 0 0
  mono : ∀ i, i + 1 < cdf.length - 1 → cdf.getD i 0 ≤ cdf.getD (i + 1) 0
  last_eq : cdf.getD (cdf.length - 2) 0 = 32768
  count_nonneg : 0 ≤ cdf.getD (cdf.length - 1) 0
  count_le : cdf.getD (cdf.length - 1) 0 ≤ 32

/-- A default/initial AV1 CDF vector (§9.4, §8.2.3): valid, strictly increasing across all
symbol cumulative probabilities, and with adaptation count initialized to `0`. -/
structure InitialCdf (cdf : List Int) : Prop extends ValidCdf cdf where
  strict_mono : ∀ i, i + 1 < cdf.length - 1 → cdf.getD i 0 < cdf.getD (i + 1) 0
  count_zero : cdf.getD (cdf.length - 1) 0 = 0
private theorem list_getD_eq {α : Type} (l : List α) (i : Nat) (d : α) :
    l.getD i d = (l[i]?).getD d := by
  simp [List.getD]
private theorem list_eq_of_getD {α : Type} {l1 l2 : List α} (d : α)
    (hlen : l1.length = l2.length)
    (hget : ∀ i, i < l1.length → l1.getD i d = l2.getD i d) : l1 = l2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h := hget i hi1
  simp only [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at h
  exact h
/-! ## Sound Checker for Default CDF Tables (§9.4) -/

/-- Check a stream of unsigned `Nat` entries representing consecutive CDF vectors of stride `len`. -/
def checkCdfStream (len pos prev : Nat) : List Nat → Bool
  | [] => pos == 0
  | v :: vs =>
    if pos == 0 then
      (0 < v && v < 32768) && checkCdfStream len 1 v vs
    else if pos + 1 < len - 1 then
      (prev < v && v < 32768) && checkCdfStream len (pos + 1) v vs
    else if pos + 1 == len - 1 then
      (prev < v && v == 32768) && checkCdfStream len (pos + 1) v vs
    else
      (v == 0) && checkCdfStream len 0 0 vs

/-- Fast streaming checker directly over a single 64-entry packed 16-bit word. -/
def checkPackedWord (len : Nat) : Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, pos, prev, _ => (true, pos, prev)
  | count + 1, pos, prev, word =>
    let v := word % 65536
    let ok :=
      if pos == 0 then 0 < v && v < 32768
      else if pos + 1 < len - 1 then prev < v && v < 32768
      else if pos + 1 == len - 1 then prev < v && v == 32768
      else v == 0
    if ok then
      let (pos', prev') := if pos + 1 < len then (pos + 1, v) else (0, 0)
      checkPackedWord len count pos' prev' (word / 65536)
    else
      (false, pos, prev)

/-- Fast streaming checker directly over packed 16-bit rows (`bits = 16, least = 0`). -/
def checkPackedRows (len : Nat) : Nat → Nat → Nat → List Nat → Bool
  | _, pos, _, [] => pos == 0
  | total, pos, prev, row :: rows =>
    let (ok, pos', prev') := checkPackedWord len (min total 64) pos prev row
    ok && checkPackedRows len (total - 64) pos' prev' rows

/-- `Nat` analogue of `Notation.unpack 16 0`. -/
def unpackNat16 : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, word => (word % 65536) :: unpackNat16 count (word / 65536)

/-- `Nat` analogue of `Notation.unpackAll 16 0`. -/
def unpackAllNat16 : Nat → List Nat → List Nat
  | _, [] => []
  | count, row :: rows => unpackNat16 (min count 64) row ++ unpackAllNat16 (count - 64) rows

theorem unpack_eq_map_ofNat (count word : Nat) :
    Notation.unpack 16 0 count word = (unpackNat16 count word).map Int.ofNat := by
  induction count generalizing word with
  | zero => rfl
  | succ k ih =>
    simp [Notation.unpack, unpackNat16, show 2 ^ 16 = 65536 by decide,
      Nat.shiftRight_eq_div_pow, ih]

theorem unpackAll_eq_map_ofNat (count : Nat) (rows : List Nat) :
    Notation.unpackAll 16 0 count rows = (unpackAllNat16 count rows).map Int.ofNat := by
  induction rows generalizing count with
  | nil => rfl
  | cons row rows ih =>
    simp [Notation.unpackAll, unpackAllNat16, List.map_append, unpack_eq_map_ofNat, ih]

private theorem checkPackedWord_sound (len count pos prev word : Nat) (rest : List Nat)
    (hlen : 3 ≤ len) (hpos : pos < len)
    (hok : (checkPackedWord len count pos prev word).1 = true) :
    checkCdfStream len pos prev (unpackNat16 count word ++ rest) =
      checkCdfStream len (checkPackedWord len count pos prev word).2.1
        (checkPackedWord len count pos prev word).2.2 rest := by
  induction count generalizing pos prev word with
  | zero =>
    simp [checkPackedWord, unpackNat16]
  | succ k ih =>
    simp only [checkPackedWord, unpackNat16, List.cons_append] at hok ⊢
    by_cases h0 : pos = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, show (0 : Nat) + 1 < len by omega] at hok ⊢
      by_cases hcond : (0 < word % 65536 && word % 65536 < 32768) = true
      · simp only [hcond, ↓reduceIte] at hok ⊢
        simp only [checkCdfStream, beq_self_eq_true, ↓reduceIte, hcond, Bool.true_and]
        exact ih 1 (word % 65536) (word / 65536) (by omega) hok
      · simp [hcond] at hok
    · have hne0 : (pos == 0) = false := by simp [h0]
      by_cases hmid : pos + 1 < len - 1
      · simp only [hne0, Bool.false_eq_true, ↓reduceIte, hmid,
          show pos + 1 < len by omega] at hok ⊢
        by_cases hcond : (prev < word % 65536 && word % 65536 < 32768) = true
        · simp only [hcond, ↓reduceIte] at hok ⊢
          simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid,
            hcond, Bool.true_and]
          exact ih (pos + 1) (word % 65536) (word / 65536) (by omega) hok
        · simp [hcond] at hok
      · by_cases hlast : pos + 1 = len - 1
        · have hbl : (pos + 1 == len - 1) = true := by simp [hlast]
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl,
            show pos + 1 < len by omega] at hok ⊢
          by_cases hcond : (prev < word % 65536 && word % 65536 == 32768) = true
          · simp only [hcond, ↓reduceIte] at hok ⊢
            simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl,
              hcond, Bool.true_and]
            exact ih (pos + 1) (word % 65536) (word / 65536) (by omega) hok
          · simp [hcond] at hok
        · have hbl : (pos + 1 == len - 1) = false := by simp [hlast]
          have hnotlt : ¬ (pos + 1 < len) := by omega
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl, hnotlt] at hok ⊢
          by_cases hcond : (word % 65536 == 0) = true
          · simp only [hcond, ↓reduceIte] at hok ⊢
            simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl,
              hcond, Bool.true_and]
            exact ih 0 0 (word / 65536) (by omega) hok
          · simp [hcond] at hok

private theorem checkPackedWord_pos_lt (len count pos prev word : Nat)
    (hlen : 3 ≤ len) (hpos : pos < len) :
    (checkPackedWord len count pos prev word).2.1 < len := by
  induction count generalizing pos prev word with
  | zero => exact hpos
  | succ k ih =>
    unfold checkPackedWord
    dsimp only
    by_cases hok :
        ((if pos == 0 then 0 < word % 65536 && word % 65536 < 32768
          else if pos + 1 < len - 1 then prev < word % 65536 && word % 65536 < 32768
          else if pos + 1 == len - 1 then prev < word % 65536 && word % 65536 == 32768
          else word % 65536 == 0) = true)
    · simp only [hok]
      by_cases hlt : pos + 1 < len
      · simp only [hlt, ↓reduceIte]
        exact ih (pos + 1) (word % 65536) (word / 65536) hlt
      · simp only [hlt]
        exact ih 0 0 (word / 65536) (by omega)
    · simp only [hok]
      exact hpos

theorem checkPackedRows_sound (len total pos prev : Nat) (rows : List Nat)
    (hlen : 3 ≤ len) (hpos : pos < len)
    (hok : checkPackedRows len total pos prev rows = true) :
    checkCdfStream len pos prev (unpackAllNat16 total rows) = true := by
  induction rows generalizing total pos prev with
  | nil =>
    simp only [checkPackedRows, unpackAllNat16, checkCdfStream] at hok ⊢
    exact hok
  | cons row rows ih =>
    simp only [checkPackedRows, Bool.and_eq_true] at hok
    have hw := checkPackedWord_sound len (min total 64) pos prev row
      (unpackAllNat16 (total - 64) rows) hlen hpos hok.1
    have hpos' := checkPackedWord_pos_lt len (min total 64) pos prev row hlen hpos
    simp only [unpackAllNat16]
    rw [hw]
    exact ih (total - 64) _ _ hpos' hok.2

/-- Split a list into consecutive slices of length `len`. -/
def slices {α : Type} (len : Nat) : List α → List (List α)
  | [] => []
  | x :: xs =>
    if len = 0 then [] else (x :: xs).take len :: slices len ((x :: xs).drop len)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Walk `k` remaining entries of a CDF vector of length `len` (`3 ≤ len ≤ 17`). -/
private theorem checkCdfStream_walk (len : Nat) (hlen_ge : 3 ≤ len) :
    ∀ (k cur prev : Nat) (ys : List Nat),
      cur + k = len → 1 ≤ k → ys.length ≥ k →
      checkCdfStream len cur prev ys = true →
      (∀ i, i + 1 < k →
        let a := (ys.take k).getD i 0
        let b := (ys.take k).getD (i + 1) 0
        (cur + i + 2 < len - 1 → a < b ∧ b < 32768) ∧
        (cur + i + 2 = len - 1 → a < b ∧ b = 32768) ∧
        (cur + i + 2 = len → b = 0)) ∧
      (cur = 0 → 0 < (ys.take k).getD 0 0 ∧ (ys.take k).getD 0 0 < 32768) ∧
      (0 < cur → cur + 1 < len - 1 → prev < (ys.take k).getD 0 0 ∧ (ys.take k).getD 0 0 < 32768) ∧
      (cur + 1 = len - 1 → prev < (ys.take k).getD 0 0 ∧ (ys.take k).getD 0 0 = 32768) ∧
      (cur = len - 1 → (ys.take k).getD 0 0 = 0) ∧
      checkCdfStream len 0 0 (ys.drop k) = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro cur prev ys hck _ hly hst
    cases ys with
    | nil => simp at hly
    | cons v vs =>
      simp only [List.length_cons] at hly
      simp only [List.take_succ_cons, List.drop_succ_cons]
      have h0eq : (v :: vs.take k).getD 0 0 = v := by simp
      by_cases hk0 : k = 0
      · subst hk0
        have hcur : cur = len - 1 := by omega
        subst hcur
        have hne0 : (len - 1 == 0) = false := by simp; omega
        have hmid : ¬ (len - 1 + 1 < len - 1) := by omega
        have hbl : (len - 1 + 1 == len - 1) = false := by simp
        simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl,
          Bool.and_eq_true, beq_iff_eq] at hst
        refine ⟨fun i hi => by omega,
          fun h => by omega,
          fun _ h => by omega,
          fun h => by omega,
          fun _ => by rw [h0eq]; exact hst.1,
          hst.2⟩
      · have hk_pos : 1 ≤ k := by omega
        have h1eq : (v :: vs.take k).getD 1 0 = (vs.take k).getD 0 0 := by simp
        by_cases hc0 : cur = 0
        · subst hc0
          simp only [checkCdfStream, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hst
          have hrec := ih 1 v vs (by omega) hk_pos (by omega) hst.2
          refine ⟨?_, fun _ => by rw [h0eq]; exact hst.1, fun h => by omega,
            fun h => by omega, fun h => by omega, hrec.2.2.2.2.2⟩
          intro i hi
          cases i with
          | zero =>
            rw [h0eq, h1eq]
            refine ⟨fun h1 => hrec.2.2.1 (by omega) (by omega),
              fun h2 => hrec.2.2.2.1 (by omega),
              fun h3 => by omega⟩
          | succ j =>
            have hj := hrec.1 j (by omega)
            have ha : (v :: vs.take k).getD (j + 1) 0 = (vs.take k).getD j 0 := by simp
            have hb : (v :: vs.take k).getD (j + 2) 0 = (vs.take k).getD (j + 1) 0 := by simp
            rw [ha, hb]
            refine ⟨fun h1 => hj.1 (by omega), fun h2 => hj.2.1 (by omega),
              fun h3 => hj.2.2 (by omega)⟩
        · by_cases hmid : cur + 1 < len - 1
          · have hne0 : (cur == 0) = false := by simp [hc0]
            simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid,
              Bool.and_eq_true, decide_eq_true_eq] at hst
            have hrec := ih (cur + 1) v vs (by omega) hk_pos (by omega) hst.2
            refine ⟨?_, fun h => by omega,
              fun _ _ => by rw [h0eq]; exact hst.1,
              fun h => by omega, fun h => by omega, hrec.2.2.2.2.2⟩
            intro i hi
            cases i with
            | zero =>
              rw [h0eq, h1eq]
              refine ⟨fun h1 => hrec.2.2.1 (by omega) (by omega),
                fun h2 => hrec.2.2.2.1 (by omega),
                fun h3 => by omega⟩
            | succ j =>
              have hj := hrec.1 j (by omega)
              have ha : (v :: vs.take k).getD (j + 1) 0 = (vs.take k).getD j 0 := by simp
              have hb : (v :: vs.take k).getD (j + 2) 0 = (vs.take k).getD (j + 1) 0 := by simp
              rw [ha, hb]
              refine ⟨fun h1 => hj.1 (by omega), fun h2 => hj.2.1 (by omega),
                fun h3 => hj.2.2 (by omega)⟩
          · have hlast : cur + 1 = len - 1 := by omega
            have hne0 : (cur == 0) = false := by simp [hc0]
            have hbl : (cur + 1 == len - 1) = true := by simp [hlast]
            simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl,
              Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
            have hrec := ih (cur + 1) v vs (by omega) hk_pos (by omega) hst.2
            refine ⟨?_, fun h => by omega, fun _ h => by omega,
              fun _ => by rw [h0eq]; exact hst.1,
              fun h => by omega, hrec.2.2.2.2.2⟩
            intro i hi
            cases i with
            | zero =>
              rw [h1eq]
              refine ⟨fun h1 => by omega, fun h2 => by omega,
                fun _ => hrec.2.2.2.2.1 (by omega)⟩
            | succ j =>
              have hj := hrec.1 j (by omega)
              have ha : (v :: vs.take k).getD (j + 1) 0 = (vs.take k).getD j 0 := by simp
              have hb : (v :: vs.take k).getD (j + 2) 0 = (vs.take k).getD (j + 1) 0 := by simp
              rw [ha, hb]
              refine ⟨fun h1 => hj.1 (by omega), fun h2 => hj.2.1 (by omega),
                fun h3 => hj.2.2 (by omega)⟩

private theorem checkCdfStream_head (len : Nat) (xs : List Nat) (prev : Nat)
    (hlen_ge : 3 ≤ len) (hlen_le : len ≤ 17) (hlen_xs : xs.length ≥ len)
    (hok : checkCdfStream len 0 prev xs = true) :
    InitialCdf ((xs.take len).map Int.ofNat) ∧
    checkCdfStream len 0 0 (xs.drop len) = true := by
  have hw := checkCdfStream_walk len hlen_ge len 0 prev xs (by omega) (by omega) hlen_xs hok
  have hget_map : ∀ i, i < len →
      ((xs.take len).map Int.ofNat).getD i 0 = Int.ofNat ((xs.take len).getD i 0) := by
    intro i hi
    rw [list_getD_eq, list_getD_eq, List.getElem?_map]
    cases hx : (xs.take len)[i]? with
    | none => simp at hx; omega
    | some v => simp
  have htlen : ((xs.take len).map Int.ofNat).length = len := by simp; omega
  have hstrict : ∀ i, i + 1 < len - 1 → (xs.take len).getD i 0 < (xs.take len).getD (i + 1) 0 := by
    intro i hi
    by_cases hlt : i + 2 < len - 1
    · exact ((hw.1 i (by omega)).1 (by omega)).1
    · exact ((hw.1 i (by omega)).2.1 (by omega)).1
  have hlast : (xs.take len).getD (len - 2) 0 = 32768 := by
    have h := (hw.1 (len - 3) (by omega)).2.1 (by omega)
    have heq : len - 3 + 1 = len - 2 := by omega
    rw [heq] at h; exact h.2
  have hcnt : (xs.take len).getD (len - 1) 0 = 0 := by
    have h := (hw.1 (len - 2) (by omega)).2.2 (by omega)
    have heq : len - 2 + 1 = len - 1 := by omega
    rw [heq] at h; exact h
  refine ⟨{
    symbolCount_ge := by rw [htlen]; omega
    symbolCount_le := by rw [htlen]; omega
    first_pos := by
      rw [hget_map 0 (by omega)]
      exact Int.ofNat_lt.mpr (hw.2.1 rfl).1
    mono := by
      intro i hi; rw [htlen] at hi
      rw [hget_map i (by omega), hget_map (i + 1) (by omega)]
      exact Int.ofNat_le.mpr (Nat.le_of_lt (hstrict i hi))
    last_eq := by
      rw [htlen, hget_map (len - 2) (by omega), hlast]; rfl
    count_nonneg := by
      rw [htlen, hget_map (len - 1) (by omega), hcnt]
      exact Int.le_refl 0
    count_le := by
      rw [htlen, hget_map (len - 1) (by omega), hcnt]
      exact Int.ofNat_le.mpr (by omega)
    strict_mono := by
      intro i hi; rw [htlen] at hi
      rw [hget_map i (by omega), hget_map (i + 1) (by omega)]
      exact Int.ofNat_lt.mpr (hstrict i hi)
    count_zero := by
      rw [htlen, hget_map (len - 1) (by omega), hcnt]; rfl
  }, hw.2.2.2.2.2⟩

private theorem checkCdfStream_len_ge (len : Nat) (hlen : 3 ≤ len) :
    ∀ (xs : List Nat) (pos prev : Nat),
      pos < len →
      checkCdfStream len pos prev xs = true →
      xs = [] ∨ xs.length ≥ len - pos := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; exact Or.inl rfl
  | cons v vs ih =>
    intro pos prev hpos hok
    right
    simp only [List.length_cons]
    by_cases hc0 : pos = 0
    · subst hc0
      simp only [checkCdfStream, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      cases ih 1 v (by omega) hok.2 with
      | inl hnil => subst hnil; simp [checkCdfStream] at hok
      | inr hlen_vs => omega
    · by_cases hmid : pos + 1 < len - 1
      · have hne0 : (pos == 0) = false := by simp [hc0]
        simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid,
          Bool.and_eq_true] at hok
        cases ih (pos + 1) v (by omega) hok.2 with
        | inl hnil =>
          subst hnil; simp [checkCdfStream, show (pos + 1 == 0) = false by simp] at hok
        | inr hlen_vs => omega
      · by_cases hlast : pos + 1 = len - 1
        · have hne0 : (pos == 0) = false := by simp [hc0]
          have hbl : (pos + 1 == len - 1) = true := by simp [hlast]
          simp only [checkCdfStream, hne0, Bool.false_eq_true, ↓reduceIte, hmid, hbl,
            Bool.and_eq_true] at hok
          cases ih (pos + 1) v (by omega) hok.2 with
          | inl hnil =>
            subst hnil; simp [checkCdfStream, show (pos + 1 == 0) = false by simp] at hok
          | inr hlen_vs => omega
        · omega

theorem checkCdfStream_sound (len : Nat) (xs : List Nat)
    (hlen_ge : 3 ≤ len) (hlen_le : len ≤ 17)
    (hok : checkCdfStream len 0 0 xs = true) :
    ∀ c ∈ slices len xs, InitialCdf (c.map Int.ofNat) := by
  match hxs : xs with
  | [] => simp [slices]
  | v :: vs =>
    have hge : (v :: vs).length ≥ len := by
      cases checkCdfStream_len_ge len hlen_ge (v :: vs) 0 0 (by omega) hok with
      | inl h => contradiction
      | inr h => omega
    have ⟨hinit, htail⟩ := checkCdfStream_head len (v :: vs) 0 hlen_ge hlen_le hge hok
    rw [slices]
    simp only [show len ≠ 0 by omega, ↓reduceIte, List.mem_cons]
    intro c hc
    rcases hc with rfl | hrest
    · exact hinit
    · exact checkCdfStream_sound len ((v :: vs).drop len) hlen_ge hlen_le htail c hrest
termination_by xs.length
decreasing_by
  subst hxs
  simp only [List.length_drop, List.length_cons]
  omega

/-- Every CDF vector in a packed `Table.values = .numbers sizes 16 0 rows` satisfies `InitialCdf`. -/
def PackedTableValid (sizes : List Nat) (rows : List Nat) : Prop :=
  ∃ len, sizes.getLast? = some len ∧ 3 ≤ len ∧ len ≤ 17 ∧
    ∀ c ∈ slices len (unpackAllNat16 (sizes.foldl (· * ·) 1) rows), InitialCdf (c.map Int.ofNat)

/-- Fast boolean checker for a packed `Table.values = .numbers sizes 16 0 rows`. -/
def checkPackedTable (sizes : List Nat) (bits : Nat) (least : Int) (rows : List Nat) : Bool :=
  match sizes.getLast? with
  | some len =>
    bits == 16 && least == 0 && 3 ≤ len && len ≤ 17 &&
      checkPackedRows len (sizes.foldl (· * ·) 1) 0 0 rows
  | none => false

theorem checkPackedTable_sound {sizes : List Nat} {bits : Nat} {least : Int} {rows : List Nat}
    (h : checkPackedTable sizes bits least rows = true) :
    bits = 16 ∧ least = 0 ∧ PackedTableValid sizes rows := by
  unfold checkPackedTable at h
  cases hlast : sizes.getLast? with
  | none => simp [hlast] at h
  | some len =>
    simp only [hlast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hge⟩, hle⟩, hrows⟩
    refine ⟨rfl, rfl, len, hlast, hge, hle, ?_⟩
    exact checkCdfStream_sound len _ hge hle
      (checkPackedRows_sound len _ 0 0 rows hge (by omega) hrows)

/-! ## Sound Checker for Written CDF Tables (§9.4) -/

/-- Evaluate the constant expressions used in the 7 `.written` default CDF tables of `S9_4.lean`. -/
def evalConst : Expr → Option Int
  | .num n => some (Int.ofNat n)
  | .between .times a b => do return (← evalConst a) * (← evalConst b)
  | _ => none

mutual
/-- Structurally recursive extraction of all leaf CDF vectors from a `.written` `Expr`. -/
def evalWrittenCdfs : Expr → Option (List (List Int))
  | .list [] => none
  | .list (.list e :: rest) => do
    let first ← evalWrittenCdfs (.list e)
    let more ← evalWrittenList rest
    pure (first ++ more)
  | .list es => (es.mapM evalConst).map (fun v => [v])
  | _ => none

def evalWrittenList : List Expr → Option (List (List Int))
  | [] => pure []
  | e :: rest => do
    let first ← evalWrittenCdfs e
    let more ← evalWrittenList rest
    pure (first ++ more)
end

/-- Boolean check for `InitialCdf` on a concrete `List Int`. -/
def checkInitialCdfList (cdf : List Int) : Bool :=
  let n := cdf.length - 1
  2 ≤ n && n ≤ 16 &&
  0 < cdf.getD 0 0 &&
  (List.range (n - 1)).all (fun i => cdf.getD i 0 < cdf.getD (i + 1) 0) &&
  cdf.getD (n - 1) 0 == 32768 &&
  cdf.getD n 0 == 0

theorem checkInitialCdfList_sound {cdf : List Int} (h : checkInitialCdfList cdf = true) :
    InitialCdf cdf := by
  unfold checkInitialCdfList at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hge, hle⟩, hpos⟩, hmono⟩, hlast⟩, hcnt⟩
  refine
    { symbolCount_ge := hge
      symbolCount_le := hle
      first_pos := hpos
      mono := fun i hi => Int.le_of_lt (hmono i (by omega))
      last_eq := by simpa [show cdf.length - 2 = cdf.length - 1 - 1 by omega] using hlast
      count_nonneg := by omega
      count_le := by omega
      strict_mono := fun i hi => hmono i (by omega)
      count_zero := hcnt }

/-- Unified validity predicate for any `Codecs.Notation.Table` holding default AV1 CDFs. -/
def TableCdfsValid (t : Table) : Prop :=
  match t.values with
  | .numbers sizes bits least rows =>
    bits = 16 ∧ least = 0 ∧ PackedTableValid sizes rows
  | .written e =>
    ∃ cdfs, evalWrittenCdfs e = some cdfs ∧ ∀ c ∈ cdfs, InitialCdf c

/-- Unified fast boolean checker for any `Codecs.Notation.Table` holding default AV1 CDFs. -/
def checkTableCdfs (t : Table) : Bool :=
  match t.values with
  | .numbers sizes bits least rows => checkPackedTable sizes bits least rows
  | .written e =>
    match evalWrittenCdfs e with
    | some cdfs => cdfs.all checkInitialCdfList
    | none => false

theorem checkTableCdfs_sound {t : Table} (h : checkTableCdfs t = true) : TableCdfsValid t := by
  unfold checkTableCdfs TableCdfsValid at *
  cases hv : t.values with
  | numbers sizes bits least rows =>
    simp only [hv] at h ⊢
    exact checkPackedTable_sound h
  | written e =>
    simp only [hv] at h ⊢
    cases he : evalWrittenCdfs e with
    | none => simp [he] at h
    | some cdfs =>
      simp only [he, List.all_eq_true] at h
      exact ⟨cdfs, rfl, fun c hc => checkInitialCdfList_sound (h c hc)⟩

/-! ## All 96 Default CDF Tables from `Codecs.Gen.Av1.S9_4` -/

/-- Exact list of all 96 default CDF tables in AV1 §9.4 (`Codecs.Av1.tables`). -/
def defaultCdfTables : List Table :=
  Codecs.Av1.tables.filter (fun t => t.«section» == "9.4")

private theorem check_Intra_Frame_Y_Mode : checkTableCdfs Default_Intra_Frame_Y_Mode_Cdf = true := by decide
private theorem check_Y_Mode : checkTableCdfs Default_Y_Mode_Cdf = true := by decide
private theorem check_Uv_Mode_Cfl_Not_Allowed : checkTableCdfs Default_Uv_Mode_Cfl_Not_Allowed_Cdf = true := by decide
private theorem check_Uv_Mode_Cfl_Allowed : checkTableCdfs Default_Uv_Mode_Cfl_Allowed_Cdf = true := by decide
private theorem check_Angle_Delta : checkTableCdfs Default_Angle_Delta_Cdf = true := by decide
private theorem check_Intrabc : checkTableCdfs Default_Intrabc_Cdf = true := by decide
private theorem check_Partition_W8 : checkTableCdfs Default_Partition_W8_Cdf = true := by decide
private theorem check_Partition_W16 : checkTableCdfs Default_Partition_W16_Cdf = true := by decide
private theorem check_Partition_W32 : checkTableCdfs Default_Partition_W32_Cdf = true := by decide
private theorem check_Partition_W64 : checkTableCdfs Default_Partition_W64_Cdf = true := by decide
private theorem check_Partition_W128 : checkTableCdfs Default_Partition_W128_Cdf = true := by decide
private theorem check_Tx_8x8 : checkTableCdfs Default_Tx_8x8_Cdf = true := by decide
private theorem check_Tx_16x16 : checkTableCdfs Default_Tx_16x16_Cdf = true := by decide
private theorem check_Tx_32x32 : checkTableCdfs Default_Tx_32x32_Cdf = true := by decide
private theorem check_Tx_64x64 : checkTableCdfs Default_Tx_64x64_Cdf = true := by decide
private theorem check_Txfm_Split : checkTableCdfs Default_Txfm_Split_Cdf = true := by decide
private theorem check_Filter_Intra_Mode : checkTableCdfs Default_Filter_Intra_Mode_Cdf = true := by decide
private theorem check_Filter_Intra : checkTableCdfs Default_Filter_Intra_Cdf = true := by decide
private theorem check_Segment_Id : checkTableCdfs Default_Segment_Id_Cdf = true := by decide
private theorem check_Segment_Id_Predicted : checkTableCdfs Default_Segment_Id_Predicted_Cdf = true := by decide
private theorem check_Mv_Class0_Hp : checkTableCdfs Default_Mv_Class0_Hp_Cdf = true := by decide
private theorem check_Mv_Hp : checkTableCdfs Default_Mv_Hp_Cdf = true := by decide
private theorem check_Mv_Sign : checkTableCdfs Default_Mv_Sign_Cdf = true := by decide
private theorem check_Mv_Bit : checkTableCdfs Default_Mv_Bit_Cdf = true := by decide
private theorem check_Mv_Class0_Bit : checkTableCdfs Default_Mv_Class0_Bit_Cdf = true := by decide
private theorem check_New_Mv : checkTableCdfs Default_New_Mv_Cdf = true := by decide
private theorem check_Zero_Mv : checkTableCdfs Default_Zero_Mv_Cdf = true := by decide
private theorem check_Ref_Mv : checkTableCdfs Default_Ref_Mv_Cdf = true := by decide
private theorem check_Drl_Mode : checkTableCdfs Default_Drl_Mode_Cdf = true := by decide
private theorem check_Is_Inter : checkTableCdfs Default_Is_Inter_Cdf = true := by decide
private theorem check_Comp_Mode : checkTableCdfs Default_Comp_Mode_Cdf = true := by decide
private theorem check_Skip_Mode : checkTableCdfs Default_Skip_Mode_Cdf = true := by decide
private theorem check_Skip : checkTableCdfs Default_Skip_Cdf = true := by decide
private theorem check_Comp_Ref : checkTableCdfs Default_Comp_Ref_Cdf = true := by decide
private theorem check_Comp_Bwd_Ref : checkTableCdfs Default_Comp_Bwd_Ref_Cdf = true := by decide
private theorem check_Single_Ref : checkTableCdfs Default_Single_Ref_Cdf = true := by decide
private theorem check_Compound_Mode : checkTableCdfs Default_Compound_Mode_Cdf = true := by decide
private theorem check_Interp_Filter : checkTableCdfs Default_Interp_Filter_Cdf = true := by decide
private theorem check_Motion_Mode : checkTableCdfs Default_Motion_Mode_Cdf = true := by decide
private theorem check_Mv_Joint : checkTableCdfs Default_Mv_Joint_Cdf = true := by decide
private theorem check_Mv_Class : checkTableCdfs Default_Mv_Class_Cdf = true := by decide
private theorem check_Mv_Class0_Fr : checkTableCdfs Default_Mv_Class0_Fr_Cdf = true := by decide
private theorem check_Mv_Fr : checkTableCdfs Default_Mv_Fr_Cdf = true := by decide
private theorem check_Palette_Y_Size : checkTableCdfs Default_Palette_Y_Size_Cdf = true := by decide
private theorem check_Palette_Uv_Size : checkTableCdfs Default_Palette_Uv_Size_Cdf = true := by decide
private theorem check_Palette_Size_2_Y_Color : checkTableCdfs Default_Palette_Size_2_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_3_Y_Color : checkTableCdfs Default_Palette_Size_3_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_4_Y_Color : checkTableCdfs Default_Palette_Size_4_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_5_Y_Color : checkTableCdfs Default_Palette_Size_5_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_6_Y_Color : checkTableCdfs Default_Palette_Size_6_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_7_Y_Color : checkTableCdfs Default_Palette_Size_7_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_8_Y_Color : checkTableCdfs Default_Palette_Size_8_Y_Color_Cdf = true := by decide
private theorem check_Palette_Size_2_Uv_Color : checkTableCdfs Default_Palette_Size_2_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Size_3_Uv_Color : checkTableCdfs Default_Palette_Size_3_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Size_4_Uv_Color : checkTableCdfs Default_Palette_Size_4_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Size_5_Uv_Color : checkTableCdfs Default_Palette_Size_5_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Size_6_Uv_Color : checkTableCdfs Default_Palette_Size_6_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Size_7_Uv_Color : checkTableCdfs Default_Palette_Size_7_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Size_8_Uv_Color : checkTableCdfs Default_Palette_Size_8_Uv_Color_Cdf = true := by decide
private theorem check_Palette_Y_Mode : checkTableCdfs Default_Palette_Y_Mode_Cdf = true := by decide
private theorem check_Palette_Uv_Mode : checkTableCdfs Default_Palette_Uv_Mode_Cdf = true := by decide
private theorem check_Delta_Q : checkTableCdfs Default_Delta_Q_Cdf = true := by decide
private theorem check_Delta_Lf : checkTableCdfs Default_Delta_Lf_Cdf = true := by decide
private theorem check_Intra_Tx_Type_Set1 : checkTableCdfs Default_Intra_Tx_Type_Set1_Cdf = true := by decide
private theorem check_Intra_Tx_Type_Set2 : checkTableCdfs Default_Intra_Tx_Type_Set2_Cdf = true := by decide
private theorem check_Inter_Tx_Type_Set1 : checkTableCdfs Default_Inter_Tx_Type_Set1_Cdf = true := by decide
private theorem check_Inter_Tx_Type_Set2 : checkTableCdfs Default_Inter_Tx_Type_Set2_Cdf = true := by decide
private theorem check_Inter_Tx_Type_Set3 : checkTableCdfs Default_Inter_Tx_Type_Set3_Cdf = true := by decide
private theorem check_Compound_Idx : checkTableCdfs Default_Compound_Idx_Cdf = true := by decide
private theorem check_Comp_Group_Idx : checkTableCdfs Default_Comp_Group_Idx_Cdf = true := by decide
private theorem check_Compound_Type : checkTableCdfs Default_Compound_Type_Cdf = true := by decide
private theorem check_Inter_Intra : checkTableCdfs Default_Inter_Intra_Cdf = true := by decide
private theorem check_Inter_Intra_Mode : checkTableCdfs Default_Inter_Intra_Mode_Cdf = true := by decide
private theorem check_Wedge_Index : checkTableCdfs Default_Wedge_Index_Cdf = true := by decide
private theorem check_Wedge_Inter_Intra : checkTableCdfs Default_Wedge_Inter_Intra_Cdf = true := by decide
private theorem check_Use_Obmc : checkTableCdfs Default_Use_Obmc_Cdf = true := by decide
private theorem check_Comp_Ref_Type : checkTableCdfs Default_Comp_Ref_Type_Cdf = true := by decide
private theorem check_Uni_Comp_Ref : checkTableCdfs Default_Uni_Comp_Ref_Cdf = true := by decide
private theorem check_Cfl_Sign : checkTableCdfs Default_Cfl_Sign_Cdf = true := by decide
private theorem check_Cfl_Alpha : checkTableCdfs Default_Cfl_Alpha_Cdf = true := by decide
private theorem check_Use_Wiener : checkTableCdfs Default_Use_Wiener_Cdf = true := by decide
private theorem check_Use_Sgrproj : checkTableCdfs Default_Use_Sgrproj_Cdf = true := by decide
private theorem check_Restoration_Type : checkTableCdfs Default_Restoration_Type_Cdf = true := by decide
private theorem check_Txb_Skip : checkTableCdfs Default_Txb_Skip_Cdf = true := by decide
private theorem check_Eob_Pt_16 : checkTableCdfs Default_Eob_Pt_16_Cdf = true := by decide
private theorem check_Eob_Pt_32 : checkTableCdfs Default_Eob_Pt_32_Cdf = true := by decide
private theorem check_Eob_Pt_64 : checkTableCdfs Default_Eob_Pt_64_Cdf = true := by decide
private theorem check_Eob_Pt_128 : checkTableCdfs Default_Eob_Pt_128_Cdf = true := by decide
private theorem check_Eob_Pt_256 : checkTableCdfs Default_Eob_Pt_256_Cdf = true := by decide
private theorem check_Eob_Pt_512 : checkTableCdfs Default_Eob_Pt_512_Cdf = true := by decide
private theorem check_Eob_Pt_1024 : checkTableCdfs Default_Eob_Pt_1024_Cdf = true := by decide
private theorem check_Eob_Extra : checkTableCdfs Default_Eob_Extra_Cdf = true := by decide
private theorem check_Dc_Sign : checkTableCdfs Default_Dc_Sign_Cdf = true := by decide
private theorem check_Coeff_Base_Eob : checkTableCdfs Default_Coeff_Base_Eob_Cdf = true := by decide
private theorem check_Coeff_Base : checkTableCdfs Default_Coeff_Base_Cdf = true := by decide
private theorem check_Coeff_Br : checkTableCdfs Default_Coeff_Br_Cdf = true := by decide

private theorem filter_slice_eq {α : Type} (p : α → Bool) (xs : List α) (a b : Nat)
    (hpre : (xs.take a).all (fun x => !p x) = true)
    (hmid : ((xs.drop a).take b).all p = true)
    (hsuf : (xs.drop (a + b)).all (fun x => !p x) = true) :
    xs.filter p = (xs.drop a).take b := by
  have hsplit : xs = xs.take a ++ ((xs.drop a).take b ++ xs.drop (a + b)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [congrArg (List.filter p) hsplit]
  rw [List.filter_append, List.filter_append]
  have h1 : (xs.take a).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.all_eq_true, Bool.not_eq_true'] at hpre
    rw [hpre x hx]; decide
  have h2 : ((xs.drop a).take b).filter p = (xs.drop a).take b := by
    rw [List.filter_eq_self]
    simpa [List.all_eq_true] using hmid
  have h3 : (xs.drop (a + b)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.all_eq_true, Bool.not_eq_true'] at hsuf
    rw [hsuf x hx]; decide
  rw [h1, h2, h3]; simp

private theorem allDefaultCdfTables_eq :
    defaultCdfTables = [
      Default_Intra_Frame_Y_Mode_Cdf, Default_Y_Mode_Cdf,
      Default_Uv_Mode_Cfl_Not_Allowed_Cdf, Default_Uv_Mode_Cfl_Allowed_Cdf,
      Default_Angle_Delta_Cdf, Default_Intrabc_Cdf,
      Default_Partition_W8_Cdf, Default_Partition_W16_Cdf,
      Default_Partition_W32_Cdf, Default_Partition_W64_Cdf,
      Default_Partition_W128_Cdf,
      Default_Tx_8x8_Cdf, Default_Tx_16x16_Cdf, Default_Tx_32x32_Cdf, Default_Tx_64x64_Cdf,
      Default_Txfm_Split_Cdf, Default_Filter_Intra_Mode_Cdf, Default_Filter_Intra_Cdf,
      Default_Segment_Id_Cdf, Default_Segment_Id_Predicted_Cdf,
      Default_Mv_Class0_Hp_Cdf, Default_Mv_Hp_Cdf, Default_Mv_Sign_Cdf, Default_Mv_Bit_Cdf,
      Default_Mv_Class0_Bit_Cdf, Default_New_Mv_Cdf, Default_Zero_Mv_Cdf, Default_Ref_Mv_Cdf,
      Default_Drl_Mode_Cdf, Default_Is_Inter_Cdf, Default_Comp_Mode_Cdf, Default_Skip_Mode_Cdf,
      Default_Skip_Cdf, Default_Comp_Ref_Cdf, Default_Comp_Bwd_Ref_Cdf, Default_Single_Ref_Cdf,
      Default_Compound_Mode_Cdf, Default_Interp_Filter_Cdf, Default_Motion_Mode_Cdf,
      Default_Mv_Joint_Cdf, Default_Mv_Class_Cdf, Default_Mv_Class0_Fr_Cdf, Default_Mv_Fr_Cdf,
      Default_Palette_Y_Size_Cdf, Default_Palette_Uv_Size_Cdf,
      Default_Palette_Size_2_Y_Color_Cdf, Default_Palette_Size_3_Y_Color_Cdf,
      Default_Palette_Size_4_Y_Color_Cdf, Default_Palette_Size_5_Y_Color_Cdf,
      Default_Palette_Size_6_Y_Color_Cdf, Default_Palette_Size_7_Y_Color_Cdf,
      Default_Palette_Size_8_Y_Color_Cdf,
      Default_Palette_Size_2_Uv_Color_Cdf, Default_Palette_Size_3_Uv_Color_Cdf,
      Default_Palette_Size_4_Uv_Color_Cdf, Default_Palette_Size_5_Uv_Color_Cdf,
      Default_Palette_Size_6_Uv_Color_Cdf, Default_Palette_Size_7_Uv_Color_Cdf,
      Default_Palette_Size_8_Uv_Color_Cdf,
      Default_Palette_Y_Mode_Cdf, Default_Palette_Uv_Mode_Cdf,
      Default_Delta_Q_Cdf, Default_Delta_Lf_Cdf,
      Default_Intra_Tx_Type_Set1_Cdf, Default_Intra_Tx_Type_Set2_Cdf,
      Default_Inter_Tx_Type_Set1_Cdf, Default_Inter_Tx_Type_Set2_Cdf, Default_Inter_Tx_Type_Set3_Cdf,
      Default_Compound_Idx_Cdf, Default_Comp_Group_Idx_Cdf, Default_Compound_Type_Cdf,
      Default_Inter_Intra_Cdf, Default_Inter_Intra_Mode_Cdf,
      Default_Wedge_Index_Cdf, Default_Wedge_Inter_Intra_Cdf, Default_Use_Obmc_Cdf,
      Default_Comp_Ref_Type_Cdf, Default_Uni_Comp_Ref_Cdf,
      Default_Cfl_Sign_Cdf, Default_Cfl_Alpha_Cdf,
      Default_Use_Wiener_Cdf, Default_Use_Sgrproj_Cdf, Default_Restoration_Type_Cdf,
      Default_Txb_Skip_Cdf,
      Default_Eob_Pt_16_Cdf, Default_Eob_Pt_32_Cdf, Default_Eob_Pt_64_Cdf,
      Default_Eob_Pt_128_Cdf, Default_Eob_Pt_256_Cdf, Default_Eob_Pt_512_Cdf, Default_Eob_Pt_1024_Cdf,
      Default_Eob_Extra_Cdf, Default_Dc_Sign_Cdf,
      Default_Coeff_Base_Eob_Cdf, Default_Coeff_Base_Cdf, Default_Coeff_Br_Cdf
    ] := by
  have hslice : defaultCdfTables = (Codecs.Av1.tables.drop 116).take 96 :=
    filter_slice_eq (fun (t : Table) => t.«section» == "9.4") Codecs.Av1.tables 116 96
      (by decide) (by decide) (by decide)
  rw [hslice]
  apply list_eq_of_getD (⟨"", "", [], .written (.num 0)⟩ : Table) (by decide)
  intro i hi
  have hi96 : i < 96 := by
    have : ((Codecs.Av1.tables.drop 116).take 96).length = 96 := by decide
    omega
  match i, hi96 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _
  | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _
  | 50, _ | 51, _ | 52, _ | 53, _ | 54, _ | 55, _ | 56, _ | 57, _ | 58, _ | 59, _
  | 60, _ | 61, _ | 62, _ | 63, _ | 64, _ | 65, _ | 66, _ | 67, _ | 68, _ | 69, _
  | 70, _ | 71, _ | 72, _ | 73, _ | 74, _ | 75, _ | 76, _ | 77, _ | 78, _ | 79, _
  | 80, _ | 81, _ | 82, _ | 83, _ | 84, _ | 85, _ | 86, _ | 87, _ | 88, _ | 89, _
  | 90, _ | 91, _ | 92, _ | 93, _ | 94, _ | 95, _ => rfl
  | n + 96, h => omega

theorem defaultCdfTables_length : defaultCdfTables.length = 96 := by
  rw [allDefaultCdfTables_eq]; rfl

private theorem all_valid_cons {t : Table} {ts : List Table}
    (ht : checkTableCdfs t = true) (hts : ∀ x ∈ ts, TableCdfsValid x) :
    ∀ x ∈ t :: ts, TableCdfsValid x := by
  intro x hx
  cases hx with
  | head => exact checkTableCdfs_sound ht
  | tail _ h => exact hts x h

theorem defaultCdfTables_valid : ∀ t ∈ defaultCdfTables, TableCdfsValid t := by
  rw [allDefaultCdfTables_eq]
  apply all_valid_cons check_Intra_Frame_Y_Mode
  apply all_valid_cons check_Y_Mode
  apply all_valid_cons check_Uv_Mode_Cfl_Not_Allowed
  apply all_valid_cons check_Uv_Mode_Cfl_Allowed
  apply all_valid_cons check_Angle_Delta
  apply all_valid_cons check_Intrabc
  apply all_valid_cons check_Partition_W8
  apply all_valid_cons check_Partition_W16
  apply all_valid_cons check_Partition_W32
  apply all_valid_cons check_Partition_W64
  apply all_valid_cons check_Partition_W128
  apply all_valid_cons check_Tx_8x8
  apply all_valid_cons check_Tx_16x16
  apply all_valid_cons check_Tx_32x32
  apply all_valid_cons check_Tx_64x64
  apply all_valid_cons check_Txfm_Split
  apply all_valid_cons check_Filter_Intra_Mode
  apply all_valid_cons check_Filter_Intra
  apply all_valid_cons check_Segment_Id
  apply all_valid_cons check_Segment_Id_Predicted
  apply all_valid_cons check_Mv_Class0_Hp
  apply all_valid_cons check_Mv_Hp
  apply all_valid_cons check_Mv_Sign
  apply all_valid_cons check_Mv_Bit
  apply all_valid_cons check_Mv_Class0_Bit
  apply all_valid_cons check_New_Mv
  apply all_valid_cons check_Zero_Mv
  apply all_valid_cons check_Ref_Mv
  apply all_valid_cons check_Drl_Mode
  apply all_valid_cons check_Is_Inter
  apply all_valid_cons check_Comp_Mode
  apply all_valid_cons check_Skip_Mode
  apply all_valid_cons check_Skip
  apply all_valid_cons check_Comp_Ref
  apply all_valid_cons check_Comp_Bwd_Ref
  apply all_valid_cons check_Single_Ref
  apply all_valid_cons check_Compound_Mode
  apply all_valid_cons check_Interp_Filter
  apply all_valid_cons check_Motion_Mode
  apply all_valid_cons check_Mv_Joint
  apply all_valid_cons check_Mv_Class
  apply all_valid_cons check_Mv_Class0_Fr
  apply all_valid_cons check_Mv_Fr
  apply all_valid_cons check_Palette_Y_Size
  apply all_valid_cons check_Palette_Uv_Size
  apply all_valid_cons check_Palette_Size_2_Y_Color
  apply all_valid_cons check_Palette_Size_3_Y_Color
  apply all_valid_cons check_Palette_Size_4_Y_Color
  apply all_valid_cons check_Palette_Size_5_Y_Color
  apply all_valid_cons check_Palette_Size_6_Y_Color
  apply all_valid_cons check_Palette_Size_7_Y_Color
  apply all_valid_cons check_Palette_Size_8_Y_Color
  apply all_valid_cons check_Palette_Size_2_Uv_Color
  apply all_valid_cons check_Palette_Size_3_Uv_Color
  apply all_valid_cons check_Palette_Size_4_Uv_Color
  apply all_valid_cons check_Palette_Size_5_Uv_Color
  apply all_valid_cons check_Palette_Size_6_Uv_Color
  apply all_valid_cons check_Palette_Size_7_Uv_Color
  apply all_valid_cons check_Palette_Size_8_Uv_Color
  apply all_valid_cons check_Palette_Y_Mode
  apply all_valid_cons check_Palette_Uv_Mode
  apply all_valid_cons check_Delta_Q
  apply all_valid_cons check_Delta_Lf
  apply all_valid_cons check_Intra_Tx_Type_Set1
  apply all_valid_cons check_Intra_Tx_Type_Set2
  apply all_valid_cons check_Inter_Tx_Type_Set1
  apply all_valid_cons check_Inter_Tx_Type_Set2
  apply all_valid_cons check_Inter_Tx_Type_Set3
  apply all_valid_cons check_Compound_Idx
  apply all_valid_cons check_Comp_Group_Idx
  apply all_valid_cons check_Compound_Type
  apply all_valid_cons check_Inter_Intra
  apply all_valid_cons check_Inter_Intra_Mode
  apply all_valid_cons check_Wedge_Index
  apply all_valid_cons check_Wedge_Inter_Intra
  apply all_valid_cons check_Use_Obmc
  apply all_valid_cons check_Comp_Ref_Type
  apply all_valid_cons check_Uni_Comp_Ref
  apply all_valid_cons check_Cfl_Sign
  apply all_valid_cons check_Cfl_Alpha
  apply all_valid_cons check_Use_Wiener
  apply all_valid_cons check_Use_Sgrproj
  apply all_valid_cons check_Restoration_Type
  apply all_valid_cons check_Txb_Skip
  apply all_valid_cons check_Eob_Pt_16
  apply all_valid_cons check_Eob_Pt_32
  apply all_valid_cons check_Eob_Pt_64
  apply all_valid_cons check_Eob_Pt_128
  apply all_valid_cons check_Eob_Pt_256
  apply all_valid_cons check_Eob_Pt_512
  apply all_valid_cons check_Eob_Pt_1024
  apply all_valid_cons check_Eob_Extra
  apply all_valid_cons check_Dc_Sign
  apply all_valid_cons check_Coeff_Base_Eob
  apply all_valid_cons check_Coeff_Base
  apply all_valid_cons check_Coeff_Br
  intro _ h; nomatch h

/-- Every §9.4 default CDF table in `Codecs.Av1.tables` holds only `InitialCdf` vectors. -/
theorem default_cdfs_valid :
    defaultCdfTables.length = 96 ∧
    (∀ t ∈ defaultCdfTables, TableCdfsValid t) :=
  ⟨defaultCdfTables_length, defaultCdfTables_valid⟩

end Codecs.Av1
