import Wasm.Integers
import Wasm.Text.Literals

/-!
# Numbers in a text are read as the grammars have them

`integer?` answers exactly where `TiN` derives a number, and with the one that it derives, and `float?` does for `TfN` (spec 016 FR2, FR10). The grammars say how digits make a value, a sign, a point and an exponent by adding one digit
after the other at the left or at the right; the reader takes all digits up to the point, those behind it, and the exponent. So the value of digits behind a point is proved to be the number that they are, divided by the power of the base
that they have digits.
-/

namespace Wasm.Text

/-! ## Digits -/

theorem digit_iff {s : List Char} {n : Nat} : Spec.Tdigit s n ↔ ∃ c, s = [c] ∧ digit? c = some n := by
  constructor
  · intro h; cases h <;> exact ⟨_, rfl, by decide⟩
  · rintro ⟨c, rfl, h⟩
    have at_ {k : Nat} (hk : c.toNat = k) {m : Nat} (g : Spec.Tdigit [Char.ofNat k] m) (e : m = n) : Spec.Tdigit [c] n := by
      rw [of_toNat hk]; exact e ▸ g
    simp only [digit?] at h
    split at h
    · next r =>
      cases h
      have all : c.toNat = 0x30 ∨ c.toNat = 0x31 ∨ c.toNat = 0x32 ∨ c.toNat = 0x33 ∨ c.toNat = 0x34 ∨ c.toNat = 0x35 ∨ c.toNat = 0x36 ∨ c.toNat = 0x37 ∨ c.toNat = 0x38 ∨
        c.toNat = 0x39 := by omega
      rcases all with e | e | e | e | e | e | e | e | e | e
      · exact at_ e .mk (by rw [e])
      · exact at_ e .mk_2 (by rw [e])
      · exact at_ e .mk_3 (by rw [e])
      · exact at_ e .mk_4 (by rw [e])
      · exact at_ e .mk_5 (by rw [e])
      · exact at_ e .mk_6 (by rw [e])
      · exact at_ e .mk_7 (by rw [e])
      · exact at_ e .mk_8 (by rw [e])
      · exact at_ e .mk_9 (by rw [e])
      · exact at_ e .mk_10 (by rw [e])
    · cases h

theorem num_is_number : IsNumber 10 digit? Spec.Tnum where
  one h := .digit (digit_iff.mpr ⟨_, rfl, h⟩)
  more g hk h := .digit_2 g hk (digit_iff.mpr ⟨_, rfl, h⟩)
  cases g := by
    cases g with
    | digit g => exact .inl (digit_iff.mp g)
    | digit_2 g hk g' => obtain ⟨c, rfl, h⟩ := digit_iff.mp g'; exact .inr ⟨_, _, _, _, _, g, hk, h, rfl, rfl⟩

/-- spec 016 FR2: decimal numbers. -/
theorem num_iff {s : List Char} {n : Nat} : number? 10 digit? s = some n ↔ Spec.Tnum s n := number_iff (by decide) num_is_number

/-- What a number begins with: a digit. -/
theorem number_head {base : Nat} {d? : Char → Option Nat} {s : List Char} {n : Nat} (h : number? base d? s = some n) : ∃ c cs d, s = c :: cs ∧ d? c = some d := by
  cases s with
  | nil => cases h
  | cons c cs => obtain ⟨d, hd, _⟩ := Option.bind_eq_some_iff.mp (show (d? c).bind _ = _ from h); exact ⟨c, cs, d, rfl, hd⟩

/-- `0x` begins no decimal number. -/
theorem num_not_hex {cs : List Char} {n : Nat} : ¬Spec.Tnum ('0' :: 'x' :: cs) n := by
  intro h
  have h := num_iff.mpr h
  have no : digit? 'x' = none := by decide
  simp [number?, digitsFrom, no, show digit? '0' = some 0 by decide] at h

/-- spec 016 FR2: a natural number is decimal, or hexadecimal behind `0x`. -/
theorem nat_iff {s : List Char} {n : Nat} : nat? s = some n ↔ Spec.Tnum s n ∨ ∃ cs, s = '0' :: 'x' :: cs ∧ Spec.Thexnum cs n := by
  unfold nat?
  split
  · next cs =>
    rw [hexnum_iff]
    constructor
    · exact fun h => .inr ⟨_, rfl, h⟩
    · rintro (h | ⟨_, e, h⟩)
      · exact absurd h num_not_hex
      · cases e; exact h
  · next not =>
    rw [num_iff]
    constructor
    · exact .inl
    · rintro (h | ⟨_, rfl, _⟩)
      · exact h
      · exact absurd rfl (not _)

/-- A natural number begins with a digit, so with no sign. -/
theorem nat_head {s : List Char} {n : Nat} (h : nat? s = some n) : s.head? ≠ some '+' ∧ s.head? ≠ some '-' := by
  rcases nat_iff.mp h with h | ⟨cs, rfl, _⟩
  · obtain ⟨c, cs, d, rfl, hd⟩ := number_head (num_iff.mpr h)
    have plus : digit? '+' = none := by decide
    have minus : digit? '-' = none := by decide
    constructor <;> intro e <;> cases e
    · rw [plus] at hd; cases hd
    · rw [minus] at hd; cases hd
  · simp

/-! ## Signs -/

theorem sign_iff {s t : List Char} (ht : t.head? ≠ some '+' ∧ t.head? ≠ some '-') {negative signed : Bool} :
    sign s = (negative, signed, t) ↔ s = (if signed then (if negative then '-' else '+') :: t else t) ∧ (negative = true → signed = true) := by
  constructor
  · intro h
    unfold sign at h
    split at h <;> cases h <;> simp
  · rintro ⟨rfl, h⟩
    cases signed with
    | true => cases negative <;> rfl
    | false =>
      cases negative with
      | true => exact absurd (h rfl) (by decide)
      | false =>
        cases t with
        | nil => rfl
        | cons c cs => unfold sign; split <;> first | rfl | (next e => cases e; exact absurd rfl ht.1) | (next e => cases e; exact absurd rfl ht.2)

/-- A text that begins with no sign has none. -/
theorem sign_none {t : List Char} (ht : t.head? ≠ some '+' ∧ t.head? ≠ some '-') : sign t = (false, false, t) := (sign_iff ht).mpr ⟨rfl, nofun⟩

/-- The grammar of signs: nothing or `+` for one, and `-` for minus one. -/
theorem sign_plus {s : List Char} : Spec.Tsign s 1 ↔ s = [] ∨ s = ['+'] := by
  constructor
  · intro h; cases h <;> simp
  · rintro (rfl | rfl)
    · exact .mk
    · exact .mk_2

theorem sign_minus {s : List Char} : Spec.Tsign s (-1) ↔ s = ['-'] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .mk_3

/-! ## Integers -/

/-- spec 016 FR2: `TuN` is a natural number that fits. -/
theorem uN_iff {N : Nat} {s : List Char} {c : uN N} : Spec.TuN N s c ↔ nat? s = some c.toNat := by
  rw [nat_iff]
  constructor
  · intro h
    cases h with
    | num g _ e => exact .inl (uN.mk?_eq_some.mp e ▸ g)
    | hexnum g _ e => exact .inr ⟨_, rfl, uN.mk?_eq_some.mp e ▸ g⟩
  · rintro (g | ⟨cs, rfl, g⟩)
    · exact .num g c.isLt (uN.mk?_eq_some.mpr rfl)
    · exact .hexnum g c.isLt (uN.mk?_eq_some.mpr rfl)

theorem unsigned_iff {N : Nat} {s : List Char} {c : uN N} : unsigned? N s = some (some c) ↔ Spec.TuN N s c := by
  rw [uN_iff]
  unfold unsigned?
  constructor
  · intro h
    obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.mp h
    rw [hn, uN.mk?_eq_some.mp h]
  · intro h
    rw [h, Option.map_some, uN.mk?_eq_some.mpr rfl]

/-- What `TsN` derives: a sign that may be there, a natural number, and the integer that the two are, as the bits that stand for it. -/
theorem sN_iff {N : Nat} {s : List Char} {c : sN N} : Spec.TsN N s c ↔ ∃ t n, 1 ≤ N ∧ nat? t = some n ∧ n < 2 ^ N ∧
    (s = t ∧ c.toInt = n ∨ s = '+' :: t ∧ c.toInt = n ∨ s = '-' :: t ∧ c.toInt = -(n : Int)) := by
  constructor
  · rintro ⟨sign, num, hN, low, high, e⟩
    rename_i z m bs t
    have num := uN_iff.mp num
    have value := (sN.mk?_eq_some.mp e).2
    refine ⟨t, m.toNat, hN, num, m.isLt, ?_⟩
    cases sign with
    | mk => exact .inl ⟨rfl, by omega⟩
    | mk_2 => exact .inr (.inl ⟨rfl, by omega⟩)
    | mk_3 => exact .inr (.inr ⟨rfl, by omega⟩)
  · rintro ⟨t, n, hN, num, small, h⟩
    have num : Spec.TuN N t (BitVec.ofNat N n) := uN_iff.mpr (by rw [num]; simp [Nat.mod_eq_of_lt small])
    have value : ((BitVec.ofNat N n).toNat : Int) = n := by simp [Nat.mod_eq_of_lt small]
    have low := BitVec.le_toInt c
    have high : c.toInt < 2 ^ (N - 1) := BitVec.toInt_lt
    have cast : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
    have of {z : Int} {bs : List Char} (sign : Spec.Tsign bs z) (e : c.toInt = z * n) : Spec.TsN N (bs ++ t) c :=
      .mk sign num hN (by rw [value, ← e, cast]; exact low) (by rw [value, ← e, cast]; exact high) (sN.mk?_eq_some.mpr ⟨hN, by rw [value, e]⟩)
    rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact of .mk (by omega)
    · exact of .mk_2 (by omega)
    · exact of .mk_3 (by omega)

/-- spec 016 FR2: an integer of a text is read exactly as `TiN` has it: a natural number that fits, or one with a sign whose value is between -2^(N-1) and 2^(N-1) - 1. -/
theorem integer_iff {N : Nat} (hN : 0 < N) {s : List Char} {c : iN N} : integer? N s = some (some c) ↔ Spec.TiN N s c := by
  have pow : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hN]
  have positive := Nat.two_pow_pos (N - 1)
  have cast : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
  constructor
  · intro h
    unfold integer? at h
    obtain ⟨negative, signed, t, hs⟩ : ∃ negative signed t, sign s = (negative, signed, t) := ⟨_, _, _, rfl⟩
    rw [hs] at h
    replace h := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨e, both⟩ := (sign_iff (nat_head hn)).mp hs
    have signedOne (hs : Spec.TsN N s c) : Spec.TiN N s c := .sN hs (Integers.inv_signed hN rfl) (uN.mk?_eq_some.mpr rfl)
    cases negative with
    | true =>
      rw [both rfl] at e
      rw [ite_eq_left rfl] at h
      split at h
      · next small =>
        cases h
        refine signedOne (sN_iff.mpr ⟨_, n, hN, hn, by omega, .inr (.inr ⟨e, ?_⟩)⟩)
        refine BitVec.toInt_ofInt_eq_self hN ?_ ?_ <;> omega
      · cases h
    | false =>
      rw [ite_eq_right (by decide)] at h
      cases signed with
      | true =>
        rw [ite_eq_left rfl] at h
        split at h
        · next small =>
          cases h
          refine signedOne (sN_iff.mpr ⟨_, n, hN, hn, by omega, .inr (.inl ⟨e, ?_⟩)⟩)
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
        · cases h
      | false =>
        rw [ite_eq_right (by decide)] at h
        obtain rfl : s = t := e
        have h : uN.mk? N n = some c := h
        exact .uN (uN_iff.mpr (by rw [hn, uN.mk?_eq_some.mp h]))
  · intro h
    unfold integer?
    cases h with
    | uN g =>
      have hn := uN_iff.mp g
      rw [sign_none (nat_head hn)]
      show (nat? s).map _ = _
      rw [hn, Option.map_some]
      exact congrArg some (uN.mk?_eq_some.mpr rfl)
    | sN g e' e =>
      rename_i i n
      obtain ⟨t, m, _, hm, small, h⟩ := sN_iff.mp g
      have ic : i = c := by
        have := Integers.inv_signed hN (c := i) rfl
        rw [e'] at this
        have := Option.some.inj this
        exact BitVec.eq_of_toNat_eq (by rw [uN.mk?_eq_some.mp e, this])
      subst ic
      have begins := nat_head hm
      have bound := BitVec.le_toInt i
      have bound' : i.toInt < 2 ^ (N - 1) := BitVec.toInt_lt
      have wide : ((2 ^ N : Nat) : Int) = 2 * ((2 ^ (N - 1) : Nat) : Int) := by omega
      rcases h with ⟨rfl, v⟩ | ⟨rfl, v⟩ | ⟨rfl, v⟩
      · rw [sign_none begins]
        have : i.toNat = m := by rw [BitVec.toInt_eq_toNat_cond] at v; split at v <;> omega
        show (nat? s).map _ = _
        rw [hm, Option.map_some]
        exact congrArg some (uN.mk?_eq_some.mpr this)
      · show (nat? t).map _ = _
        have : i.toNat = m := by rw [BitVec.toInt_eq_toNat_cond] at v; split at v <;> omega
        have less : m < 2 ^ (N - 1) := by omega
        rw [hm, Option.map_some]
        simp only [Bool.false_eq_true, ↓reduceIte, less]
        rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show (nat? t).map _ = _
        have less : m ≤ 2 ^ (N - 1) := by omega
        rw [hm, Option.map_some]
        simp only [↓reduceIte, less, ← v, BitVec.ofInt_toInt]

/-! ## Digits behind a point -/

/-- What a number of a text has as many of as it has digits: characters that are no `_`. -/
def count (cs : List Char) : Nat := (cs.filter (· ≠ '_')).length

/-- A grammar of digits behind a point that is written as `Tfrac` and `Thexfrac` are: the first digit, divided by the base with what the others are. -/
structure IsFraction (base : Nat) (d? : Char → Option Nat) (G : List Char → Rat → Prop) : Prop where
  one {c : Char} {d : Nat} : d? c = some d → G [c] ((d : Rat) / (base : Rat))
  more {c : Char} {d k : Nat} {s : List Char} {p : Rat} : d? c = some d → k ≤ 1 → G s p → G ([c] ++ (List.replicate k ['_']).flatten ++ s) (((d : Rat) + p) / (base : Rat))
  cases {s : List Char} {q : Rat} : G s q → (∃ c d, s = [c] ∧ d? c = some d ∧ q = (d : Rat) / (base : Rat)) ∨
    ∃ c d k s' p, d? c = some d ∧ k ≤ 1 ∧ G s' p ∧ s = [c] ++ (List.replicate k ['_']).flatten ++ s' ∧ q = ((d : Rat) + p) / (base : Rat)

theorem frac_is_fraction : IsFraction 10 digit? Spec.Tfrac where
  one h := .digit (digit_iff.mpr ⟨_, rfl, h⟩)
  more h hk g := .frac (digit_iff.mpr ⟨_, rfl, h⟩) hk g
  cases g := by
    cases g with
    | digit g => obtain ⟨c, rfl, h⟩ := digit_iff.mp g; exact .inl ⟨_, _, rfl, h, rfl⟩
    | frac g hk g' => obtain ⟨c, rfl, h⟩ := digit_iff.mp g; exact .inr ⟨_, _, _, _, _, h, hk, g', rfl, rfl⟩

theorem hexfrac_is_fraction : IsFraction 16 hexdigit? Spec.Thexfrac where
  one h := .hexdigit (hexdigit_iff.mpr ⟨_, rfl, h⟩)
  more h hk g := .hexfrac (hexdigit_iff.mpr ⟨_, rfl, h⟩) hk g
  cases g := by
    cases g with
    | hexdigit g => obtain ⟨c, rfl, h⟩ := hexdigit_iff.mp g; exact .inl ⟨_, _, rfl, h, rfl⟩
    | hexfrac g hk g' => obtain ⟨c, rfl, h⟩ := hexdigit_iff.mp g; exact .inr ⟨_, _, _, _, _, h, hk, g', rfl, rfl⟩

/-- Digits that come behind others add what they are, and move the others up by their count. -/
theorem digitsFrom_add {base : Nat} {d? : Char → Option Nat} (no : d? '_' = none) (n : Nat) (s : List Char) :
    ∀ k, digitsFrom base d? (n + k) s = (digitsFrom base d? n s).map (· + k * base ^ count s) := by
  induction n, s using digitsFrom.induct (base := base) with
  | case1 n => intro k; simp [digitsFrom, count]
  | case2 n c cs ih =>
    intro k
    simp only [digitsFrom]
    cases hc : d? c with
    | none => rfl
    | some d =>
      have plain : c ≠ '_' := by rintro rfl; rw [no] at hc; cases hc
      simp only [Option.bind_some]
      have := ih d (base * k)
      rw [show base * (n + k) + d = base * n + d + base * k by rw [Nat.mul_add]; omega, this]
      have many : count ('_' :: c :: cs) = count cs + 1 := by simp [count, plain]
      rw [many, Nat.pow_succ]
      congr 1; funext m; rw [Nat.mul_comm base k, Nat.mul_assoc, Nat.mul_comm base]
  | case3 n c cs not ih =>
    intro k
    have step (n : Nat) : digitsFrom base d? n (c :: cs) = (d? c).bind fun d => digitsFrom base d? (base * n + d) cs := by rw [digitsFrom]; exact not
    rw [step, step]
    cases hc : d? c with
    | none => rfl
    | some d =>
      have plain : c ≠ '_' := by rintro rfl; rw [no] at hc; cases hc
      simp only [Option.bind_some]
      have := ih d (base * k)
      rw [show base * (n + k) + d = base * n + d + base * k by rw [Nat.mul_add]; omega, this]
      have many : count (c :: cs) = count cs + 1 := by simp [count, plain]
      rw [many, Nat.pow_succ]
      congr 1; funext m; rw [Nat.mul_comm base k, Nat.mul_assoc, Nat.mul_comm base]

theorem count_cons {c : Char} {cs : List Char} (plain : c ≠ '_') : count (c :: cs) = count cs + 1 := by simp [count, plain]

/-- A digit in front of a number: it counts as many times as the base has the power of the digits behind it. -/
theorem number_cons {base : Nat} {d? : Char → Option Nat} (no : d? '_' = none) {c : Char} {d k : Nat} {s : List Char} {n : Nat} (hc : d? c = some d) (hk : k ≤ 1) (hs : number? base d? s = some n) :
    number? base d? ([c] ++ (List.replicate k ['_']).flatten ++ s) = some (n + d * base ^ count s) := by
  obtain ⟨a, s, e, rfl, ha⟩ := number_head hs
  have plain : a ≠ '_' := by rintro rfl; rw [no] at ha; cases ha
  have hs : digitsFrom base d? e s = some n := by rw [← hs]; simp [number?, ha]
  have first : number? base d? ([c] ++ (List.replicate k ['_']).flatten ++ a :: s) = digitsFrom base d? (base * d + e) s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · show (d? c).bind (fun d => digitsFrom base d? d (a :: s)) = _
      rw [hc, Option.bind_some, digitsFrom]
      · rw [ha, Option.bind_some]
      · intro x y e; exact absurd e plain
    · show (d? c).bind (fun d => digitsFrom base d? d ('_' :: a :: s)) = _
      rw [hc, Option.bind_some, digitsFrom, ha, Option.bind_some]
  rw [first, Nat.add_comm (base * d) e, digitsFrom_add no, hs, count_cons plain, Option.map_some, Nat.pow_succ]
  congr 2; rw [Nat.mul_comm base d, Nat.mul_assoc, Nat.mul_comm base]

/-- A number of several digits is a digit, perhaps with a `_` behind it, and a number. -/
theorem number_uncons {base : Nat} {d? : Char → Option Nat} (no : d? '_' = none) {s : List Char} {n : Nat} (hs : number? base d? s = some n) :
    (∃ c, s = [c] ∧ d? c = some n) ∨ ∃ c d k s' m, d? c = some d ∧ k ≤ 1 ∧ number? base d? s' = some m ∧ s = [c] ++ (List.replicate k ['_']).flatten ++ s' ∧ s'.length < s.length := by
  obtain ⟨c, s, d, rfl, hc⟩ := number_head hs
  have hs : digitsFrom base d? d s = some n := by rw [← hs]; simp [number?, hc]
  cases s with
  | nil => cases hs; exact .inl ⟨c, rfl, hc⟩
  | cons a s =>
    right
    by_cases ha : a = '_'
    · subst ha
      cases s with
      | nil => simp [digitsFrom, no] at hs
      | cons b s =>
        rw [digitsFrom] at hs
        obtain ⟨e, he, hs⟩ := Option.bind_eq_some_iff.mp hs
        have : ∃ m, number? base d? (b :: s) = some m := by
          rw [show base * d + e = e + base * d by omega, digitsFrom_add no] at hs
          obtain ⟨m, hm, _⟩ := Option.map_eq_some_iff.mp hs
          exact ⟨m, by simp [number?, he, hm]⟩
        obtain ⟨m, hm⟩ := this
        exact ⟨c, d, 1, b :: s, m, hc, Nat.le_refl 1, hm, rfl, by simp⟩
    · rw [digitsFrom] at hs
      · obtain ⟨e, he, hs⟩ := Option.bind_eq_some_iff.mp hs
        have : ∃ m, number? base d? (a :: s) = some m := by
          rw [show base * d + e = e + base * d by omega, digitsFrom_add no] at hs
          obtain ⟨m, hm, _⟩ := Option.map_eq_some_iff.mp hs
          exact ⟨m, by simp [number?, he, hm]⟩
        obtain ⟨m, hm⟩ := this
        exact ⟨c, d, 0, a :: s, m, hc, Nat.zero_le 1, hm, rfl, by simp⟩
      · intro x y e; exact absurd e ha

theorem count_join {c : Char} {k : Nat} {s : List Char} (plain : c ≠ '_') : count ([c] ++ (List.replicate k ['_']).flatten ++ s) = count s + 1 := by
  have none_ : ((List.replicate k ['_']).flatten).filter (· ≠ '_') = [] := by rw [signs]; simp
  simp only [count, List.filter_append, none_]
  simp [plain]

theorem power_ne {base : Nat} (positive : 0 < base) (k : Nat) : ((base ^ k : Nat) : Rat) ≠ 0 := by
  have := Nat.pow_pos (n := k) positive
  intro e
  have : base ^ k = 0 := Rat.natCast_inj.mp e
  omega

/-- spec 016 FR2: digits behind a point are the number that they are, divided by the power of the base for as many digits. -/
theorem fraction_iff {base : Nat} {d? : Char → Option Nat} {G : List Char → Rat → Prop} (no : d? '_' = none) (positive : 0 < base) (hG : IsFraction base d? G) {s : List Char} {q : Rat} :
    G s q ↔ ∃ n, number? base d? s = some n ∧ q = (n : Rat) / ((base ^ count s : Nat) : Rat) := by
  have nonzero : (base : Rat) ≠ 0 := by simp; omega
  have power (k : Nat) : ((base ^ k : Nat) : Rat) ≠ 0 := power_ne positive k
  have value {d n k : Nat} : ((d : Rat) + (n : Rat) / ((base ^ k : Nat) : Rat)) / (base : Rat) = ((n + d * base ^ k : Nat) : Rat) / ((base ^ (k + 1) : Nat) : Rat) := by
    have h1 := power k
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul]
    grind
  have digit {c : Char} {d : Nat} (hc : d? c = some d) : c ≠ '_' := by rintro rfl; rw [no] at hc; cases hc
  constructor
  · have go : ∀ (l : Nat) (s : List Char) (q : Rat), s.length ≤ l → G s q → ∃ n, number? base d? s = some n ∧ q = (n : Rat) / ((base ^ count s : Nat) : Rat) := by
      intro l
      induction l with
      | zero => intro s q short g; rcases hG.cases g with ⟨c, d, rfl, _⟩ | ⟨c, d, k, s', p, _, _, _, rfl, _⟩ <;> simp at short
      | succ l ih =>
        intro s q short g
        rcases hG.cases g with ⟨c, d, rfl, hc, rfl⟩ | ⟨c, d, k, s', p, hc, hk, g', rfl, rfl⟩
        · exact ⟨d, by simp [number?, hc, digitsFrom], by simp [count, digit hc]⟩
        · obtain ⟨n, hn, rfl⟩ := ih s' p (by simp at short; omega) g'
          exact ⟨_, number_cons no hc hk hn, by rw [count_join (digit hc)]; exact value⟩
    exact go s.length s q (Nat.le_refl _)
  · rintro ⟨n, hn, rfl⟩
    have go : ∀ (l : Nat) (s : List Char) (n : Nat), s.length ≤ l → number? base d? s = some n → G s ((n : Rat) / ((base ^ count s : Nat) : Rat)) := by
      intro l
      induction l with
      | zero => intro s n short h; obtain ⟨c, cs, _, rfl, _⟩ := number_head h; simp at short
      | succ l ih =>
        intro s n short h
        rcases number_uncons no h with ⟨c, rfl, hc⟩ | ⟨c, d, k, s', m, hc, hk, hm, rfl, shorter⟩
        · simpa [count, digit hc] using hG.one hc
        · have g := hG.more hc hk (ih s' m (by omega) hm)
          have := (number_cons no hc hk hm).symm.trans h
          cases this
          rw [count_join (digit hc), ← value]; exact g
    exact go s.length s n (Nat.le_refl _) hn

/-! ## Floating-point numbers -/

theorem span_loop {p : Char → Bool} (cs acc : List Char) : List.span.loop p cs acc = (acc.reverse ++ cs.takeWhile p, cs.dropWhile p) := by
  induction cs generalizing acc with
  | nil => simp [List.span.loop]
  | cons c cs ih =>
    rw [List.span.loop]
    cases h : p c with
    | true => simp [ih, h]
    | false => simp [h]

/-- The digits that `digitsUpTo` takes: it stops at the first character that is no digit and no `_`. -/
theorem digitsUpTo_iff {d? : Char → Option Nat} {cs w rest : List Char} : digitsUpTo (fun c => (d? c).isSome) cs = (w, rest) ↔
    cs = w ++ rest ∧ (∀ c ∈ w, (d? c).isSome ∨ c = '_') ∧ ∀ c, rest.head? = some c → d? c = none ∧ c ≠ '_' := by
  have taken : digitsUpTo (fun c => (d? c).isSome) cs = (cs.takeWhile fun c => (d? c).isSome || c == '_', cs.dropWhile fun c => (d? c).isSome || c == '_') := by
    unfold digitsUpTo List.span; rw [span_loop]; rfl
  rw [taken]
  constructor
  · intro h
    cases h
    refine ⟨List.takeWhile_append_dropWhile.symm, ?_, ?_⟩
    · intro c hc
      have : ∀ (l : List Char), c ∈ l.takeWhile (fun c => (d? c).isSome || c == '_') → ((d? c).isSome || c == '_') = true := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.takeWhile_cons]
          split
          · next ha => 
            intro h
            rcases List.mem_cons.mp h with rfl | h
            · exact ha
            · exact ih h
          · simp
      simpa using this cs hc
    · intro c hc
      have := List.head?_dropWhile_not (fun c => (d? c).isSome || c == '_') cs
      rw [hc] at this
      simpa using this
  · rintro ⟨rfl, all, stops⟩
    have each : ∀ c ∈ w, ((d? c).isSome || c == '_') = true := by intro c hc; simpa using all c hc
    rw [List.takeWhile_append_of_pos each, List.dropWhile_append_of_pos each]
    cases rest with
    | nil => simp
    | cons c rest =>
      obtain ⟨no, plain⟩ := stops c rfl
      simp [no, plain]

/-- Every character of a number is a digit or a `_`. -/
theorem number_chars {base : Nat} {d? : Char → Option Nat} (no : d? '_' = none) {s : List Char} {n : Nat} (h : number? base d? s = some n) : ∀ c ∈ s, (d? c).isSome ∨ c = '_' := by
  have go : ∀ (l : Nat) (s : List Char) (n : Nat), s.length ≤ l → number? base d? s = some n → ∀ c ∈ s, (d? c).isSome ∨ c = '_' := by
    intro l
    induction l with
    | zero => intro s n short h; obtain ⟨c, cs, _, rfl, _⟩ := number_head h; simp at short
    | succ l ih =>
      intro s n short h
      rcases number_uncons no h with ⟨c, rfl, hc⟩ | ⟨c, d, k, s', m, hc, _, hm, rfl, shorter⟩
      · simp [hc]
      · intro a ha
        rw [signs] at ha
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_replicate] at ha
        rcases ha with rfl | ⟨_, rfl⟩ | ha
        · exact .inl (by simp [hc])
        · exact .inr rfl
        · exact ih s' m (by omega) hm a ha
  exact go s.length s n (Nat.le_refl _) h

/-- What the grammars of mantissas have in common: a number, and a point with digits behind it or none. -/
def IsMantissa (base : Nat) (d? : Char → Option Nat) (s : List Char) (q : Rat) : Prop :=
  ∃ w n, number? base d? w = some n ∧ ((s = w ∨ s = w ++ ['.']) ∧ q = (n : Rat) ∨
    ∃ f m, number? base d? f = some m ∧ s = w ++ '.' :: f ∧ q = (n : Rat) + (m : Rat) / ((base ^ count f : Nat) : Rat))

theorem mant_iff {s : List Char} {q : Rat} : Spec.Tmant s q ↔ IsMantissa 10 digit? s q := by
  constructor
  · rintro (⟨g, hk⟩ | ⟨g, g'⟩)
    · rename_i n w k
      refine ⟨w, n, num_iff.mpr g, .inl ⟨?_, rfl⟩⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · left; simp
      · right; rfl
    · rename_i n p w f
      obtain ⟨m, hm, rfl⟩ := (fraction_iff (by decide) (by decide) frac_is_fraction).mp g'
      exact ⟨w, n, num_iff.mpr g, .inr ⟨f, m, hm, by simp, rfl⟩⟩
  · rintro ⟨w, n, hn, ⟨(rfl | rfl), rfl⟩ | ⟨f, m, hm, rfl, rfl⟩⟩
    · simpa using Spec.Tmant.num (k := 0) (num_iff.mp hn) (by decide)
    · exact Spec.Tmant.num (k := 1) (num_iff.mp hn) (by decide)
    · simpa using Spec.Tmant.frac (num_iff.mp hn) ((fraction_iff (by decide) (by decide) frac_is_fraction).mpr ⟨m, hm, rfl⟩)

theorem hexmant_iff {s : List Char} {q : Rat} : Spec.Thexmant s q ↔ IsMantissa 16 hexdigit? s q := by
  constructor
  · rintro (⟨g, hk⟩ | ⟨g, g'⟩)
    · rename_i n w k
      refine ⟨w, n, hexnum_iff.mpr g, .inl ⟨?_, rfl⟩⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · left; simp
      · right; rfl
    · rename_i n p w f
      obtain ⟨m, hm, rfl⟩ := (fraction_iff (by decide) (by decide) hexfrac_is_fraction).mp g'
      exact ⟨w, n, hexnum_iff.mpr g, .inr ⟨f, m, hm, by simp, rfl⟩⟩
  · rintro ⟨w, n, hn, ⟨(rfl | rfl), rfl⟩ | ⟨f, m, hm, rfl, rfl⟩⟩
    · simpa using Spec.Thexmant.hexnum (k := 0) (hexnum_iff.mp hn) (by decide)
    · exact Spec.Thexmant.hexnum (k := 1) (hexnum_iff.mp hn) (by decide)
    · simpa using Spec.Thexmant.hexfrac (hexnum_iff.mp hn) ((fraction_iff (by decide) (by decide) hexfrac_is_fraction).mpr ⟨m, hm, rfl⟩)

/-- What the grammars of floating-point numbers have in common behind a prefix: a mantissa, and an exponent with a sign, by which a power of another base is meant. -/
def IsFloat (base : Nat) (d? : Char → Option Nat) (isExponent : Char → Bool) (expBase : Nat) (s : List Char) (q : Rat) : Prop :=
  ∃ m p, IsMantissa base d? m p ∧ (s = m ∧ q = p ∨ ∃ c sign ds e, isExponent c = true ∧ number? 10 digit? ds = some e ∧ s = m ++ c :: (sign ++ ds) ∧
    ((sign = [] ∨ sign = ['+']) ∧ q = p * ((expBase ^ e : Nat) : Rat) ∨ sign = ['-'] ∧ q = p / ((expBase ^ e : Nat) : Rat)))

/-- What stands behind a mantissa: nothing, or an exponent. -/
def exponent? (isExponent : Char → Bool) (expBase : Nat) (q : Rat) : List Char → Option Rat
  | [] => some q
  | c :: rest =>
    if isExponent c then do
      let (negative, _, digits) := sign rest
      let e ← number? 10 digit? digits
      some (q * power expBase (if negative then -e else e))
    else none

theorem exponent_cons {isExponent : Char → Bool} {expBase : Nat} {p : Rat} {c : Char} {rest t : List Char} {negative signed : Bool} (hs : sign rest = (negative, signed, t)) :
    exponent? isExponent expBase p (c :: rest) = if isExponent c then (number? 10 digit? t).bind fun e => some (p * power expBase (if negative then -(e : Int) else e)) else none := by
  rw [exponent?, hs]; rfl

theorem exponent_iff {isExponent : Char → Bool} {expBase : Nat} {p q : Rat} {s : List Char} : exponent? isExponent expBase p s = some q ↔
    s = [] ∧ q = p ∨ ∃ c sign ds e, isExponent c = true ∧ number? 10 digit? ds = some e ∧ s = c :: (sign ++ ds) ∧
      ((sign = [] ∨ sign = ['+']) ∧ q = p * ((expBase ^ e : Nat) : Rat) ∨ sign = ['-'] ∧ q = p / ((expBase ^ e : Nat) : Rat)) := by
  have up (e : Nat) : power expBase (e : Int) = ((expBase ^ e : Nat) : Rat) := by unfold power; rw [ite_eq_left (by omega)]; rfl
  have down (e : Nat) : p * power expBase (-(e : Int)) = p / ((expBase ^ e : Nat) : Rat) := by
    unfold power
    split
    · next h =>
      have : e = 0 := by omega
      subst this
      have : ((expBase ^ (-((0 : Nat) : Int)).toNat : Nat) : Rat) = 1 := rfl
      rw [this]
      have : ((expBase ^ 0 : Nat) : Rat) = 1 := rfl
      rw [this]; grind
    · rw [Int.neg_neg, Int.toNat_natCast]; grind
  have digits {ds : List Char} {e : Nat} (h : number? 10 digit? ds = some e) : ds.head? ≠ some '+' ∧ ds.head? ≠ some '-' :=
    nat_head (nat_iff.mpr (.inl (num_iff.mp h)))
  constructor
  · intro h
    cases s with
    | nil => cases h; exact .inl ⟨rfl, rfl⟩
    | cons c s =>
      obtain ⟨negative, signed, t, hs⟩ : ∃ negative signed t, sign s = (negative, signed, t) := ⟨_, _, _, rfl⟩
      rw [exponent_cons hs] at h
      split at h
      · next hc =>
        obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rfl, both⟩ := (sign_iff (digits he)).mp hs
        replace h := Option.some.inj h
        subst h
        refine .inr ⟨c, if signed then [if negative then '-' else '+'] else [], t, e, hc, he, by cases signed <;> rfl, ?_⟩
        cases negative with
        | true => cases both rfl; exact .inr ⟨rfl, down e⟩
        | false => exact .inl ⟨by cases signed <;> simp, by rw [← up]; rfl⟩
      · cases h
  · rintro (⟨rfl, rfl⟩ | ⟨c, _, ds, e, hc, he, rfl, h⟩)
    · rfl
    · rcases h with ⟨(rfl | rfl), rfl⟩ | ⟨rfl, rfl⟩
      · rw [List.nil_append, exponent_cons (sign_none (digits he)), ite_eq_left hc, he, ← up]; rfl
      · rw [exponent_cons (t := ds) (negative := false) (signed := true) rfl, ite_eq_left hc, he, ← up]; rfl
      · rw [exponent_cons (t := ds) (negative := true) (signed := true) rfl, ite_eq_left hc, he, ← down]; rfl

/-- What stands behind the digits of a mantissa: a point with digits behind it or none, and then perhaps an exponent. -/
def point? (base : Nat) (d? : Char → Option Nat) (isExponent : Char → Bool) (expBase n : Nat) : List Char → Option Rat
  | '.' :: rest =>
    let (f, rest) := digitsUpTo (fun c => (d? c).isSome) rest
    if f.isEmpty then exponent? isExponent expBase (n : Rat) rest
    else (number? base d? f).bind fun m => exponent? isExponent expBase ((n : Rat) + (m : Rat) / ((base ^ count f : Nat) : Rat)) rest
  | rest => exponent? isExponent expBase (n : Rat) rest

/-- What `magnitude?` does, with its parts by name. -/
theorem magnitude_eq {base : Nat} {d? : Char → Option Nat} {isExponent : Char → Bool} {expBase : Nat} {cs w rest : List Char} (hs : digitsUpTo (fun c => (d? c).isSome) cs = (w, rest)) :
    magnitude? base d? isExponent expBase cs = (number? base d? w).bind fun n => point? base d? isExponent expBase n rest := by
  unfold magnitude?
  rw [hs]
  show (number? base d? w).bind _ = _
  refine congrArg _ (funext fun n => ?_)
  unfold point?
  split
  · next rest =>
    obtain ⟨f, rest', hr⟩ : ∃ f rest', digitsUpTo (fun c => (d? c).isSome) rest = (f, rest') := ⟨_, _, rfl⟩
    simp only [hr]
    by_cases e : f.isEmpty
    · simp only [e, ↓reduceIte]; rfl
    · simp only [e, Bool.false_eq_true, ↓reduceIte]
      cases number? base d? f <;> rfl
  · next not =>
    split
    · next rest => exact absurd rfl (not rest)
    · rfl

theorem point_eq {base : Nat} {d? : Char → Option Nat} {isExponent : Char → Bool} {expBase n : Nat} {cs f rest : List Char} (hs : digitsUpTo (fun c => (d? c).isSome) cs = (f, rest)) :
    point? base d? isExponent expBase n ('.' :: cs) = if f.isEmpty then exponent? isExponent expBase (n : Rat) rest
      else (number? base d? f).bind fun m => exponent? isExponent expBase ((n : Rat) + (m : Rat) / ((base ^ count f : Nat) : Rat)) rest := by
  rw [point?, hs]

theorem point_none {base : Nat} {d? : Char → Option Nat} {isExponent : Char → Bool} {expBase n : Nat} {cs : List Char} (h : cs.head? ≠ some '.') :
    point? base d? isExponent expBase n cs = exponent? isExponent expBase (n : Rat) cs := by
  unfold point?
  split
  · exact absurd rfl h
  · rfl

/-- The digits that are taken from a text that begins with a number and goes on with none of its characters: the number. -/
theorem taken {base : Nat} {d? : Char → Option Nat} (no : d? '_' = none) {w rest : List Char} {n : Nat} (hw : number? base d? w = some n) (stops : ∀ c, rest.head? = some c → d? c = none ∧ c ≠ '_') :
    digitsUpTo (fun c => (d? c).isSome) (w ++ rest) = (w, rest) := digitsUpTo_iff.mpr ⟨rfl, number_chars no hw, stops⟩

/-- spec 016 FR2: a floating-point number behind its prefix is read exactly as the grammars have it. A point and the letter of an exponent are no digits. -/
theorem magnitude_iff {base : Nat} {d? : Char → Option Nat} {isExponent : Char → Bool} {expBase : Nat} (no : d? '_' = none) (point : d? '.' = none) (apart : ∀ c, isExponent c = true → d? c = none ∧ c ≠ '_' ∧ c ≠ '.')
    {s : List Char} {q : Rat} : magnitude? base d? isExponent expBase s = some q ↔ IsFloat base d? isExponent expBase s q := by
  constructor
  · intro h
    obtain ⟨w, rest, hs⟩ : ∃ w rest, digitsUpTo (fun c => (d? c).isSome) s = (w, rest) := ⟨_, _, rfl⟩
    rw [magnitude_eq hs] at h
    obtain ⟨rfl, _, _⟩ := digitsUpTo_iff.mp hs
    replace h := Option.bind_eq_some_iff.mp h
    obtain ⟨n, hn, h⟩ := h
    by_cases begins : rest.head? = some '.'
    · obtain ⟨rest, rfl⟩ : ∃ r, rest = '.' :: r := by cases rest with | nil => cases begins | cons c r => cases begins; exact ⟨r, rfl⟩
      obtain ⟨f, rest', hr⟩ : ∃ f rest', digitsUpTo (fun c => (d? c).isSome) rest = (f, rest') := ⟨_, _, rfl⟩
      rw [point_eq hr] at h
      obtain ⟨rfl, _, _⟩ := digitsUpTo_iff.mp hr
      cases f with
      | nil =>
        rcases exponent_iff.mp (show exponent? isExponent expBase (n : Rat) rest' = some q from h) with ⟨rfl, rfl⟩ | ⟨c, sign, ds, e, hc, he, rfl, v⟩
        · exact ⟨_, _, ⟨w, n, hn, .inl ⟨.inr rfl, rfl⟩⟩, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, _, ⟨w, n, hn, .inl ⟨.inr rfl, rfl⟩⟩, .inr ⟨c, sign, ds, e, hc, he, by simp, v⟩⟩
      | cons a f =>
        obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp (show (number? base d? (a :: f)).bind _ = some q from h)
        rcases exponent_iff.mp h with ⟨rfl, rfl⟩ | ⟨c, sign, ds, e, hc, he, rfl, v⟩
        · exact ⟨_, _, ⟨w, n, hn, .inr ⟨a :: f, m, hm, rfl, rfl⟩⟩, .inl ⟨by simp, rfl⟩⟩
        · exact ⟨_, _, ⟨w, n, hn, .inr ⟨a :: f, m, hm, rfl, rfl⟩⟩, .inr ⟨c, sign, ds, e, hc, he, by simp, v⟩⟩
    · rw [point_none begins] at h
      rcases exponent_iff.mp h with ⟨rfl, rfl⟩ | ⟨c, sign, ds, e, hc, he, rfl, v⟩
      · exact ⟨_, _, ⟨w, n, hn, .inl ⟨.inl rfl, rfl⟩⟩, .inl ⟨by simp, rfl⟩⟩
      · exact ⟨_, _, ⟨w, n, hn, .inl ⟨.inl rfl, rfl⟩⟩, .inr ⟨c, sign, ds, e, hc, he, rfl, v⟩⟩
  · rintro ⟨m, p, ⟨w, n, hn, hm⟩, hs⟩
    -- What stands behind the mantissa, and that it is read there.
    obtain ⟨rest, rfl, stops, h⟩ : ∃ rest, s = m ++ rest ∧ (∀ c, rest.head? = some c → d? c = none ∧ c ≠ '_' ∧ c ≠ '.') ∧ exponent? isExponent expBase p rest = some q := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨c, sign, ds, e, hc, he, rfl, v⟩
      · exact ⟨[], by simp, nofun, exponent_iff.mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨_, rfl, fun x hx => by cases hx; exact apart _ hc, exponent_iff.mpr (.inr ⟨c, sign, ds, e, hc, he, rfl, v⟩)⟩
    have plain : ∀ c, rest.head? = some c → d? c = none ∧ c ≠ '_' := fun c hc => ⟨(stops c hc).1, (stops c hc).2.1⟩
    have dot : ∀ c, ('.' :: rest).head? = some c → d? c = none ∧ c ≠ '_' := fun c hc => by cases hc; exact ⟨point, by decide⟩
    rcases hm with ⟨(rfl | rfl), rfl⟩ | ⟨f, k, hk, rfl, rfl⟩
    · rw [magnitude_eq (taken no hn plain), hn, Option.bind_some, point_none fun e => (stops '.' e).2.2 rfl]
      exact h
    · rw [List.append_assoc]
      show magnitude? base d? isExponent expBase (w ++ '.' :: rest) = _
      have none_ : digitsUpTo (fun c => (d? c).isSome) rest = ([], rest) := digitsUpTo_iff.mpr ⟨rfl, nofun, plain⟩
      rw [magnitude_eq (taken no hn dot), hn, Option.bind_some, point_eq none_]
      exact h
    · rw [List.append_assoc]
      show magnitude? base d? isExponent expBase (w ++ '.' :: (f ++ rest)) = _
      have dot' : ∀ c, ('.' :: (f ++ rest)).head? = some c → d? c = none ∧ c ≠ '_' := fun c hc => by cases hc; exact ⟨point, by decide⟩
      rw [magnitude_eq (taken no hn dot'), hn, Option.bind_some, point_eq (taken no hk plain)]
      obtain ⟨a, f, _, rfl, _⟩ := number_head hk
      show (number? base d? (a :: f)).bind _ = _
      rw [hk]; exact h

theorem letter_e {s : List Char} : Spec.Tfloat.or1 s ↔ ∃ c, (c == 'e' || c == 'E') = true ∧ s = [c] := by
  constructor
  · intro h
    cases h with
    | case_1 => exact ⟨'E', by decide, rfl⟩
    | case_2 => exact ⟨'e', by decide, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    rcases (by simpa using hc : c = 'e' ∨ c = 'E') with rfl | rfl
    · exact .case_2
    · exact .case_1

theorem letter_e_2 {s : List Char} : Spec.Tfloat.or2 s ↔ Spec.Tfloat.or1 s := by
  constructor <;> intro h <;> cases h
  · exact .case_1
  · exact .case_2
  · exact .case_1
  · exact .case_2

theorem letter_p {s : List Char} : Spec.Thexfloat.or1 s ↔ ∃ c, (c == 'p' || c == 'P') = true ∧ s = [c] := by
  constructor
  · intro h
    cases h with
    | case_1 => exact ⟨'P', by decide, rfl⟩
    | case_2 => exact ⟨'p', by decide, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    rcases (by simpa using hc : c = 'p' ∨ c = 'P') with rfl | rfl
    · exact .case_2
    · exact .case_1

theorem letter_p_2 {s : List Char} : Spec.Thexfloat.or2 s ↔ Spec.Thexfloat.or1 s := by
  constructor <;> intro h <;> cases h
  · exact .case_1
  · exact .case_2
  · exact .case_1
  · exact .case_2

theorem float_iff_shape {s : List Char} {q : Rat} : Spec.Tfloat s q ↔ IsFloat 10 digit? (fun c => c == 'e' || c == 'E') 10 s q := by
  constructor
  · intro h
    cases h with
    | mant g => exact ⟨_, _, mant_iff.mp g, .inl ⟨rfl, rfl⟩⟩
    | num g g' s' n' =>
      obtain ⟨c, hc, rfl⟩ := letter_e.mp g'
      exact ⟨_, _, mant_iff.mp g, .inr ⟨c, _, _, _, hc, num_iff.mpr n', by simp, .inl ⟨sign_plus.mp s', rfl⟩⟩⟩
    | num_2 g g' s' n' _ =>
      obtain ⟨c, hc, rfl⟩ := letter_e.mp (letter_e_2.mp g')
      exact ⟨_, _, mant_iff.mp g, .inr ⟨c, _, _, _, hc, num_iff.mpr n', by simp, .inr ⟨sign_minus.mp s', rfl⟩⟩⟩
  · rintro ⟨m, p, hm, ⟨rfl, rfl⟩ | ⟨c, sign, ds, e, hc, he, rfl, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩⟩
    · exact .mant (mant_iff.mpr hm)
    · simpa using Spec.Tfloat.num (mant_iff.mpr hm) (letter_e.mpr ⟨c, hc, rfl⟩) (sign_plus.mpr hs) (num_iff.mp he)
    · simpa using Spec.Tfloat.num_2 (mant_iff.mpr hm) (letter_e_2.mpr (letter_e.mpr ⟨c, hc, rfl⟩)) (sign_minus.mpr hs) (num_iff.mp he) (by simp)

theorem hexfloat_iff_shape {s : List Char} {q : Rat} : Spec.Thexfloat s q ↔ ∃ t, s = '0' :: 'x' :: t ∧ IsFloat 16 hexdigit? (fun c => c == 'p' || c == 'P') 2 t q := by
  constructor
  · intro h
    cases h with
    | hexmant g => exact ⟨_, rfl, _, _, hexmant_iff.mp g, .inl ⟨rfl, rfl⟩⟩
    | num g g' s' n' =>
      obtain ⟨c, hc, rfl⟩ := letter_p.mp g'
      exact ⟨_, by simp, _, _, hexmant_iff.mp g, .inr ⟨c, _, _, _, hc, num_iff.mpr n', rfl, .inl ⟨sign_plus.mp s', rfl⟩⟩⟩
    | num_2 g g' s' n' _ =>
      obtain ⟨c, hc, rfl⟩ := letter_p.mp (letter_p_2.mp g')
      exact ⟨_, by simp, _, _, hexmant_iff.mp g, .inr ⟨c, _, _, _, hc, num_iff.mpr n', rfl, .inr ⟨sign_minus.mp s', rfl⟩⟩⟩
  · rintro ⟨t, rfl, m, p, hm, ⟨rfl, rfl⟩ | ⟨c, sign, ds, e, hc, he, rfl, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩⟩
    · exact .hexmant (hexmant_iff.mpr hm)
    · simpa using Spec.Thexfloat.num (hexmant_iff.mpr hm) (letter_p.mpr ⟨c, hc, rfl⟩) (sign_plus.mpr hs) (num_iff.mp he)
    · simpa using Spec.Thexfloat.num_2 (hexmant_iff.mpr hm) (letter_p_2.mpr (letter_p.mpr ⟨c, hc, rfl⟩)) (sign_minus.mpr hs) (num_iff.mp he) (by simp)

/-- What a magnitude is that is written in digits: `Tfloat` or `Thexfloat`. -/
def digits? (cs : List Char) : Option Rat := match cs with
  | '0' :: 'x' :: cs => magnitude? 16 hexdigit? (fun c => c == 'p' || c == 'P') 2 cs
  | cs => magnitude? 10 digit? (fun c => c == 'e' || c == 'E') 10 cs

theorem decimal_iff {s : List Char} {q : Rat} : magnitude? 10 digit? (fun c => c == 'e' || c == 'E') 10 s = some q ↔ Spec.Tfloat s q := by
  rw [float_iff_shape]
  refine magnitude_iff (by decide) (by decide) fun c hc => ?_
  rcases (by simpa using hc : c = 'e' ∨ c = 'E') with rfl | rfl <;> decide

theorem hexadecimal_iff {s : List Char} {q : Rat} : magnitude? 16 hexdigit? (fun c => c == 'p' || c == 'P') 2 s = some q ↔ Spec.Thexfloat ('0' :: 'x' :: s) q := by
  rw [hexfloat_iff_shape, magnitude_iff (by decide) (by decide)]
  · constructor
    · exact fun h => ⟨s, rfl, h⟩
    · rintro ⟨t, e, h⟩; cases e; exact h
  · intro c hc
    rcases (by simpa using hc : c = 'p' ∨ c = 'P') with rfl | rfl <;> decide

/-- What a number in digits begins with: a digit, and then no `x` if it is decimal. -/
theorem decimal_head {s : List Char} {q : Rat} (h : Spec.Tfloat s q) : (∃ c cs d, s = c :: cs ∧ digit? c = some d) ∧ ∀ cs, s ≠ '0' :: 'x' :: cs := by
  obtain ⟨m, p, ⟨w, n, hn, hm⟩, hs⟩ := float_iff_shape.mp h
  have begins : ∃ t, s = w ++ t ∧ ∀ c, t.head? = some c → c = '.' ∨ c = 'e' ∨ c = 'E' := by
    have behind : ∃ t, m = w ++ t ∧ (t = [] ∨ t.head? = some '.') := by
      rcases hm with ⟨(rfl | rfl), _⟩ | ⟨f, _, _, rfl, _⟩
      · exact ⟨[], by simp, .inl rfl⟩
      · exact ⟨_, rfl, .inr rfl⟩
      · exact ⟨_, rfl, .inr rfl⟩
    obtain ⟨t, rfl, ht⟩ := behind
    rcases hs with ⟨rfl, _⟩ | ⟨c, sign, ds, e, hc, _, rfl, _⟩
    · exact ⟨t, rfl, fun c hc => by rcases ht with rfl | ht; (· cases hc); rw [ht] at hc; cases hc; exact .inl rfl⟩
    · refine ⟨t ++ c :: (sign ++ ds), by simp, fun x hx => ?_⟩
      rcases ht with rfl | ht
      · cases hx; exact .inr (by simpa using hc)
      · rw [List.head?_append, ht] at hx; cases hx; exact .inl rfl
  obtain ⟨t, rfl, ht⟩ := begins
  obtain ⟨c, cs, d, rfl, hd⟩ := number_head hn
  refine ⟨⟨c, cs ++ t, d, rfl, hd⟩, fun r e => ?_⟩
  cases cs with
  | nil =>
    cases t with
    | nil => cases e
    | cons a t => cases e; rcases ht _ rfl with e | e | e <;> exact absurd e (by decide)
  | cons a cs => cases e; exact num_not_hex (num_iff.mp hn)

theorem digits_iff {s : List Char} {q : Rat} : digits? s = some q ↔ Spec.Tfloat s q ∨ Spec.Thexfloat s q := by
  unfold digits?
  split
  · next cs =>
    rw [hexadecimal_iff]
    constructor
    · exact .inr
    · rintro (h | h)
      · exact absurd rfl ((decimal_head h).2 cs)
      · exact h
  · next not =>
    rw [decimal_iff]
    constructor
    · exact .inl
    · rintro (h | h)
      · exact h
      · obtain ⟨t, rfl, _⟩ := hexfloat_iff_shape.mp h; exact absurd rfl (not t)

/-- A number in digits begins with a digit. -/
theorem digits_head {s : List Char} {q : Rat} (h : digits? s = some q) : ∃ c cs d, s = c :: cs ∧ digit? c = some d := by
  rcases digits_iff.mp h with h | h
  · exact (decimal_head h).1
  · obtain ⟨t, rfl, _⟩ := hexfloat_iff_shape.mp h; exact ⟨_, _, 0, rfl, rfl⟩

/-! ## The whole -/

theorem canon_ok {N n : Nat} (h : Spec.canon_ N = some n) : FNMag.NAN_ok N n := by
  unfold Spec.canon_ at h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next positive =>
    cases h
    exact ⟨Nat.two_pow_pos _, m, hm, Nat.pow_lt_pow_right (by decide) (by omega)⟩
  · cases h

/-- What `floatMagnitude?` does with a text that is none of the three words. -/
theorem magnitude_digits {N : Nat} {cs : List Char} (inf : cs ≠ ['i', 'n', 'f']) (nan : cs ≠ ['n', 'a', 'n']) (payload : ∀ ds, cs ≠ 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: ds) :
    floatMagnitude? N cs = (digits? cs).map fun q => (Spec.ieee_ N q).filter (· ≠ .INF) := by
  unfold floatMagnitude?
  split
  · exact absurd rfl inf
  · exact absurd rfl nan
  · next ds => exact absurd rfl (payload ds)
  · rfl

/-- spec 016 FR2: the magnitude of a floating-point number is read exactly as `TfNmag` has it: the digits, rounded once, `inf`, `nan`, or `nan:0x` and a number that fits into the significand. -/
theorem fNmag_iff {N : Nat} {s : List Char} {m : FNMag N} : floatMagnitude? N s = some (some m) ↔ Spec.TfNmag N s m := by
  have letters {c : Char} {cs : List Char} {q : Rat} (h : digits? (c :: cs) = some q) : c ≠ 'i' ∧ c ≠ 'n' := by
    obtain ⟨_, _, d, e, hd⟩ := digits_head h
    cases e
    constructor <;> rintro rfl <;> exact absurd hd (by rw [show digit? _ = none by decide]; nofun)
  have number {q : Rat} (h : digits? s = some q) (e : Spec.ieee_ N q = some m) (some_ : m ≠ .INF) : floatMagnitude? N s = some (some m) := by
    rw [magnitude_digits (by rintro rfl; exact (letters h).1 rfl) (by rintro rfl; exact (letters h).2 rfl) (by rintro ds rfl; exact (letters h).2 rfl), h]
    simp [e, some_]
  constructor
  · intro h
    by_cases inf : s = ['i', 'n', 'f']
    · subst inf; cases h; exact .INF
    by_cases nan : s = ['n', 'a', 'n']
    · subst nan
      replace h : (do let n ← Spec.canon_ N; if h : FNMag.NAN_ok N n then some (FNMag.NAN n h) else none) = some m := Option.some.inj h
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      rw [dite_eq_left (canon_ok hn)] at h
      cases h
      exact .NAN _ hn
    by_cases payload : ∃ ds, s = 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: ds
    · obtain ⟨ds, rfl⟩ := payload
      replace h : (number? 16 hexdigit? ds).map (fun n => if h : FNMag.NAN_ok N n then some (FNMag.NAN n h) else none) = some (some m) := h
      obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.mp h
      split at h
      · next ok =>
        cases h
        obtain ⟨low, k, hk, high⟩ := ok
        exact .NAN_2 ⟨low, k, hk, high⟩ (hexnum_iff.mp hn) low hk high
      · cases h
    rw [magnitude_digits inf nan fun ds e => payload ⟨ds, e⟩] at h
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h, some_⟩ := Option.filter_eq_some_iff.mp h
    rcases digits_iff.mp hq with g | g
    · exact .float g h (by simpa using some_)
    · exact .hexfloat g h (by simpa using some_)
  · intro h
    cases h with
    | float g e some_ => exact number (digits_iff.mpr (.inl g)) e some_
    | hexfloat g e some_ => exact number (digits_iff.mpr (.inr g)) e some_
    | INF => rfl
    | NAN ok hn =>
      show some (do let n ← Spec.canon_ N; if h : FNMag.NAN_ok N n then some (FNMag.NAN n h) else none) = _
      rw [hn]
      show some (if h : _ then _ else _) = _
      rw [dite_eq_left ok]
    | NAN_2 ok g low hk high =>
      rename_i ds _
      show (number? 16 hexdigit? ds).map (fun n => if h : FNMag.NAN_ok N n then some (FNMag.NAN n h) else none) = _
      rw [hexnum_iff.mpr g, Option.map_some, dite_eq_left ok]

/-- spec 016 FR2, FR10: a floating-point number of a text is read exactly as `TfN` has it. -/
theorem float_iff {N : Nat} {s : List Char} {x : fN N} : float? N s = some (some x) ↔ Spec.TfN N s x := by
  have begins {t : List Char} {m : FNMag N} (h : Spec.TfNmag N t m) : t.head? ≠ some '+' ∧ t.head? ≠ some '-' := by
    have of {q : Rat} (h : digits? t = some q) : t.head? ≠ some '+' ∧ t.head? ≠ some '-' := by
      obtain ⟨c, cs, d, rfl, hd⟩ := digits_head h
      constructor <;> intro e <;> cases e <;> exact absurd hd (by rw [show digit? _ = none by decide]; nofun)
    cases h with
    | float g _ _ => exact of (digits_iff.mpr (.inl g))
    | hexfloat g _ _ => exact of (digits_iff.mpr (.inr g))
    | _ => constructor <;> exact (by intro e; cases e)
  have reads {t : List Char} {negative signed : Bool} (hs : sign s = (negative, signed, t)) :
      float? N s = (floatMagnitude? N t).map (·.map fun m => if negative then .NEG m else .POS m) := by rw [float?, hs]
  constructor
  · intro h
    obtain ⟨negative, signed, t, hs⟩ : ∃ negative signed t, sign s = (negative, signed, t) := ⟨_, _, _, rfl⟩
    rw [reads hs] at h
    obtain ⟨m, hm, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m, rfl, h⟩ := Option.map_eq_some_iff.mp h
    have g := fNmag_iff.mp hm
    obtain ⟨rfl, both⟩ := (sign_iff (begins g)).mp hs
    cases negative with
    | true => cases both rfl; cases h; exact .NEG (sign_minus.mpr rfl) g
    | false =>
      cases h
      cases signed with
      | true => exact .POS (sign_plus.mpr (.inr rfl)) g
      | false => exact .POS (sign_plus.mpr (.inl rfl)) g
  · intro h
    cases h with
    | POS hs g =>
      rename_i t
      rcases sign_plus.mp hs with rfl | rfl
      · rw [reads (sign_none (begins g)), List.nil_append, fNmag_iff.mpr g]; rfl
      · rw [reads (t := t) (negative := false) (signed := true) rfl, fNmag_iff.mpr g]; rfl
    | NEG hs g =>
      rename_i t
      obtain rfl := sign_minus.mp hs
      rw [reads (t := t) (negative := true) (signed := true) rfl, fNmag_iff.mpr g]; rfl

end Wasm.Text
