import Wasm.Integers
import Wasm.Operators.Bounds

/-!
# What the sentences of the chapter on numerics claim

The document's formulas are the generated functions, or are proved to be theirs in `Wasm.Document`, `Wasm.Numbers` and `Wasm.Nans`. Its prose and
its notes say what follows from them. Each such claim is a theorem here, with its words, and `marks.txt` beside the corrections names it for the
sentence.
-/

namespace Wasm.Sentences

open Numbers Integers Test

variable {N N' : Nat} {P : Choices}

/-! ## Integers -/

/-- spec 016 FR1: "This operator is partial": `$irem_` has no result where the divisor is 0, and nowhere else. (For `$idiv_` it is
`Wasm.Integers.division_has_no_result`.) -/
theorem remainder_has_no_result (sx : Sx) (i_1 i_2 : iN N) : Spec.irem_ N sx i_1 i_2 = some none ↔ i_2.toNat = 0 := by
  by_cases zero : i_2.toNat = 0
  · cases sx <;> simp [Spec.irem_, zero]
  simp only [zero, iff_false]
  intro h
  cases sx with
  | U =>
    simp only [Spec.irem_, zero, ite_false, ne_eq, not_false_eq_true, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; cases h
  | S =>
    simp only [Spec.irem_, zero, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, _, h⟩ := h; cases h
    · cases h

/-- spec 016 FR1: "As long as both operators are defined, it holds that i_1 = i_2 · idivu(i_1, i_2) + iremu(i_1, i_2)." -/
theorem quotient_and_remainder {i_1 i_2 q r : iN N} (hq : Spec.idiv_ N .U i_1 i_2 = some (some q)) (hr : Spec.irem_ N .U i_1 i_2 = some (some r)) :
    i_1.toNat = i_2.toNat * q.toNat + r.toNat := by
  by_cases zero : i_2.toNat = 0
  · simp [Spec.idiv_, zero] at hq
  simp only [Spec.idiv_, Spec.irem_, zero, ite_false, ne_eq, not_false_eq_true, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at hq hr
  obtain ⟨a, ha, _, ha', rfl⟩ := hq
  obtain ⟨b, hb, _, hb', rfl⟩ := hr
  have ha := ((equal_to_a_natural_number a).1 _).mp ha
  have hb := ((equal_to_a_natural_number b).1 _).mp hb
  rw [uN.mk?_eq_some.mp ha', uN.mk?_eq_some.mp hb']
  rw [ha] at hb
  have : ((i_2.toNat * a + b : Nat) : Int) = i_1.toNat := by rw [Int.natCast_add, Int.natCast_mul]; omega
  omega

/-- spec 016 FR1: "As long as both operators are defined, it holds that i_1 = i_2 · idivs(i_1, i_2) + irems(i_1, i_2)", of the numbers with
their signs. -/
theorem signed_quotient_and_remainder {i_1 i_2 q r : iN N} (hq : Spec.idiv_ N .S i_1 i_2 = some (some q))
    (hr : Spec.irem_ N .S i_1 i_2 = some (some r)) : i_1.toInt = i_2.toInt * q.toInt + r.toInt := by
  by_cases zero : i_2.toNat = 0
  · simp [Spec.idiv_, zero] at hq
  have h : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (by have := i_2.isLt; omega) zero
    · exact h
  have value {i : Int} {n : Nat} {c : iN N} (a : Spec.inv_signed_ N i = some n) (b : uN.mk? N n = some c) : c.toInt = i := by
    have e := ((signed_is_bijective h).2.2 n i).mpr a
    rw [← uN.mk?_eq_some.mp b, signed_eq h] at e
    exact Option.some.inj e
  simp only [Spec.idiv_, zero, ite_false, signed_eq h, Option.bind_eq_bind, Option.bind_some] at hq
  simp only [Spec.irem_, zero, ite_false, signed_eq h, Option.bind_eq_bind, Option.bind_some] at hr
  split at hq
  · cases hq
  split at hq
  · next nonzero =>
    rw [ite_eq_left nonzero] at hr
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hq hr
    obtain ⟨a, ha, _, ha', rfl⟩ := hq
    obtain ⟨b, hb, _, hb', rfl⟩ := hr
    rw [value ha ha', value hb hb']; omega
  · cases hq

/-- spec 016 FR1, FR10: "This operator is partial. It is not defined for NaNs, infinities, or values for which the result is out of range",
and it is for all others: with a sign the range is that of the numbers with a sign. -/
theorem truncation_has_no_result (h : 1 ≤ N') (sx : Sx) (z : fN N) : Spec.trunc__ N N' sx z = some none ↔
    Nans.IsNan z ∨ z = .POS .INF ∨ z = .NEG .INF ∨ ∃ q, Spec.fval_ N z = some q ∧
      ¬(match sx with
        | .U => 0 ≤ Spec.truncz q ∧ Spec.truncz q < ((2 ^ N' : Nat) : Int)
        | .S => -((2 ^ (N' - 1) : Nat) : Int) ≤ Spec.truncz q ∧ Spec.truncz q < ((2 ^ (N' - 1) : Nat) : Int)) := by
  -- What gives a number, whatever comes before it, is not `some none`.
  have number {α : Type} {o : Option α} {f : α → Option Nat} : (o.bind fun a => (f a).bind fun n => (uN.mk? N' n).bind fun c => some (some c)) ≠ some none := by
    simp [Option.bind_eq_some_iff]
  have in_range {c d : Prop} [Decidable c] {out : Option (Option (iN N'))} (some_number : out ≠ some none) (same : c ↔ d) :
      (if c then out else some none) = some none ↔ ¬d := by
    split
    · next hc => simp [some_number, same.mp hc]
    · next hc => simpa using fun hd => hc (same.mpr hd)
  have of_mag {p : FNMag N} {q : Rat} (hq : Spec.fmag_ N p = some q) : Spec.fval_ N (.POS p) = some q ∧ Spec.fval_ N (.NEG p) = some (-q) :=
    ⟨hq, by rw [Spec.fval_, hq]; rfl⟩
  rcases z with (⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩) | (⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩)
  case POS.INF | NEG.INF => cases sx <;> simp [Spec.trunc__]
  case POS.NAN | NEG.NAN => cases sx <;> simp [Spec.trunc__, Nans.IsNan]
  case POS.NORM | NEG.NORM =>
    obtain ⟨q, hq⟩ := norm_value ok
    cases sx <;> simp only [Spec.trunc__, hq, of_mag hq, Option.bind_eq_bind, Option.mem_some_iff, exists_eq_left', Option.some.injEq, Nans.IsNan, reduceCtorEq,
      fN.POS.injEq, fN.NEG.injEq, false_or] <;> exact in_range number (by omega)
  case POS.SUBNORM | NEG.SUBNORM =>
    obtain ⟨q, hq⟩ := subnorm_value ok
    cases sx <;> simp only [Spec.trunc__, hq, of_mag hq, Option.bind_eq_bind, Option.mem_some_iff, exists_eq_left', Option.some.injEq, Nans.IsNan, reduceCtorEq,
      fN.POS.injEq, fN.NEG.injEq, false_or] <;> exact in_range number (by omega)

/-- spec 016 FR1: "In the abstract syntax, unsigned extension just reinterprets the same value." -/
theorem unsigned_extension_keeps_the_value {i : iN N} {c : iN N'} (h : Spec.extend__ N N' .U i = some c) : c.toNat = i.toNat :=
  uN.mk?_eq_some.mp h

/-! ## Floating-point numbers -/

/-- A number that has a value is of a width with floating-point numbers. -/
theorem width_of_value {z : fN N} {q : Rat} (h : Spec.fval_ N z = some q) : ∃ M E B, Width N M E B := by
  rcases width_or_none N with w | ⟨m, _, _⟩
  · exact w
  · rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> simp [Spec.fval_, Spec.fmag_, m] at h

theorem zero_value (ok : FNMag.SUBNORM_ok N 0) : Spec.fval_ N (.POS (.SUBNORM 0 ok) : fN N) = some 0 ∧ Spec.fval_ N (.NEG (.SUBNORM 0 ok) : fN N) = some 0 := by
  have pos : Spec.fmag_ N (.SUBNORM 0 ok) = some 0 := by
    obtain ⟨q, hq⟩ := subnorm_value ok
    obtain ⟨M, E, B, w⟩ := width_of_value (z := .POS (.SUBNORM 0 ok)) hq
    rw [fmag_eq w]; simp [parts]
  exact ⟨pos, by rw [show Spec.fval_ N (.NEG (.SUBNORM 0 ok) : fN N) = (Spec.fmag_ N (.SUBNORM 0 ok)).bind fun n => some (-n) from rfl, pos]; rfl⟩

/-- Rounding does not change what is a floating-point number, but for the sign of a zero. -/
theorem rounds_to_itself {z : fN N} {q : Rat} (h : Spec.fval_ N z = some q) (nonzero : q ≠ 0) : Spec.float_ N q = some z := by
  obtain ⟨M, E, B, w⟩ := width_of_value h
  exact (float_iff w).mpr (.exact nonzero h)

/-- spec 016 FR1: "Up to the non-determinism regarding NaNs, it always holds that fsub_N(z_1, z_2) = fadd_N(z_1, fneg_N(z_2))." With all
NaNs that each may give, too: `$fneg_` gives one number. -/
theorem difference_is_a_sum (z_1 z_2 : fN N) : ∃ z, Spec.fneg_ N z_2 = [z] ∧ Spec.fsub_ P N z_1 z_2 = Spec.fadd_ P N z_1 z := by
  refine ⟨Spec.fminus_ N z_2, by rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rfl, ?_⟩
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · rw [Nans.fsub_nan h, Nans.fadd_nan (by simpa [Symmetric.minus_nan] using h)]
    exact Symmetric.nans_congr (by simp [Symmetric.canonical_minus])
  · have sum (a b : fN N) : ((Spec.fval_ N a).bind fun x => (Spec.fval_ N b).bind fun y => (Spec.float_ N (x - y)).bind fun f => some [f]) =
        (Spec.fval_ N a).bind fun x => (Spec.fval_ N (Spec.fminus_ N b)).bind fun y => (Spec.float_ N (x + y)).bind fun f => some [f] := by
      rw [Symmetric.value_minus]
      cases Spec.fval_ N a <;> cases Spec.fval_ N b <;> simp [Rat.sub_eq_add_neg]
    -- 0 - z_2, where z_2 has the other sign, is computed, and is the number without its sign.
    have from_zero (a b : fN N) (ha : Spec.fval_ N a = some 0) (hb : ∃ q, Spec.fval_ N b = some q) (nonzero : ∀ ok, b ≠ .POS (.SUBNORM 0 ok) ∧ b ≠ .NEG (.SUBNORM 0 ok)) :
        ((Spec.fval_ N a).bind fun x => (Spec.fval_ N b).bind fun y => (Spec.float_ N (x - y)).bind fun f => some [f]) = some [Spec.fminus_ N b] := by
      obtain ⟨q, hq⟩ := hb
      have q0 : q ≠ 0 := by
        rintro rfl
        obtain ⟨ok, e | e⟩ := Symmetric.zero_of_value hq
        · exact (nonzero ok).1 e
        · exact (nonzero ok).2 e
      have m : Spec.fval_ N (Spec.fminus_ N b) = some (0 - q) := by rw [Symmetric.value_minus, hq, Option.map_some]; congr 1; grind
      rw [ha, hq, Option.bind_some, Option.bind_some, rounds_to_itself m (by grind)]; rfl
    rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
    all_goals
      rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
    all_goals first
      | (simp only [Spec.fsub_, Spec.fadd_, Spec.fminus_]; done)
      | rfl
      | exact sum _ _
      | exact from_zero _ _ (zero_value a).1 (has_value (by simp) (by simp) (by simp) (by simp)) (by simp)
      | exact from_zero _ _ (zero_value a).2 (has_value (by simp) (by simp) (by simp) (by simp)) (by simp)
      | (simp only [Spec.fsub_, Spec.fadd_, Spec.fminus_]
         split
         · rfl
         · exact sum _ _)

/-- spec 016 FR1: "A limit number … that magnitude is 2^{128} for N = 32 and 2^{1024} for N = 64": it is the smallest power of 2 that no
number of the width is. -/
theorem limits : limit 32 = 2 ^ 128 ∧ limit 64 = 2 ^ 1024 ∧ ∀ {M E B : Nat}, Width N M E B →
    ¬Exact N (limit N) ∧ ∀ i : Int, 0 ≤ i → ¬Exact N (2 ^ i) → limit N ≤ 2 ^ i := by
  have power {B n : Nat} (h : B + 1 = n) : (2 : Rat) ^ ((B : Int) + 1) = 2 ^ n := by rw [← h, ← Rat.zpow_natCast]; rfl
  refine ⟨(limit_eq width_32).trans (power rfl), (limit_eq width_64).trans (power rfl), fun {M E B} w => ⟨fun h => ?_, fun i h0 h => ?_⟩⟩
  · have := (exact_lt_limit w h).2; grind
  · rw [limit_eq w]
    refine two_pow_mono (Int.not_lt.mp fun low => h ?_)
    have e : ((2 ^ M : Nat) : Rat) * 2 ^ (i - (M : Int)) = 2 ^ i := (scale M i).symm
    rw [← e]
    exact exact_of_digits w ⟨by rw [Nat.pow_succ]; have := Nat.two_pow_pos M; omega, by have := w.bias_pos; omega, by omega, fun _ => Nat.le_refl _⟩

/-- spec 016 FR1: "Each of these functions is a bijection, hence they are invertible": numbers of both kinds have as many bits as their
width, each sequence of N bits is that of one number, and the inverse gives it. -/
theorem bits_are_bijective : (∀ (bs : List Bit) (i : iN N), Spec.inv_ibits_ N bs = some i ↔ Spec.ibits_ N i = bs) ∧
    (∀ bs : List Bit, bs.length = N → ∃ i, Spec.ibits_ N i = bs) ∧ ∀ {M E B : Nat}, Width N M E B →
      (∀ (bs : List Bit) (f : fN N), Spec.inv_fbits_ N bs = some f ↔ Spec.fbits_ N f = some bs) ∧
      (∀ f : fN N, ∃ bs, Spec.fbits_ N f = some bs ∧ bs.length = N) ∧ ∀ bs : List Bit, bs.length = N → ∃ f, Spec.fbits_ N f = some bs := by
  refine ⟨fun bs i => inv_ibits_iff, fun bs h => ?_, fun w => ⟨fun bs f => inv_fbits_iff w, fbits_length w, fun bs h => ?_⟩⟩
  · refine ⟨BitVec.ofNat N (Spec.number bs), ibits_iff.mpr ⟨h, ?_⟩⟩
    have := number_lt bs
    rw [h] at this
    simpa using (Nat.mod_eq_of_lt this).symm
  · obtain ⟨f, e⟩ := fbits_surjective w h
    exact ⟨f, (inv_fbits_iff w).mp e⟩

/-- spec 016 FR1: "Again these functions are invertible bijections": the bytes of a number, of either kind. -/
theorem bytes_are_bijective : (∀ (bytes : List Byte) (i : iN N), Spec.inv_ibytes_ N bytes = some i ↔ Spec.ibytes_ N i = some bytes) ∧
    (8 ∣ N → ∀ i : iN N, ∃ bytes, Spec.ibytes_ N i = some bytes ∧ 8 * bytes.length = N) ∧
    (∀ k, N = 8 * k → ∀ bytes : List Byte, bytes.length = k → ∃ i, Spec.ibytes_ N i = some bytes) ∧ ∀ {M E B : Nat}, Width N M E B →
      (∀ (bytes : List Byte) (f : fN N), Spec.inv_fbytes_ N bytes = some f ↔ Spec.fbytes_ N f = some bytes) ∧
      ∀ k, N = 8 * k → (∀ f : fN N, ∃ bytes, Spec.fbytes_ N f = some bytes ∧ bytes.length = k) ∧
        ∀ bytes : List Byte, bytes.length = k → ∃ f, Spec.fbytes_ N f = some bytes := by
  refine ⟨fun _ _ => inv_ibytes_iff, fun h i => ibytes_isSome h i, fun k e bytes l => ?_, fun w => ⟨fun _ _ => inv_fbytes_iff w, fun k e => ?_⟩⟩
  · subst e; obtain ⟨i, h⟩ := coded_int.all l; exact ⟨i, inv_ibytes_iff.mp h⟩
  · have c := coded_float w e
    exact ⟨c.length, fun bytes l => by obtain ⟨f, h⟩ := c.all l; exact ⟨f, c.inverse.mp h⟩⟩

/-- Values that have k bytes each, as many as fill a vector, are the lanes of one. -/
theorem lanes_of {α : Type} {k M : Nat} {to : α → Option (List Byte)} {of : List Byte → Option α} (c : Coded k to of) (h : 8 * k * M = 128)
    (cs : List α) (len : cs.length = M) : ∃ v, ((Spec.ibytes_ 128 v).bind fun bytes => (List.range M).mapM fun j =>
      if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) = some cs := by
  have bytes : ∀ cs : List α, ∃ bss, cs.mapM to = some bss ∧ (Spec.concat_ bss).length = cs.length * k := by
    intro cs
    induction cs with
    | nil => exact ⟨[], rfl, by simp [Spec.concat_]⟩
    | cons x cs ih =>
      obtain ⟨bs, h1, l1⟩ := c.length x
      obtain ⟨bss, h2, l2⟩ := ih
      exact ⟨bs :: bss, by simp [List.mapM_cons, h1, h2], by simp [Spec.concat_, l1, l2, Nat.succ_mul, Nat.add_comm]⟩
  obtain ⟨bss, e, l⟩ := bytes cs
  obtain ⟨v, hv⟩ := (coded_int (k := 16)).all (bytes := Spec.concat_ bss) (by rw [Nat.mul_assoc] at h; rw [l, len, Nat.mul_comm]; omega)
  exact ⟨v, (lanes_go c h v cs).mpr ⟨len, by rw [e]; exact hv⟩⟩

-- The bytes of a number are not to be computed where two sides are compared.
attribute [local irreducible] Spec.ibytes_ Spec.inv_ibytes_ Spec.fbytes_ Spec.inv_fbytes_ Rat.toNat? Spec.concat_ in
/-- spec 016 FR1: "This function is a bijection on iN, hence it is invertible": every vector has lanes, every sequence of as many values is
that of one vector, and `$inv_lanes_` gives it. -/
theorem lanes_are_bijective (sh : Shape) : (∀ v, ∃ cs, Spec.lanes_ sh v = some cs ∧ cs.length = (Spec.dim sh).i) ∧
    (∀ cs, cs.length = (Spec.dim sh).i → ∃ v, Spec.lanes_ sh v = some cs) ∧ ∀ v cs, Spec.lanes_ sh v = some cs ↔ Spec.inv_lanes_ sh cs = some v := by
  refine ⟨lanes_isSome sh, ?_, fun v cs => lanes_iff⟩
  match sh with
  | .X .I32 _ h => exact fun cs l => by obtain ⟨v, e⟩ := lanes_of (coded_int (k := 4)) h cs l; exact ⟨v, (take_eq (k := 4) rfl _ v).trans e⟩
  | .X .I64 _ h => exact fun cs l => by obtain ⟨v, e⟩ := lanes_of (coded_int (k := 8)) h cs l; exact ⟨v, (take_eq (k := 8) rfl _ v).trans e⟩
  | .X .F32 _ h => exact fun cs l => by obtain ⟨v, e⟩ := lanes_of (coded_float width_32 (k := 4) rfl) h cs l; exact ⟨v, (take_eq (k := 4) rfl _ v).trans e⟩
  | .X .F64 _ h => exact fun cs l => by obtain ⟨v, e⟩ := lanes_of (coded_float width_64 (k := 8) rfl) h cs l; exact ⟨v, (take_eq (k := 8) rfl _ v).trans e⟩
  | .X .I8 _ h => exact fun cs l => by obtain ⟨v, e⟩ := lanes_of (coded_int (k := 1)) h cs l; exact ⟨v, (take_eq (k := 1) rfl _ v).trans e⟩
  | .X .I16 _ h => exact fun cs l => by obtain ⟨v, e⟩ := lanes_of (coded_int (k := 2)) h cs l; exact ⟨v, (take_eq (k := 2) rfl _ v).trans e⟩

/-! ## Rounding: where the words and the formula differ in form -/

section
variable {M E B : Nat} (w : Width N M E B)
include w

theorem zero_is_a_candidate : Candidate N 0 := .inl ⟨_, value_zero w⟩

/-- spec 016 FR1: "Else if |r - z_1| = |r - z_2| and the significand of z_1 is even, then let z be z_1. Else, let z be z_2." The formula has
a condition in the last case too, that z_2 is even: one of the two always is. -/
theorem one_is_even {a b : Rat} (c : CandidatePair N a b) : Even N a ∨ Even N b := by
  have from_zero {a b : Rat} (a0 : 0 ≤ a) (c : CandidatePair N a b) : Even N a ∨ Even N b := by
    obtain ⟨ca, cb, ab, none_between⟩ := c
    have low : a < (a + b) / 2 := by grind
    have high : (a + b) / 2 < b := by grind
    have same : ((a + b) / 2 - a).abs = ((a + b) / 2 - b).abs := (distances low high).2.2.mpr rfl
    obtain ⟨p, _, i⟩ := ieee_pos w (q := (a + b) / 2) (by grind)
    cases i with
    | zero h => grind
    | exact h v => rcases none_between _ (.inl ⟨_, v⟩) with h | h <;> grind
    | above h => have := candidate_le w cb; grind
    | @closest a' b' _ h _ h1 h2 pair near =>
      obtain ⟨ca', cb', _, none'⟩ := pair
      have ea : a = a' := by
        rcases none' _ ca with x | x <;> rcases none_between _ ca' with y | y <;> grind
      have eb : b = b' := by
        rcases none' _ cb with x | x <;> rcases none_between _ cb' with y | y <;> grind
      subst ea eb
      cases near with
      | first h => grind
      | second h => grind
      | first_even _ h => exact .inl h
      | second_even _ h => exact .inr h
  rcases c.2.2.2 0 (zero_is_a_candidate w) with h | h
  · exact from_zero h c
  · rcases from_zero (by grind) (pair_minus c) with e | e
    · exact .inr (by simpa using even_minus e)
    · exact .inl (by simpa using even_minus e)

/-- spec 016 FR1: "Else if z is a limit number, then: if r < 0, then return -∞. Else, return +∞." The formula takes the sign of the limit,
which is that of r. -/
theorem limits_have_the_sign {r a b : Rat} (c : CandidatePair N a b) (h1 : a < r) (h2 : r < b) :
    (a = limit N ∨ b = limit N → 0 < r) ∧ (a = -limit N ∨ b = -limit N → r < 0) := by
  have l := limit_pos w
  have ha := candidate_le w (candidate_neg c.1)
  have hb := candidate_le w c.2.1
  have ab := c.2.2.1
  rcases c.2.2.2 0 (zero_is_a_candidate w) with h | h <;> constructor <;> rintro (rfl | rfl) <;> grind

end

end Wasm.Sentences
