import Wasm.Utf8
import Wasm.Gen.ExecutionInstructions
import Wasm.Gen.TextValues
import Wasm.Operators.Bounds
import Wasm.Tactic.Compute

/-!
# Conversions of numbers that the generated Lean leaves out

In the official form of the source a sum has the type of its left side, and a number is converted to it on the way: `(n - 2^7 : int <:> nat)`.
Such a conversion has no value where the number is not one of the smaller type. Where the generated Lean needs the number in the smaller type,
it has that condition (`7 ≤ N`, `8 ∣ N`, `Int.toNat? i = some n`). Elsewhere it computes on in the larger type: these places are in the
generator's list `LARGER` (`crates/wasm-gen/src/lean/hand.rs`), each with a theorem from here, and a new one stops it. What is computed is the same, but for `BsN`, `Tfrac`, `Thexfrac`, `Tmant` and `Thexmant`, where the official form cannot be meant
(`docs/spec-issues/wasm-conversions-in-sums.md`).
-/

namespace Wasm.Test.Conversions

open Integers

/-! ## Numbers of several bytes -/

/-- spec 016 FR1: `BuN`, the second production, takes `n - 2^7` as an integer, and the official form as a natural number. The sum is the
same for every byte that the production can have. -/
theorem uN_agrees {m n c : Nat} (h : n ≥ 2 ^ 7) :
    Int.toNat? (((2 ^ 7 * m : Nat) : Int) + ((n : Int) - ((2 ^ 7 : Nat) : Int))) = some c ↔ 2 ^ 7 * m + (n - 2 ^ 7) = c := by
  have : ((2 ^ 7 * m : Nat) : Int) + ((n : Int) - ((2 ^ 7 : Nat) : Int)) = ((2 ^ 7 * m + (n - 2 ^ 7) : Nat) : Int) := by omega
  rw [this]
  simp [Int.toNat?]

/-- spec 016 FR1: `BsN`, the third production, for an `i` that is not negative: the official form gives the same. -/
theorem sN_agrees_from_zero {i : Int} {n : Nat} (hn : n ≥ 2 ^ 7) (hi : 0 ≤ i) :
    ((2 ^ 7 : Nat) : Int) * i + ((n : Int) - ((2 ^ 7 : Nat) : Int)) = ((2 ^ 7 * i.toNat + (n - 2 ^ 7) : Nat) : Int) := by
  omega

/-! ## UTF-8 -/

/-- spec 016 FR1: the clauses of two, three and four bytes have `b_1 - 0xC0`, `- 0xE0` and `- 0xF0`, which are natural numbers in the
official form. Where a clause holds they are. -/
theorem utf8_first_bytes {ch : Char} {bs : List Byte} (h : Spec.utf8single_clauses ch bs) :
    match bs with
    | [_] => True
    | b :: _ :: [] => 0xC0 ≤ b.toNat
    | b :: _ :: _ :: [] => 0xE0 ≤ b.toNat
    | b :: _ => 0xF0 ≤ b.toNat
    | [] => False := by
  cases h with
  | clause_1 => trivial
  | clause_2 least most c2 is => rw [Spec.cont_eq_some] at c2; dsimp only; omega
  | clause_3 range c2 c3 is => rw [Spec.cont_eq_some] at c2 c3; dsimp only; omega
  | clause_4 least most c2 c3 c4 is => rw [Spec.cont_eq_some] at c2 c3 c4; dsimp only; omega

/-! ## Loads, stores and data: `N/8`

The rules that trap compare rationals, and in the official form `N/8` is a natural number. Every width there is one of whole bytes. -/

/-- spec 016 FR1: every width of a load, a store or a piece of data has whole bytes. -/
theorem widths_are_whole : (∀ N, Sz.mk_ok N → 8 ∣ N) ∧ (∀ nt, 8 ∣ Spec.size nt) ∧ (∀ vt, 8 ∣ Spec.vsize vt) ∧
    ∀ zt n, Spec.zsize zt = some n → 8 ∣ n := by
  refine ⟨fun N h => ?_, fun nt => ?_, fun vt => ?_, fun zt n h => ?_⟩
  · simp only [Sz.mk_ok] at h; omega
  · cases nt <;> decide
  · cases vt; decide
  · cases zt <;> simp [Spec.zsize, Spec.size, Spec.vsize, Spec.psize] at h <;> omega

/-- spec 016 FR1: so has every atomic access, and every load of a vector from a shared memory. -/
theorem shared_widths_are_whole : (∀ nt op n, Spec.atomicsize nt op = some n → 8 ∣ n) ∧ ∀ op, 8 ∣ Spec.vloadbits op := by
  have width (sz : Sz) : 8 ∣ sz.i := by have := sz.h; simp only [Sz.mk_ok] at this; omega
  constructor
  · intro nt op n h
    cases op with
    | none => obtain rfl := Option.some.inj h; cases nt <;> decide
    | some op => cases nt <;> cases op <;> obtain rfl := Option.some.inj h <;> exact width _
  · intro op
    match op with
    | none => decide
    | some (.SHAPE_X sz M _ _) => exact Nat.dvd_trans (width sz) (Nat.dvd_mul_right ..)
    | some (.SPLAT sz) => exact width sz
    | some (.ZERO sz _) => exact width sz

/-- spec 016 FR1: `a + n/8 > l` says the same of rationals and of natural numbers. -/
theorem bounds_agree {a n l : Nat} (h : 8 ∣ n) : (a : Rat) + (n : Rat) / (8 : Rat) > (l : Rat) ↔ a + n / 8 > l := by
  obtain ⟨k, rfl⟩ := h
  have : ((8 * k : Nat) : Rat) / 8 = (k : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_comm, show ((8 : Nat) : Rat) = 8 from rfl, Rat.mul_div_cancel (by decide)]
  rw [this, Nat.mul_div_cancel_left _ (by decide), ← Rat.natCast_add]
  exact Rat.natCast_lt_natCast

/-- spec 016 FR1: and so have several of them, `K * M` and `n * $zsize(zt)`. -/
theorem products_are_whole {K M : Nat} (h : 8 ∣ K) : 8 ∣ K * M ∧ 8 ∣ M * K :=
  ⟨Nat.dvd_trans h (Nat.dvd_mul_right ..), Nat.dvd_trans h (Nat.dvd_mul_left ..)⟩

/-! ## Fractions -/

/-- A digit is below 10, and a hexadecimal one below 16. -/
theorem digit_below {cs : List Char} {d : Nat} (h : Spec.Tdigit cs d) : d < 10 := by cases h <;> decide

theorem hexdigit_below {cs : List Char} {d : Nat} (h : Spec.Thexdigit cs d) : d < 16 := by
  cases h with
  | digit h => exact Nat.lt_trans (digit_below h) (by decide)
  | _ => decide

/-- A tenth of a number is one more digit behind it. -/
theorem tenth {q : Rat} (h : 0 ≤ q) (h' : q < 10) : 0 ≤ q / 10 ∧ q / 10 < 1 := by
  rw [Rat.div_def]
  constructor
  · exact Rat.mul_nonneg h (by decide +kernel)
  · have := Rat.mul_lt_mul_of_pos_right h' (show (0 : Rat) < (10 : Rat)⁻¹ by decide +kernel)
    rwa [Rat.mul_inv_cancel _ (by decide)] at this

/-- A fraction is from 0 to below 1. -/
theorem frac_below_one {cs : List Char} {p : Rat} (h : Spec.Tfrac cs p) : 0 ≤ p ∧ p < 1 := by
  have digit {cs : List Char} {d : Nat} (h : Spec.Tdigit cs d) : (0 : Rat) ≤ d ∧ (d : Rat) ≤ 9 := by
    have := digit_below h
    exact ⟨Rat.natCast_nonneg, by exact_mod_cast (show d ≤ 9 by omega)⟩
  induction h with
  | digit h => have := digit h; exact tenth this.1 (by grind)
  | frac h _ _ ih => have := digit h; exact tenth (by grind) (by grind)

/-- spec 016 FR1: `Tfrac`, the second production, in the official form: `p/10` has to be a natural number, for a sum has the type of its
left side, `d`. So it has a value only where the rest of the fraction is 0. -/
theorem rest_of_a_fraction {cs : List Char} {p : Rat} (h : Spec.Tfrac cs p) (n : Nat) : p / 10 = (n : Rat) → p = 0 := by
  have := frac_below_one h
  intro e
  have : (n : Rat) < 1 := by grind
  have : n < 1 := by exact_mod_cast this
  obtain rfl : n = 0 := by omega
  grind

/-- spec 016 FR1: `Tmant`, the second production, in the official form: `q` has to be a natural number too. So `1.5` has no value there. -/
theorem fraction_of_a_number {cs : List Char} {q : Rat} (h : Spec.Tfrac cs q) (n : Nat) : q = (n : Rat) → q = 0 := by
  have := frac_below_one h
  intro e
  have : (n : Rat) < 1 := by grind
  have : n < 1 := by exact_mod_cast this
  obtain rfl : n = 0 := by omega
  grind

/-! ## The lanes of a load -/

/-- spec 016 FR1: `vload_pack_val` adds `k * K / 8` to the place in the memory: a natural number for each lane, since `K` is a width. -/
theorem lanes_are_whole {a k K : Nat} (h : Sz.mk_ok K) :
    Rat.toNat? ((a : Rat) + ((k * K : Nat) : Rat) / (8 : Rat)) = some (a + k * K / 8) := by
  obtain ⟨m, rfl⟩ := widths_are_whole.1 K h
  have : ((k * (8 * m) : Nat) : Rat) / 8 = ((k * m : Nat) : Rat) := by
    rw [show k * (8 * m) = 8 * (k * m) by grind, Rat.natCast_mul, Rat.mul_comm, show ((8 : Nat) : Rat) = 8 from rfl,
      Rat.mul_div_cancel (by decide)]
  rw [this, show k * (8 * m) / 8 = k * m by rw [show k * (8 * m) = 8 * (k * m) by grind]; omega, ← Rat.natCast_add]
  have (n : Nat) : Rat.toNat? (n : Rat) = some n := by
    unfold Rat.toNat? Rat.toInt?
    rw [Rat.den_natCast, Rat.num_natCast, ite_eq_left rfl]
    rfl
  exact this _

/-! ## `BsN` -/

/-- spec 016 FR1: `BsN`, the third production, in the official form: `i` has to be a natural number. So no negative number of several bytes
has a value there: `FF 7F` is -1, with `i` = -1. -/
theorem sN_differs {i : Int} {n : Nat} (hn : n < 2 ^ 8) (hi : i < 0) :
    Int.toNat? i = none ∧ ((2 ^ 7 : Nat) : Int) * i + ((n : Int) - ((2 ^ 7 : Nat) : Int)) < 0 := by
  refine ⟨?_, by omega⟩
  cases i with
  | ofNat i => simp at hi; omega
  | negSucc i => rfl

/-- spec 016 FR1 (`wasm-conversions-in-sums`): `FF 7F` is -1, as the core suite has it, and `80 7F` is -128. -/
theorem negative_numbers_have_several_bytes : Spec.BsN 32 [0xFF, 0x7F] (-1) ∧ Spec.BsN 32 [0x80, 0x7F] (-128) := by
  have last : Spec.BsN 25 [0x7F] (-1) := .byte_2 (n := 0x7F) .mk (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨.sN (bs := [0xFF]) (n := 0xFF) (by decide) .mk last (by decide) (by decide) (by decide +kernel),
    .sN (bs := [0x80]) (n := 0x80) (by decide) .mk last (by decide) (by decide) (by decide +kernel)⟩

end Wasm.Test.Conversions
