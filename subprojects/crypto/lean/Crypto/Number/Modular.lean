/-!
# Lengths, inverses and the Jacobi symbol

What curves need of numbers: how long one is, the inverse of one modulo another, and whether one is a square modulo a prime (see FIPS 186-5, B, and the same algorithms in FIPS 186-4, C).
-/

namespace Crypto.Number

/-- How many bits a number has, len(n): the least count with n < 2^count. "The binary length of an integer C is defined as the smallest integer n satisfying C < 2^n" (SP 800-56A, C.4). -/
def len (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- The number of some bits { x_1, …, x_n }: "(x_1 ∗ 2^{n–1}) + (x_2 ∗ 2^{n–2}) + …" + x_n (SP 800-56A, C.4), so that the first one is the most significant. -/
def ofBits (own : List Bool) : Nat := own.foldl (fun n bit => 2 * n + bit.toNat) 0

/-- The other way: the n bits of a number below 2^n, "b_1 is the most significant bit, while b_n is the least significant bit" (FIPS 186-5, B.2.2; FIPS 186-4, C.2.2; SP 800-186, F.3). -/
def toBits : (n : Nat) → (c : Nat) → List Bool
  | 0, _ => []
  | n + 1, c => c.testBit n :: toBits n c

theorem ofBits_append (one two : List Bool) : ofBits (one ++ two) = ofBits one * 2 ^ two.length + ofBits two := by
  have step : ∀ (own : List Bool) (n : Nat), own.foldl (fun n bit => 2 * n + bit.toNat) n = n * 2 ^ own.length + own.foldl (fun n bit => 2 * n + bit.toNat) 0 := by
    intro own
    induction own with
    | nil => simp
    | cons b rest ih =>
      intro n
      rw [List.foldl_cons, List.foldl_cons, ih, ih (2 * 0 + b.toNat), List.length_cons, Nat.pow_succ]
      grind
  rw [ofBits, List.foldl_append, step two]
  rfl

/-- Each number is that of its bits, and no others. -/
theorem ofBits_toBits (n c : Nat) : ofBits (toBits n c) = c % 2 ^ n := by
  have length : ∀ n c, (toBits n c).length = n := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih => simp [toBits, ih]
  induction n with
  | zero => simp [toBits, ofBits, Nat.mod_one]
  | succ n ih =>
    have split := ofBits_append [c.testBit n] (toBits n c)
    rw [List.singleton_append] at split
    rw [toBits, split, ih, length]
    have bit : c.testBit n = decide (c / 2 ^ n % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq]
    have one : ofBits [c.testBit n] = c / 2 ^ n % 2 := by
      rw [bit]
      rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ n) with h | h <;> simp [ofBits, h]
    rw [one, Nat.pow_succ, Nat.mod_mul]
    grind

/-- a / b, rounded up. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The greatest number whose square isn't above c, bit by bit from the highest one on. -/
def root (c : Nat) : Nat := (List.range (len c / 2 + 1)).foldr (fun i r => if (r + 2 ^ i) * (r + 2 ^ i) ≤ c then r + 2 ^ i else r) 0

/-- (e, q) with n = 2^e q and q odd, for n that is not 0. -/
def split (n : Nat) : Nat × Nat :=
  if n ≠ 0 ∧ n % 2 = 0 then
    let (e, q) := split (n / 2)
    (e + 1, q)
  else (0, n)
termination_by n
decreasing_by omega

theorem split_le (n : Nat) : (split n).2 ≤ n := by
  fun_induction split n with
  | case1 n _ _ _ h ih => simp only [h] at ih ⊢; omega
  | case2 => simp

/-! ## The inverse -/

/-- Steps 3 to 7 of the inverse: i and y_2 at the end (see FIPS 186-5, B.1). The second number falls in each round, for the remainder is below it. -/
def inverseRounds (i j : Nat) (y2 y1 : Int) : Nat × Int :=
  if _h : 0 < j then
    let quotient := i / j
    inverseRounds j (i - j * quotient) y1 (y2 - y1 * quotient)
  else (i, y2)
termination_by j
decreasing_by
  have := Nat.mod_lt i _h
  have := Nat.div_add_mod i j
  omega

/-- The inverse of z modulo a, for 0 < z < a (see FIPS 186-5, B.1; FIPS 186-4, C.1): `none` where the text has an error, when z isn't in that range or has no inverse. -/
def inverse (z a : Nat) : Option Nat :=
  if 0 < z ∧ z < a then
    let (i, y2) := inverseRounds a z 0 1
    if i ≠ 1 then none else some (y2 % a).toNat
  else none

/-! ## The Jacobi symbol -/

/-- The Jacobi symbol (a/n) for an odd n that is not 0 (see FIPS 186-5, B.5; FIPS 186-4, C.5). -/
def jacobi (a : Int) (n : Nat) : Int :=
  if _hn : n = 0 then 0
  else
    let r := (a % n).toNat
    if r = 1 ∨ n = 1 then 1
    else if r = 0 then 0
    else
      let e := (split r).1
      let a1 := (split r).2
      let s : Int := if e % 2 = 0 ∨ n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
      let s := if n % 4 = 3 ∧ a1 % 4 = 3 then -s else s
      s * jacobi (n % a1 : Nat) a1
termination_by n
decreasing_by
  have below := split_le (a % (n : Int)).toNat
  have := Int.emod_lt_of_pos a (show (0 : Int) < n by omega)
  have := Int.emod_nonneg a (show (n : Int) ≠ 0 by omega)
  show (split (a % (n : Int)).toNat).2 < n
  omega

end Crypto.Number
