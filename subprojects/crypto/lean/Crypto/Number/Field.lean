import Crypto.Number.Prime

/-!
# Prime fields

The numbers modulo a prime number `p`, which the curves compute with (SEC 1, 2.1.1; SP 800-186, 2.1). They are a field of their
own and not `Fin p`, whose division is that of numbers. An inverse comes from the extended Euclidean algorithm of Lean's own
library, which comes with its theorem; Fermat's little theorem would give the same with p - 2 multiplications.

`Lean.Grind.Field` lets `grind` compute with them as with any field, which the theorems of the curves need.
-/

namespace Crypto

/-- A number modulo `p`, as the number from 0 to p - 1 that stands for it. -/
structure Field (p : Nat) where
  val : Nat
  /-- [GB/T 32918.1: Part 1, 3.1.2/1; SEC 1: 2.1.1/4] -/
  lt : val < p
deriving DecidableEq

/-- That a number is prime, as a class, so that the fields of the curves find it. -/
class IsPrime (p : Nat) : Prop where
  prime : Prime p

namespace Field

variable {p : Nat}

theorem ext {a b : Field p} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- The element that a number stands for. -/
def ofNat [NeZero p] (n : Nat) : Field p := ⟨n % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

/-- The element that an integer stands for. -/
def ofInt [NeZero p] (i : Int) : Field p :=
  ⟨(i % (p : Int)).toNat, by
    have pos : (0 : Int) < p := by have := NeZero.ne p; omega
    have := Int.emod_lt_of_pos i pos
    have := Int.emod_nonneg i (Int.ne_of_gt pos)
    omega⟩

instance {n : Nat} [NeZero p] : OfNat (Field p) n := ⟨ofNat n⟩
instance [NeZero p] : NatCast (Field p) := ⟨ofNat⟩
instance [NeZero p] : IntCast (Field p) := ⟨ofInt⟩
instance [NeZero p] : Inhabited (Field p) := ⟨0⟩

instance : Add (Field p) := ⟨fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (by have := a.lt; omega)⟩⟩
instance : Mul (Field p) := ⟨fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (by have := a.lt; omega)⟩⟩
instance : Neg (Field p) := ⟨fun a => ⟨(p - a.val) % p, Nat.mod_lt _ (by have := a.lt; omega)⟩⟩
instance : Sub (Field p) := ⟨fun a b => ⟨(a.val + (p - b.val)) % p, Nat.mod_lt _ (by have := a.lt; omega)⟩⟩

/-- a^n, by squaring and multiplying (`Nat.powMod`). -/
instance : HPow (Field p) Nat (Field p) :=
  ⟨fun a n => ⟨Nat.powMod a.val n p, by rw [Nat.powMod_def]; exact Nat.mod_lt _ (by have := a.lt; omega)⟩⟩

/-- The inverse, from Bézout's coefficient of `a` in a · s + p · t = gcd(a, p). That of 0 is 0. -/
instance : Inv (Field p) :=
  ⟨fun a => ⟨((Nat.extendedGcd a.val p).coeffA % (p : Int)).toNat, by
    have pos : (0 : Int) < p := by have := a.lt; omega
    have := Int.emod_lt_of_pos (Nat.extendedGcd a.val p).coeffA pos
    have := Int.emod_nonneg (Nat.extendedGcd a.val p).coeffA (Int.ne_of_gt pos)
    omega⟩⟩

instance : Div (Field p) := ⟨fun a b => a * b⁻¹⟩

instance [NeZero p] : HPow (Field p) Int (Field p) :=
  ⟨fun a i => match i with
    | .ofNat n => a ^ n
    | .negSucc n => (a ^ (n + 1))⁻¹⟩

instance [NeZero p] : SMul Nat (Field p) := ⟨fun n a => (n : Field p) * a⟩
instance [NeZero p] : SMul Int (Field p) := ⟨fun i a => (i : Field p) * a⟩

/-- [GB/T 32918.1: Part 1, 3.1.2/4; SEC 1: 2.1.1/6] -/
@[simp] theorem val_add (a b : Field p) : (a + b).val = (a.val + b.val) % p := rfl
/-- [GB/T 32918.1: Part 1, 3.1.2/5; SEC 1: 2.1.1/7] -/
@[simp] theorem val_mul (a b : Field p) : (a * b).val = (a.val * b.val) % p := rfl
/-- [SEC 1: 2.1.1/12] -/
@[simp] theorem val_neg (a : Field p) : (-a).val = (p - a.val) % p := rfl
@[simp] theorem val_sub (a b : Field p) : (a - b).val = (a.val + (p - b.val)) % p := rfl
@[simp] theorem val_ofNat [NeZero p] (n : Nat) : (no_index (OfNat.ofNat n) : Field p).val = n % p := rfl
@[simp] theorem val_zero [NeZero p] : (0 : Field p).val = 0 := Nat.zero_mod p
@[simp] theorem val_natCast [NeZero p] (n : Nat) : (n : Field p).val = n % p := rfl
theorem val_pow (a : Field p) (n : Nat) : (a ^ n).val = a.val ^ n % p := Nat.powMod_def ..

/-! ## A commutative ring -/

theorem add_assoc (a b c : Field p) : a + b + c = a + (b + c) := by
  apply ext; simp [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_comm (a b : Field p) : a + b = b + a := by
  apply ext; simp [Nat.add_comm]

/-- [GB/T 32918.1: Part 1, 3.1.2/2; SEC 1: 2.1.1/9] -/
theorem add_zero [NeZero p] (a : Field p) : a + 0 = a := by
  apply ext; simp only [val_add, val_zero, Nat.add_zero]; exact Nat.mod_eq_of_lt a.lt

/-- [SEC 1: 2.1.1/12] -/
theorem neg_add_cancel [NeZero p] (a : Field p) : -a + a = 0 := by
  apply ext
  simp only [val_add, val_neg, val_zero, Nat.mod_add_mod]
  rw [Nat.sub_add_cancel (Nat.le_of_lt a.lt), Nat.mod_self]

theorem mul_assoc (a b c : Field p) : a * b * c = a * (b * c) := by
  apply ext; simp [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mul_comm (a b : Field p) : a * b = b * a := by
  apply ext; simp [Nat.mul_comm]

/-- [GB/T 32918.1: Part 1, 3.1.2/3; SEC 1: 2.1.1/9] -/
theorem mul_one [NeZero p] (a : Field p) : a * 1 = a := by
  apply ext
  have one : (1 : Field p).val = 1 % p := rfl
  simp only [val_mul, one, Nat.mul_mod_mod, Nat.mul_one]
  exact Nat.mod_eq_of_lt a.lt

theorem one_mul [NeZero p] (a : Field p) : 1 * a = a := by rw [mul_comm, mul_one]

theorem zero_mul [NeZero p] (a : Field p) : 0 * a = 0 := by
  apply ext; simp only [val_mul, val_zero, Nat.zero_mul, Nat.zero_mod]

theorem mul_zero [NeZero p] (a : Field p) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Field p) : a * (b + c) = a * b + a * c := by
  apply ext; simp only [val_mul, val_add, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.left_distrib]

theorem right_distrib (a b c : Field p) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c, mul_comm c]

/-- [SEC 1: 2.1.1/16] -/
theorem sub_eq_add_neg (a b : Field p) : a - b = a + -b := by
  apply ext; simp only [val_sub, val_add, val_neg, Nat.add_mod_mod]

theorem pow_zero [NeZero p] (a : Field p) : a ^ 0 = 1 := by
  apply ext; rw [val_pow, Nat.pow_zero]; rfl

theorem pow_succ (a : Field p) (n : Nat) : a ^ (n + 1) = a ^ n * a := by
  apply ext; simp only [val_pow, val_mul, Nat.pow_succ, Nat.mod_mul_mod]

theorem ofNat_succ [NeZero p] (n : Nat) : (OfNat.ofNat (n + 1) : Field p) = OfNat.ofNat n + 1 := by
  apply ext
  show (n + 1) % p = (n % p + 1 % p) % p
  rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem intCast_ofNat [NeZero p] (n : Nat) : ((OfNat.ofNat n : Int) : Field p) = OfNat.ofNat n := by
  apply ext
  show ((n : Int) % (p : Int)).toNat = n % p
  rw [← Int.natCast_emod, Int.toNat_natCast]

theorem intCast_neg [NeZero p] (i : Int) : ((-i : Int) : Field p) = -(i : Field p) := by
  apply ext
  show ((-i) % (p : Int)).toNat = (p - (i % (p : Int)).toNat) % p
  have pos : (0 : Int) < p := by have := NeZero.ne p; omega
  have lt := Int.emod_lt_of_pos i pos
  have le := Int.emod_nonneg i (Int.ne_of_gt pos)
  rw [Int.neg_emod]
  split
  · next dvd => rw [Int.emod_eq_zero_of_dvd dvd, Int.toNat_zero, Nat.sub_zero, Nat.mod_self]
  · next nonzero =>
    have : (i % (p : Int)).toNat < p := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem neg_mul [NeZero p] (a b : Field p) : -a * b = -(a * b) := by
  have : -a * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  calc -a * b = -a * b + (a * b + -(a * b)) := by rw [← sub_eq_add_neg, self_sub, add_zero]
    _ = -(a * b) := by rw [← add_assoc, this, add_comm, add_zero]
where
  self_sub (x : Field p) : x - x = 0 := by
    rw [sub_eq_add_neg, add_comm, neg_add_cancel]

instance [NeZero p] : Lean.Grind.CommRing (Field p) where
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := pow_zero
  pow_succ := pow_succ
  ofNat_succ := ofNat_succ
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul i a := by
    show (((-i : Int)) : Field p) * a = -((i : Field p) * a)
    rw [intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul n a := by
    show ((n : Int) : Field p) * a = (n : Field p) * a
    congr 1
  intCast_ofNat := intCast_ofNat
  intCast_neg := intCast_neg

instance [NeZero p] : Lean.Grind.IsCharP (Field p) p where
  ofNat_ext_iff {x y} := by
    constructor
    · intro h; exact congrArg Field.val h
    · intro h; exact ext h

/-! ## A field, when `p` is prime -/

instance [IsPrime p] : NeZero p := ⟨fun zero => by have := IsPrime.prime (p := p) |>.two_le; omega⟩

theorem val_inv (a : Field p) : (a⁻¹).val = ((Nat.extendedGcd a.val p).coeffA % (p : Int)).toNat := rfl

/-- spec 063 FR5: what is not 0 has an inverse. [SEC 1: 2.1.1/13] -/
theorem mul_inv [IsPrime p] {a : Field p} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  have prime := IsPrime.prime (p := p)
  have two := prime.two_le
  have nonzero : a.val ≠ 0 := fun zero => h (ext (by rw [zero, val_zero]))
  -- a and p have no divisor in common but 1, so a · s + p · t = 1.
  have coprime : Nat.gcd a.val p = 1 := by
    rw [Nat.gcd_comm]
    refine prime.coprime_of_not_dvd fun dvd => nonzero ?_
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) dvd
    have := a.lt
    omega
  have bezout : (1 : Int) = a.val * (Nat.extendedGcd a.val p).coeffA + p * (Nat.extendedGcd a.val p).coeffB := by
    have := Nat.extendedGcd_bezout a.val p
    rw [coprime] at this
    exact_mod_cast this
  apply ext
  show a.val * ((Nat.extendedGcd a.val p).coeffA % (p : Int)).toNat % p = 1 % p
  generalize (Nat.extendedGcd a.val p).coeffA = s at bezout ⊢
  generalize (Nat.extendedGcd a.val p).coeffB = t at bezout
  have le := Int.emod_nonneg s (show (p : Int) ≠ 0 by omega)
  have key : ((a.val : Int) * (s % p)) % p = 1 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_mul_emod_self_left (a.val * s) p t, ← bezout]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have cast : ((a.val * (s % (p : Int)).toNat % p : Nat) : Int) = ((a.val : Int) * (s % p)) % p := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg le]
  rw [Nat.mod_eq_of_lt (show 1 < p by omega)]
  exact_mod_cast cast.trans key

theorem inv_zero [NeZero p] : (0 : Field p)⁻¹ = 0 := by
  apply ext
  rw [val_inv, val_zero, Nat.extendedGcd_zero_left]
  simp

theorem zero_ne_one [IsPrime p] : (0 : Field p) ≠ 1 := fun h => by
  have := congrArg Field.val h
  have two := (IsPrime.prime (p := p)).two_le
  rw [val_zero, show (1 : Field p).val = 1 % p from rfl, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem inv_ne_zero [IsPrime p] {a : Field p} (h : a ≠ 0) : a⁻¹ ≠ 0 := fun zero =>
  zero_ne_one (by rw [← mul_inv h, zero, mul_zero])

theorem inv_inv [IsPrime p] (a : Field p) : a⁻¹⁻¹ = a := by
  by_cases zero : a = 0
  · rw [zero, inv_zero, inv_zero]
  · calc a⁻¹⁻¹ = (a * a⁻¹) * a⁻¹⁻¹ := by rw [mul_inv zero, one_mul]
      _ = a := by rw [mul_assoc, mul_inv (inv_ne_zero zero), mul_one]

theorem one_inv [IsPrime p] : (1 : Field p)⁻¹ = 1 := by
  rw [← one_mul (1 : Field p)⁻¹, mul_inv (Ne.symm zero_ne_one)]

instance [IsPrime p] : Lean.Grind.Field (Field p) where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv
  zpow_zero a := pow_zero a
  zpow_succ a n := pow_succ a n
  zpow_neg a i := by
    match i with
    | .ofNat 0 => show a ^ (0 : Nat) = (a ^ (0 : Nat))⁻¹; rw [pow_zero, one_inv]
    | .ofNat (n + 1) => rfl
    | .negSucc n => show a ^ (n + 1) = (a ^ (n + 1))⁻¹⁻¹; rw [inv_inv]

/-! ## Powers and square roots -/

theorem pow_mul' (a : Field p) (m n : Nat) : (a ^ m) ^ n = a ^ (m * n) := by
  apply ext; rw [val_pow, val_pow, val_pow, ← Nat.pow_mod, ← Nat.pow_mul]

theorem pow_add' (a : Field p) (m n : Nat) : a ^ m * a ^ n = a ^ (m + n) := by
  apply ext; simp only [val_mul, val_pow, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem zero_pow [NeZero p] {n : Nat} (h : n ≠ 0) : (0 : Field p) ^ n = 0 := by
  apply ext; rw [val_pow, val_zero, Nat.zero_pow (Nat.pos_of_ne_zero h), Nat.zero_mod]

/-- Fermat's little theorem in the field. -/
theorem pow_sub_one [IsPrime p] {a : Field p} (h : a ≠ 0) : a ^ (p - 1) = 1 := by
  have prime := IsPrime.prime (p := p)
  apply ext
  rw [val_pow, show (1 : Field p).val = 1 % p from rfl]
  rw [prime.pow_sub_one_mod fun dvd => h (ext ?_), Nat.mod_eq_of_lt (by have := prime.two_le; omega)]
  rw [val_zero]
  exact Nat.eq_zero_of_dvd_of_lt dvd a.lt

/-- A square root when p ≡ 3 mod 4, as for P-256, P-384 and P-521: a^((p + 1)/4), if its square is `a` (SEC 1, 2.3.4,
step 2.4.1, which leaves to the implementation how a square root is found). For other primes the number may be none of the roots,
and the answer is then `none`. -/
def sqrt? (a : Field p) : Option (Field p) :=
  let r := a ^ ((p + 1) / 4)
  if r * r = a then some r else none

/-- What `sqrt?` gives is a square root. -/
theorem mul_self_of_sqrt {a r : Field p} (h : sqrt? a = some r) : r * r = a := by
  unfold sqrt? at h
  dsimp only at h
  split at h
  · next square => simp only [Option.some.injEq] at h; subst h; exact square
  · simp at h

/-- spec 063 FR5: when p ≡ 3 mod 4, `sqrt?` finds a square root of every square. -/
theorem sqrt_isSome [IsPrime p] (h : p % 4 = 3) (y : Field p) : (sqrt? (y * y)).isSome := by
  have prime := IsPrime.prime (p := p)
  have two := prime.two_le
  unfold sqrt?
  dsimp only
  have power : (y * y) ^ ((p + 1) / 4) * (y * y) ^ ((p + 1) / 4) = y ^ (p - 1) * (y * y) := by
    have square : y * y = y ^ 2 := by rw [show (2 : Nat) = 0 + 1 + 1 from rfl, pow_succ, pow_succ, pow_zero, one_mul]
    rw [square, pow_mul', pow_add', pow_add']
    congr 1
    omega
  by_cases zero : y = 0
  · rw [zero, zero_mul, zero_pow (by omega), zero_mul]; simp
  · rw [power, pow_sub_one zero, one_mul]; simp

theorem ratio_rearrange [IsPrime p] (u v W : Field p) :
    v * (u * v ^ 3 * W * (u * v ^ 3 * W)) = u * (u * v ^ 7 * W * W) := by grind

theorem one_or_neg_one [IsPrime p] {e : Field p} (h : e * e = 1) : e = 1 ∨ e = -1 := by grind

/-- The candidate for a root of v x² = u when p ≡ 5 mod 8: u v³ (u v⁷)^((p - 5)/8) (RFC 8032, 5.1.3, step 2). -/
def ratioRoot (u v : Field p) : Field p := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)

/-- spec 063 FR5: for p ≡ 5 mod 8, the candidate x has v x² = u or v x² = -u whenever v x² = u has a root t at all (RFC 8032, 5.1.3,
step 3): with s = t v⁴, u v⁷ = s² and v x² = u s^((p - 1)/2), and that power is 1 or -1, since its square is s^(p - 1) = 1. -/
theorem ratioRoot_square [IsPrime p] (h : p % 8 = 5) {u v t : Field p} (ht : v * (t * t) = u) :
    v * (ratioRoot u v * ratioRoot u v) = u ∨ v * (ratioRoot u v * ratioRoot u v) = -u := by
  unfold ratioRoot
  rw [ratio_rearrange]
  have hs : u * v ^ 7 = (t * v ^ 4) ^ 2 := by rw [← ht]; grind
  by_cases zero : t * v ^ 4 = 0
  · -- Then t or v is 0, and u with it.
    have : u = 0 := by
      rcases Lean.Grind.Field.of_mul_eq_zero zero with a | a
      · rw [← ht, a]; grind
      · have : v = 0 := by grind
        rw [← ht, this]; grind
    left; rw [this]; grind
  · have power : u * v ^ 7 * (u * v ^ 7) ^ ((p - 5) / 8) * (u * v ^ 7) ^ ((p - 5) / 8) = (t * v ^ 4) ^ ((p - 1) / 2) := by
      rw [hs, pow_mul', pow_add', pow_add']; congr 1; omega
    have square : (t * v ^ 4) ^ ((p - 1) / 2) * (t * v ^ 4) ^ ((p - 1) / 2) = 1 := by
      rw [pow_add', show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega, pow_sub_one zero]
    rw [power]
    rcases one_or_neg_one square with e | e <;> rw [e]
    · left; grind
    · right; grind

/-- When p is odd, a number and its opposite differ in their last bit, unless they are 0. -/
theorem neg_val_mod_two [NeZero p] (odd : p % 2 = 1) {r : Field p} (h : r ≠ 0) : (-r).val % 2 = 1 - r.val % 2 := by
  have pos : r.val ≠ 0 := fun zero => h (ext (by rw [zero, val_zero]))
  have := r.lt
  rw [val_neg, Nat.mod_eq_of_lt (show p - r.val < p by omega)]
  omega

end Field

end Crypto
