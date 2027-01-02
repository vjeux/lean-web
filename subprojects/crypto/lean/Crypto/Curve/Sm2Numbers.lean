import Crypto.Curve.General
import Crypto.Number.Octets
import Crypto.Number.Witness

/-!
# Powers and sequences of SM2's first part

GB/T 32918.1, B.1.1, B.1.2, B.1.3 and B.1.10, where the library has the same answers by another way: powers in a field, and the inverse as
one; Lucas' sequences by their recurrence; and the test of Miller and Rabin with bases up to u - 1, which FIPS 186-5 leaves out.
-/

namespace Crypto.Ec.Sm2

open Crypto.Number

/-- Step d of the power: x after the bits of e below the first `i`. -/
def powerRounds (F : BaseField) (g e : Nat) : (i : Nat) → (x : Nat) → Nat
  -- [GB/T 32918.1: Part 1, B.1.1/11]
  | 0, x => x
  -- [GB/T 32918.1: Part 1, B.1.1/8]
  | i + 1, x =>
    -- [GB/T 32918.1: Part 1, B.1.1/9]
    let x := F.mul x x
    -- [GB/T 32918.1: Part 1, B.1.1/2, 10]
    powerRounds F g e i (if e.testBit i then F.mul g x else x)

/-- g^a in a field, for an a above 0 and a g that is not 0 (GB/T 32918.1, B.1.1). [GB/T 32918.1: Part 1, B.1.1/1, 3, 4] -/
def power (F : BaseField) (g a : Nat) : Nat :=
  -- [GB/T 32918.1: Part 1, B.1.1/5]
  let e := a % (F.order - 1)
  -- [GB/T 32918.1: Part 1, B.1.1/5]
  if e = 0 then 1
  -- [GB/T 32918.1: Part 1, B.1.1/6, 7]
  else powerRounds F g e e.log2 g

/-- The inverse of an element that is not 0, as its power q - 2 (GB/T 32918.1, B.1.2). `BaseField.inv` is the faster way that the text names beside it. [GB/T 32918.1: Part 1, B.1.2/1, 3, 5 to 8] -/
def inverseByPower (F : BaseField) (g : Nat) : Nat := power F g (F.order - 2)

/-- U_k and U_{k+1}, and V_k and V_{k+1}, of Lucas' sequences of X and Y (GB/T 32918.1, B.1.3). -/
def lucasPairs (x y : Int) : (k : Nat) → (Int × Int) × (Int × Int)
  -- [GB/T 32918.1: Part 1, B.1.3/3, 4]
  | 0 => ((0, 1), (2, x))
  | k + 1 =>
    let ((u, u'), (v, v')) := lucasPairs x y k
    -- [GB/T 32918.1: Part 1, B.1.3/3, 4]
    ((u', x * u' - y * u), (v', x * v' - y * v))

/-- U_k and V_k. `Number.lucasSequence` has them modulo a prime for a large k. [GB/T 32918.1: Part 1, B.1.3/1, 2] -/
def lucasByRecurrence (x y : Int) (k : Nat) : Int × Int :=
  let ((u, _), (v, _)) := lucasPairs x y k
  (u, v)

/-- spec 063 FR19: each of both sequences is made of the two in front of it. -/
theorem lucas_recurrence (x y : Int) (k : Nat) :
    (lucasByRecurrence x y (k + 2)).1 = x * (lucasByRecurrence x y (k + 1)).1 - y * (lucasByRecurrence x y k).1 ∧
      (lucasByRecurrence x y (k + 2)).2 = x * (lucasByRecurrence x y (k + 1)).2 - y * (lucasByRecurrence x y k).2 := ⟨rfl, rfl⟩

/-- The test of Miller and Rabin for an odd u with so many bases from 2 to u - 1: `true` where it may be a prime, and `false` where it's composite (GB/T 32918.1, B.1.10). A number of the generator that is out of this range is drawn again. [GB/T 32918.1: Part 1, B.1.10/2 to 4] -/
def isProbablyPrime (u : Nat) : (rounds : Nat) → Draws Bool
  -- [GB/T 32918.1: Part 1, B.1.10/16]
  | 0 => pure true
  -- [GB/T 32918.1: Part 1, B.1.10/6]
  | rounds + 1 => do
    -- [GB/T 32918.1: Part 1, B.1.10/5]
    let (v, w) := split (u - 1)
    -- [GB/T 32918.1: Part 1, B.1.10/7]
    let a ← Draws.bitsWith (len u) fun a => 2 ≤ a && a ≤ u - 1
    -- [GB/T 32918.1: Part 1, B.1.10/14]
    if isWitness u v w a then pure false
    -- [GB/T 32918.1: Part 1, B.1.10/7, 15]
    else isProbablyPrime u rounds

/-- spec 063 FR19: an odd number that the test calls composite is no prime, whatever the bases are. [GB/T 32918.1: Part 1, B.1.10/17] -/
theorem isProbablyPrime_composite {u : Nat} (odd : u % 2 = 1) {rounds : Nat} {draws rest : List Nat} (h : isProbablyPrime u rounds draws = some (false, rest)) : ¬Prime u := by
  intro prime
  induction rounds generalizing draws with
  | zero => simp [isProbablyPrime, pure, StateT.pure] at h
  | succ rounds ih =>
    unfold isProbablyPrime at h
    cases own : Draws.bitsWith (len u) (fun a => 2 ≤ a && a ≤ u - 1) draws with
    | none => simp [bind, StateT.bind, own] at h
    | some pair =>
      obtain ⟨a, left⟩ := pair
      have range := bitsWith_holds own
      simp only [Bool.and_eq_true, decide_eq_true_eq] at range
      have := prime.two_le
      have none_ := not_isWitness prime odd (show 1 < a by omega) (by omega)
      simp [bind, StateT.bind, own, none_] at h
      exact ih h

end Crypto.Ec.Sm2
