import Crypto.Number.Field

/-!
# Curves over prime fields

SEC 1, 2.2.1: the points of y² = x³ + ax + b over the field of `p` elements, and the point at infinity, with the rule that adds
them; and scalar multiplication by double-and-add. A point carries the proof that it is on its curve, so that a function that
takes points cannot be given one that is not.
-/

namespace Crypto

/-- A curve y² = x³ + ax + b over the field of a prime `p`, with a base point `G` of order `n` and the cofactor `h`
(SEC 1, 3.1.1; SP 800-186, 2.1.1). The primes that are 3 modulo 4 are those whose square roots `Field.sqrt?` finds, which
compressed points need; the curves of FR3 have them. -/
structure Curve where
  p : Nat
  [prime : IsPrime p]
  three_mod_four : p % 4 = 3
  a : Field p
  b : Field p
  gx : Field p
  gy : Field p
  on_curve : gy * gy = gx * gx * gx + a * gx + b
  n : Nat
  one_lt : 1 < n
  h : Nat

attribute [instance] Curve.prime

/-- A point of a curve: the point at infinity, or one with coordinates that satisfy the curve's equation. -/
inductive Point (c : Curve) where
  | infinity
  /-- [SEC 1: 2.2.1/2] -/
  | affine (x y : Field c.p) (on : y * y = x * x * x + c.a * x + c.b)
deriving DecidableEq

namespace Point

variable {c : Curve}

/-- The base point. -/
def base (c : Curve) : Point c := .affine c.gx c.gy c.on_curve

/-- The point with the other y (SEC 1, 2.2.1, rule 3). -/
def neg : Point c → Point c
  | .infinity => .infinity
  | .affine x y on => .affine x (-y) (by grind)

/-- spec 063 FR5: Rule 4: the sum of two points with different x-coordinates is on the curve. -/
theorem add_on_curve {x1 y1 x2 y2 : Field c.p} (h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b)
    (h2 : y2 * y2 = x2 * x2 * x2 + c.a * x2 + c.b) (hx : x1 ≠ x2) :
    let l := (y2 - y1) / (x2 - x1)
    let x3 := l * l - x1 - x2
    (l * (x1 - x3) - y1) * (l * (x1 - x3) - y1) = x3 * x3 * x3 + c.a * x3 + c.b := by
  have : x2 - x1 ≠ 0 := fun zero => hx (by grind)
  intro l x3
  grind

/-- spec 063 FR5: Rule 5: the double of a point whose y-coordinate is not 0 is on the curve. Two points with the same x-coordinate and
y-coordinates that do not add up to 0 have the same y-coordinate, which is not 0. -/
theorem double_on_curve {x1 y1 y2 : Field c.p} (h1 : y1 * y1 = x1 * x1 * x1 + c.a * x1 + c.b)
    (h2 : y2 * y2 = x1 * x1 * x1 + c.a * x1 + c.b) (hy : y1 ≠ -y2) :
    let l := (3 * x1 * x1 + c.a) / (2 * y1)
    let x3 := l * l - 2 * x1
    (l * (x1 - x3) - y1) * (l * (x1 - x3) - y1) = x3 * x3 * x3 + c.a * x3 + c.b := by
  have same : y1 = y2 := by
    have : (y1 - y2) * (y1 + y2) = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero this with zero | zero
    · grind
    · exact absurd (by grind) hy
  have : 2 * y1 ≠ 0 := fun zero => hy (by grind)
  intro l x3
  grind

/-- The sum of two points by the rules of SEC 1, 2.2.1. -/
def add : Point c → Point c → Point c
  -- [SEC 1: 2.2.1/12, 15]
  | .infinity, q => q
  -- [SEC 1: 2.2.1/15]
  | p, .infinity => p
  | .affine x1 y1 h1, .affine x2 y2 h2 =>
    -- [SEC 1: 2.2.1/18]
    if hx : x1 = x2 then
      -- [SEC 1: 2.2.1/18, 26]
      if hy : y1 = -y2 then .infinity
      else
        -- [SEC 1: 2.2.1/26]
        let l := (3 * x1 * x1 + c.a) / (2 * y1)
        let x3 := l * l - 2 * x1
        -- [SEC 1: 2.2.1/27]
        .affine x3 (l * (x1 - x3) - y1) (double_on_curve h1 (hx ▸ h2) hy)
    else
      -- [SEC 1: 2.2.1/22]
      let l := (y2 - y1) / (x2 - x1)
      let x3 := l * l - x1 - x2
      -- [SEC 1: 2.2.1/23]
      .affine x3 (l * (x1 - x3) - y1) (add_on_curve h1 h2 hx)

instance : Add (Point c) := ⟨add⟩
instance : Neg (Point c) := ⟨neg⟩

/-- The multiple from the bits of `k` below `n`, after `acc`, by double-and-add from the most significant one. -/
def mulGo (q : Point c) (k : Nat) : (n : Nat) → (acc : Point c) → Point c
  | 0, acc => acc
  | n + 1, acc =>
    let acc := acc + acc
    mulGo q k n (if k.testBit n then acc + q else acc)

/-- [k]Q, Q added to itself k times (SEC 1, 2.2.1), by double-and-add. [GB/T 32918.1: Part 1, 3.2.4/1 to 3, 5, 7; SEC 1: 2.2.1/33, 34] -/
def mul (k : Nat) (q : Point c) : Point c := mulGo q k (k.log2 + 1) .infinity

/-- spec 063 FR5: the steps of double-and-add for the bits from n + m - 1 down to n are those for the m lowest bits of k >>> n: so the
kernel can check a multiplication in parts, each of its own. -/
theorem mulGo_add (q : Point c) (k n m : Nat) (acc : Point c) :
    mulGo q k (n + m) acc = mulGo q k n (mulGo q (k >>> n) m acc) := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, mulGo, mulGo, ih, Nat.testBit_shiftRight, Nat.add_comm n m]

end Point

end Crypto
