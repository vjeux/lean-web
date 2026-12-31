import Crypto.Number.Modular

/-!
# Binary polynomials

Polynomials with the coefficients 0 and 1, which curves over binary fields need. One is a number whose bit i is the coefficient of xⁱ,
so that a sum is an exclusive or.
-/

namespace Crypto.BinaryPolynomial

/-- The degree of a polynomial that is not 0. -/
def degree (a : Nat) : Nat := a.log2

/-- a with multiples of f added, one for each of the coefficients from x^(d + i - 1) down to x^d, where d is the degree of f. -/
def modRounds (f d : Nat) : (i : Nat) → (a : Nat) → Nat
  | 0, a => a
  | i + 1, a => modRounds f d i (if a.testBit (d + i) then a ^^^ (f <<< i) else a)

/-- The remainder of a by f, for an f that is not 0. -/
def mod (a f : Nat) : Nat := modRounds f (degree f) (Number.len a - degree f) a

/-- a b modulo a polynomial f of degree m, reduced after each coefficient of b. -/
def mulModRounds (m f a b : Nat) : (i : Nat) → (sum : Nat) → Nat
  | 0, sum => sum
  | i + 1, sum =>
    let sum := sum <<< 1
    let sum := if sum.testBit m then sum ^^^ f else sum
    mulModRounds m f a b i (if b.testBit i then sum ^^^ a else sum)

/-- The product in the field of the polynomials modulo f, for a and b of a lower degree than f. -/
def mulMod (m f a b : Nat) : Nat := mulModRounds m f a b (Number.len b) 0

/-- a squared `count` times, which is a to the power 2^count. -/
def squares (m f : Nat) : (count : Nat) → (a : Nat) → Nat
  | 0, a => a
  | count + 1, a => squares m f count (mulMod m f a a)

/-- The extended algorithm of Euclid: b with b a = 1 modulo f, by polynomials u and v with u = g a and v = h a modulo f, of which one loses its first coefficient in each step. -/
def inverseRounds : (fuel : Nat) → (u v g h : Nat) → Nat
  | 0, _, _, g, _ => g
  | fuel + 1, u, v, g, h =>
    if u ≤ 1 then g
    else if degree u < degree v then inverseRounds fuel v u h g
    else
      let by_ := degree u - degree v
      inverseRounds fuel (u ^^^ (v <<< by_)) v (g ^^^ (h <<< by_)) h

/-- The inverse in the field of the polynomials modulo f, for an a that is not 0. -/
def inverse (m f a : Nat) : Nat := mod (inverseRounds (4 * m + 4) a f 1 0) f

/-- The polynomial with these exponents. -/
def ofExponents (exponents : List Nat) : Nat := exponents.foldl (fun f i => f ^^^ 1 <<< i) 0

end Crypto.BinaryPolynomial
