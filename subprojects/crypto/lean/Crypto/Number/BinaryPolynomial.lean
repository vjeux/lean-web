import Crypto.Number.Modular

/-!
# Binary polynomials

Polynomials with the coefficients 0 and 1, which curves over binary fields need. One is a number whose bit i is the coefficient of xⁱ,
so that a sum is an exclusive or.
-/

namespace Crypto.BinaryPolynomial

/-- The degree of a polynomial that is not 0. -/
def degree (a : Nat) : Nat := a.log2

/-- The product of a and the lowest `i` coefficients of b, after what is there of the others. -/
def mulRounds (a b : Nat) : (i : Nat) → (sum : Nat) → Nat
  | 0, sum => sum
  | i + 1, sum => mulRounds a b i ((sum <<< 1) ^^^ (if b.testBit i then a else 0))

def mul (a b : Nat) : Nat := mulRounds a b (Number.len b) 0

/-- a with multiples of f added, one for each of the coefficients from x^(d + i - 1) down to x^d, where d is the degree of f. -/
def modRounds (f d : Nat) : (i : Nat) → (a : Nat) → Nat
  | 0, a => a
  | i + 1, a => modRounds f d i (if a.testBit (d + i) then a ^^^ (f <<< i) else a)

/-- The remainder of a by f, for an f that is not 0. -/
def mod (a f : Nat) : Nat := modRounds f (degree f) (Number.len a - degree f) a

/-- The quotient of a by f, from the same steps. -/
def divRounds (f d : Nat) : (i : Nat) → (a quotient : Nat) → Nat
  | 0, _, quotient => quotient
  | i + 1, a, quotient =>
    if a.testBit (d + i) then divRounds f d i (a ^^^ (f <<< i)) (quotient ||| 1 <<< i) else divRounds f d i a quotient

def div (a f : Nat) : Nat := divRounds f (degree f) (Number.len a - degree f) a 0

/-- The greatest common divisor, in at most `fuel` steps: the degree falls in each (GB/T 32918.1, B.2.1, whose division by the first coefficient does nothing here). -/
def gcdRounds : (fuel : Nat) → (a b : Nat) → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b = 0 then a else gcdRounds fuel b (mod a b)

def gcd (a b : Nat) : Nat := gcdRounds (Number.len a + Number.len b + 1) a b

/-- a b modulo a polynomial f of degree m, reduced after each coefficient of b. -/
def mulModRounds (m f a b : Nat) : (i : Nat) → (sum : Nat) → Nat
  | 0, sum => sum
  | i + 1, sum =>
    let sum := sum <<< 1
    let sum := if sum.testBit m then sum ^^^ f else sum
    mulModRounds m f a b i (if b.testBit i then sum ^^^ a else sum)

/-- The product in the field of the polynomials modulo f, for a and b of a lower degree than f. [GB/T 32918.1: Part 1, 3.1.3/10, 11; Part 1, A.2.1.1/6; SEC 1: 2.1.2/7] -/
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

/-- Whether a polynomial over the two numbers has no divisor but 1 and itself: whether x^(2^i) - x and f have no common divisor for each i up to half its degree
(GB/T 32918.1, B.2.4). [GB/T 32918.1: Part 1, B.2.4/2, 3] -/
def isIrreducible (f : Nat) : Bool :=
  -- [GB/T 32918.1: Part 1, B.2.4/4]
  let m := degree f
  -- [GB/T 32918.1: Part 1, B.2.4/7 to 9]
  let step := fun (u, isSo) _ => let u := mod (mul u u) f; (u, isSo && gcd (u ^^^ 2) f == 1)
  -- [GB/T 32918.1: Part 1, B.2.4/5, 6, 10]
  decide (1 ≤ m) && ((List.range (m / 2)).foldl step (2, true)).2

/-- The polynomial with these exponents. -/
def ofExponents (exponents : List Nat) : Nat := exponents.foldl (fun f i => f ^^^ 1 <<< i) 0

/-- How many terms a polynomial has. -/
def terms (f : Nat) : Nat := (List.range (Number.len f)).countP f.testBit

/-- Whether a polynomial of degree m can represent a field by a trinomial or a pentanomial basis: it's irreducible with three terms, or with five where no irreducible polynomial of this degree has three (GB/T 32918.1, 5.3.2, step a). One with
three terms is as irreducible as the one read from its other end, so that half of them are enough. -/
def isForBasis (m f : Nat) : Bool :=
  let hasTrinomial := fun (_ : Unit) => ((List.range (m / 2 + 1)).drop 1).any fun k => isIrreducible (ofExponents [m, k, 0])
  -- [GB/T 32918.1: Part 1, 5.3.2/5]
  degree f == m && isIrreducible f && (terms f == 3 || terms f == 5 && !hasTrinomial ())

end Crypto.BinaryPolynomial
