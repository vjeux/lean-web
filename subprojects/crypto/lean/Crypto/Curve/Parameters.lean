import Crypto.Curve.General
import Crypto.Hash.Function
import Crypto.Number.Primality

/-!
# The parameters of a curve: whether they are valid, and where they come from

SEC 1, 3.1: what has to hold of a field, a curve, a base point, its order and the cofactor, so that logarithms on the curve are hard (3.1.1.2.1, 3.1.2.2.1); how b comes of a seed (3.1.3.1), and the base point too (3.1.3.2). Whoever
takes parameters from somebody else asks these. How many points a curve has isn't counted here: the order that somebody gives is checked with the base point.
-/

namespace Crypto.Ec

open Crypto.Number

/-- The security levels, each with the length of a prime for it and the number that a binary field's degree is below half of: t and t' (see SEC 1, 3.1.1.1, step 1; 3.1.2.1, step 1). [SEC 1: 2.1.1/18; 3.1.1.1/9; 3.1.1.2.1/4, 9; 3.1.2.1/9; 3.1.2.2.1/4, 8] -/
def levels : List (Nat × Nat × Nat) := [(80, 192, 112), (112, 224, 128), (128, 256, 192), (192, 384, 256), (256, 521, 512)]

/-- The binary fields by their degree, with each polynomial that one has (see SEC 1, table 1 in 2.1.2). -/
def binaryFields : List (Nat × List Nat) :=
  let f := BinaryPolynomial.ofExponents
  -- [SEC 1: 2.1.2/19, 20; 3.1.2.1/10, 12; 3.1.2.2.1/9, 11]
  [(163, [f [163, 7, 6, 3, 0]]), (233, [f [233, 74, 0]]), (239, [f [239, 36, 0], f [239, 158, 0]]), (283, [f [283, 12, 7, 5, 0]]), (409, [f [409, 87, 0]]), (571, [f [571, 10, 5, 2, 0]])]

/-- Whether b^B is not 1 modulo n for all B from 1 to `most`, which keeps logarithms out of a field that is not much larger (see SEC 1, 3.1.1.2.1, step 8; 3.1.2.2.1, step 9). [GB/T 32918.1: Part 1, A.4.2.1/10, 11] -/
def hasLargeDegree (b n : Nat) : (most : Nat) → (power : Nat) → Bool
  -- [GB/T 32918.1: Part 1, A.4.2.1/16]
  | 0, _ => true
  -- [GB/T 32918.1: Part 1, A.4.2.1/13]
  | most + 1, power =>
    -- [GB/T 32918.1: Part 1, 5.2.2/13; Part 1, 5.3.2/13; Part 1, A.4.2.1/14]
    let power := power * b % n
    -- [GB/T 32918.1: Part 1, A.4.2.1/15]
    power ≠ 1 && hasLargeDegree b n most power

/-- What is wrong with the field of a curve for a security level, if something is: the prime has the level's length (see SEC 1, 3.1.1.2.1, step 1), or the degree is one of the list between twice the level and twice the next
one, with a polynomial of the list (see SEC 1, 3.1.2.2.1, steps 1 and 2). -/
def BaseField.isFor (F : BaseField) (level : Nat) (isPrime : Nat → Draws Bool) : Draws Bool :=
  match levels.lookup level, F with
  | none, _ => pure false
  -- [SEC 1: 2.1.1/17; 2.2.1/1; 3.1.1.1/9; 3.1.1.2.1/9]
  | some (bits, _), .prime p => if p % 2 = 0 ∨ len p ≠ bits then pure false else isPrime p
  -- [SEC 1: 2.1.2/18, 20; 3.1.2.1/10; 3.1.2.2.1/9, 11]
  | some (_, next), .binary m f => pure (2 * level < m && m < 2 * next && (binaryFields.lookup m).any (·.contains f))

/-- Whether y² = x³ + a x + b, or y² + x y = x³ + a x² + b, is a curve without a point where it has no tangent: 4 a³ + 27 b² is not 0, or b is not (see SEC 1, 2.2). -/
def Domain.isSmooth (T : Domain) : Bool :=
  match T.field with
  -- [GB/T 32918.1: Part 1, 3.2.1/2; Part 1, 5.2.2/8; Part 1, A.1.2.2/1; SEC 1: 2.2.1/1; 3.1.1.1/14; 3.1.1.2.1/12]
  | .prime p => (4 * T.a ^ 3 + 27 * T.b ^ 2) % p ≠ 0
  -- [GB/T 32918.1: Part 1, 3.2.2/2; Part 1, 5.3.2/8; Part 1, A.2.2.2/1; SEC 1: 2.2.2/1; 3.1.2.1/17; 3.1.2.2.1/14]
  | .binary .. => T.b ≠ 0

/-- Whether the parameters are valid for a security level: the field, coefficients and coordinates in it, a smooth curve with the base point on it, a prime order n that is the base point's, the cofactor that Hasse's bound leaves, at
most 2^(t/8), and none of the curves whose logarithms are easy (see SEC 1, 3.1.1.2.1 and 3.1.2.2.1). [SEC 1: 3.1.1.2/6; 3.1.1.2.1/1, 4, 6; 3.1.2.2/6; 3.1.2.2.1/1, 4, 5; 4.1.1/8, 11; 6.1.1/10] -/
def Domain.isValid (T : Domain) (level : Nat) (isPrime : Nat → Draws Bool) : Draws Bool := do
  let q := T.field.order
  -- [SEC 1: 3.1.1.2.1/11; 3.1.2.2.1/13]
  let isInField := fun x => decide (x < q)
  -- [SEC 1: 3.1.1/5; 3.1.1.2.1/11 to 13, 22; 3.1.2/5; 3.1.2.2.1/13 to 15, 24]
  if !([T.a, T.b, T.gx, T.gy].all isInField && T.isSmooth && T.isOn T.base) then return false
  -- [SEC 1: 3.1.1/5; 3.1.1.1/17; 3.1.1.2.1/16, 22; 3.1.2/5; 3.1.2.1/20; 3.1.2.2.1/18, 24]
  if !(T.h ≤ 2 ^ (level / 8) && T.n ≠ 0 && T.h = cofactorOf q T.n) then return false
  let isHard := match T.field with
    -- [SEC 1: 3.1.1.1/15, 16; 3.1.1.2.1/20]
    | .prime p => T.n ≠ p && hasLargeDegree p T.n 99 1
    -- [SEC 1: 3.1.2.1/18, 19; 3.1.2.2.1/22]
    | .binary m _ => T.n * T.h ≠ 2 ^ m && hasLargeDegree 2 T.n (100 * m - 1) 1
  -- [SEC 1: 3.1.1/5; 3.1.1.2.1/18, 22; 3.1.2/5; 3.1.2.2.1/20, 24]
  if !isHard || T.mul T.n T.base != .infinity then return false
  -- [SEC 1: 3.1.1.2.1/22; 3.1.2.2.1/24]
  if !(← T.field.isFor level isPrime) then return false
  -- [SEC 1: 3.1.1/5; 3.1.1.2.1/15, 22; 3.1.2/5; 3.1.2.2.1/17, 24]
  isPrime T.n

/-- The same by GB/T 32918.1 (see 3.1.1, 5.2.2 and 5.3.2), which has no levels: a prime above 2^191, or a prime degree above 192 with a trinomial, or a pentanomial where there is none; an order above 2^191 and above 4 √p, or 2^(2 + m/2);
and powers up to 27 for the field that logarithms may not go to. The cofactor is checked where a caller wants it, for that is "optional". [GB/T 32918.1: Part 1, 5.2.2/3; Part 1, 5.3.2/3; GB/T 32918.2: Part 2, 5.2/6, 7] -/
def Domain.isValidForSm2 (T : Domain) (isPrime : Nat → Draws Bool) (checksCofactor : Bool := true) : Draws Bool := do
  let q := T.field.order
  let isInField := fun x => decide (x < q)
  -- [GB/T 32918.1: Part 1, 5.2.1/5; Part 1, 5.2.2/6, 14; Part 1, 5.3.1/5; Part 1, 5.3.2/6, 14; Part 1, C.2/5 to 13, 18 to 26; Part 1, C.3/5 to 13, 19 to 27]
  if !([T.a, T.b, T.gx, T.gy].all isInField && T.isSmooth && T.isOn T.base) then return false
  -- [GB/T 32918.1: Part 1, 5.2.1/6, 7; Part 1, 5.2.2/2, 10, 12, 14; Part 1, 5.3.1/6; Part 1, 5.3.2/2, 10, 12, 14; Part 1, A.4.2.3/1; Part 1, C.2/14, 15, 27, 28; Part 1, C.3/14, 15, 28, 29]
  if !(2 ^ 191 < T.n && 16 * q < T.n * T.n && (!checksCofactor || T.h = cofactorOf q T.n)) then return false
  -- [GB/T 32918.1: Part 1, 3.2.6/2; Part 1, A.4.1/13]
  let isHard := match T.field with
    -- [GB/T 32918.1: Part 1, 3.1.1/2; Part 1, 3.2.6/3; Part 1, 5.2.1/2; Part 1, 5.2.2/5, 13; Part 1, A.4.2.1/7, 12; Part 1, A.4.2.2/4, 6 to 8; Part 1, C.2/3, 4, 16, 17]
    | .prime p => p % 2 = 1 && 2 ^ 191 < p && T.n ≠ p && hasLargeDegree p T.n 27 1
    -- [GB/T 32918.1: Part 1, 3.1.1/3; Part 1, 3.2.6/3; Part 1, 5.3.2/13; Part 1, A.4.2.1/7, 12; Part 1, A.4.2.3/1; Part 1, C.3/3, 4, 17, 18]
    | .binary m f => 192 < m && isPrimeByDivision m && BinaryPolynomial.isForBasis m f && hasLargeDegree (2 ^ m) T.n 27 1
  -- [GB/T 32918.1: Part 1, 3.2.6/2; Part 1, 5.2.2/11, 14; Part 1, 5.3.2/11, 14; Part 1, A.4.1/13; Part 1, C.2/9, 22; Part 1, C.3/9, 23]
  if !isHard || T.mul T.n T.base != .infinity then return false
  -- [GB/T 32918.1: Part 1, 5.2.2/5; Part 1, C.2/3, 4, 16, 17]
  if let .prime p := T.field then if !(← isPrime p) then return false
  -- [GB/T 32918.1: Part 1, 5.2.2/4, 10, 14; Part 1, 5.3.2/4, 10, 14; Part 1, A.4.2.3/1; Part 1, C.2/14, 15, 27, 28; Part 1, C.3/14, 15, 28, 29]
  isPrime T.n

/-! ## Coefficients and base points from a seed -/

/-- The number of the digests of the seed and of the numbers behind it, one after the other, without the bits that are too many (see SEC 1, 3.1.3.1, steps 1 to 7). -/
def numberOfSeed (F : BaseField) (hash : Hash) (seed : ByteArray) : Nat :=
  -- [SEC 1: 3.1.3.1/4, 5]
  let (m, t, g) := (len (F.order - 1), 8 * hash.outputSize, 8 * seed.size)
  -- [SEC 1: 3.1.3.1/6]
  let s := (m - 1) / t
  let k := match F with
    -- [SEC 1: 3.1.3.1/8]
    | .binary .. => m - s * t
    -- [SEC 1: 3.1.3.1/8]
    | .prime _ => m - s * t - 1
  -- [SEC 1: 3.1.3.1/10]
  let s0 := toNatBE seed
  -- [SEC 1: 3.1.3.1/12, 13, 15, 16, 18, 19, 23, 25]
  (List.range (s + 1)).foldl (fun e j => e * 2 ^ t + toNatBE (hash.digest (ofNatBE seed.size ((s0 + j) % 2 ^ g)))) 0 % 2 ^ (k + s * t)

/-- The coefficients b that a seed allows, with a over a prime field: b² = a³ / r, which has two roots, and over a binary one b = r (see SEC 1, 3.1.3.1, steps 8 to 10). No b is "failure". [SEC 1: 3.1.3.1/1, 2] -/
def coefficients (F : BaseField) (hash : Hash) (seed : ByteArray) (a : Nat) : List Nat :=
  -- [SEC 1: 3.1/6; 3.1.3.1/21]
  let r := numberOfSeed F hash seed
  match F with
  -- [SEC 1: 3.1.2.1/22; 3.1.3.1/29, 31]
  | .binary .. => if r = 0 then [] else [r]
  | .prime p =>
    -- [SEC 1: 3.1.3.1/35, 37]
    if a = 0 ∨ r % p = 0 ∨ (4 * r + 27) % p = 0 then []
    -- [SEC 1: 3.1.1.1/19; 3.1.3.1/39]
    else match BaseField.rootModPrime p (F.div (F.mul a (F.mul a a)) (r % p)) with
      -- [SEC 1: 3.1.3.1/40]
      | some b => if b = 0 then [0] else [b, p - b]
      -- [SEC 1: 3.1.3.1/39]
      | none => []

/-- Whether b comes of the seed that stands beside a curve, which the older texts make with SHA-1 (see SEC 1, 3.1.1.2.1 and 3.1.2.2.1, where it "may also be checked"). `none` when there is no seed. [SEC 1: 3.1.1.2.1/5, 25; 3.1.2.2.1/27; C.2/32] -/
def Domain.isOfSeed (T : Domain) (hash : Hash := .sha1) : Option Bool := T.seed.map fun seed => (coefficients T.field hash seed T.a).contains T.b

/-- A base point from a seed: the digest of "Base point", the octet 01, a counter and the seed says x and which y, until there is such a point, and the cofactor takes it into the group of the order n (see SEC 1, 3.1.3.2). [SEC 1: 3.1.3.2/1, 2, 8] -/
def Domain.baseOfSeed (T : Domain) (hash : Hash) (seed : ByteArray) : (fuel : Nat) → (c : Nat := 1) → Option Point
  | 0, _ => none
  | fuel + 1, c =>
    let q := T.field.order
    -- [SEC 1: 3.1.3.2/10]
    let counter := ofNatBE (Nat.log2 c / 8 + 1) c
    -- [SEC 1: 3.1/6; 3.1.3.2/5, 7, 11, 13, 14]
    let t := toNatBE (hash.digest ("Base point".toUTF8.push 1 ++ counter ++ seed)) % (2 * q)
    -- [SEC 1: 3.1.3.2/15, 17, 19]
    match T.withX (t % q) (t / q) with
    -- [SEC 1: 3.1.1.1/19; 3.1.1.2.1/25; 3.1.2.1/22; 3.1.2.2.1/27; 3.1.3.2/22 to 24]
    | some r => some (T.mul T.h r)
    -- [SEC 1: 3.1.3.2/21]
    | none => T.baseOfSeed hash seed fuel (c + 1)

end Crypto.Ec
