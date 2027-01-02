import Crypto.Number.Draws
import Crypto.Number.Modular

/-!
# Inverses, squares and tests for primes

FIPS 186-5, B, with the same algorithms in FIPS 186-4, C, and in GB/T 32918.1, B.1: the inverse of a number, the tests of Miller and Rabin and of Lucas, trial division and a
sieve. The numbers of a random bit generator are an argument (`Draws`).
-/

namespace Crypto.Number

/-! ## The inverse -/

/-! ## Squares -/

/-- Newton's steps from a number that is not below the root: each one is smaller, until it's the root rounded down. -/
def rootRounds (c x : Nat) : Nat :=
  if _h : x ≠ 0 ∧ (x + c / x) / 2 < x then rootRounds c ((x + c / x) / 2) else x
termination_by x
decreasing_by omega

/-- Whether a number is a perfect square (FIPS 186-5, B.4; FIPS 186-4, C.4). The text computes with fractions until less than 1 is missing, and says that any algorithm with
the same result will do: this one rounds down in each step. -/
def isSquare (c : Nat) : Bool := root c * root c == c

/-! ## The Jacobi symbol and Lucas' test -/

/-- The first D of 5, -7, 9, -11, … from this one on with (D/C) = -1 and no divisor that C and (1 - D)/4 have in common, or `none` when (D/C) is 0 for one before
(FIPS 186-5, B.3.3, step 2; FIPS 186-4, C.3.3, step 2). One of the first C numbers of the sequence is C or -C, so that more are never asked. -/
def lucasParameter (c : Nat) : (fuel : Nat) → (d : Int) → Option Int
  | 0, _ => none
  | fuel + 1, d =>
    let symbol := jacobi d c
    if symbol = 0 then none
    else if symbol = -1 ∧ Nat.gcd c ((1 - d) / 4).natAbs = 1 then some d
    else lucasParameter c fuel (if 0 < d then -(d + 2) else -d + 2)

/-- A/2 modulo an odd C, for any A. -/
def half (a : Int) (c : Nat) : Int := (if a % 2 = 0 then a / 2 else (a + c) / 2) % c

/-- Step 6 of Lucas' test: (U, V) after the bits of K below the first `i`. -/
def lucasRounds (c : Nat) (d : Int) (k : Nat) : (i : Nat) → (u v : Int) → Int
  | 0, u, _ => u
  | i + 1, u, v =>
    let u' := u * v % c
    let v' := half (v * v + d * (u * u)) c
    if k.testBit i then lucasRounds c d k i (half (u' + v') c) (half (v' + d * u') c)
    else lucasRounds c d k i u' v'

/-- Lucas' test: whether an odd number is probably a prime (FIPS 186-5, B.3.3; FIPS 186-4, C.3.3). -/
def lucas (c : Nat) : Bool :=
  if isSquare c then false
  else match lucasParameter c c 5 with
    | none => false
    | some d =>
      let k := c + 1
      lucasRounds c d k k.log2 1 1 == 0

/-! ## The test of Miller and Rabin -/

/-- Steps 4.5.1 to 4.5.3: whether no square of z in so many rounds is w - 1. -/
def isWitnessBySquares (w : Nat) : (rounds : Nat) → (z : Nat) → Bool
  -- [GB/T 32918.1: Part 1, B.1.10/14]
  | 0, _ => true
  | rounds + 1, z =>
    -- [GB/T 32918.1: Part 1, B.1.10/10]
    let z := z * z % w
    -- [GB/T 32918.1: Part 1, B.1.10/11 to 13]
    if z = w - 1 then false else if z = 1 then true else isWitnessBySquares w rounds z

/-- Whether b shows that w is composite, with w - 1 = 2^a m and m odd: steps 4.3 to 4.6 (FIPS 186-5, B.3.1). -/
def isWitness (w a m b : Nat) : Bool :=
  let z := Nat.powMod b m w
  -- [GB/T 32918.1: Part 1, B.1.10/8, 9]
  if z = 1 ∨ z = w - 1 then false else isWitnessBySquares w (a - 1) z

/-- The test of Miller and Rabin with so many bases, which are drawn: whether an odd number is probably a prime (FIPS 186-5, B.3.1; FIPS 186-4, C.3.1; GB/T 32918.1, B.1.10).
A base that is not from 2 to w - 2 is drawn again (step 4.2). -/
def millerRabin (w : Nat) : (iterations : Nat) → Draws Bool
  | 0 => pure true
  | iterations + 1 => do
    let b ← Draws.bitsWith (len w) fun b => 1 < b && b < w - 1
    let (a, m) := split (w - 1)
    if isWitness w a m b then pure false else millerRabin w iterations

/-- What the longer test says. -/
inductive Verdict where
  | probablyPrime
  /-- It is composite, and this is a divisor. -/
  | withFactor (g : Nat)
  /-- It is composite, and no power of a prime. -/
  | notAPower
deriving DecidableEq, Repr

/-- Steps 4.7 to 4.11: the x whose difference from 1 may have a divisor with w, or `none` when the base shows nothing. -/
def lastRoot (w : Nat) : (rounds : Nat) → (z : Nat) → Option Nat
  | 0, x =>
    let z := x * x % w
    some (if z = 1 then x else z)
  | rounds + 1, x =>
    let z := x * x % w
    if z = w - 1 then none else if z = 1 then some x else lastRoot w rounds z

/-- What a base shows of w, with w - 1 = 2^a m: steps 4.3 to 4.14 (FIPS 186-5, B.3.2). -/
def verdictOf (w a m b : Nat) : Verdict :=
  let g := Nat.gcd b w
  if 1 < g then .withFactor g
  else
    let z := Nat.powMod b m w
    if z = 1 ∨ z = w - 1 then .probablyPrime
    else match lastRoot w (a - 1) z with
      | none => .probablyPrime
      | some x =>
        let g := Nat.gcd (x - 1) w
        if 1 < g then .withFactor g else .notAPower

/-- The longer test of Miller and Rabin, which says why a number is composite (FIPS 186-5, B.3.2; FIPS 186-4, C.3.2). -/
def millerRabinEnhanced (w : Nat) : (iterations : Nat) → Draws Verdict
  | 0 => pure .probablyPrime
  | iterations + 1 => do
    let b ← Draws.bitsWith (len w) fun b => 1 < b && b < w - 1
    let (a, m) := split (w - 1)
    match verdictOf w a m b with
    | .probablyPrime => millerRabinEnhanced w iterations
    | other => pure other

/-- How a number is tested: with how many bases, and whether Lucas' test follows (FIPS 186-5, B.3; FIPS 186-4, C.3). -/
structure Test where
  iterations : Nat
  withLucas : Bool := false
deriving DecidableEq, Repr

/-- Whether a number is probably a prime by such a test. Even numbers are for whoever calls it: the texts only test odd ones. -/
def Test.run (test : Test) (w : Nat) : Draws Bool := do
  if ← millerRabin w test.iterations then pure (!test.withLucas || lucas w) else pure false

/-- The least number of bases for the primes of an RSA key with p and q of so many bits, for an error of 2^-100 and for one of the key's strength: first for p_1, p_2, q_1 and
q_2, then for p and q (FIPS 186-5, B.3, table B.1). `none` for other lengths, for which C.1 has a formula. -/
def rsaRounds (bits : Nat) (isStrong : Bool) : Option (Nat × Nat) :=
  match bits, isStrong with
  | 1024, false => some (32, 4)
  | 1024, true => some (38, 5)
  | 1536, false => some (27, 3)
  | 1536, true => some (41, 4)
  | 2048, false => some (22, 2)
  | 2048, true => some (44, 4)
  | _, _ => none

/-- The least number of bases for DSA's p and q, first alone, and then for p and for q when Lucas' test follows (FIPS 186-4, C.3, table C.1). -/
def dsaRounds (l n : Nat) : Option (Nat × Nat × Nat) :=
  match l, n with
  | 1024, 160 => some (40, 3, 19)
  | 2048, 224 => some (56, 3, 24)
  | 2048, 256 => some (56, 3, 27)
  | 3072, 256 => some (64, 2, 27)
  | _, _ => none

/-- The least number of bases for the primes of an RSA key in the older edition, for an error of the key's strength and for one of 2^-100: first for p_1, p_2, q_1 and q_2, then
for p and q (FIPS 186-4, C.3, tables C.2 and C.3). -/
def rsaRoundsOf2013 (bits : Nat) (isStrong : Bool) : Option (Nat × Nat) :=
  match bits, isStrong with
  | 512, true => some (28, 5)
  | 512, false => some (38, 7)
  | 1024, true => some (38, 5)
  | 1024, false => some (32, 4)
  | 1536, true => some (41, 4)
  | 1536, false => some (27, 3)
  | _, _ => none

/-- 2^(64 - r/j), rounded up, for an r below j: the least number whose j-th power is above 2^(64 j - r). -/
def powerOfTwoAbove (r j : Nat) : Nat := (List.range 65).foldr (fun i x => if (x + 2 ^ i) ^ j ≤ 2 ^ (64 * j - r) then x + 2 ^ i else x) 0 + 1

/-- Whether so many rounds are enough for an odd number of k bits: p_(k,t) is at most 2^-e for one M from `m` on (FIPS 186-5, C.1, steps 1.1 to 1.1.2; FIPS 186-4, F.1). `inner` is the sum over j up to m - 1, and `outer` the one over m, as multiples of 2^-1200. All that isn't whole is
rounded up, ln 2 and π² in their 19th digit, so that no number of rounds is too small. -/
def areEnough (k e t : Nat) : (count : Nat) → (m inner outer : Nat) → Bool
  | 0, _, _, _ => false
  | count + 1, m, inner, outer =>
    let inner := inner + powerOfTwoAbove ((k - 1) % m) m * 2 ^ 1136 / 2 ^ (m + (k - 1) / m) + 1
    let outer := outer + inner * 2 ^ m / 2 ^ ((m - 1) * t) + 1
    -- 2.00743 ln(2) k (2^(-2 - M t) + 2 (π² - 6) / 3 times the sum) ≤ 2^-e
    let scaled := 200743 * 6931471805599453095 * k * (3 * 10 ^ 19 * (2 ^ 1200 / 2 ^ (2 + m * t) + 1) + 2 * 38696044010893586189 * outer)
    scaled ≤ 3 * 10 ^ 43 * (2 ^ 1200 / 2 ^ e) || areEnough k e t count (m + 1) inner outer

/-- The least number of rounds after which an odd number of k bits that was drawn at random is composite with a probability of at most 2^-e (FIPS 186-5, C.1; FIPS 186-4, F.1). It gives each number of the tables above but one: for DSA's q of 256 bits beside p of 2048 it says 20, and table C.1
of FIPS 186-4 has 27 there, as beside p of 3072. -/
def roundsFor (k e : Nat) : Option Nat :=
  -- The sum over j begins with 2, and the one over m with 3.
  let first := powerOfTwoAbove ((k - 1) % 2) 2 * 2 ^ 1136 / 2 ^ (2 + (k - 1) / 2) + 1
  ((List.range (ceilDiv e 2)).map (· + 1)).find? fun t => areEnough k e t (root (4 * (k - 1)) - 3) 3 first 0

/-- The number of rounds after which a composite number is found with a probability of at least 1 - 2^-e, whoever chose it: each round finds one with a probability of 3/4 (FIPS 186-5, C.1; FIPS 186-4, F.2). -/
def roundsForAny (e : Nat) : Nat := ceilDiv e 2

/-! ## Trial division and a sieve -/

/-- Whether a number has a divisor from d on that is not above its root, in at most `fuel` steps. -/
def hasDivisorFrom (c : Nat) : (fuel : Nat) → (d : Nat) → Bool
  | 0, _ => false
  | fuel + 1, d => if c < d * d then false else if c % d = 0 then true else hasDivisorFrom c fuel (d + 1)

/-- Whether a number is a prime, by dividing it by all numbers up to its root (FIPS 186-5, B.7; FIPS 186-4, C.7), as the text allows in place of a table of primes. -/
def isPrimeByDivision (c : Nat) : Bool := decide (2 ≤ c) && !hasDivisorFrom c (root c + 1) 2

/-- The primes that are not above a limit. -/
def primesUpTo (limit : Nat) : List Nat := (List.range (limit + 1)).filter isPrimeByDivision

/-- Whether a number has none of these primes as a divisor but itself: what may be asked before a probabilistic test, so that only few numbers need one (FIPS 186-5, B.3, which takes the primes up to a limit from 10^3 to 10^5). -/
def hasNoneOf (primes : List Nat) (w : Nat) : Bool := primes.all fun p => w % p ≠ 0 || w = p

/-- A test for primes behind trial division: a number with one of these primes as a divisor is composite, and nothing else is asked of it (FIPS 186-5, B.3). The answer is that of the test alone wherever that is right. -/
def behindDivision (primes : List Nat) (isPrime : Nat → Draws Bool) (w : Nat) : Draws Bool := if hasNoneOf primes w then isPrime w else pure false

/-- The places of an array of j + 1 from a first one on in steps of p. -/
def markFrom (p : Nat) : (fuel : Nat) → (at_ : Nat) → Array Bool → Array Bool
  | 0, _, marks => marks
  | fuel + 1, at_, marks => if at_ < marks.size then markFrom p fuel (at_ + p) (marks.set! at_ true) else marks

/-- Which of the numbers y, y + 1, …, y + j are divisible by one of these primes (FIPS 186-5, B.8, steps 1 to 4 of the first procedure). -/
def sieve (y j : Nat) (primes : List Nat) : Array Bool :=
  primes.foldl (fun marks p => markFrom p (j + 2) (if y % p = 0 then 0 else p - y % p) marks) (Array.replicate (j + 1) false)

/-- Which of the numbers y, y + h, …, y + j h are divisible by one of these primes, none of which divides h (FIPS 186-5, B.8, steps 1 to 5 of the second procedure). -/
def sieveProgression (y h j : Nat) (primes : List Nat) : Array Bool :=
  primes.foldl (fun marks p =>
    -- r = - S T^-1 mod p; modulo 2 and 3 as well, for `inverse` takes 1 modulo 2.
    match inverse (h % p) p with
    | some t => markFrom p (j + 2) ((p - y % p) * t % p) marks
    | none => marks) (Array.replicate (j + 1) false)

/-! ## Orders and Lucas' sequences -/

/-- The least k with g^k = 1 modulo p, from b = g^j on, in at most `fuel` steps. -/
def orderFrom (g p : Nat) : (fuel : Nat) → (b j : Nat) → Option Nat
  | 0, _, _ => none
  -- [GB/T 32918.1: Part 1, B.1.8/5 to 7]
  | fuel + 1, b, j => if b ≤ 1 then some j else orderFrom g p fuel (g * b % p) (j + 1)

/-- The order of g modulo a prime p, for 1 < g < p, one power after the other (GB/T 32918.1, B.1.8). [GB/T 32918.1: Part 1, B.1.8/1 to 4] -/
def order (g p : Nat) : Option Nat := orderFrom g p p g 1

/-- The different prime divisors of a number, from d on, in at most `fuel` steps. -/
def primeDivisorsFrom : (fuel : Nat) → (n d : Nat) → List Nat
  | 0, _, _ => []
  | fuel + 1, n, d =>
    if n < 2 then [] else if n < d * d then [n]
    else if n % d = 0 then
      let rest := primeDivisorsFrom fuel (n / d) d
      if rest.head? = some d then rest else d :: rest
    else primeDivisorsFrom fuel n (d + 1)

def primeDivisors (n : Nat) : List Nat := primeDivisorsFrom (n + 1) n 2

/-- Whether k is the order of g modulo p, for a k that divides p - 1 (GB/T 32918.1, B.1.7). [GB/T 32918.1: Part 1, B.1.7/1 to 9] -/
def isOrder (g p k : Nat) : Bool := 0 < k && Nat.powMod g k p == 1 && (primeDivisors k).all fun l => Nat.powMod g (k / l) p != 1

/-- A number whose order modulo p is t, a divisor of p - 1: g is drawn until t divides its order (GB/T 32918.1, B.1.9). [GB/T 32918.1: Part 1, B.1.9/1, 3, 4] -/
def withOrder (p t : Nat) : Draws Nat :=
  -- [GB/T 32918.1: Part 1, B.1.9/2]
  Draws.again do
    -- [GB/T 32918.1: Part 1, B.1.9/5]
    let g ← Draws.bitsWith (len p) fun g => 1 < g && g < p
    -- [GB/T 32918.1: Part 1, B.1.9/6 to 8]
    pure ((order g p).bind fun k => if k % t = 0 then some (Nat.powMod g (k / t) p) else none)

/-- (U, V) after the bits of k below the first `i`: step d of Lucas' sequences. -/
def lucasSequenceRounds (p : Nat) (x delta : Int) (k : Nat) : (i : Nat) → (u v : Int) → Int × Int
  -- [GB/T 32918.1: Part 1, B.1.3/15]
  | 0, u, v => (u, v)
  -- [GB/T 32918.1: Part 1, B.1.3/12]
  | i + 1, u, v =>
    -- [GB/T 32918.1: Part 1, B.1.3/13]
    let u' := u * v % p
    -- [GB/T 32918.1: Part 1, B.1.3/13]
    let v' := half (v * v + delta * (u * u)) p
    -- [GB/T 32918.1: Part 1, B.1.3/14]
    if k.testBit i then lucasSequenceRounds p x delta k i (half (u' * x + v') p) (half (x * v' + delta * u') p)
    else lucasSequenceRounds p x delta k i u' v'

/-- (U_k mod p, V_k mod p) of Lucas' sequences for x and y, with k above 0 (GB/T 32918.1, B.1.3). [GB/T 32918.1: Part 1, B.1.3/6 to 8] -/
def lucasSequence (p : Nat) (x y : Int) (k : Nat) : Int × Int :=
  -- [GB/T 32918.1: Part 1, B.1.3/9 to 12]
  lucasSequenceRounds p x (x * x - 4 * y) k k.log2 1 (x % p)

/-- A square root of g modulo a prime p that is 5 modulo 8, by two powers, or `none` when g has none (GB/T 32918.1, B.1.4, the second algorithm). [GB/T 32918.1: Part 1, B.1.4/11] -/
def rootByPowers (p g : Nat) : Option Nat :=
  -- 0 has one root, itself. [GB/T 32918.1: Part 1, B.1.4/2]
  if g = 0 then some 0 else
  -- [GB/T 32918.1: Part 1, B.1.4/11]
  let u := p / 8
  -- [GB/T 32918.1: Part 1, B.1.4/12]
  let z := Nat.powMod g (2 * u + 1) p
  -- [GB/T 32918.1: Part 1, B.1.4/13 to 15]
  if z = 1 then some (Nat.powMod g (u + 1) p) else if z = p - 1 then some (2 * g * Nat.powMod (4 * g) u p % p) else none

/-- A square root of g modulo a prime p that is 1 modulo 8, by Lucas' sequences for numbers that are drawn, or `none` when g has none (GB/T 32918.1, B.1.4, the third
algorithm). [GB/T 32918.1: Part 1, B.1.4/16] -/
def rootByLucas (p g : Nat) : Draws (Option Nat) :=
  if g = 0 then pure (some 0) else
  -- [GB/T 32918.1: Part 1, B.1.4/22]
  Draws.again do
    -- [GB/T 32918.1: Part 1, B.1.4/18]
    let x ← Draws.bitsWith (len p) fun x => 0 < x && x < p
    -- [GB/T 32918.1: Part 1, B.1.4/17, 19]
    let (u, v) := lucasSequence p x g (4 * (p / 8) + 1)
    -- [GB/T 32918.1: Part 1, B.1.4/20, 21]
    pure (if (v * v - 4 * g) % p = 0 then some (some (half v p).toNat) else if u % p ≠ 1 ∧ u % p ≠ p - 1 then some none else none)

/-- The parts of u by the numbers from l on up to `most`: what is left of u, and the product of what was taken out. -/
def takeOut (least : Nat) : (count : Nat) → (l v h : Nat) → Option (Nat × Nat)
  | 0, _, v, h => some (v, h)
  | count + 1, l, v, h =>
    let (v, h) := divideOut l v v h
    -- [GB/T 32918.1: Part 1, B.1.11/7, 11, 12]
    if v < least then none else takeOut least count (l + 1) v h
where
  /-- v without its factors l, and h with them. -/
  divideOut (l : Nat) : (fuel : Nat) → (v h : Nat) → Nat × Nat
    | 0, v, h => (v, h)
    -- [GB/T 32918.1: Part 1, B.1.11/8 to 10]
    | fuel + 1, v, h => if 1 < l ∧ v % l = 0 ∧ v ≠ 0 then divideOut l fuel (v / l) (h * l) else (v, h)

/-- (h, v) with u = h v, h without a prime divisor above `most`, and v that is probably a prime and not below `least`, or `none` when u is no such number (GB/T 32918.1,
B.1.11). [GB/T 32918.1: Part 1, B.1.11/2 to 5] -/
def nearlyPrime (u most least : Nat) (test : Test) : Draws (Option (Nat × Nat)) :=
  -- [GB/T 32918.1: Part 1, B.1.11/1, 6, 7]
  match takeOut least (most - 1) 2 u 1 with
  | none => pure none
  -- [GB/T 32918.1: Part 1, B.1.11/13, 14]
  | some (v, h) => do
    -- The test is for odd numbers, and 1 is no prime.
    let isPrime ← if v < 2 ∨ v % 2 = 0 then pure (v == 2) else test.run v
    return if isPrime then some (h, v) else none

end Crypto.Number
