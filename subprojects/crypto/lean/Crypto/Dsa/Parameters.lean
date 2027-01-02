import Crypto.Dsa.Dsa
import Crypto.Number.Primality
import Crypto.Number.PrimeGeneration

/-!
# DSA's domain parameters: made, and checked

FIPS 186-4, A: p and q from a seed, either probably prime (A.1.1) or proved to be (A.1.2), and g, so that nobody has to believe who made it (A.2.3, A.2.4), or of which only the order is known (A.2.1, A.2.2). Who checks
what somebody else has made needs the seed and the counter.
-/

namespace Crypto.Dsa

open Crypto.Number

/-- A seed is a string of so many bits; where a step adds to it, the sum is taken modulo 2^seedlen and has as many bits. -/
structure Seed where
  value : Nat
  length : Nat
deriving DecidableEq, Repr

/-- The seed and a number more, "mod 2^{seedlen}" (A.1.1.1, step 5; A.1.1.2, step 11.1). -/
def Seed.add (own : Seed) (n : Nat) : Seed := { own with value := (own.value + n) % 2 ^ own.length }

/-- The seed as the string that is hashed. NIST's files and its server have seeds of whole bytes. -/
def Seed.bytes (own : Seed) : ByteArray := ofNatBE (ceilDiv own.length 8) own.value

def Seed.hash (own : Seed) (hash : Hash) : Nat := toNatBE (hash.digest own.bytes)

/-- Of V_0, V_1, … the number V_0 + V_1 2^outlen + … + (V_n mod 2^b) 2^(n outlen), where V_j is the digest of the seed with offset + j added to it (A.1.1.2, steps 11.1 and 11.2). `bits` is how many bits it
has, L - 1, and so says what n and b are (steps 3 and 4). -/
def wide (hash : Hash) (seed : Seed) (offset bits : Nat) : Nat :=
  let outlen := 8 * hash.outputSize
  let n := ceilDiv (bits + 1) outlen - 1
  let b := bits - n * outlen
  (List.range (n + 1)).foldl (fun w j =>
    let v := (seed.add (offset + j)).hash hash
    w + (if j = n then v % 2 ^ b else v) * 2 ^ (j * outlen)) 0

/-- A candidate for p: X = W + 2^(L-1) less c - 1, where c is X modulo 2 q, so that 2 q divides p - 1 (A.1.1.2, steps 11.3 to 11.5). -/
def candidateFor (hash : Hash) (seed : Seed) (l q offset : Nat) : Nat :=
  let x := wide hash seed offset (l - 1) + 2 ^ (l - 1)
  x - (x % (2 * q) - 1)

/-- Steps 11 of generation and validation: the candidates for p by their counter, from one on, until one is long enough and probably a prime. The offset begins at a number that the two methods don't share, and
moves on by n + 1 with each candidate (A.1.1.2, step 11; A.1.1.3, step 13). `none` stands for a generator that gave no more numbers. -/
def searchP (hash : Hash) (seed : Seed) (l q : Nat) (isPrime : Nat → Draws Bool) (first step : Nat) : (fuel : Nat) → (counter : Nat) → Draws (Option (Nat × Nat))
  | 0, _ => pure none
  | fuel + 1, counter => do
    let p := candidateFor hash seed l q (first + counter * step)
    if 2 ^ (l - 1) ≤ p then
      if ← isPrime p then return some (p, counter)
    searchP hash seed l q isPrime first step fuel (counter + 1)

/-- q from a seed: U is its digest modulo 2^(N-1), and q is 2^(N-1) + U + 1 - (U mod 2), which is odd and has N bits (A.1.1.2, steps 6 and 7). -/
def qOf (hash : Hash) (seed : Seed) (n : Nat) : Nat :=
  let u := seed.hash hash % 2 ^ (n - 1)
  2 ^ (n - 1) + u + 1 - u % 2

/-- p and q that are probably prime with the counter that says which candidate p was, and the seed they came from. -/
structure Probable where
  (p q : Nat)
  seed : Seed
  counter : Nat
deriving DecidableEq, Repr

/-- Whether two lengths can be used: a pair of 4.2, and a seed and a digest that are not shorter than q (A.1.1.2, steps 1 and 2, and what stands before them). -/
def areLengths (l n seedlen outlen : Nat) : Bool := lengths.contains (l, n) && n ≤ seedlen && n ≤ outlen

/-- p and q from the seeds that somebody draws, one after the other until q is a prime and one of the next 4 L numbers is p (A.1.1.2). `isP` and `isQ` are tests of C.3. `some none` stands for INVALID. -/
def probablePrimes (hash : Hash) (l n seedlen : Nat) (isP isQ : Nat → Draws Bool) : Draws (Option Probable) := do
  let outlen := 8 * hash.outputSize
  if !areLengths l n seedlen outlen then return none
  some <$> Draws.again do
    let seed : Seed := ⟨← Draws.bits seedlen, seedlen⟩
    let q := qOf hash seed n
    if !(← isQ q) then return none
    match ← searchP hash seed l q isP 1 (ceilDiv l outlen) (4 * l) 0 with
    | some (p, counter) => return some ⟨p, q, seed, counter⟩
    | none => return none

/-- Whether p and q came from a seed and a counter by that method (A.1.1.3). -/
def areProbablePrimes (hash : Hash) (own : Probable) (isP isQ : Nat → Draws Bool) : Draws Bool := do
  let (l, n, outlen) := (len own.p, len own.q, 8 * hash.outputSize)
  if !areLengths l n own.seed.length outlen || own.counter > 4 * l - 1 then return false
  let q := qOf hash own.seed n
  if q ≠ own.q then return false
  if !(← isQ q) then return false
  let found ← searchP hash own.seed l q isP 1 (ceilDiv l outlen) (own.counter + 1) 0
  return found == some (own.p, own.counter)

/-- Whether p of 1024 bits and q of 160 came from a seed and a counter by the method of the editions before 2009, which has SHA-1 only and can't be used for new ones (A.1.1.1): q from two digests whose exclusive
or has its first and its last bit set, and the candidates for p from the third number behind the seed on. -/
def arePrimesOfOldEditions (own : Probable) (isP isQ : Nat → Draws Bool) : Draws Bool := do
  if len own.p ≠ 1024 ∨ len own.q ≠ 160 ∨ own.counter > 4095 ∨ own.seed.length < 160 then return false
  let q := (own.seed.hash .sha1 ^^^ (own.seed.add 1).hash .sha1) ||| 2 ^ 159 ||| 1
  if q ≠ own.q then return false
  if !(← isQ q) then return false
  let found ← searchP .sha1 own.seed 1024 q isP 2 7 (own.counter + 1) 0
  return found == some (own.p, own.counter)

/-! ## Parameters of any length, for Diffie-Hellman -/

/-- The sum U or V of digests over m' or L' numbers, each of its own 160 bits (RFC 2631, 2.2.1.1, steps 6 and 12). [RFC 2631: 2.2.1.1/9, 23] -/
def sumOf (count : Nat) (one : Nat → Nat) : Nat := (List.range count).foldl (fun sum i => sum + one i * 2 ^ (160 * i)) 0

/-- q of m bits from a seed: U is made of pairs of digests, whose exclusive or is taken, and q is U modulo 2^m with its first and its last bit set (RFC 2631, 2.2.1.1, steps 1 and 5 to 7, as erratum 2506 has them: the seed with a number more is taken modulo 2^seedlen). -/
def agreementQ (seed : Seed) (m : Nat) : Nat :=
  -- [RFC 2631: 2.2.1.1/3]
  let count := ceilDiv m 160
  -- [RFC 2631: 2.2.1.1/10, 11, 13]
  let u := sumOf count fun i => (seed.add i).hash .sha1 ^^^ (seed.add (count + i)).hash .sha1
  -- [RFC 2631: 2.2.1.1/15, 16]
  u % 2 ^ m ||| 2 ^ (m - 1) ||| 1

/-- The candidate for p of L bits by its counter: R = seed + 2 m' + L' counter, V of L' digests from there on, X = V mod 2^L with the first bit set, and the number below it that is 1 more than a multiple of 2 q (RFC 2631, 2.2.1.1, steps 9 to 15). -/
def agreementP (seed : Seed) (l m q counter : Nat) : Nat :=
  -- [RFC 2631: 2.2.1.1/5]
  let count := ceilDiv l 160
  -- [RFC 2631: 2.2.1.1/22]
  let first := 2 * ceilDiv m 160 + count * counter
  -- [RFC 2631: 2.2.1.1/24 to 27]
  let x := sumOf count (fun i => (seed.add (first + i)).hash .sha1) % 2 ^ l ||| 2 ^ (l - 1)
  -- [RFC 2631: 2.2.1.1/28]
  x - x % (2 * q) + 1

/-- Steps 8 to 20: candidates from one counter on, each asked only if it is greater than 2^(L-1) (RFC 2631, 2.2.1.1). -/
def agreementSearch (seed : Seed) (l m q : Nat) (isPrime : Nat → Draws Bool) : (fuel counter : Nat) → Draws (Option (Nat × Nat))
  -- [RFC 2631: 2.2.1.1/37]
  | 0, _ => pure none
  | fuel + 1, counter => do
    let p := agreementP seed l m q counter
    -- [RFC 2631: 2.2.1.1/30]
    if 2 ^ (l - 1) < p then
      -- [RFC 2631: 2.2.1.1/30, 33]
      if ← isPrime p then return some (p, counter)
    -- [RFC 2631: 2.2.1.1/31, 34]
    agreementSearch seed l m q isPrime fuel (counter + 1)

/-- How many candidates there are: "If counter < (4096 * N) then go to 8", with N = L / 1024, rounded upwards as m' and L' are (RFC 2631, 2.2.1.1, steps 3 and 19; erratum 6302 for the letter). [RFC 2631: 2.2.1.1/6] -/
def agreementMost (l : Nat) : Nat := 4096 * ceilDiv l 1024

/-- p of L bits and q of m from seeds that somebody draws, until q is a prime and one of the candidates is p (RFC 2631, 2.2.1.1). "m MUST be >=160 bits in length", "p must be a minimum of 512 bits long" (2.2), and the seed has m bits or more (step 4). A seed without a prime p is given up, and so gives
`some none`, as the text's "failure". [RFC 2631: 2.2.1/1] -/
def agreementPrimes (l m seedlen : Nat) (isP isQ : Nat → Draws Bool) : Draws (Option Probable) := do
  -- [RFC 2631: 2.2.1.1/8]
  if l < 512 ∨ m < 160 ∨ l ≤ m ∨ seedlen < m then return none
  -- [RFC 2631: 2.2.1.1/20]
  let (seed, q) ← Draws.again do
    -- [RFC 2631: 2.2.1.1/8]
    let seed : Seed := ⟨← Draws.bits seedlen, seedlen⟩
    let q := agreementQ seed m
    -- [RFC 2631: 2.2.1.1/18]
    return if ← isQ q then some (seed, q) else none
  -- [RFC 2631: 2.2.1.1/21]
  match ← agreementSearch seed l m q isP (agreementMost l) 0 with
  | some (p, counter) => return some ⟨p, q, seed, counter⟩
  | none => return none

/-- Whether p and q came from a seed and a counter so (RFC 2631, 2.2.2): "Verify that p=qj + 1", and that "p is found when 'counter' = pgenCounter" by the procedure of FIPS 186, which also asks whether q and p are prime; from no seed without them. -/
def areAgreementPrimes (own : Probable) (isP isQ : Nat → Draws Bool) : Draws Bool := do
  let (l, m) := (len own.p, len own.q)
  if l < 512 ∨ m < 160 ∨ own.seed.length < m ∨ own.counter ≥ agreementMost l ∨ agreementQ own.seed m ≠ own.q then return false
  if !(← isQ own.q) then return false
  -- [RFC 2631: 2.2.2/1]
  return (← agreementSearch own.seed l m own.q isP (own.counter + 1) 0) == some (own.p, own.counter)

/-- j, by which p is q j + 1, and g = h^j for the first h from 2 on that doesn't give 1 (RFC 2631, 2.2.1.2): "any integer, where 1 < h < p - 1 and h differs from any value previously tried". -/
def agreementGenerator (p q : Nat) (most : Nat := 100) : Option (Nat × Nat) :=
  if q = 0 ∨ (p - 1) % q ≠ 0 then none
  else ((List.range most).findSome? fun i => if i + 2 < p - 1 then generator? (i + 2) else none)
where
  -- [RFC 2631: 2.2.1.2/2, 6, 7; erratum 5480]
  generator? (h : Nat) : Option (Nat × Nat) := let g := Nat.powMod h ((p - 1) / q) p; if g ≤ 1 then none else some ((p - 1) / q, g)

/-! ## Primes that are proved -/

/-- p and q that are proved to be primes, with the seeds and counters of each: the whole seed is firstseed, pseed and qseed (A.1.2.1). -/
structure Provable where
  (p q firstSeed pSeed qSeed pCounter qCounter : Nat)
deriving DecidableEq, Repr

/-- Whether a number can be the first seed: not below 2^(N-1), and so the one that A.1.2.1.1 draws until it is one. -/
def firstSeed (n seedlen : Nat) : Draws (Option Nat) :=
  if !(lengths.any (·.2 = n)) ∨ seedlen < n then pure none else some <$> Draws.bitsWith seedlen fun seed => decide (2 ^ (n - 1) ≤ seed)

/-- Steps 11 to 22: candidates 2 t q p_0 + 1, each proved to be a prime by a number whose powers show it (A.1.2.1.2). -/
def provableP (hash : Hash) (seedBits l q p0 iterations most : Nat) : (fuel : Nat) → (t seed counter : Nat) → Option (Nat × Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, t, seed, counter =>
    let t := if 2 * t * q * p0 + 1 > 2 ^ l then ceilDiv (2 ^ (l - 1)) (2 * q * p0) else t
    let p := 2 * t * q * p0 + 1
    let counter := counter + 1
    let a := 2 + hashesFrom hash seedBits seed iterations % (p - 3)
    let seed := seed + iterations + 1
    let z := Nat.powMod a (2 * t * q) p
    if Nat.gcd (z - 1) p = 1 ∧ Nat.powMod z p0 p = 1 then some (p, seed, counter)
    else if counter > most then none
    else provableP hash seedBits l q p0 iterations most fuel (t + 1) seed counter

/-- p and q from a first seed of so many bits, proved to be primes by the routine of Shawe-Taylor (A.1.2.1.2). -/
def provablePrimes (hash : Hash) (l n seedBits firstSeed : Nat) : Option Provable := do
  guard (lengths.contains (l, n))
  let q ← randomPrime hash seedBits n firstSeed
  let p0 ← randomPrime hash seedBits (ceilDiv l 2 + 1) q.seed
  let iterations := ceilDiv l (8 * hash.outputSize) - 1
  let x := 2 ^ (l - 1) + hashesFrom hash seedBits p0.seed iterations % 2 ^ (l - 1)
  let (p, seed, counter) ← provableP hash seedBits l q.prime p0.prime iterations (4 * l + p0.counter) (4 * l + 1) (ceilDiv x (2 * q.prime * p0.prime)) (p0.seed + iterations + 1) p0.counter
  return ⟨p, q.prime, firstSeed, seed, q.seed, counter, q.counter⟩

/-- Whether p and q came from a first seed by that method, with the same seeds and counters on the way (A.1.2.2). -/
def areProvablePrimes (hash : Hash) (seedBits : Nat) (own : Provable) : Bool :=
  let (l, n) := (len own.p, len own.q)
  lengths.contains (l, n) && 2 ^ (n - 1) ≤ own.firstSeed && (own.p - 1) % own.q = 0 && provablePrimes hash l n seedBits own.firstSeed == some own

/-! ## The generator -/

/-- g from a number h: h^((p-1)/q) modulo p, unless that is 1 (A.2.1). Who checks it later can only see its order: `isGenerator`. -/
def generatorFrom (p q h : Nat) : Option Nat :=
  let g := Nat.powMod h ((p - 1) / q) p
  if 1 < h ∧ h < p - 1 ∧ g ≠ 1 then some g else none

/-- Partial validation of g: from 2 to p - 1, and g^q is 1 modulo p (A.2.2). -/
def isGenerator (p q g : Nat) : Bool := 2 ≤ g && g ≤ p - 1 && Nat.powMod g q p = 1

/-- Steps 5 to 10: the first count, from one on and below 2^16, whose digest gives a g of 2 or more. -/
def generatorRounds (hash : Hash) (p e : Nat) (start : ByteArray) : (left : Nat) → Option Nat
  | 0 => none
  | left + 1 =>
    let g := Nat.powMod (toNatBE (hash.digest (start ++ ofNatBE 2 (2 ^ 16 - 1 - left)))) e p
    if g < 2 then generatorRounds hash p e start left else some g

/-- g that everybody can compute again, from the seed of p and q, the text "ggen", an index and a count (A.2.3). An index has 8 bits. For primes that are proved the seed is firstseed, pseed and qseed one after
the other. -/
def generator (hash : Hash) (p q : Nat) (seed : ByteArray) (index : Nat) : Option Nat :=
  if index < 2 ^ 8 then generatorRounds hash p ((p - 1) / q) (seed ++ "ggen".toUTF8 ++ ofNatBE 1 index) (2 ^ 16 - 1) else none

/-- Whether g is the one that A.2.3 gives (A.2.4). -/
def isGeneratorFrom (hash : Hash) (p q : Nat) (seed : ByteArray) (index g : Nat) : Bool := isGenerator p q g && generator hash p q seed index == some g

end Crypto.Dsa
