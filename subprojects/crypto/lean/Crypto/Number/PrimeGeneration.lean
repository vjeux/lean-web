import Crypto.Hash.Function
import Crypto.Number.Primality

/-!
# Primes for keys

How FIPS 186-5, A.1, B.6, B.9 and B.10 make primes, of which some are proved to be prime by how they are made, and others are probably prime. The seeds are numbers, and a hash
function takes one as the bytes that it needs. What the texts call "zeroize" is for whoever holds the memory: a function of Lean leaves nothing behind.
-/

namespace Crypto.Number

/-- The hash of a seed as a number. A seed is a string of so many bits; one that a step makes by adding to it can be longer by one, and has as many whole bytes as it needs. -/
def hashOf (hash : Hash) (seedBits seed : Nat) : Nat :=
  toNatBE (hash.digest (ofNatBE (max (ceilDiv seedBits 8) (ceilDiv (len seed) 8)) seed))

/-- The hashes of seed, seed + 1, …, seed + iterations as one number, the first one last (FIPS 186-5, B.6, steps 19 and 27). -/
def hashesFrom (hash : Hash) (seedBits seed iterations : Nat) : Nat :=
  (List.range (iterations + 1)).foldl (fun x i => x + hashOf hash seedBits (seed + i) * 2 ^ (i * hash.bits)) 0

/-- What the routine for a random prime gives: the prime, the seed for what comes next, and how many candidates it took. -/
structure MadePrime where
  prime : Nat
  seed : Nat
  counter : Nat
deriving DecidableEq, Repr

/-- Steps 5 to 13 of the routine for up to 32 bits: numbers from the hash of two seeds until one is a prime (FIPS 186-5, B.6). -/
def shortPrime (hash : Hash) (seedBits length : Nat) : (fuel : Nat) → (seed counter : Nat) → Option MadePrime
  | 0, _, _ => none
  | fuel + 1, seed, counter =>
    let c := hashOf hash seedBits seed ^^^ hashOf hash seedBits (seed + 1)
    let c := 2 ^ (length - 1) + c % 2 ^ (length - 1)
    let c := 2 * (c / 2) + 1
    let counter := counter + 1
    let seed := seed + 2
    if isPrimeByDivision c then some ⟨c, seed, counter⟩
    else if counter > 4 * length then none
    else shortPrime hash seedBits length fuel seed counter

/-- Steps 23 to 34: candidates 2 t c_0 + 1, each proved to be prime by a number whose powers show it, for c_0 is a prime (FIPS 186-5, B.6). -/
def longPrime (hash : Hash) (seedBits length iterations c0 most : Nat) : (fuel : Nat) → (t seed counter : Nat) → Option MadePrime
  | 0, _, _, _ => none
  | fuel + 1, t, seed, counter =>
    let t := if 2 * t * c0 + 1 > 2 ^ length then ceilDiv (2 ^ (length - 1)) (2 * c0) else t
    let c := 2 * t * c0 + 1
    let counter := counter + 1
    let a := hashesFrom hash seedBits seed iterations
    let seed := seed + iterations + 1
    let a := 2 + a % (c - 3)
    let z := Nat.powMod a (2 * t) c
    if Nat.gcd (z - 1) c = 1 ∧ Nat.powMod z c0 c = 1 then some ⟨c, seed, counter⟩
    else if counter ≥ most then none
    else longPrime hash seedBits length iterations c0 most fuel (t + 1) seed counter

/-- The routine of Shawe-Taylor: a random prime of so many bits from a seed, proved to be one by a prime of half its length that the routine makes first (FIPS 186-5, B.6;
FIPS 186-4, C.6). `none` stands for FAILURE. -/
def randomPrime (hash : Hash) (seedBits length seed : Nat) : Option MadePrime :=
  if _h : length < 2 then none
  else if _h : length < 33 then shortPrime hash seedBits length (4 * length + 1) seed 0
  else do
    let ⟨c0, seed, counter⟩ ← randomPrime hash seedBits (ceilDiv length 2 + 1) seed
    let iterations := ceilDiv length hash.bits - 1
    let x := hashesFrom hash seedBits seed iterations
    let seed := seed + iterations + 1
    let x := 2 ^ (length - 1) + x % 2 ^ (length - 1)
    longPrime hash seedBits length iterations c0 (4 * length + counter) (4 * length) (ceilDiv x (2 * c0)) seed counter
termination_by length
decreasing_by simp only [ceilDiv]; omega

/-! ## Primes of RSA that are proved -/

/-- ⌊√2 · 2^(l-1)⌋: the least number that is allowed for a prime of l bits is above √2 · 2^(l-1) (FIPS 186-5, A.1.1). -/
def leastPrime (l : Nat) : Nat := root (2 ^ (2 * l - 1))

/-- The primes that the construction gives: p, the prime divisors p_1 of p - 1 and p_2 of p + 1, or 1 for each that isn't asked for, and a seed. -/
structure ProvablePrime where
  (p p1 p2 seed : Nat)
deriving DecidableEq, Repr

/-- Steps 16 to 22: candidates for p until one is proved to be a prime (FIPS 186-5, B.10). -/
def provableCandidates (hash : Hash) (seedBits l e iterations p0 p1 p2 y : Nat) : (fuel : Nat) → (t seed counter : Nat) → Option ProvablePrime
  | 0, _, _, _ => none
  | fuel + 1, t, seed, counter =>
    let t := if 2 * (t * p2 - y) * p0 * p1 + 1 > 2 ^ l then ceilDiv (2 * y * p0 * p1 + leastPrime l) (2 * p0 * p1 * p2) else t
    let p := 2 * (t * p2 - y) * p0 * p1 + 1
    let counter := counter + 1
    let next := fun seed => if counter ≥ 5 * l then none else provableCandidates hash seedBits l e iterations p0 p1 p2 y fuel (t + 1) seed counter
    if Nat.gcd (p - 1) e = 1 then
      let a := hashesFrom hash seedBits seed iterations
      let seed := seed + iterations + 1
      let a := 2 + a % (p - 3)
      let z := Nat.powMod a (2 * (t * p2 - y) * p1) p
      if Nat.gcd (z - 1) p = 1 ∧ Nat.powMod z p0 p = 1 then some ⟨p, p1, p2, seed⟩ else next seed
    else next seed

/-- A prime of l bits that is proved to be one, for which p - 1 and e have no common divisor. With n1 or n2 from 2 on, p - 1 has a prime divisor of n1 bits and p + 1 one of n2
bits, which are proved, too (FIPS 186-5, B.10). `none` stands for FAILURE; the lengths have to leave enough room, which step 1 asks for. -/
def provablePrime (hash : Hash) (seedBits l n1 n2 firstSeed e : Nat) : Option ProvablePrime :=
  if l < 33 ∨ n1 = 0 ∨ n2 = 0 ∨ n1 + n2 > l - ceilDiv l 2 - 4 then none
  else do
    let ⟨p1, seed, _⟩ ← if n1 = 1 then some ⟨1, firstSeed, 0⟩ else randomPrime hash seedBits n1 firstSeed
    let ⟨p2, seed, _⟩ ← if n2 = 1 then some ⟨1, seed, 0⟩ else randomPrime hash seedBits n2 seed
    let ⟨p0, seed, _⟩ ← randomPrime hash seedBits (ceilDiv l 2 + 1) seed
    if Nat.gcd (p0 * p1) p2 ≠ 1 then none
    else
      let iterations := ceilDiv l hash.bits - 1
      let x := hashesFrom hash seedBits seed iterations
      let seed := seed + iterations + 1
      let x := leastPrime l + x % (2 ^ l - leastPrime l)
      -- y from 1 to p_2 with y p_0 p_1 = 1 modulo p_2, which is 1 when p_2 is.
      let y ← if p2 = 1 then some 1 else inverse (p0 * p1 % p2) p2
      provableCandidates hash seedBits l e iterations p0 p1 p2 y (5 * l) (ceilDiv (2 * y * p0 * p1 + x) (2 * p0 * p1 * p2)) seed 0

/-- The security strength of an RSA key with a modulus of so many bits, for the three lengths of table B.1 (SP 800-57, part 1, as FIPS 186-5, 5.1 and B.3 name it), and the least
one that is above for others. -/
def rsaStrength (nlen : Nat) : Nat := if nlen < 3072 then 112 else if nlen < 7680 then 128 else if nlen < 15360 then 192 else 256

/-- Whether e can be a public exponent: odd, above 2^16 and below 2^256 (FIPS 186-5, A.1.1). -/
def isExponent (e : Nat) : Bool := decide (2 ^ 16 < e) && decide (e < 2 ^ 256) && decide (e % 2 = 1)

/-- Whether the lengths of two auxiliary primes are allowed for a modulus of nlen bits (FIPS 186-5, A.1.1, table A.1): each above the least one, and both together at most so many bits, which are fewer when p is proved, and 3 fewer when
p has to be a certain number modulo 8. -/
def areAuxiliaryLengths (nlen : Nat) (isProved : Bool) (one two : Nat) (hasMod8 : Bool := false) : Bool :=
  let (least, probable, proved) := if nlen < 3072 then (140, 1007, 494) else if nlen < 4096 then (170, 1518, 750) else (200, 2030, 1005)
  let most := if isProved then proved else if hasMod8 then probable - 3 else probable
  2048 ≤ nlen && least < one && least < two && one + two ≤ most

/-- The seed for the methods that prove their primes: a string of twice the key's strength in bits, from the generator, with that length (FIPS 186-5, A.1.2.1). `some none` is FAILURE, for a length that no key has. -/
def seedFor (nlen : Nat) : Draws (Option (Nat × Nat)) :=
  if nlen < 2048 ∨ nlen % 2 = 1 then pure none else return some (2 * rsaStrength nlen, ← Draws.bits (2 * rsaStrength nlen))

/-- Whether two primes for a modulus of nlen bits are far enough apart (FIPS 186-5, A.1.1). -/
def areApart (nlen p q : Nat) : Bool := decide (2 ^ (nlen / 2 - 100) < max p q - min p q)

/-- Steps 7 and 8: seeds one after the other until q is far enough from p. -/
def secondProvable (hash : Hash) (seedBits nlen n1 n2 e p : Nat) : (fuel : Nat) → (seed : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, seed => do
    let ⟨q, _, _, seed⟩ ← provablePrime hash seedBits (nlen / 2) n1 n2 seed e
    if areApart nlen p q then some q else secondProvable hash seedBits nlen n1 n2 e p fuel seed

/-- Two primes for a modulus of nlen bits from a seed, both proved to be primes (FIPS 186-5, A.1.2.2). With lengths for four more primes, p - 1, p + 1, q - 1 and q + 1 have
prime divisors of these lengths, proved to be primes, too (A.1.4). The seed has at least twice as many bits as the strength of the key. Lengths that table A.1 doesn't have give nothing, unless with `anyLengths`. -/
def provablePrimes (hash : Hash) (nlen e seedBits seed : Nat) (lengths : Nat × Nat × Nat × Nat := (1, 1, 1, 1)) (anyLengths : Bool := false) : Option (Nat × Nat) :=
  let (n1, n2, n3, n4) := lengths
  let areAllowed := anyLengths || lengths == (1, 1, 1, 1) || areAuxiliaryLengths nlen true n1 n2 && areAuxiliaryLengths nlen true n3 n4
  if nlen < 2048 ∨ nlen % 2 = 1 ∨ !isExponent e ∨ seedBits < 2 * rsaStrength nlen ∨ !areAllowed then none
  else do
    let ⟨p, _, _, seed⟩ ← provablePrime hash seedBits (nlen / 2) n1 n2 seed e
    -- Two primes that are too near to each other are rarer than anything that a computer meets twice.
    let q ← secondProvable hash seedBits nlen n3 n4 e p 1000 seed
    pure (p, q)

/-! ## Primes of RSA that are probably prime -/

/-- The candidate for a prime from a number of the generator: the next odd number, or the next one that is c modulo 8 (FIPS 186-5, A.1.3, steps 4.3 and 5.3). -/
def candidate (n : Nat) (mod8 : Option Nat) : Nat :=
  match mod8 with
  | some c => n + (c + 8 - n % 8) % 8
  | none => if n % 2 = 0 then n + 1 else n

/-- Steps 4 and 5 for one of the two primes: numbers are drawn until one is probably a prime, `none` after `rounds` that are not too small (FIPS 186-5, A.1.3). -/
def probablePrime (nlen e : Nat) (mod8 : Option Nat) (isPrime : Nat → Draws Bool) (isAllowed : Nat → Bool) : (rounds : Nat) → Draws (Option Nat)
  | 0 => pure none
  | rounds + 1 => do
    let p ← Draws.again do
      let p := candidate (← Draws.bits (nlen / 2)) mod8
      -- p < √2 · 2^(nlen/2 - 1), by their squares.
      pure (if p * p < 2 ^ (nlen - 1) ∨ !isAllowed p then none else some p)
    if Nat.gcd (p - 1) e = 1 then
      if ← isPrime p then return some p
    probablePrime nlen e mod8 isPrime isAllowed rounds

/-- Two primes for a modulus of nlen bits, both probably prime (FIPS 186-5, A.1.3), and each the wanted number modulo 8 where one is given. `some none` stands for FAILURE, and
`none` when the numbers don't suffice. -/
def probablePrimes (nlen e : Nat) (isPrime : Nat → Draws Bool) (mod8 : Option Nat × Option Nat := (none, none)) : Draws (Option (Nat × Nat)) := do
  if nlen < 2048 ∨ nlen % 2 = 1 ∨ !isExponent e then return none
  match ← probablePrime nlen e mod8.1 isPrime (fun _ => true) (5 * nlen) with
  | none => pure none
  | some p =>
    match ← probablePrime nlen e mod8.2 isPrime (areApart nlen p) (10 * nlen) with
    | none => pure none
    | some q => pure (some (p, q))

/-- Steps 5 to 11 of the routine with two divisors: candidates in steps of the least number that keeps all remainders (FIPS 186-5, B.9). `none` in the result says that the
candidate is too large, and that another X has to be drawn. -/
def withDivisorsFrom (nlen e step : Nat) (isPrime : Nat → Draws Bool) : (rounds : Nat) → (y i : Nat) → Draws (Option (Option Nat × Nat))
  | 0, _, _ => pure (some (none, 0))
  | rounds + 1, y, i => do
    if y ≥ 2 ^ (nlen / 2) then return none
    if Nat.gcd (y - 1) e = 1 then
      if ← isPrime y then return some (some y, i)
    if i + 1 ≥ 20 * (nlen / 2) then return some (none, i + 1)
    withDivisorsFrom nlen e step isPrime rounds (y + step) (i + 1)

/-- A number that is probably a prime, with a prime divisor r1 of it less 1 and one r2 of it plus 1, with the number X from which it was made (FIPS 186-5, B.9). `none` stands for
FAILURE. -/
def withDivisors (r1 r2 nlen e : Nat) (mod8 : Option Nat) (isPrime : Nat → Draws Bool) : Draws (Option (Nat × Nat)) :=
  if Nat.gcd (2 * r1) r2 ≠ 1 then pure none
  else match inverse (r2 % (2 * r1)) (2 * r1), inverse (2 * r1 % r2) r2 with
    | some a, some b => Draws.again do
        -- R is 1 modulo 2 r_1 and -1 modulo r_2.
        let r : Int := a * r2 - b * (2 * r1)
        let modulus := 2 * r1 * r2
        let x ← Draws.bitsWith (nlen / 2) fun x => decide (2 ^ (nlen - 1) ≤ x * x)
        let y := x + ((r - x) % modulus).toNat
        let y := match mod8 with
          | some c => ((List.range 4).map fun i => y + i * modulus).find? (· % 8 == c) |>.getD y
          | none => y
        match ← withDivisorsFrom nlen e (if mod8.isSome then 4 * modulus else modulus) isPrime (20 * (nlen / 2)) y 0 with
        | none => pure none
        | some (none, _) => pure (some none)
        | some (some p, _) => pure (some (some (p, x)))
    | _, _ => pure none

/-- Steps 6 and 7: a prime q with its two divisors, drawn again until it's far enough from p, and so are the numbers from which they were made. -/
def secondWithDivisors (nlen e p xp : Nat) (mod8 : Option Nat) (isPrime : Nat → Draws Bool) (divisors : Draws (Option (Nat × Nat))) : Draws (Option Nat) :=
  Draws.again do
    match ← divisors with
    | none => pure (some none)
    | some (q1, q2) =>
      match ← withDivisors q1 q2 nlen e mod8 isPrime with
      | none => pure (some none)
      | some (q, xq) => pure (if areApart nlen p q && areApart nlen xp xq then some (some q) else none)

/-- Steps 6 and 7: q_1 and q_2, proved to be primes from a seed that goes on from p_2's, and q with them; all of it once more, from the seed behind, as long as q, or the number from which it was made, is too near to p's (FIPS 186-5, A.1.5). -/
def secondWithProvedDivisors (hash : Hash) (seedBits n1 n2 nlen e p xp : Nat) (mod8 : Option Nat) (isPrime : Nat → Draws Bool) : (rounds : Nat) → (seed : Nat) → Draws (Option Nat)
  | 0, _ => pure none
  | rounds + 1, seed =>
    match (randomPrime hash seedBits n1 seed).bind fun one => (randomPrime hash seedBits n2 one.seed).map (one, ·) with
    | none => pure none
    | some (one, two) => do
      match ← withDivisors one.prime two.prime nlen e mod8 isPrime with
      | none => pure none
      | some (q, xq) => if areApart nlen p q && areApart nlen xp xq then pure (some q) else secondWithProvedDivisors hash seedBits n1 n2 nlen e p xp mod8 isPrime rounds two.seed

/-- Two primes for a modulus of nlen bits that are probably prime, with prime divisors of p - 1, p + 1, q - 1 and q + 1 of these lengths that are proved, from a seed and from
numbers that are drawn (FIPS 186-5, A.1.5). Lengths that table A.1 doesn't have give nothing, unless with `anyLengths`. -/
def primesWithProvedDivisors (hash : Hash) (nlen e seedBits seed : Nat) (lengths : Nat × Nat × Nat × Nat) (isPrime : Nat → Draws Bool)
    (mod8 : Option Nat × Option Nat := (none, none)) (anyLengths : Bool := false) : Draws (Option (Nat × Nat)) := do
  let (n1, n2, n3, n4) := lengths
  let areAllowed := anyLengths || areAuxiliaryLengths nlen false n1 n2 mod8.1.isSome && areAuxiliaryLengths nlen false n3 n4 mod8.2.isSome
  if nlen < 2048 ∨ nlen % 2 = 1 ∨ !isExponent e ∨ seedBits < 2 * rsaStrength nlen ∨ !areAllowed then return none
  match (randomPrime hash seedBits n1 seed).bind fun one => (randomPrime hash seedBits n2 one.seed).map (one, ·) with
  | none => pure none
  | some (one, two) =>
    match ← withDivisors one.prime two.prime nlen e mod8.1 isPrime with
    | none => pure none
    | some (p, xp) =>
      -- Two primes that are too near to each other are rarer than anything that a computer meets twice.
      return (← secondWithProvedDivisors hash seedBits n3 n4 nlen e p xp mod8.2 isPrime 1000 two.seed).map (p, ·)

/-- The first number from an odd one on that is probably a prime, in steps of 2 (FIPS 186-5, A.1.6, steps 4.2 and 5.2). -/
def nextProbablePrime (isPrime : Nat → Draws Bool) : (fuel : Nat) → (x : Nat) → Draws Nat
  | 0, _ => fun _ => none
  | fuel + 1, x => do if ← isPrime x then pure x else nextProbablePrime isPrime fuel (x + 2)

/-- Two divisors that are probably prime, each the first one from an odd number of its length on that is drawn. The text says "an odd integer X_{p1} of length bitlen_1 bits" (FIPS 186-5, A.1.6): its first bit is 1 here, and with `anyFirstBit`
it may be 0, as in NIST's own examples of 2011. -/
def probableDivisors (isPrime : Nat → Draws Bool) (n1 n2 : Nat) (anyFirstBit : Bool := false) : Draws (Nat × Nat) := do
  let odd := fun bits => Draws.bitsWith bits fun x => (anyFirstBit || decide (2 ^ (bits - 1) ≤ x)) && x % 2 == 1
  let x1 ← odd n1
  let x2 ← odd n2
  pure (← nextProbablePrime isPrime (2 ^ n1) x1, ← nextProbablePrime isPrime (2 ^ n2) x2)

/-- Two primes for a modulus of nlen bits with prime divisors of p - 1, p + 1, q - 1 and q + 1 of these lengths, all probably prime (FIPS 186-5, A.1.6): the first test is for
p and q, the second for the divisors. Lengths that table A.1 doesn't have give nothing, unless with `anyLengths`. -/
def primesWithProbableDivisors (nlen e : Nat) (lengths : Nat × Nat × Nat × Nat) (isPrime isDivisor : Nat → Draws Bool) (mod8 : Option Nat × Option Nat := (none, none))
    (anyFirstBit anyLengths : Bool := false) : Draws (Option (Nat × Nat)) := do
  let (n1, n2, n3, n4) := lengths
  let areAllowed := anyLengths || areAuxiliaryLengths nlen false n1 n2 mod8.1.isSome && areAuxiliaryLengths nlen false n3 n4 mod8.2.isSome
  if nlen < 2048 ∨ nlen % 2 = 1 ∨ !isExponent e ∨ !areAllowed then return none
  let (p1, p2) ← probableDivisors isDivisor n1 n2 anyFirstBit
  match ← withDivisors p1 p2 nlen e mod8.1 isPrime with
  | none => pure none
  | some (p, xp) =>
    return (← secondWithDivisors nlen e p xp mod8.2 isPrime (some <$> probableDivisors isDivisor n3 n4 anyFirstBit)).map (p, ·)

/-- Whether two primes with d are what A.1.1 asks of a key with a modulus of nlen bits: p and q above √2 · 2^(nlen/2 - 1) and below 2^(nlen/2), far enough apart, without a divisor
that p - 1 or q - 1 has in common with e, and d above 2^(nlen/2), below λ(n), and the inverse of e modulo that (FIPS 186-5, A.1.1; SP 800-56B, 6.2.1; see FIPS 186-4, B.3.1). -/
def areForAKey (nlen e d p q : Nat) : Bool :=
  let isInRange := fun p => decide (2 ^ (nlen - 1) ≤ p * p) && decide (p < 2 ^ (nlen / 2))
  let l := Nat.lcm (p - 1) (q - 1)
  isExponent e && isInRange p && isInRange q && areApart nlen p q && Nat.gcd (p - 1) e == 1 && Nat.gcd (q - 1) e == 1
    && decide (2 ^ (nlen / 2) < d) && decide (d < l) && e * d % l == 1

end Crypto.Number
