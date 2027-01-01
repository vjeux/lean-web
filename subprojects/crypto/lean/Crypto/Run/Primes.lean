import Crypto.Dsa.Parameters
import Crypto.Number.Secrets
import Crypto.Run.AllCurves

/-!
# Primes, asked by a request

Whether a number is one, and how keys and DSA's parameters are made from seeds and from the numbers of a generator (`draws`). A file says what came out and not which bases a test had: with `bases` a request has those of every test, as if the
generator had given them each time.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Number

/-- The numbers of a list, each from hexadecimal digits in pairs; none where it is not there. -/
def numbers (r : Json) (name : String) : Except String (List Nat) :=
  match (r.field? name).bind Json.arr? with
  | some all => all.mapM fun own => match own.hex? with
    | some bytes => .ok (toNatBE bytes)
    | none => .error s!"`{name}` has something that is no number"
  | none => .ok []

/-- The test of a request: by the generator's numbers with `rounds`, and `lucas` behind it; or with `bases`. -/
def testOf (r : Json) (rounds : String := "rounds") : Except String (Nat → Draws Bool) := do
  let (withLucas, bases) := (flag r "lucas", ← numbers r "bases")
  let test := if bases.isEmpty then Test.run ⟨(nat? r rounds).getD 0, withLucas⟩ else withBases bases withLucas
  -- Trial division changes no answer, but which numbers of the generator are used.
  return match nat? r "trial division" with
    | some limit => behindDivision (primesUpTo limit) test
    | none => test
where
  withBases (bases : List Nat) (withLucas : Bool) (w : Nat) : Draws Bool :=
    let (a, m) := split (w - 1)
    pure (!(bases.any fun b => 1 < b % w && b % w < w - 1 && isWitness w a m (b % w)) && (!withLucas || lucas w))

/-- Whether a number is probably a prime: 0, 1, even ones but 2, and with `signed`, where the value is in two's complement, those less than 0 are told without a test. -/
def primeCheck (r : Json) : Answer := do
  let w ← number r "value"
  if flag r "signed" ∧ ((← bytes r "value")[0]?.getD 0) ≥ 0x80 then return .obj [("prime", .bool false)]
  if w < 2 ∨ w % 2 = 0 then return .obj [("prime", .bool (w = 2))]
  if w < 2 ^ 20 then return .obj [("prime", .bool (isPrimeByDivision w))]
  match (← testOf r) w (← numbers r "draws") with
  | some (isPrime, _) => return .obj [("prime", .bool isPrime)]
  | none => return failed "no more numbers of the generator"

/-- What the longer test says (FIPS 186-5, B.3.2). -/
def primeVerdict (r : Json) : Answer := do
  match millerRabinEnhanced (← number r "value") (← nat r "rounds") (← numbers r "draws") with
  | some (.probablyPrime, _) => return .obj [("verdict", .str "probably prime")]
  | some (.withFactor g, _) => return .obj [("verdict", .str "composite"), ("factor", ofNumber g)]
  | some (.notAPower, _) => return .obj [("verdict", .str "composite"), ("power of a prime", .bool false)]
  | none => return failed "no more numbers of the generator"

/-- How many rounds the longer and the shorter test need: from a table of a text, or by the formula for a number of `bits` and an error of 2^-`target` (FIPS 186-5, B.3 and C.1; FIPS 186-4, C.3 and F). -/
def primeRounds (r : Json) : Answer := do
  let bits ← nat r "bits"
  match (r.field? "table").bind Json.str? with
  | none =>
    let e ← nat r "target"
    return .obj ([("for any number", .num (roundsForAny e))] ++ match roundsFor bits e with | some t => [("rounds", .num t)] | none => [])
  | some "DSA" => match dsaRounds bits (← nat r "order bits") with
    | some (alone, p, q) => return .obj [("alone", .num alone), ("p", .num p), ("q", .num q)]
    | none => return failed "not in the table"
  | some name =>
    let table ← match name with
      | "RSA" => pure rsaRounds
      | "RSA of 2013" => pure rsaRoundsOf2013
      | other => throw s!"no table `{other}`"
    match table bits (flag r "strong") with
    | some (divisors, primes) => return .obj [("divisors", .num divisors), ("primes", .num primes)]
    | none => return failed "not in the table"

def lengthsOf (r : Json) : Except String (Nat × Nat × Nat × Nat) := do
  match ((r.field? "lengths").bind Json.arr?).getD [] |>.filterMap Json.nat? with
  | [a, b, c, d] => return (a, b, c, d)
  | [] => return (1, 1, 1, 1)
  | _ => throw "not four lengths"

/-- The primes of an RSA key by one of the five methods of FIPS 186-5, A.1. -/
def rsaPrimes (r : Json) : Answer := do
  let (nlen, e, lengths) := (← nat r "bits", ← number r "e", ← lengthsOf r)
  let mod8 := (nat? r "p mod 8", nat? r "q mod 8")
  let (draws, method, anyLengths) := (← numbers r "draws", ← string r "method", flag r "any lengths")
  let seeded : Except String (Hash × Nat × Nat) := do
    let seed ← bytes r "seed"
    return ((← hash r).1, 8 * seed.size, toNatBE seed)
  let (isPrime, isDivisor) := (← testOf r, ← testOf r "rounds of divisors")
  let found : Option (Nat × Nat) ← match method with
    | "provable" | "provable with provable divisors" => do
      let (h, seedBits, seed) ← seeded
      pure (provablePrimes h nlen e seedBits seed lengths anyLengths)
    | "probable" => pure ((probablePrimes nlen e isPrime mod8 draws).bind (·.1))
    | "probable with provable divisors" => do
      let (h, seedBits, seed) ← seeded
      pure ((primesWithProvedDivisors h nlen e seedBits seed lengths isPrime mod8 anyLengths draws).bind (·.1))
    | "probable with probable divisors" => pure ((primesWithProbableDivisors nlen e lengths isPrime isDivisor mod8 (flag r "any first bit") anyLengths draws).bind (·.1))
    | other => throw s!"no method `{other}`"
  match found with
  | some (p, q) => return .obj [("p", ofNumber p), ("q", ofNumber q)]
  | none => return failed "FAILURE"

/-- Whether p and q with d can be a key of this length (FIPS 186-5, A.1.1). -/
def rsaPrimesCheck (r : Json) : Answer := return .obj [("valid", .bool (areForAKey (← nat r "bits") (← number r "e") (← number r "d") (← number r "p") (← number r "q")))]

def seedOf (r : Json) (name : String := "seed") : Except String Dsa.Seed := do
  let seed ← bytes r name
  return ⟨toNatBE seed, 8 * seed.size⟩

/-- DSA's p and q from a seed, by the method that a request names (FIPS 186-4, A.1). -/
def dsaPrimes (r : Json) : Answer := do
  let (h, l, n, isPrime) := ((← hash r).1, ← nat r "l", ← nat r "n", ← testOf r)
  match ← string r "method" with
  | "agreement" =>
    match Dsa.agreementPrimes l n (← seedOf r).length isPrime isPrime ((← seedOf r).value :: (← numbers r "draws")) with
    | some (some own, _) =>
      let generator := (Dsa.agreementGenerator own.p own.q).map fun (j, g) => [("j", ofNumber j), ("g", ofNumber g)]
      return .obj ([("p", ofNumber own.p), ("q", ofNumber own.q), ("counter", .num own.counter), ("seed", ofNumber own.seed.value)] ++ generator.getD [])
    | _ => return failed "failure"
  | "probable" =>
    match Dsa.probablePrimes h l n (← seedOf r).length isPrime isPrime ((← seedOf r).value :: (← numbers r "draws")) with
    | some (some own, _) => return .obj [("p", ofNumber own.p), ("q", ofNumber own.q), ("counter", .num own.counter)]
    | _ => return failed "INVALID"
  | "provable" =>
    match Dsa.provablePrimes h l n (← seedOf r).length (← seedOf r).value with
    | some own =>
      return .obj [("p", ofNumber own.p), ("q", ofNumber own.q), ("p seed", ofNumber own.pSeed), ("q seed", ofNumber own.qSeed), ("p counter", .num own.pCounter), ("q counter", .num own.qCounter)]
    | none => return failed "FAILURE"
  | other => throw s!"no method `{other}`"

/-- Whether p and q came from a seed and a counter (FIPS 186-4, A.1.1.1, A.1.1.3 and A.1.2.2). -/
def dsaPrimesCheck (r : Json) : Answer := do
  let (h, p, q, isPrime, draws) := ((← hash r).1, ← number r "p", ← number r "q", ← testOf r, ← numbers r "draws")
  let method ← string r "method"
  if method = "provable" then
    let own : Dsa.Provable := ⟨p, q, ← number r "seed", ← number r "p seed", ← number r "q seed", ← nat r "p counter", ← nat r "q counter"⟩
    return .obj [("valid", .bool (Dsa.areProvablePrimes h (← seedOf r).length own))]
  let own : Dsa.Probable := ⟨p, q, ← seedOf r, ← nat r "counter"⟩
  let isRight ← match method with
    | "probable" => pure (Dsa.areProbablePrimes h own isPrime isPrime)
    | "old" => pure (Dsa.arePrimesOfOldEditions own isPrime isPrime)
    | "agreement" => pure (Dsa.areAgreementPrimes own isPrime isPrime)
    | other => throw s!"no method `{other}`"
  match isRight draws with
  | some (valid, _) => return .obj [("valid", .bool valid)]
  | none => return failed "no more numbers of the generator"

/-- g by either method, or with a `g` whether it can be one (FIPS 186-4, A.2). -/
def dsaGenerator (r : Json) : Answer := do
  let (p, q) := (← number r "p", ← number r "q")
  if (r.field? "index").isSome then
    let (h, seed, index) := ((← hash r).1, ← bytes r "seed", ← nat r "index")
    if (r.field? "g").isSome then return .obj [("valid", .bool (Dsa.isGeneratorFrom h p q seed index (← number r "g")))]
    match Dsa.generator h p q seed index with
    | some g => return .obj [("g", ofNumber g)]
    | none => return failed "INVALID"
  if (r.field? "g").isSome then return .obj [("valid", .bool (Dsa.isGenerator p q (← number r "g")))]
  match Dsa.generatorFrom p q (← number r "h") with
  | some g => return .obj [("g", ofNumber g)]
  | none => return failed "another h"

/-- A private key or a secret number from a generator's bits, by either method (FIPS 186-5, A.4). -/
def secretNumber (r : Json) : Answer := do
  let (n, draws) := (← number r "n", ← numbers r "draws")
  let found ← match ← string r "method" with
    | "extra bits" => pure ((byExtraBits n ((nat? r "length").getD (len n + 64)) ((nat? r "threshold").getD 64) draws).bind (·.1))
    | "testing" => pure ((byTesting n draws).map (·.1))
    | "whole rounds" => pure ((byWholeRounds n ((nat? r "length").getD (len n)) draws).map (·.1))
    | other => throw s!"no method `{other}`"
  match found with
  | some k => return .obj [("k", ofNumber k)]
  | none => return failed "INVALID"

def ofPrimes : List (String × (Json → Answer)) := [
  ("prime check", primeCheck), ("prime verdict", primeVerdict), ("prime rounds", primeRounds), ("rsa primes", rsaPrimes), ("rsa primes check", rsaPrimesCheck), ("dsa primes", dsaPrimes), ("dsa primes check", dsaPrimesCheck),
  ("dsa generator", dsaGenerator), ("secret number", secretNumber)]

end Crypto.Run
