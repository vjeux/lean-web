import NodeHost.Openssl.Keys

/-!
# The numbers of DSA and Diffie–Hellman

Two primes, one of which divides the other less one, and a generator (FIPS 186-4, A.1.1.2, A.1.1.3, A.2.1 to A.2.4; for the older edition FIPS 186-2, appendices 2.2 and 4), and the secret numbers that belong to them (SP 800-56A, 5.6.1.1.4). Which lengths are taken, where
a seed comes from and what is looked at of numbers that somebody else has made is in [`crypto/ffc/ffc_params_generate.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ffc/ffc_params_generate.c), [`ffc_params_validate.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ffc/ffc_params_validate.c),
[`ffc_key_generate.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ffc/ffc_key_generate.c) and [`ffc_key_validate.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ffc/ffc_key_validate.c) beside it.
-/

namespace NodeHost.Openssl.FfcNumbers

open Node.Cpp
open Crypto.Number (len)
open Numbers (isPrime)

/-- `DH_R_BAD_FFC_PARAMETERS`, `DSA_R_BAD_FFC_PARAMETERS`, `DH_R_NOT_SUITABLE_GENERATOR` -/
def badForDh : Nat := 127
def badForDsa : Nat := 114
def notGenerator : Nat := 120

/-- How a look at numbers ends: they are wrong, or only their generator is. -/
inductive Verdict where
  | right | wrong | wrongGenerator
deriving BEq

/-! ## Making -/


/-- The digest for numbers with an order of so many bits, when somebody has named none (`default_mdname`). -/
def digestFor (own : FfcDomain) (context : Option Nat) (orderBits : Nat) : M (Option (Nat × Crypto.Hash)) := do
  let name := own.digest <|> ([(160, "SHA1"), (224, "SHA-224"), (256, "SHA-256")] : List (Nat × String)).lookup orderBits
  let some name := name | return none
  let some digest ← fetch .digest name own.properties context | return none
  let some hash := (← Digests.functionAt digest).hash? | return none
  return some (digest, hash)

/-- The seed and a number behind it, in as many bytes (`buf` of `generate_p`). -/
def after (seed : ByteArray) (n : Nat) : ByteArray := Crypto.ofNatBE seed.size ((Crypto.toNatBE seed + n) % 2 ^ (8 * seed.size))

/-- The first prime p with q in p - 1 that the numbers behind a seed give, and how many didn't (FIPS 186-4, A.1.1.2, steps 11 and 12). -/
def primeAfter (hash : Crypto.Hash) (seed : ByteArray) (start blocks most bits q : Nat) : M (Option (Nat × Nat)) := do
  let highest := 2 ^ (bits - 1)
  for i in [0:most + 1] do
    let w := (List.range (blocks + 1)).foldl (init := 0) fun sum j => sum + Crypto.toNatBE (hash.digest (after seed (start + i * (blocks + 1) + j + 1))) * 2 ^ (8 * hash.outputSize * j)
    let x := w % highest + highest
    let p := x + 1 - x % (2 * q)
    if p ≥ highest then if ← isPrime p then return some (p, i)
  return none

/-- The order that a seed gives: FIPS 186-4 takes the end of its digest, FIPS 186-2 that of the seed and of the number behind it. -/
def orderAfter (hash : Crypto.Hash) (isOlder : Bool) (seed : ByteArray) (size : Nat) : Nat :=
  let own := Crypto.toNatBE (hash.digest seed)
  let own := if isOlder then own ^^^ Crypto.toNatBE (hash.digest (after seed 1)) else own
  -- The older way takes the front of two digests that are longer.
  let own := if isOlder then own / 2 ^ (8 * (hash.outputSize - size)) else if hash.outputSize < size then own * 2 ^ (8 * (size - hash.outputSize)) else own % 2 ^ (8 * size)
  own ||| 2 ^ (8 * size - 1) ||| 1

/-- The generator of an index (FIPS 186-4, A.2.3). -/
def generatorAt (hash : Crypto.Hash) (seed : ByteArray) (index : Int) (p e : Nat) : Option Nat := go 65535 1
where
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, count =>
      let g := Nat.powMod (Crypto.toNatBE (hash.digest (seed ++ "ggen".toUTF8 ++ Crypto.ofNatBE 1 ((index % 256).toNat) ++ Crypto.ofNatBE 2 count))) e p
      if g > 1 then some g else go fuel (count + 1)

/-- A generator and the number whose power it is (FIPS 186-4, A.2.1). -/
def generatorOf (p e : Nat) : Option (Nat × Nat) := go 1000000 2
where
  go : Nat → Nat → Option (Nat × Nat)
    | 0, _ => none
    | fuel + 1, h =>
      let g := Nat.powMod h e p
      if g > 1 then some (g, h) else if h + 1 ≥ p - 1 then none else go fuel (h + 1)

/-- Whether lengths are ones that somebody takes (`ffc_validate_LN`). -/
def areLengths (isDh : Bool) (bits orderBits : Nat) : M Bool := do
  if isDh then
    if (bits, orderBits) ∈ [(1024, 160), (2048, 224), (2048, 256)] then return true
    raise Keys.ofDh badForDh
    return false
  if orderBits > 512 then
    raise Keys.ofDsa badForDsa s!"N is {orderBits}, but the maximum supported N is 512"
    return false
  if (bits ≥ 3072 && orderBits ≥ 256) || (bits ≥ 2048 && orderBits ≥ 224) || (bits ≥ 1024 && orderBits ≥ 160) then return true
  raise Keys.ofDsa badForDsa
  return false

def isGenerator (p q g : Nat) : Bool := 1 < g && g < p && Nat.powMod g q p = 1

/-- New numbers: `ossl_ffc_params_FIPS186_4_generate`, and `ossl_ffc_params_FIPS186_2_generate` for the older way. A seed that is there is the one that is taken, and primes that are there stay. -/
def make (own : FfcDomain) (context : Option Nat) (isDh isOlder : Bool) (bits orderBits : Nat) : M (Option FfcDomain) := do
  let orderBits := if orderBits = 0 && own.digest.isNone then (if bits ≥ 2048 then 256 else 160) else orderBits
  let some (_, hash) ← digestFor own context orderBits | return none
  let orderBits := if orderBits = 0 then 8 * hash.outputSize else orderBits
  let size := orderBits / 8
  if isOlder then if bits < 512 || size ∉ [20, 28, 32] || hash.outputSize < size then return none
  if !isOlder then if bits ≤ orderBits || !(← areLengths isDh bits orderBits) then return none
  let bits := if isOlder then (bits + 63) / 64 * 64 else bits
  let given ← match own.seed with
    | none => pure none
    | some seed =>
      if seed.size < size then return none
      pure (some (if isOlder then seed.extract 0 size else seed))
  let finish (p q : Nat) (seed : Option ByteArray) (counter : Int) : M (Option FfcDomain) := do
    let e := (p - 1) / q
    let found := if !isOlder && seed.isSome && own.index ≠ -1 then (generatorAt hash (seed.getD .empty) own.index p e).map (·, 0) else generatorOf p e
    let some (g, h) := found | return none
    return some { own with p := some p, q := some q, g := some g, seed, counter, h }
  match own.p, own.q with
  | some p, some q =>
    if isOlder && given.isNone then undefined "a generator by FIPS 186-2 for primes without a seed, for which OpenSSL keeps whatever stood in its memory"
    return ← finish p q given 0
  | none, none => pure ()
  | _, _ => return none
  let (blocks, start) := if isOlder then ((bits - 1) / 160, 1) else ((bits - 1) / (8 * hash.outputSize), 0)
  let mut given := given
  for _ in [0:1000000] do
    let isGiven := given.isSome
    let seed ← match given with
      | some own => pure own
      | none => Modes.randomOf (if isOlder then size else hash.outputSize)
    -- The older way goes on with other seeds when the given one gives no prime.
    given := none
    let q := orderAfter hash isOlder seed size
    if ← isPrime q then
      if let some (p, counter) ← primeAfter hash seed start blocks (4 * bits - 1) bits q then return ← finish p q (some seed) counter
    if isGiven && !isOlder then return none
  Node.Cpp.limit "seeds that give no primes"

/-! ## Looking at numbers -/

/-- `ossl_ffc_params_FIPS186_4_validate` and `ossl_ffc_params_FIPS186_2_validate`: whether the seed and the counter give these primes, and whether the generator has their order. -/
def look (own : FfcDomain) (context : Option Nat) (isDh isOlder checksPrimes checksGenerator : Bool) : M Verdict := do
  let (some p, some q) := (own.p, own.q) | return .wrong
  let (bits, orderBits) := (len p, len q)
  let some (_, hash) ← digestFor own context orderBits | return .wrong
  let size := orderBits / 8
  if isOlder then if bits < 512 || size ∉ [20, 28, 32] then return .wrong
  if !isOlder then if bits ≤ orderBits || !(← areLengths isDh bits orderBits) then return .wrong
  if checksPrimes && (own.seed.isNone || own.counter < 0) then return .wrong
  if checksGenerator && own.g.isNone then return .wrong
  if checksPrimes then
    let seed := own.seed.getD .empty
    if seed.size < size then return .wrong
    let seed := if isOlder then seed.extract 0 size else seed
    let wide := if isOlder then (bits + 63) / 64 * 64 else bits
    if own.counter > 4 * wide - 1 then return .wrong
    let most := own.counter.toNat
    let (blocks, start) := if isOlder then ((wide - 1) / 160, 1) else ((wide - 1) / (8 * hash.outputSize), 0)
    let found := orderAfter hash isOlder seed size
    -- By FIPS 186-2 the library then looks for primes from seeds of its own, which are never these two.
    if !(← isPrime found) then return .wrong
    if found ≠ q && !isOlder then return .wrong
    let some (again, counter) ← primeAfter hash seed start blocks most wide found | return .wrong
    if counter ≠ most || again ≠ p then return .wrong
    if !checksGenerator then return .right
  if checksGenerator then
    if !isGenerator p q (own.g.getD 0) then return .wrongGenerator
    if !isOlder && own.index ≠ -1 then
      if let some seed := own.seed then if generatorAt hash seed own.index p ((p - 1) / q) ≠ own.g then return .wrong
  return .right

/-- `ossl_ffc_params_simple_validate`: only the lengths and the generator. -/
def lookQuickly (own : FfcDomain) (context : Option Nat) (isDh : Bool) : M Bool := do
  let verdict ← look { own with index := -1 } context isDh own.isOlder false true
  if verdict == .wrongGenerator then raise Keys.ofDh notGenerator
  return verdict == .right

/-- `ossl_ffc_params_full_validate`: with a seed everything that the numbers want to be looked at, and without one whether both are primes too. -/
def lookWell (own : FfcDomain) (context : Option Nat) (isDh : Bool) : M Bool := do
  if own.seed.isSome then return (← look own context isDh own.isOlder own.checksPrimes own.checksGenerator) == .right
  if !(← lookQuickly own context isDh) then return false
  if !(← isPrime (own.q.getD 0)) then
    raise Keys.ofDsa 113  -- `DSA_R_Q_NOT_PRIME`
    return false
  if !(← isPrime (own.p.getD 0)) then
    raise Keys.ofDsa 115  -- `DSA_R_P_NOT_PRIME`
    return false
  return true

/-! ## Secret numbers -/

/-- A secret number of so many bits below an order, for a strength (`ossl_ffc_generate_private_key`; SP 800-56A, 5.6.1.1.4). -/
def secretBelow (q keyLength bits strength : Nat) : M (Option Nat) := do
  if strength = 0 then return none
  let bits := if bits = 0 then (if keyLength ≠ 0 then keyLength else 2 * strength) else bits
  if bits < 2 * strength || bits > len q then return none
  let bound := min q (2 ^ bits)
  for _ in [0:100000] do
    let some n ← Numbers.randomBelow (2 ^ bits) | return none
    if n + 1 < bound then return some (n + 1)
  Node.Cpp.limit "random numbers that are too large"

end NodeHost.Openssl.FfcNumbers
