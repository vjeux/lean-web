import Crypto.Curve.Gen.Groups
import Crypto.Number.Primality
import NodeHost.Openssl.Bio
import NodeHost.Openssl.Modes

/-!
# OpenSSL's numbers of any size

`BN_new(3)`, `BN_copy(3)`, `BN_num_bytes(3)`, `BN_bn2bin(3)`, `BN_add(3)`, `BN_add_word(3)`, `BN_cmp(3)`, `BN_zero(3)`, `BN_set_bit(3)`, `BN_rand(3)`, `BN_generate_prime(3)` and `BN_CTX_new(3)`, and the parameters of `OSSL_PARAM_BLD(3)`
that are made of them. A number is a size and a sign here. What the pages leave open is from [`crypto/bn/`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn): which error there is, what a null pointer gives, and that zero can have a sign.
`NodeHost.Calls.NumbersTest` holds it to the release.
-/

namespace NodeHost.Openssl.Numbers

open Node.Cpp (M Ptr load store missing undefined)
open Crypto.Number (len)
open NodeProgram.Gen (at_ossl_param_st_key at_ossl_param_st_data_type at_ossl_param_st_data at_ossl_param_st_data_size size_of_ossl_param_st)

/-- The part of the library that raises these errors, `ERR_LIB_BN`, and its reasons, `BN_R_…` of `openssl/bnerr.h`. -/
def ofNumbers : Nat := 3
def evenModulus : Nat := 102
def divisionByZero : Nat := 103
def tooMany : Nat := 113
def tooLong : Nat := 114
def invalidRange : Nat := 115
def tooFewBits : Nat := 118
def invalidShift : Nat := 119

/-! ## Objects -/

/-- `BN_value_one(3)`, which nobody gives back. -/
def one : Ptr := constant valueOne 0

def at_ (p : Ptr) : M BigNumber := do
  if p == one then return { magnitude := 1 }
  match ← itemAt p with
  | .number own => return own
  | _ => undefined "a number that is none"
def BigNumber.value (own : BigNumber) : Int := if own.isNegative then -(own.magnitude : Int) else own.magnitude
def valueAt (p : Ptr) : M Int := return BigNumber.value (← at_ p)

/-- How many words of 64 bits a number has. -/
def wordsOf (n : Nat) : Nat := (len n + 63) / 64

/-- `BN_new(3)`, `BN_secure_new(3)` -/
def new : M Ptr := newItem (.number {})
def newSecret : M Ptr := newItem (.number { isSecret := true })
/-- `BN_free(3)`, `BN_clear_free(3)` -/
def free (p : Ptr) : M Unit := do
  if p == .null || p == one then return
  let own ← at_ p
  if own.place != .null then secureClearFree own.place (UInt64.ofNat (8 * own.room))
  freeItem p

/-- A number in the place of another one, for which there has to be room (`bn_expand2` in [`bn_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_lib.c)): a secret one has its words in the heap for secrets, if there is one. -/
def put (p : Ptr) (magnitude : Nat) (isNegative : Bool) : M Bool := do
  if p == one then undefined "a constant that somebody changes"
  let own ← at_ p
  let words := wordsOf magnitude
  let own ← if words ≤ own.room then pure own else do
    if words > 2 ^ 23 - 1 then
      raise ofNumbers tooLong
      return false
    if !own.isSecret || (← secureHeap).isNone then pure { own with room := words } else do
      let place ← newSecure (UInt64.ofNat (8 * words))
      if place == .null then return false
      if own.place != .null then secureClearFree own.place (UInt64.ofNat (8 * own.room))
      pure { own with room := words, place }
  setItem p (.number { own with magnitude, isNegative })
  return true
def putValue (p : Ptr) (value : Int) : M Bool := put p value.natAbs (value < 0)
def ofBool (isRight : Bool) : Int32 := if isRight then 1 else 0

/-- `BN_copy(3)` -/
def copy (to_ from_ : Ptr) : M Ptr := do
  if to_ == from_ then return to_
  let own ← at_ from_
  return if ← put to_ own.magnitude own.isNegative then to_ else .null
/-- `BN_dup(3)`: of a secret one a secret one. -/
def dup (from_ : Ptr) : M Ptr := do
  if from_ == .null then return .null
  let to_ ← if (← at_ from_).isSecret then newSecret else new
  if (← copy to_ from_) != .null then return to_
  free to_
  return .null

/-! ## What a number is -/

/-- `BN_num_bits(3)` -/
def bits (p : Ptr) : M Int32 := return Int32.ofNat (len (← at_ p).magnitude)
/-- `BN_cmp(3)`, which the page has for two numbers only: nothing comes behind any number. -/
def compare (a b : Ptr) : M Int32 := do
  if a == .null || b == .null then return if a != .null then -1 else if b != .null then 1 else 0
  let (a, b) := (← at_ a, ← at_ b)
  if a.isNegative != b.isNegative then return if a.isNegative then -1 else 1
  let (a, b) := (BigNumber.value a, BigNumber.value b)
  return if a < b then -1 else if a = b then 0 else 1
/-- `BN_ucmp(3)`: of two with different numbers of words by how many, where the page has -1 and 1. Here nothing comes in front of any number. -/
def compareSizes (a b : Ptr) : M Int32 := do
  if a == .null || b == .null then return (if b == .null then 1 else 0) - (if a == .null then 1 else 0)
  let (a, b) := ((← at_ a).magnitude, (← at_ b).magnitude)
  let words := (wordsOf a : Int) - wordsOf b
  return if words ≠ 0 then Int32.ofInt words else if a < b then -1 else if a = b then 0 else 1
def isZero (p : Ptr) : M Int32 := return ofBool ((← at_ p).magnitude = 0)
def isOne (p : Ptr) : M Int32 := return ofBool (BigNumber.value (← at_ p) = 1)
def isOdd (p : Ptr) : M Int32 := return ofBool ((← at_ p).magnitude % 2 = 1)
def isNegative (p : Ptr) : M Int32 := return ofBool (← at_ p).isNegative
/-- `BN_get_word(3)`: without the sign. -/
def word (p : Ptr) : M UInt64 := do
  let n := (← at_ p).magnitude
  return if n < 2 ^ 64 then UInt64.ofNat n else 0xFFFFFFFFFFFFFFFF
/-- `BN_set_word(3)` -/
def setWord (p : Ptr) (n : UInt64) : M Int32 := ofBool <$> put p n.toNat false

/-! ## Bytes and digits -/

/-- `BN_bin2bn(3)`, and `BN_native2bn(3)` with the least byte first. When all bytes are 0, a number that was there keeps its sign. -/
def ofBytes (isLeastFirst : Bool) (from_ : Ptr) (n : Int32) (to_ : Ptr) : M Ptr := do
  if n < 0 then return .null
  let bytes ← readBytes from_ n.toNatClampNeg
  let magnitude := if isLeastFirst then Crypto.toNatLE bytes else Crypto.toNatBE bytes
  let own ← if to_ == .null then new else pure to_
  if ← put own magnitude (magnitude = 0 && !bytes.isEmpty && (← at_ own).isNegative) then return own
  if to_ == .null then free own
  return .null
/-- `BN_bn2binpad(3)` -/
def toBytes (p to_ : Ptr) (n : Int32) : M Int32 := do
  let own := (← at_ p).magnitude
  if n < 0 || (len own + 7) / 8 > n.toNatClampNeg then return -1
  putBytes to_ (Crypto.ofNatBE n.toNatClampNeg own)
  return n
/-- `BN_bn2hex(3)`: two digits for each byte, and for zero one without a sign ([`bn_conv.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_conv.c)). -/
def digits (p : Ptr) : M Ptr := do
  let own ← at_ p
  let text := if own.magnitude = 0 then "0" else (if own.isNegative then "-" else "") ++ hexadecimal own.magnitude (2 * ((len own.magnitude + 7) / 8)) true
  let to_ ← newMemory (UInt64.ofNat (text.length + 1))
  if to_ != .null then C.putText to_ text
  return to_
/-- `BN_print(3)`: no zeros in front ([`bn_print.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_print.c)). -/
def print (asked : Asked) (bio p : Ptr) : M Int32 := do
  let own ← at_ p
  let text := (if own.isNegative then "-" else "") ++ hexadecimal own.magnitude 0 true
  let place ← C.newText text
  let n ← Bio.write asked bio place (Int32.ofNat text.length)
  Node.Cpp.free place
  return ofBool (n.toInt = text.length)

/-! ## Arithmetic -/

/-- `BN_add_word(3)`, `BN_sub_word(3)` ([`bn_word.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_word.c)): with 0 nothing changes. -/
def addWord (p : Ptr) (n : UInt64) : M Int32 := do if n == 0 then return 1 else return ofBool (← putValue p ((← valueAt p) + n.toNat))
def subWord (p : Ptr) (n : UInt64) : M Int32 := do if n == 0 then return 1 else return ofBool (← putValue p ((← valueAt p) - n.toNat))
/-- `BN_sub(3)` -/
def sub (to_ a b : Ptr) : M Int32 := do return ofBool (← putValue to_ ((← valueAt a) - (← valueAt b)))
/-- `BN_mul(3)` -/
def mul (to_ a b _context : Ptr) : M Int32 := do return ofBool (← putValue to_ ((← valueAt a) * (← valueAt b)))
/-- `BN_div(3)`: both are rounded towards zero. -/
def div (quotient rest a b _context : Ptr) : M Int32 := do
  let (a, b) := (← valueAt a, ← valueAt b)
  if b = 0 then
    raise ofNumbers divisionByZero
    return 0
  let isRight ← if quotient == .null then pure true else putValue quotient (a.tdiv b)
  let isRest ← if rest == .null then pure true else putValue rest (a.tmod b)
  return ofBool (isRight && isRest)
/-- `BN_lshift(3)`, `BN_rshift1(3)` ([`bn_shift.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_shift.c)) -/
def shiftLeft (to_ a : Ptr) (n : Int32) : M Int32 := do
  if n < 0 then
    raise ofNumbers invalidShift
    return 0
  return ofBool (← putValue to_ ((← valueAt a) * 2 ^ n.toNatClampNeg))
def halve (to_ a : Ptr) : M Int32 := do return ofBool (← putValue to_ ((← valueAt a).tdiv 2))

/-- a^p mod m: the signs of p and m don't count, and the rest isn't below zero ([`bn_exp.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_exp.c)). -/
def power (a p m : Int) : Nat := if m.natAbs = 1 then 0 else Nat.powMod (a % m.natAbs).toNat p.natAbs m.natAbs
/-- `BN_mod_exp(3)`: modulo 0 there is only the power 0. -/
def powerModulo (to_ a p m _context : Ptr) : M Int32 := do
  let (a, p, m) := (← valueAt a, ← valueAt p, ← valueAt m)
  if m = 0 && p ≠ 0 then return 0
  return ofBool (← put to_ (if m = 0 then 1 else power a p m) false)
/-- `BN_mod_exp_mont_consttime(3)`: only for an odd modulus. -/
def powerModuloOdd (to_ a p m _context _mont : Ptr) : M Int32 := do
  let (a, p, m) := (← valueAt a, ← valueAt p, ← valueAt m)
  if m % 2 = 0 then
    raise ofNumbers evenModulus
    return 0
  return ofBool (← put to_ (power a p m) false)

/-- `BN_CTX_new(3)`: a place for what functions need on their way, of which nothing shows. -/
def newWorkspace : M Ptr := newItem .workspace

/-! ## Random numbers: [`bn_rand.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_rand.c) -/

/-- A random number of so many bits, whose highest one (`top` is 0) or two (above 0) are 1 when somebody asks for that, and the lowest one too. -/
def random (bits top : Int32) (isOdd : Bool) : M (Option Nat) := do
  if bits < 0 || (bits == 0 && (top != -1 || isOdd)) || (bits == 1 && top > 0) then
    raise ofNumbers tooFewBits
    return none
  let n := bits.toNatClampNeg
  if n = 0 then return some 0
  let own := Crypto.toNatBE (← Modes.randomOf ((n + 7) / 8)) % 2 ^ n
  let own := if top < 0 then own else if top == 0 then own ||| 2 ^ (n - 1) else own ||| 3 * 2 ^ (n - 2)
  return some (if isOdd then own ||| 1 else own)
/-- `BN_priv_rand(3)` -/
def putRandom (to_ : Ptr) (bits top bottom : Int32) : M Int32 := do
  let some n ← random bits top (bottom != 0) | return 0
  return ofBool (← put to_ n false)

/-- A random number below another one. When its first digits are 100, one of one bit more is drawn and reduced, for three times the other one has as many. -/
def randomBelow (range : Nat) : M (Option Nat) := do
  let n := len range
  if n = 1 then return some 0
  let isShort := !range.testBit (n - 2) && !(3 ≤ n && range.testBit (n - 3))
  for _ in List.range 99 do
    let some own ← random (Int32.ofNat (if isShort then n + 1 else n)) (-1) false | return none
    let own := if isShort && own ≥ range then (if own - range ≥ range then own - 2 * range else own - range) else own
    if own < range then return some own
  raise ofNumbers tooMany
  return none
/-- `BN_priv_rand_range(3)` -/
def putRandomBelow (to_ range : Ptr) : M Int32 := do
  if to_ == .null then
    raise ofNumbers (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
    return 0
  let range ← valueAt range
  if range ≤ 0 then
    raise ofNumbers invalidRange
    return 0
  let some n ← randomBelow range.toNat | return 0
  return ofBool (← put to_ n false)

/-! ## Primes: [`bn_prime.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_prime.c) -/

/-- `BN_GENCB_new(3)`, `BN_GENCB_set(3)`, `BN_GENCB_get_arg(3)` -/
def newReport : M Ptr := newItem (.report none)
def setReport (report f data : Ptr) : M Unit := setItem report (.report (some (f, data)))
def reportAt (report : Ptr) : M (Ptr × Ptr) := do match ← itemAt report with
  | .report (some own) => return own
  | _ => undefined "a report to nobody"
def dataOf (report : Ptr) : M Ptr := return (← reportAt report).2

/-- `BN_GENCB_call(3)`: whether to go on. Without anybody to ask it does. -/
def goesOn (asked : Asked) (report : Ptr) (a b : Int32) : M Bool := do
  if report == .null then return true
  return (← asked.progress (← reportAt report).1 a b report) != 0
/-- Who hears of each step, and says whether it goes on; and when nobody does. -/
abbrev Goes := Int32 → Int32 → M Bool
def always : Goes := fun _ _ => return true

/-- The primes by which a number is divided first, in their order: 2,048 of them. -/
def smallPrimes : Array Nat :=
  let limit := 17864
  let divided := (List.range 134).foldl (init := Array.replicate limit false) fun divided d => if d < 2 || divided[d]! then divided else Crypto.Number.markFrom d limit (d * d) divided
  ((List.range limit).filter fun n => 2 ≤ n && !divided[n]!).toArray
#guard smallPrimes.size = 2048
/-- How many of them, by the bits of a number. -/
def divisionsFor (bits : Nat) : Nat := if bits ≤ 512 then 64 else if bits ≤ 1024 then 128 else if bits ≤ 2048 then 384 else if bits ≤ 4096 then 1024 else 2048

/-- The test of Miller and Rabin (FIPS 186-4, C.3.1) with so many random bases, for an odd number above 3; nothing when somebody has stopped it. -/
def isProbablyPrime (goes : Goes) (n rounds : Nat) : M (Option Bool) := do
  let (a, m) := Crypto.Number.split (n - 1)
  for i in [0:rounds] do
    let some b ← randomBelow (n - 3) | return none
    if Crypto.Number.isWitness n a m (b + 2) then return some false
    if !(← goes 1 (Int32.ofNat i)) then return none
  return some true

/-- `bn_is_prime_int` -/
def testPrime (goes : Goes) (n : Int) (rounds : Nat) (divides : Bool) : M (Option Bool) := do
  if n ≤ 3 then return some (n = 2 || n = 3)
  let n := n.toNat
  if n % 2 = 0 then return some false
  if divides then
    if let some p := (smallPrimes.extract 1 (divisionsFor (len n))).find? (n % · = 0) then return some (n = p)
    if !(← goes 1 (-1)) then return none
  isProbablyPrime goes n rounds
/-- 64 rounds, and 128 for more than 2,048 bits. -/
def roundsFor (bits : Nat) : Nat := if bits > 2048 then 128 else 64

/-- Whether a number is a prime, when nobody hears of it. -/
def isPrime (n : Nat) : M Bool := return (← testPrime always n (roundsFor (len n)) true) == some true

/-- `BN_check_prime(3)` -/
def checkPrime (asked : Asked) (p _context report : Ptr) : M Int32 := do
  let n ← valueAt p
  return match ← testPrime (goesOn asked report) n (roundsFor (len n.natAbs)) true with
    | some isPrime => ofBool isPrime
    | none => -1

/-- The next one from a number on, in steps, that no small prime divides, and for a safe prime neither it nor the half of it (`probable_prime`, `probable_prime_dh`). Nothing when the steps go too far. -/
def sieved (n step bits : Nat) (isSafe : Bool) : Option Nat :=
  let primes := smallPrimes.extract 1 (divisionsFor bits)
  let most := 2 ^ 64 - 1 - max (primes.back?.getD 0) step
  -- For a small number only those count whose square isn't above it.
  let isFree (n delta : Nat) : Bool := primes.all fun p => (bits ≤ 31 && delta ≤ 0x7FFFFFFF && p * p > n) || (if isSafe then n % p > 1 else n % p ≠ 0)
  go isFree most 100000000 0
where
  go (isFree : Nat → Nat → Bool) (most : Nat) : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, delta => if delta > most then none else if isFree (n + delta) delta then some (n + delta) else go isFree most fuel (delta + step)

/-- A random number of so many bits that may be a prime: without a divisor its two highest bits are 1, and with one it leaves a given rest. -/
def candidate (bits : Int32) (isSafe : Bool) (add rest : Option Int) : M (Option Int) := again 1000000
where
  /-- `BN_get_word(3)`: a number of more than one word is the largest word. -/
  wordOf (n : Int) : Nat := min n.natAbs (2 ^ 64 - 1)
  again : Nat → M (Option Int)
    | 0 => Node.Cpp.limit "random numbers without a prime"
    | fuel + 1 => do
      let n := bits.toNatClampNeg
      match add with
      | none =>
        let some own ← random bits 1 true | return none
        let own := if isSafe then own ||| 2 else own
        match sieved own (if isSafe then 4 else 2) n isSafe with
        | some own => if len own = n then return some own else again fuel
        | none => again fuel
      | some add =>
        let some own ← random bits 0 true | return none
        if add = 0 then
          raise ofNumbers divisionByZero
          return none
        let own : Int := own - own % add.natAbs + rest.getD (if isSafe then 3 else 1)
        let own := if len own.natAbs < n || wordOf own < (if isSafe then 5 else 3) then own + add else own
        -- The signs don't count in a remainder, and a step goes up from a number below zero too.
        match sieved own.natAbs (wordOf add) n isSafe with
        | some next => return some (own + (next - own.natAbs))
        | none => again fuel

/-- A prime of so many bits, a safe one or one with a rest, and nothing when somebody stops it. `tries` gets each number before it is looked at. -/
def prime (goes : Goes) (tries : Int → M Bool) (bits : Int32) (isSafe : Bool) (add rest : Option Int) : M (Option Nat) := do
  if bits < 2 || (add.isNone && isSafe && bits < 6 && bits != 3) then
    raise ofNumbers tooFewBits
    return none
  let rounds := roundsFor bits.toNatClampNeg
  for i in [0:1000000000] do
    let some n ← candidate bits isSafe add rest | return none
    if !(← tries n) then return none
    if !(← goes 0 (Int32.ofNat i)) then return none
    if !isSafe then
      match ← testPrime goes n rounds false with
      | some true => return some n.toNat
      | some false => continue
      | none => return none
    let mut isPrime := true
    for _ in [0:rounds] do
      for n in [n, n / 2] do
        if isPrime then
          match ← testPrime goes n 1 false with
          | some isRight => isPrime := isRight
          | none => return none
      if !isPrime then break
      if !(← goes 2 (Int32.ofNat i)) then return none
    if isPrime then return some n.toNat
  Node.Cpp.limit "numbers without a prime"

/-- `BN_generate_prime_ex(3)` -/
def generatePrime (asked : Asked) (to_ : Ptr) (bits safe : Int32) (add rest report : Ptr) : M Int32 := do
  let read (p : Ptr) : M (Option Int) := if p == .null then pure none else some <$> valueAt p
  return ofBool (← prime (goesOn asked report) (fun n => put to_ n.natAbs (n < 0)) bits (safe != 0) (← read add) (← read rest)).isSome

/-- `BN_get_rfc2409_prime_768` and its like, in a number that somebody has or a new one. -/
def putGroup (group : Crypto.Group.Printed) (to_ : Ptr) : M Ptr := do
  let own ← if to_ == .null then new else pure to_
  return if ← put own group.p false then own else .null

/-! ## Parameters that are made one by one: [`crypto/param_build.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/param_build.c), [`crypto/params_dup.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/params_dup.c) -/

def builderAt (builder : Ptr) : M (List Building) := do match ← itemAt builder with
  | .builder own => return own
  | _ => undefined "a builder of parameters that is none"
/-- `OSSL_PARAM_BLD_new(3)` -/
def newBuilder : M Ptr := newItem (.builder [])
def refuseNull : M Int32 := do
  raise ofLibrary (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
  return 0
def push (builder : Ptr) (own : Building) : M Int32 := do
  setItem builder (.builder (own :: (← builderAt builder)))
  return 1

/-- `OSSL_PARAM_BLD_push_BN(3)`: a number, or nothing, as the builder will find it when it makes the parameters. A zero has a byte, and one below zero has one more for its sign; the page says at one place that there is none for those. -/
def pushNumber (builder name number : Ptr) : M Int32 := do
  if builder == .null || name == .null then return ← refuseNull
  if number == .null then return ← push builder { name, kind := typeOfUnsigned, size := 0 }
  let own ← at_ number
  let size := (len own.magnitude + 7) / 8
  push builder (if own.isNegative then { name, kind := typeOfInteger, size := size + 1, number, isSecret := own.isSecret } else { name, kind := typeOfUnsigned, size := max size 1, number, isSecret := own.isSecret })
/-- `OSSL_PARAM_BLD_push_utf8_string(3)`, `OSSL_PARAM_BLD_push_octet_string(3)` -/
def pushText (builder name text : Ptr) (n : UInt64) : M Int32 := do
  if builder == .null || name == .null || text == .null then return ← refuseNull
  let size ← if n == 0 then pure (← Node.Cpp.Library.bytesAt text).length else pure n.toNat
  push builder { name, kind := typeOfText, size, text, isSecret := (← isSecure text) != 0 }
def pushOctets (builder name text : Ptr) (n : UInt64) : M Int32 := do
  if builder == .null || name == .null || (text == .null && n != 0) then return ← refuseNull
  push builder { name, kind := typeOfOctets, size := n.toNat, text, isSecret := text != .null && (← isSecure text) != 0 }

/-- `OSSL_PARAM_BLD_to_param(3)`: the array with all that it leads to behind it, in blocks of 8 bytes, and what is secret in a place of its own, which the last one names. The builder is empty then. -/
def toParameters (builder : Ptr) : M Ptr := do
  if builder == .null then
    let _ ← refuseNull
    return .null
  let all := (← builderAt builder).reverse
  let blocks (own : Building) : Nat := 8 * ((own.size + (if own.kind == typeOfText then 1 else 0) + 7) / 8)
  let total (isSecret : Bool) : Nat := (all.filter (·.isSecret == isSecret)).foldl (fun n own => n + blocks own) 0
  let secret ← if total true = 0 then pure .null else newSecure (UInt64.ofNat (total true))
  if secret == .null && total true ≠ 0 then return .null
  let head := size_of_ossl_param_st * (all.length + 1)
  let array ← newMemory (UInt64.ofNat (head + total false))
  if array == .null then return .null
  let mut (plain, hidden) := (head, 0)
  for (own, i) in all.zipIdx do
    let place := if own.isSecret then secret +ₚ hidden else array +ₚ plain
    if own.isSecret then hidden := hidden + blocks own else plain := plain + blocks own
    construct own.kind (array +ₚ size_of_ossl_param_st * i) own.name place (UInt64.ofNat own.size)
    putBytes place (← if own.number != .null then do
        let value ← valueAt own.number
        pure (Crypto.ofNatLE own.size (if value < 0 then value + 2 ^ (8 * own.size) else value).toNat)
      else if own.text == .null then pure (Crypto.zeros own.size) else readBytes own.text own.size)
    if own.kind == typeOfText then store (place +ₚ own.size) (0 : UInt8)
  let last := array +ₚ size_of_ossl_param_st * all.length
  constructEnd last
  store (last +ₚ at_ossl_param_st_data_type) allocatedEnd
  store (last +ₚ at_ossl_param_st_data) secret
  store (last +ₚ at_ossl_param_st_data_size) (UInt64.ofNat (total true))
  setItem builder (.builder [])
  return array
where
  /-- The type of the last one of an array that was allocated, `OSSL_PARAM_ALLOCATED_END`. -/
  allocatedEnd : UInt32 := 127

/-- `OSSL_PARAM_free(3)` -/
def freeParameters (all : Ptr) : M Unit := do
  if all == .null then return
  let last ← lastOf 1000000 all
  if (← load UInt32 (last +ₚ at_ossl_param_st_data_type)) == 127 then secureClearFree (← load Ptr (last +ₚ at_ossl_param_st_data)) (← load UInt64 (last +ₚ at_ossl_param_st_data_size))
  Node.Cpp.free all
where
  lastOf : Nat → Ptr → M Ptr
    | 0, _ => Node.Cpp.limit "parameters in one array"
    | fuel + 1, p => do if (← load Ptr (p +ₚ at_ossl_param_st_key)) == .null then return p else lastOf fuel (p +ₚ size_of_ossl_param_st)

end NodeHost.Openssl.Numbers
