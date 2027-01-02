import NodeHost.Openssl.KeyChecks

/-!
# New keys and new domains

EVP_PKEY_keygen(3) has a kind make a key, and EVP_PKEY_paramgen(3) the numbers that keys have in common. What somebody can say beforehand is on the kind's own page (EVP_PKEY-RSA(7), EVP_PKEY-FFC(7), EVP_PKEY-DH(7), EVP_PKEY-DSA(7), EVP_PKEY-EC(7), EVP_PKEY-X25519(7), EVP_PKEY-ML-DSA(7),
EVP_PKEY-ML-KEM(7), EVP_PKEY-SLH-DSA(7)), and the ways are those of the standards: for RSA FIPS 186-4, B.3.6 with the lengths of FIPS 186-5, A.1.6, or for short and many primes the one before it, for curves a random number below the order, for the others FIPS 203, 204 and 205. Which way is taken when is in
[`crypto/rsa/rsa_gen.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_gen.c), [`rsa_sp800_56b_gen.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_sp800_56b_gen.c) and [`bn/bn_rsa_fips186_4.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bn/bn_rsa_fips186_4.c), in [`dh/dh_gen.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dh/dh_gen.c), [`dh/dh_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dh/dh_key.c), [`dsa/dsa_gen.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dsa/dsa_gen.c), [`dsa/dsa_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dsa/dsa_key.c) and [`ec/ec_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_key.c), and in `…_gen` of
[`rsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/rsa_kmgmt.c), [`dh_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/dh_kmgmt.c), [`dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/dsa_kmgmt.c), [`ec_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ec_kmgmt.c), [`ecx_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ecx_kmgmt.c), [`ml_dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ml_dsa_kmgmt.c), [`ml_kem_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ml_kem_kmgmt.c), [`slh_dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/slh_dsa_kmgmt.c) of `providers/implementations/keymgmt`.
-/

namespace NodeHost.Openssl.KeyMaking

open Node.Cpp
open Crypto.Number (len)
open Numbers (isPrime always)
open Keys (Family selects secretPart publicPart domainPart bothParts parametersPart ofRsa ofDh ofDsa)

/-! ## What somebody says beforehand -/

/-- `PROV_R_KEY_SIZE_TOO_SMALL`, and `ERR_R_PASSED_INVALID_ARGUMENT` and `ERR_R_UNSUPPORTED` of every part -/
def tooShort : Nat := 171
def invalidArgument : Nat := common 262
def unsupportedReason : Nat := common 268

/-- A way to make numbers by its name: 0 for a prime with a generator, 1 and 2 for FIPS 186-2 and 186-4, 3 for a group with a name; for DSA 3 leaves it to the length. -/
def wayOf (family : Family) (name : String) : Option Nat := match family with
  | .dsa => ([("default", 3), ("fips186_4", 2), ("fips186_2", 1)] : List (String × Nat)).lookup (key name)
  | .dh isX942 =>
    if name = "default" then some (if isX942 then 1 else 0)
    else ((if isX942 then [("group", 3), ("fips186_4", 2), ("fips186_2", 1)] else [("group", 3), ("generator", 0)] : List (String × Nat))).lookup (key name)
  | _ => none

/-- Settings of a making (`…_gen_set_params`). Nothing when one of them is refused; what came before it stays. -/
def tell (family : Family) (context : Option Nat) (own : Making) (words : List Parameter) : M (Making × Bool) := do
  if words.isEmpty then return (own, true)
  let refuse (own : Making) (reason : Nat) : M (Making × Bool) := do
    raise ofProvider reason
    return (own, false)
  let size (own : Making) (name : String) (set : Nat → Making) : M (Making × Bool) := match named words name with
    | none => return (own, true)
    | some word => do match ← word.asNumber (2 ^ 64) with
      | some n => return (set n, true)
      | none => return (own, false)
  let signed (own : Making) (name : String) (set : Int → Making) : M (Making × Bool) := match named words name with
    | none => return (own, true)
    | some word => do match ← word.asSigned with
      | some n => return (set n, true)
      | none => return (own, false)
  -- A text, and nothing but a text.
  let text (own : Making) (name : String) (set : String → Making) : Making × Bool := match named words name with
    | none => (own, true)
    | some word => match Groups.wordOf word with
      | some text => (set text, true)
      | none => (own, false)
  let seed (own : Making) (room : Nat) : M (Making × Bool) := match named words "seed" with
    | none => return (own, true)
    | some word => do match ← word.asOctets (some room) with
      | some bytes => return ({ own with seed := if bytes.isEmpty then none else some bytes }, true)
      | none => return ({ own with seed := none }, false)
  match family with
  | .rsa isPss =>
    let (own, true) ← size own "bits" fun bits => { own with bits } | return (own, false)
    if (named words "bits").isSome && own.bits < 512 then return ← refuse own tooShort
    let (own, true) ← size own "primes" fun primes => { own with primes } | return (own, false)
    let mut own := own
    if let some word := named words "e" then
      let some exponent ← word.asBig | return (own, false)
      own := { own with exponent }
    if isPss then
      let some limits ← Keys.limitsFrom own.limits context words | return (own, false)
      own := { own with limits }
    return (own, true)
  | .dsa | .dh _ =>
    let isDh := family matches .dh _
    let isX942 := family matches .dh true
    let some own := (match named words "type" with
      | none => some own
      | some word => ((Groups.wordOf word).bind (wayOf family)).map fun way => { own with way }) | return ← refuse own invalidArgument
    let some own := (match if isDh then named words "group" else none with
      | none => some own
      | some word => ((Groups.wordOf word).bind Keys.groupNamed).map fun group => { own with group := group.number }) | return ← refuse own invalidArgument
    let (own, true) ← size own "pbits" fun bits => { own with bits } | return (own, false)
    let (own, true) ← if isDh then signed own "priv_len" fun keyLength => { own with keyLength } else pure (own, true) | return (own, false)
    if isDh && !isX942 then
      let (own, true) ← signed own "safeprime-generator" fun generator => { own with generator } | return (own, false)
      if ["gindex", "pcounter", "hindex", "seed", "qbits", "digest", "properties"].any fun name => (named words name).isSome then return ← refuse own invalidArgument
      return (own, true)
    let (own, true) ← signed own "gindex" fun index => { own with index } | return (own, false)
    let (own, true) ← signed own "pcounter" fun counter => { own with counter } | return (own, false)
    let (own, true) ← signed own "hindex" fun h => { own with h } | return (own, false)
    let some own := (match named words "seed" with
      | none => some own
      | some word => if word.kind != typeOfOctets then none else some { own with seed := word.data.bind fun bytes => if bytes.isEmpty then none else some bytes }) | return (own, false)
    let (own, true) ← size own "qbits" fun orderBits => { own with orderBits } | return (own, false)
    let (own, true) := text own "digest" fun name => { own with digest := some name } | return (own, false)
    let (own, true) := text own "properties" fun name => { own with properties := some name } | return (own, false)
    if isX942 && (named words "safeprime-generator").isSome then return ← refuse own unsupportedReason
    return (own, true)
  | .ec | .sm2 =>
    let (own, true) ← signed own "use-cofactor-flag" fun usesCofactor => { own with usesCofactor } | return (own, false)
    let (own, true) := text own "group" fun name => { own with curveName := some name } | return (own, false)
    let (own, true) := text own "field-type" fun name => { own with field := some name } | return (own, false)
    let (own, true) := text own "encoding" fun name => { own with encoding := some name } | return (own, false)
    let (own, true) := text own "point-format" fun name => { own with form := some name } | return (own, false)
    let (own, true) := text own "group-check" fun name => { own with check := some name } | return (own, false)
    let mut own := own
    for name in ["p", "a", "b", "order", "cofactor"] do
      if let some word := named words name then
        let some n ← word.asBig | return (own, false)
        own := { own with numbers := (name, n) :: own.numbers.filter (·.1 ≠ name) }
    for (name, set) in ([("seed", fun own bytes => { own with curveSeed := some bytes }), ("generator", fun own bytes => { own with base := some bytes }), ("dhkem-ikm", fun own bytes => { own with material := some bytes })] :
        List (String × (Making → ByteArray → Making))) do
      if let some word := named words name then
        if word.kind != typeOfOctets then return (own, false)
        own := set own (word.data.getD .empty)
    return (own, true)
  | .montgomery _ | .edwards _ =>
    let wanted := match family with
      | .montgomery is448 => some (if is448 then "x448" else "x25519")
      | _ => none
    if let some word := named words "group" then
      if wanted.isNone || (Groups.wordOf word).map key ≠ wanted then return ← refuse own invalidArgument
    let (own, true) := text own "properties" fun name => { own with properties := some name } | return (own, false)
    if let some word := named words "dhkem-ikm" then
      if word.data.any (!·.isEmpty) then
        let some bytes ← word.asOctets | return (own, false)
        return ({ own with material := some bytes }, true)
    return (own, true)
  | .mlDsa _ =>
    let (own, true) ← seed own 32 | return (own, false)
    return text own "properties" fun name => { own with properties := some name }
  | .mlKem _ =>
    let (own, true) := text own "properties" fun name => { own with properties := some name } | return (own, false)
    let some word := named words "seed" | return (own, true)
    match ← word.asOctets (some 64) with
    | some bytes => if bytes.size = 64 then return ({ own with seed := some bytes }, true)
    | none => pure ()
    refuse { own with seed := none } Keys.invalidSeedLength
  | .slhDsa .. =>
    -- `SLH_DSA_MAX_N * 3`
    let (own, true) ← seed own 96 | return (own, false)
    return text own "properties" fun name => { own with properties := some name }
  | .other => return (own, true)

/-- What a kind begins with (`…_gen_init`); nothing when it doesn't make what is asked for. -/
def beginning (family : Family) (selection : Nat) : Option Making := match family with
  | .rsa _ => if selects selection bothParts then some { selection } else none
  | .dsa => some { selection, way := 3 }
  | .dh isX942 => some { selection, way := if isX942 then 1 else 0 }
  | .ec => some { selection }
  | .sm2 => some { selection, curveName := some "sm2" }
  | _ => some { selection }

/-! ## RSA -/

/-- The first 256 bits of one over the root of 2 (`ossl_bn_inv_sqrt_2`). -/
def inverseRoot : Nat := 0xb504f333f9de6484597d89b3754abe9f1d6f60ba893ba84ced17ac8583339916
#guard let bound := 2 ^ 511; inverseRoot ^ 2 > bound && (inverseRoot - 1) ^ 2 < bound

/-- The first probable prime from an odd number on. -/
def primeFrom (n rounds : Nat) : M Nat := do
  for i in [0:1000000] do
    let n := n + 2 * i
    if (← Numbers.testPrime always n rounds true) == some true then return n
  Node.Cpp.limit "odd numbers without a prime"

/-- `ossl_bn_rsa_fips186_4_gen_prob_primes`: a prime of half the modulus' bits, with two primes of which one divides it less one and the other it and one, and the random number that it came from (FIPS 186-4, B.3.6 and C.9; FIPS 186-5, tables A.1 and B.1). -/
def primeWithFactors (bits e : Nat) : M (Nat × Nat) := do
  let (size, most, rounds, roundsForIt) := if bits ≥ 4096 then (201, 2030, 44, 4) else if bits ≥ 3072 then (171, 1518, 41, 4) else (141, 1007, 38, 5)
  let odd : M Nat := do
    let some n ← Numbers.random (Int32.ofNat size) 0 true | undefined "a random number that there isn't"
    return n
  let (x1, x2) := (← odd, ← odd)
  let (r1, r2) := (← primeFrom x1 rounds, ← primeFrom x2 rounds)
  if len r1 + len r2 > most then undefined "two primes that are too long together"
  let half := bits / 2
  let base := inverseRoot * 2 ^ (half - 256)
  let product := 2 * r1 * r2
  let (some a, some b) := (Crypto.Rsa.inverse? r2 (2 * r1), Crypto.Rsa.inverse? (2 * r1) r2) | undefined "the same prime twice"
  -- R is 1 modulo 2 r1 and -1 modulo r2.
  let r := (((a * r2 : Nat) : Int) - ((b * (2 * r1) : Nat) : Int)) % (product : Int) |>.toNat
  for _ in [0:100000] do
    let some x ← Numbers.randomBelow (2 ^ half - base) | undefined "a random number that there isn't"
    let x := x + base
    let y := x + (((r : Int) - x) % (product : Int)).toNat
    for i in [0:20 * half] do
      let y := y + i * product
      if len y > half then break
      if Nat.gcd (y - 1) e = 1 then
        if (← Numbers.testPrime always y roundsForIt true) == some true then return (y, x)
  Node.Cpp.limit "random numbers without a prime"

/-- The exponents and coefficients of a private key's factors (RFC 8017, 3.2). -/
def withRest (isPss : Bool) (limits : Option PssLimits) (e d : Nat) (factors : List Nat) : M RsaKey := do
  let p :: q :: others := factors | undefined "a key without two factors"
  let some qInv := Crypto.Rsa.inverse? q p | undefined "two factors that are the same"
  let (_, coefficients) ← others.foldlM (init := (p * q, [qInv])) fun (product, out) r => do
    let some t := Crypto.Rsa.inverse? product r | undefined "two factors that are the same"
    return (product * r, out ++ [t])
  return { isPss, limits, n := some (factors.foldl (· * ·) 1), e := some e, d := some d, factors, exponents := factors.map fun r => d % (r - 1), coefficients }

/-- `ossl_rsa_sp800_56b_generate_key`: two primes that are far from each other, and the smallest private exponent. -/
def rsaNewer (own : Making) (isPss : Bool) : M (Option RsaKey) := do
  let (bits, e) := (own.bits, own.exponent)
  if e % 2 = 0 || e ≤ 1 then
    raise ofRsa 178  -- `RSA_R_PUB_EXPONENT_OUT_OF_RANGE`
    return none
  let isFar (a b : Nat) : Bool := let distance := max a b - min a b; distance ≠ 0 && len (distance - 1) > bits / 2 - 100
  for _ in [0:1000] do
    let (p, x) ← primeWithFactors bits e
    let mut other := none
    for _ in [0:1000] do
      if other.isNone then
        let (q, y) ← primeWithFactors bits e
        if isFar x y && isFar p q then other := some q
    let some q := other | Node.Cpp.limit "primes that are too near to each other"
    let (p, q) := (max p q, min p q)
    let some d := Crypto.Rsa.inverse? e (Crypto.Rsa.carmichael p q) | undefined "an exponent without an inverse"
    if len d > bits / 2 then return some (← withRest isPss own.limits e d [p, q])
  Node.Cpp.limit "private exponents that are too small"

/-- `rsa_multiprime_keygen`: as many primes as somebody wants, whose product has just so many bits, and the private exponent modulo the product of each less one. -/
def rsaOlder (own : Making) (isPss : Bool) : M (Option RsaKey) := do
  let (bits, e, count) := (own.bits, own.exponent, own.primes)
  let refuse (reason : Nat) : M (Option RsaKey) := do
    raise ofRsa reason
    return none
  if bits < 512 then return ← refuse 120  -- `RSA_R_KEY_SIZE_TOO_SMALL`
  if e % 2 = 0 || e ≤ 1 then return ← refuse 178
  if count < 2 || count > Keys.rsaSays.mostPrimes bits then return ← refuse 165  -- `RSA_R_KEY_PRIME_NUM_INVALID`
  let lengths := (List.range count).map fun i => if i < bits % count then bits / count + 1 else bits / count
  let some factors ← again lengths count e 100000 [] 0 0 | return none
  let factors := match factors with
    | p :: q :: others => max p q :: min p q :: others
    | own => own
  let some d := Crypto.Rsa.inverse? e (factors.foldl (fun all r => all * (r - 1)) 1) | undefined "an exponent without an inverse"
  return some (← withRest isPss own.limits e d factors)
where
  /-- One prime after the other. Its product with those before has its four highest bits between 9 and 15, or the prime is made again, with more or fewer bits when there are many, and after the fourth time all of them. -/
  again (lengths : List Nat) (count e : Nat) : Nat → List Nat → Int → Nat → M (Option (List Nat))
    | 0, _, _, _ => Node.Cpp.limit "primes whose product has another length"
    | fuel + 1, found, more, tries => do
      let i := found.length
      if i = count then return some found
      let some r ← Numbers.prime always (fun _ => pure true) (Int32.ofInt ((lengths[i]?.getD 0 : Nat) + more)) false none none | return none
      if r ∈ found || Nat.gcd (r - 1) e ≠ 1 then return ← again lengths count e fuel found more tries
      if i = 0 then return ← again lengths count e fuel [r] 0 0
      let bits := (lengths.take (i + 1)).foldl (· + ·) 0
      let highest := found.foldl (· * ·) 1 * r / 2 ^ (bits - 4)
      if highest < 9 || highest > 15 then
        if count > 4 then return ← again lengths count e fuel found (if highest < 9 then more + 1 else more - 1) (tries + 1)
        if tries = 4 then return ← again lengths count e fuel [] 0 0
        return ← again lengths count e fuel found more (tries + 1)
      again lengths count e fuel (found ++ [r]) 0 0

def rsa (own : Making) (isPss : Bool) : M (Option RsaKey) :=
  if own.primes = 2 && own.bits ≥ 2048 && len own.exponent > 16 then rsaNewer own isPss else rsaOlder own isPss

/-! ## Diffie–Hellman and DSA -/

/-- `dh_builtin_genparams`: a safe prime for a generator, and the length that its keys get. -/
def safePrime (bits : Nat) (generator : Int) : M (Option FfcKey) := do
  let refuse (reason : Nat) : M (Option FfcKey) := do
    raise ofDh reason
    return none
  if bits > 10000 then return ← refuse KeyChecks.largeModulus
  if bits < 512 then return ← refuse KeyChecks.smallModulus
  if generator ≤ 1 then
    raise ofDh 101  -- `DH_R_BAD_GENERATOR`
    return ← refuse ofBigNumbers
  let (add, rest) := if generator = 2 then (24, 23) else if generator = 5 then (60, 59) else (12, 11)
  let some p ← Numbers.prime always (fun _ => pure true) (Int32.ofNat bits) true (some add) (some rest) | refuse ofBigNumbers
  return some { domain := { p := some p, g := some generator.toNat }, length := (2 * Keys.modulusStrength bits + 24) / 25 * 25 }

/-- The secret number and the public one of a domain (`generate_key` of `dh_key.c`, `dsa_keygen`). -/
def ffcPair (own : FfcKey) (isDh : Bool) (context : Option Nat) : M (Option FfcKey) := do
  let domain := own.domain
  let (some p, some g) := (domain.p, domain.g) | return none
  let refuse (reason : Nat) : M (Option FfcKey) := do
    raise ofDh reason
    return none
  let failed : M (Option FfcKey) := if isDh then refuse ofBigNumbers else return none
  if isDh then
    if len p > 10000 then return ← refuse KeyChecks.largeModulus
    if domain.q.any (len · > 10000) then return ← refuse 130  -- `DH_R_Q_TOO_LARGE`
    if len p < 512 then return ← refuse KeyChecks.smallModulus
  let secret ← match domain.q with
    | some q =>
      if isDh && domain.group.isSome then
        if own.length > len q then pure none else FfcNumbers.secretBelow q domain.keyLength own.length.toNat (Keys.modulusStrength (len p))
      else do
        if !(← FfcNumbers.lookQuickly domain context isDh) then return ← failed
        FfcNumbers.secretBelow q domain.keyLength (len q) 80  -- `MIN_STRENGTH`
    | none =>
      if !isDh || own.length ≥ len p then pure none
      else do
        let bits : Int := if own.length ≠ 0 && own.length < len p - 2 then own.length else len p - 2
        match ← Numbers.random (Int32.ofInt bits) 0 false with
        -- For the generator 2 of a safe prime that is 3 modulo 8 an even number doesn't give its lowest bit away.
        | some x => pure (some (if g = 2 && !p.testBit 2 then x / 2 * 2 else x))
        | none => pure none
  let some x := secret | return ← failed
  return some { own with privateKey := some x, publicKey := some (Nat.powMod g x p) }

/-- What the settings say of a domain before its numbers are made. -/
def withSettings (own : Making) (domain : FfcDomain) : FfcDomain :=
  let domain := if own.index ≠ -1 then { domain with index := own.index, counter := if own.counter ≠ -1 then own.counter else domain.counter } else if own.h ≠ 0 then { domain with h := own.h } else domain
  if own.digest.isSome then { domain with digest := own.digest, properties := own.properties } else domain

def dsa (own : Making) (context : Option Nat) : M (Option FfcKey) := do
  let isOlder := own.way = 1 || (own.way = 3 && own.bits < 2048)
  let domain := own.domain.getD {}
  let mut domain := withSettings own (if own.seed.isSome then { domain with seed := own.seed } else domain)
  if selects own.selection domainPart then
    let some made ← FfcNumbers.make domain context false isOlder own.bits own.orderBits | return none
    domain := made
  domain := { domain with isOlder }
  if !selects own.selection bothParts then return some { domain }
  if domain.q.isNone then return none
  ffcPair { domain } false context

/-- `dh_gen`. A group is named by its number or found by its length. -/
def dh (own : Making) (context : Option Nat) : M (Option FfcKey) := do
  let way := if own.group ≠ 0 then 3 else own.way
  let key? : Option FfcKey ←
    if way = 3 && own.domain.isNone then
      let number := if own.group ≠ 0 then own.group else (([(2048, "ffdhe2048"), (3072, "ffdhe3072"), (4096, "ffdhe4096"), (6144, "ffdhe6144"), (8192, "ffdhe8192")] : List (Nat × String)).lookup own.bits
        |>.bind Keys.groupNamed |>.map (·.number)).getD 0
      pure (Gen.groups.findIdx? (·.number == number) |>.bind fun place => (Keys.groupAt place).map fun own =>
        { domain := { p := some own.p, q := some own.q, g := some own.g, group := some place, keyLength := own.keyLength } })
    else
      let domain := withSettings own { own.domain.getD {} with seed := own.seed }
      if !selects own.selection domainPart then pure (some { domain })
      else if way = 0 then pure ((← safePrime own.bits own.generator).map fun made => { made with domain := { domain with p := made.domain.p, g := made.domain.g } })
      else pure ((← FfcNumbers.make domain context true (way = 1) own.bits own.orderBits).map fun domain => { domain })
  let some key := key? | return none
  if !selects own.selection bothParts then return some key
  let key := { key with length := if own.keyLength > 0 then own.keyLength else key.length, domain := { key.domain with isOlder := way = 1 } }
  ffcPair key true context

/-! ## Curves, and octets -/

/-- `EC_KEY_generate_key(3)`: a random number that isn't 0 below the order, for SM2 below the order less one, and its point (FIPS 186-5, A.2.2). -/
def ecPair (own : EcKey) (group : EcGroup) : M (Option EcKey) := do
  let domain := group.domain
  let bound := if Groups.number group = Groups.sm2 then domain.n - 1 else domain.n
  if bound ≤ 1 then
    raise Curves.ofCurves Groups.invalidOrder
    return none
  for _ in [0:100000] do
    let some d ← Numbers.randomBelow bound | return none
    if d ≠ 0 then return some { own with privateKey := some d, publicKey := some (domain.mul d domain.base) }
  Node.Cpp.limit "random numbers that are 0"

def ec (own : Making) (isSm2 : Bool) : M (Option EcKey) := do
  let text (name : String) (own : Option String) : List Parameter := (own.map fun own => ⟨name, typeOfText, some own.toUTF8, own.utf8ByteSize⟩).toList
  let group? : Option EcGroup ← match own.curve with
    | some group =>
      let isNamed := own.encoding.map (Groups.find? Groups.encodings)
      let form := own.form.map (Groups.find? Groups.forms)
      if isNamed == some none || form == some none then pure none
      else pure (some { group with isNamed := (isNamed.bind id).getD group.isNamed, form := (form.bind id).getD group.form })
    | none =>
      let words := text "encoding" own.encoding ++ text "point-format" own.form
      if own.curveName.isSome then Groups.ofWords (words ++ text "group" own.curveName)
      else if own.field.isNone || ["p", "a", "b", "order"].any (fun name => (own.numbers.lookup name).isNone) || own.base.isNone then pure none
      else Groups.ofWords (words ++ text "field-type" own.field ++ own.numbers.map (fun (name, n) => ⟨name, typeOfUnsigned, some (Crypto.ofNatLE (max 1 (Keys.sizeOf n)) n), max 1 (Keys.sizeOf n)⟩) ++
        ((own.curveSeed.map fun own => octets "seed" (some own) own.size).toList ++ (own.base.map fun own => octets "generator" (some own) own.size).toList))
  let some group := group? | return none
  let mut key : EcKey := { group := some group }
  if selects own.selection bothParts then
    if own.material.any (!·.isEmpty) && !isSm2 then unsupported "a key for DHKEM from given material"
    let some made ← ecPair key group | return none
    key := made
  if isSm2 then return some key
  if own.usesCofactor ≠ -1 then
    let some made := Keys.withCofactor key own.usesCofactor | return none
    key := made
  if let some name := own.check then
    let some check := Groups.find? Groups.checks name | return none
    key := { key with check }
  return some key

/-- The bits of a secret number for X25519 and X448 that are always the same (RFC 7748, 5). -/
def clamped (is448 : Bool) (own : ByteArray) : ByteArray :=
  let n := Crypto.toNatLE own
  if is448 then Crypto.ofNatLE 56 (n / 4 * 4 % 2 ^ 447 + 2 ^ 447) else Crypto.ofNatLE 32 (n / 8 * 8 % 2 ^ 254 + 2 ^ 254)

/-- `ecx_gen`, `ml_dsa_gen`, `ml_kem_gen`, `slh_dsa_gen` -/
def raw (family : Family) (own : Making) : M (Option RawKey) := do
  let wantsPair := selects own.selection bothParts
  let ofSeed (size : Nat) : M (Option ByteArray) := match own.seed with
    | some seed => return if seed.size = size then some seed else none
    | none => some <$> Modes.randomOf size
  let pair (seed : Option ByteArray) : Option (ByteArray × ByteArray) → M (Option RawKey)
    | some (shown, secret) => return some { publicKey := some shown, privateKey := some secret, seed }
    | none => undefined "octets that give no key"
  match family with
  | .montgomery is448 =>
    if !wantsPair then return some {}
    if own.material.any (!·.isEmpty) then unsupported "a key for DHKEM from given material"
    let secret := clamped is448 (← Modes.randomOf (Keys.montgomerySize is448))
    return some { publicKey := Keys.montgomeryPublic is448 secret, privateKey := some secret }
  | .edwards is448 =>
    if !wantsPair then return some {}
    if own.material.any (!·.isEmpty) then return none
    let secret ← Modes.randomOf (Keys.edwardsSize is448)
    return some { publicKey := Keys.edwardsPublic is448 secret, privateKey := some secret }
  | .mlDsa P =>
    let some seed ← ofSeed 32 | return none
    pair (some seed) (Crypto.MlDsa.keyGen P seed)
  | .mlKem P =>
    if own.selection &&& bothParts = publicPart then return none
    if !wantsPair then return some {}
    let some seed ← ofSeed 64 | return none
    pair (some seed) (Crypto.MlKem.keyGen P (seed.extract 0 32) (seed.extract 32 64))
  | .slhDsa P _ =>
    let some seed ← ofSeed (3 * P.n) | return none
    pair none (Crypto.SlhDsa.keyGen P (seed.extract 0 P.n) (seed.extract P.n (2 * P.n)) (seed.extract (2 * P.n) (3 * P.n)))
  | _ => return none

/-- A new key, or a new domain (`…_gen`); nothing when it cannot be made. -/
def make (family : Family) (own : Making) (context : Option Nat) : M (Option KeyData) := do match family with
  | .rsa isPss => return (← rsa own isPss).map .rsa
  | .dsa => return (← dsa own context).map .ffc
  | .dh _ => return (← dh own context).map .ffc
  | .ec => return (← ec own false).map .ec
  | .sm2 => return (← ec own true).map .ec
  | family => return (← raw family own).map .raw

end NodeHost.Openssl.KeyMaking
