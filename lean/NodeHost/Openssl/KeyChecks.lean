import NodeHost.Openssl.FfcNumbers

/-!
# Whether a key is right

EVP_PKEY_check(3) asks a kind for it. What each kind looks at, in which order and with which errors, is in `…_validate` of the files in
[`rsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/rsa_kmgmt.c), [`dh_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/dh_kmgmt.c), [`dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/dsa_kmgmt.c), [`ec_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ec_kmgmt.c), [`ecx_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ecx_kmgmt.c), [`ml_dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ml_dsa_kmgmt.c), [`ml_kem_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ml_kem_kmgmt.c), [`slh_dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/slh_dsa_kmgmt.c) of `providers/implementations/keymgmt`, and behind them in [`rsa_chk.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_chk.c), [`rsa_sp800_56b_check.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_sp800_56b_check.c), [`dh_check.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dh/dh_check.c), [`dsa_check.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dsa/dsa_check.c), [`ec_check.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_check.c) and [`ec_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_key.c)
of [`crypto`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_chk.c).
-/

namespace NodeHost.Openssl.KeyChecks

open Node.Cpp
open Crypto.Number (len)
open Numbers (isPrime)
open Keys (Family selects secretPart publicPart domainPart bothParts ofRsa ofDh ofDsa)
open Curves (ofCurves)

/-- Whether a check is the shorter one, `OSSL_KEYMGMT_VALIDATE_QUICK_CHECK`. -/
abbrev Quickly := Bool

def refuse (part reason : Nat) : M Bool := do
  raise part reason
  return false

/-! ## RSA -/

/-- `rsa_validate_keypair_multiprime`: everything that is wrong, each with an error. -/
def rsaPair (own : RsaKey) : M Bool := do
  let (some n, some e, some d, p :: q :: others) := (own.n, own.e, own.d, own.factors) | refuse ofRsa 147  -- `RSA_R_VALUE_MISSING`
  if others.length > 0 && own.factors.length > Keys.rsaSays.mostPrimes (len n) then return ← refuse ofRsa 167  -- `RSA_R_INVALID_MULTI_PRIME_KEY`
  let mut isRight := true
  if e = 1 then isRight ← refuse ofRsa 101  -- `RSA_R_BAD_E_VALUE`
  if e % 2 = 0 then isRight ← refuse ofRsa 101
  if !(← isPrime p) then isRight ← refuse ofRsa 128  -- `RSA_R_P_NOT_PRIME`
  if !(← isPrime q) then isRight ← refuse ofRsa 129  -- `RSA_R_Q_NOT_PRIME`
  for r in others do if !(← isPrime r) then isRight ← refuse ofRsa 170  -- `RSA_R_MP_R_NOT_PRIME`
  if own.factors.foldl (· * ·) 1 ≠ n then isRight ← refuse ofRsa (if others.isEmpty then 127 else 172)  -- `RSA_R_N_DOES_NOT_EQUAL_P_Q`, `RSA_R_N_DOES_NOT_EQUAL_PRODUCT_OF_PRIMES`
  -- A factor of 0 is one less than that, and its sign doesn't count in a remainder.
  let less (r : Nat) : Nat := if r = 0 then 1 else r - 1
  let order := own.factors.foldl (fun all r => if all = 0 then 0 else Nat.lcm all (less r)) 1
  if order = 0 then
    raise Numbers.ofNumbers 103  -- `BN_R_DIV_BY_ZERO`
    return false
  if d * e % order ≠ 1 then isRight ← refuse ofRsa 123  -- `RSA_R_D_E_NOT_CONGRUENT_TO_1`
  if let (dP :: dQ :: exponents, qInv :: coefficients) := (own.exponents, own.coefficients) then
    if d % less p ≠ dP then isRight ← refuse ofRsa 124  -- `RSA_R_DMP1_NOT_CONGRUENT_TO_D`
    if d % less q ≠ dQ then isRight ← refuse ofRsa 125  -- `RSA_R_DMQ1_NOT_CONGRUENT_TO_D`
    let some inverse := Crypto.Rsa.inverse? q p
      | raise Numbers.ofNumbers 108  -- `BN_R_NO_INVERSE`
        return false
    if inverse ≠ qInv then isRight ← refuse ofRsa 126  -- `RSA_R_IQMP_NOT_INVERSE_OF_Q`
    let mut product := p * q
    for (r, d', t) in others.zip (exponents.zip coefficients) do
      if d % less r ≠ d' then isRight ← refuse ofRsa 169  -- `RSA_R_MP_EXPONENT_NOT_CONGRUENT_TO_D`
      let some inverse := Crypto.Rsa.inverse? product r
        | raise Numbers.ofNumbers 108
          return false
      if inverse ≠ t then isRight ← refuse ofRsa 168  -- `RSA_R_MP_COEFFICIENT_NOT_INVERSE_OF_R`
      product := product * r
  return isRight

/-- The product of the primes from 3 to 751 (`ossl_bn_get0_small_factors`). -/
def smallFactors : Nat := (Numbers.smallPrimes.toList.filter fun p => 3 ≤ p && p ≤ 751).foldl (· * ·) 1

/-- `ossl_rsa_sp800_56b_check_public`: an odd modulus without a small factor that is no prime and no power of one, and an odd exponent above 1 (SP 800-56B, 6.4.2.2). -/
def rsaPublic (own : RsaKey) : M Bool := do
  let (some n, some e) := (own.n, own.e) | return false
  if len n > 16384 then return ← refuse ofRsa 105  -- `RSA_R_MODULUS_TOO_LARGE`
  if n % 2 = 0 then return ← refuse ofRsa 174  -- `RSA_R_INVALID_MODULUS`
  if e % 2 = 0 || e ≤ 1 then return ← refuse ofRsa 178  -- `RSA_R_PUB_EXPONENT_OUT_OF_RANGE`
  if Nat.gcd n smallFactors ≠ 1 then return ← refuse ofRsa 174
  let verdict ← if n ≤ 3 then pure none else do
    let (a, m) := Crypto.Number.split (n - 1)
    let mut verdict := Crypto.Number.Verdict.probablyPrime
    for _ in [0:5] do
      if verdict matches .probablyPrime then
        let some b ← Numbers.randomBelow (n - 3) | return false
        verdict := Crypto.Number.verdictOf n a m (b + 2)
    pure (some verdict)
  let isRight := match verdict with
    | some .notAPower => true
    | some (.withFactor _) => len n < 512
    | _ => false
  if isRight then return true else refuse ofRsa 174

def rsa (own : RsaKey) (selection : Nat) : M Bool := do
  if selection &&& bothParts = bothParts then return ← rsaPair own
  if selects selection secretPart then
    let (some d, some n) := (own.d, own.n) | return false
    if d < 1 || d ≥ n then return false
  if selects selection publicPart then return ← rsaPublic own
  return true

/-! ## Diffie–Hellman -/

/-- `DH_R_…` -/
def largeModulus : Nat := 103
def smallModulus : Nat := 126

/-- `DH_check_ex`, and `DH_check_params_ex` for the shorter check: everything that is wrong, each with an error, in the order of the former. -/
def dhDomain (own : FfcDomain) (isQuick : Quickly) : M Bool := do
  let raiseAll (all : List Nat) : M Bool := do
    -- `DH_R_NOT_SUITABLE_GENERATOR`, `DH_R_CHECK_Q_NOT_PRIME`, `DH_R_CHECK_INVALID_Q_VALUE`, `DH_R_CHECK_INVALID_J_VALUE`, `DH_R_CHECK_P_NOT_PRIME`, `DH_R_CHECK_P_NOT_SAFE_PRIME`
    for reason in if isQuick then [117, 120, smallModulus, largeModulus] else [120, 119, 116, 115, 117, 118, smallModulus, largeModulus] do
      if reason ∈ all then raise ofDh reason
    return all.isEmpty
  let (some p, some g) := (own.p, own.g) | raiseAll [120, 117]
  if !isQuick && own.group.isSome then return true
  -- `OPENSSL_DH_CHECK_MAX_MODULUS_BITS`, `DH_MIN_MODULUS_BITS`, `OPENSSL_DH_MAX_MODULUS_BITS`
  if !isQuick && len p > 32768 then return ← refuse ofDh largeModulus
  let simple := (if p % 2 = 0 then [117] else []) ++ (if g ≤ 1 || g ≥ p - 1 then [120] else []) ++ (if len p < 512 then [smallModulus] else []) ++ (if len p > 10000 then [largeModulus] else [])
  if isQuick then return ← raiseAll simple
  let ofOrder ← match own.q with
    | none => pure []
    | some q =>
      if p ≤ q then pure [116]
      else if q = 0 then pure [0]
      else do
        let isBad := g ≤ 1 || g ≥ p || Nat.powMod g q p ≠ 1
        pure ((if isBad then [120] else []) ++ (if ← isPrime q then [] else [119]) ++ (if p % q ≠ 1 then [116] else []) ++ (if own.j.any (· ≠ p / q) then [115] else []))
  -- Nothing is divided by 0, and no error says so.
  if ofOrder == [0] then return false
  let ofPrime ← if !(← isPrime p) then pure [117] else if own.q.isNone then (do if ← isPrime (p / 2) then pure [] else pure [118]) else pure []
  raiseAll (simple ++ ofOrder ++ ofPrime)

/-- What is wrong with a public number: `ossl_ffc_validate_public_key`, and only its bounds for the partial look. -/
def publicFaults (own : FfcDomain) (y : Nat) (isPartial : Bool) : List Nat := match own.p with
  | none => []
  | some p =>
    -- `DH_R_CHECK_PUBKEY_TOO_SMALL`, `DH_R_CHECK_PUBKEY_TOO_LARGE`, `DH_R_CHECK_PUBKEY_INVALID`
    let bounds := (if y ≤ 1 then [124] else []) ++ (if y ≥ p - 1 then [123] else [])
    if !bounds.isEmpty || isPartial then bounds else match own.q with
      | some q => if Nat.powMod y q p = 1 then [] else [122]
      | none => []

def dhPublic (own : FfcKey) : M Bool := do
  let some y := own.publicKey | return false
  let domain := own.domain
  -- A group of RFC 7919 or RFC 3526 has a safe prime, and only the bounds are looked at (`ossl_dh_is_named_safe_prime_group`).
  if domain.group.any (· < 11) then return (publicFaults domain y true).isEmpty
  let some p := domain.p | refuse ofDh 122
  if len p > 32768 then return ← refuse ofDh largeModulus
  let faults := if domain.q.any (p < ·) then [122] else publicFaults domain y false
  for reason in faults do raise ofDh reason
  return faults.isEmpty

/-- `ossl_dh_check_priv_key`: below the order, and below its own length for a group with a name; without an order the length has to be right. -/
def dhSecret (own : FfcKey) : M Bool := do
  let some x := own.privateKey | return false
  let domain := own.domain
  match domain.q, domain.p with
  | some q, _ =>
    let upper := if domain.group.isSome && own.length ≠ 0 then min q (2 ^ own.length.toNat) else q
    return 1 ≤ x && x < upper
  | none, some p => return if own.length = 0 then len x ≤ len p - 1 && len x > 1 else (len x : Int) = own.length
  | none, none => return false

/-- Whether the public number is the one of the secret one. -/
def isPair (own : FfcKey) : Bool := match own.domain.p, own.domain.g, own.privateKey, own.publicKey with
  | some p, some g, some x, some y => Nat.powMod g x p = y
  | _, _, _, _ => false

def dh (own : FfcKey) (selection : Nat) (isQuick : Quickly) : M Bool := do
  if selects selection domainPart then if !(← dhDomain own.domain isQuick) then return false
  if selects selection publicPart then if !(← dhPublic own) then return false
  if selects selection secretPart then if !(← dhSecret own) then return false
  return if selection &&& bothParts = bothParts then isPair own else true

/-! ## DSA -/

/-- `dsa_precheck_params` -/
def dsaLengths (own : FfcDomain) : M Bool := do
  let (some p, some q) := (own.p, own.q) | refuse ofDsa 114  -- `DSA_R_BAD_FFC_PARAMETERS`
  if len p > 10000 then return ← refuse ofDsa 103  -- `DSA_R_MODULUS_TOO_LARGE`
  if len q ≥ len p then return ← refuse ofDsa 102  -- `DSA_R_BAD_Q_VALUE`
  return true

def dsa (own : FfcKey) (context : Option Nat) (selection : Nat) (isQuick : Quickly) : M Bool := do
  let domain := own.domain
  if selects selection domainPart then
    if !(← dsaLengths domain) then return false
    if !(← if isQuick then FfcNumbers.lookQuickly domain context false else FfcNumbers.lookWell domain context false) then return false
  if selects selection publicPart then
    let some y := own.publicKey | return false
    if !(← dsaLengths domain) || !(publicFaults domain y false).isEmpty then return false
  if selects selection secretPart then
    let some x := own.privateKey | return false
    if !(← dsaLengths domain) || x < 1 || x ≥ domain.q.getD 0 then return false
  if selection &&& bothParts = bothParts then
    if !(← dsaLengths domain) then return false
    return isPair own
  return true

/-! ## Curves -/

/-- Whether the numbers of a curve are right (`EC_GROUP_check(3)`): it has no singular point, and its base point has the order that it says. -/
def curve (own : EcGroup) : M Bool := do
  let domain := own.domain
  let isSingular : Bool := match domain.field with
    | .prime p => (4 * domain.a ^ 3 + 27 * domain.b ^ 2) % p = 0
    | .binary .. => domain.b = 0
  if isSingular then return ← refuse ofCurves 118  -- `EC_R_DISCRIMINANT_IS_ZERO`
  if !domain.isOn domain.base then return ← refuse ofCurves Curves.notOnCurve
  if domain.n = 0 then return ← refuse ofCurves 128  -- `EC_R_UNDEFINED_ORDER`
  if domain.mul domain.n domain.base != .infinity then return ← refuse ofCurves Groups.invalidOrder
  return true

/-- `EC_GROUP_check_named_curve(3)`: whether it is a curve with a name, or even one of NIST's. -/
def namedCurve (own : EcGroup) (isNist : Bool) : M Bool := do
  let some (says, _) := own.place.bind (Curves.all[·]?) | return false
  return !isNist || says.nist.isSome

/-- `ossl_ec_key_public_check`, and without the order `ossl_ec_key_public_check_quick` (SP 800-56A, 5.6.2.3.3 and 5.6.2.3.4). -/
def pointRight (own : EcKey) (isQuick : Quickly) : M Bool := do
  let (some group, some point) := (own.group, own.publicKey) | refuse ofCurves (fatal 258)
  let domain := group.domain
  if point == .infinity then return ← refuse ofCurves Curves.atInfinity
  if !domain.isOn point then return ← refuse ofCurves Curves.notOnCurve
  if isQuick || domain.h = 1 then return true
  if domain.n = 0 then return ← refuse ofCurves Groups.invalidOrder
  if domain.mul domain.n point != .infinity then return ← refuse ofCurves 130  -- `EC_R_WRONG_ORDER`
  return true

/-- `EC_R_INVALID_PRIVATE_KEY` -/
def invalidSecret : Nat := 123

def ec (own : EcKey) (isSm2 : Bool) (selection : Nat) (isQuick : Quickly) : M Bool := do
  if selects selection domainPart then
    let some group := own.group | return ← refuse ofCurves (fatal 258)
    if !(← if own.check ≠ 0 && !isSm2 then namedCurve group (own.check = 2) else curve group) then return false
  if selects selection publicPart then if !(← pointRight own isQuick) then return false
  if selects selection secretPart then
    let (some group, some d) := (own.group, own.privateKey) | return ← refuse (if isSm2 then 53 else ofCurves) (fatal 258)
    -- SM2's keys are below the order less one.
    if isSm2 then
      if d < 1 || d ≥ group.domain.n - 1 then return ← refuse 53 113  -- `ERR_LIB_SM2`, `SM2_R_INVALID_PRIVATE_KEY`
    else if d < 1 || d ≥ group.domain.n then return ← refuse ofCurves invalidSecret
  if selection &&& bothParts = bothParts then
    let (some group, some d, some point) := (own.group, own.privateKey, own.publicKey) | return ← refuse ofCurves (fatal 258)
    if group.domain.mul d group.domain.base != point then return ← refuse ofCurves invalidSecret
  return true

/-! ## Octets -/

/-- `ecx_validate`, `ml_dsa_validate`, `ml_kem_validate` and `slh_dsa_validate`: whether the halves are there, and belong to each other when both are asked for. -/
def raw (family : Family) (kind : Nat) (own : RawKey) (selection : Nat) : M Bool := do
  if !selects selection bothParts then return true
  if !Keys.has family (.raw own) selection then return false
  if selection &&& bothParts ≠ bothParts then return true
  let (some shown, some secret) := (own.publicKey, own.privateKey) | return false
  match family with
  | .montgomery is448 => return Keys.montgomeryPublic is448 secret == some shown
  | .edwards is448 => return Keys.edwardsPublic is448 secret == some shown
  | .mlDsa P => return Crypto.MlDsa.publicKeyOf? P secret == some shown
  | .slhDsa P _ => return Crypto.SlhDsa.isPrivateKey P secret
  | .mlKem P =>
    let some (secret', cipher) := Crypto.MlKem.encaps P shown (← Modes.randomOf 32) | return false
    if Crypto.MlKem.decaps P secret cipher == some secret' then return true
    raise ofProvider Keys.invalidKey s!"public part of {Keys.nameAt kind} private key fails to match private"
    return false
  | _ => return true

/-- Whether a key of a kind is right, in the parts that are asked for (`…_validate`). -/
def isRight (kind : Nat) (context : Option Nat) (own : KeyData) (selection : Nat) (isQuick : Quickly := false) : M Bool := do
  let family ← Keys.familyAt kind
  match family, own with
  | .rsa _, .rsa own => rsa own selection
  | .dh _, .ffc own => dh own selection isQuick
  | .dsa, .ffc own => dsa own context selection isQuick
  | .ec, .ec own => ec own false selection isQuick
  | .sm2, .ec own => ec own true selection isQuick
  | family, .raw own => raw family kind own selection
  | _, _ => undefined "a key of another kind"

end NodeHost.Openssl.KeyChecks
