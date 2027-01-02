import Crypto.Curve.Ed25519
import Crypto.Curve.Ed448
import Crypto.Curve.X25519
import Crypto.Curve.X448
import Crypto.HashBased.SlhDsa
import Crypto.Lattice.MlDsa
import Crypto.Lattice.MlKem
import NodeHost.Openssl.Digests
import NodeHost.Openssl.Groups

/-!
# The kinds of keys of the provider

What a key of each kind is made of, what it has, when two are the same, and what it says for a name: EVP_PKEY-RSA(7), EVP_PKEY-FFC(7), EVP_PKEY-DH(7), EVP_PKEY-DSA(7), EVP_PKEY-EC(7), EVP_PKEY-SM2(7), EVP_PKEY-X25519(7), EVP_PKEY-ML-DSA(7), EVP_PKEY-ML-KEM(7) and
EVP_PKEY-SLH-DSA(7). How each of them takes its numbers and in which order it answers is in the files of
[`rsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/rsa_kmgmt.c), [`dh_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/dh_kmgmt.c), [`dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/dsa_kmgmt.c), [`ec_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ec_kmgmt.c), [`ecx_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ecx_kmgmt.c), [`ml_dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ml_dsa_kmgmt.c), [`ml_kem_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/ml_kem_kmgmt.c), [`slh_dsa_kmgmt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/keymgmt/slh_dsa_kmgmt.c) of `providers/implementations/keymgmt` and in [`rsa_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_backend.c), [`dh_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dh/dh_backend.c), [`dsa_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dsa/dsa_backend.c), [`ffc_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ffc/ffc_backend.c), [`ffc_params.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ffc/ffc_params.c),
[`ec_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_backend.c), [`ecx_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ecx_backend.c), [`ml_dsa_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ml_dsa/ml_dsa_key.c), [`ml_kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ml_kem/ml_kem.c) and [`slh_dsa_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/slh_dsa/slh_dsa_key.c) of [`crypto`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_backend.c).
-/

namespace NodeHost.Openssl.Keys

open Node.Cpp
open Crypto.Number (len)
open Curves (ofCurves)

/-! ## The kinds -/

inductive Family where
  | rsa (isPss : Bool)
  | dsa
  /-- Diffie–Hellman, by PKCS #3, or by ANSI X9.42. -/
  | dh (isX942 : Bool)
  | ec
  | sm2
  /-- X25519 and X448, Ed25519 and Ed448. -/
  | montgomery (is448 : Bool)
  | edwards (is448 : Bool)
  | mlDsa (own : Crypto.MlDsa.Params)
  | mlKem (own : Crypto.MlKem.Params)
  | slhDsa (own : Crypto.SlhDsa.Params) (signatureSize : Nat)
  /-- What only OpenSSL's own TLS makes, and what stands for a code or a derivation. -/
  | other

def familyOf (name : String) : Family := match name with
  | "RSA" => .rsa false
  | "RSA-PSS" => .rsa true
  | "DSA" => .dsa
  | "DH" => .dh false
  | "DHX" => .dh true
  | "EC" => .ec
  | "SM2" => .sm2
  | "X25519" => .montgomery false
  | "X448" => .montgomery true
  | "ED25519" => .edwards false
  | "ED448" => .edwards true
  | "ML-DSA-44" => .mlDsa Crypto.MlDsa.mlDsa44
  | "ML-DSA-65" => .mlDsa Crypto.MlDsa.mlDsa65
  | "ML-DSA-87" => .mlDsa Crypto.MlDsa.mlDsa87
  | "ML-KEM-512" => .mlKem Crypto.MlKem.mlKem512
  | "ML-KEM-768" => .mlKem Crypto.MlKem.mlKem768
  | "ML-KEM-1024" => .mlKem Crypto.MlKem.mlKem1024
  | name => match Crypto.SlhDsa.sets.lookup name with
    | some (own, _, _, size) => .slhDsa own size
    | none => .other

def provided : Array (Gen.KeyKind × Family) := (Gen.keys.map fun own => (own, familyOf (own.names.headD ""))).toArray

def nameAt (kind : Nat) : String := (((provided[kind]?).bind (·.1.names.head?))).getD ""
def familyAt (kind : Nat) : M Family := match provided[kind]? with
  | some (_, .other) => unsupported s!"keys of the kind {nameAt kind}"
  | some (_, own) => return own
  | none => undefined "a kind of key that there isn't"

/-! ## Parts of a key: `OSSL_KEYMGMT_SELECT_…`, `EVP_PKEY_…` of `openssl/core_dispatch.h` and `openssl/evp.h` -/

def secretPart : Nat := 1
def publicPart : Nat := 2
def domainPart : Nat := 4
def otherPart : Nat := 0x80
def bothParts : Nat := 3
def parametersPart : Nat := 0x84

def selects (selection part : Nat) : Bool := selection &&& part ≠ 0

/-! ## Digests by the numbers of their objects: [`crypto/rsa/rsa_schemes.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_schemes.c) -/

def pssDigests : List (Nat × String) := [(64, "SHA1"), (675, "SHA2-224"), (672, "SHA2-256"), (673, "SHA2-384"), (674, "SHA2-512"), (1094, "SHA2-512/224"), (1095, "SHA2-512/256")]
/-- The number of a digest of the provider, and 0 for one that the encoding of RSASSA-PSS's parameters doesn't know. -/
def pssNumber (digest : Nat) : Nat := let n := (Digests.saidAt digest).nid; if (pssDigests.lookup n).isSome then n else 0
/-- What RSASSA-PSS's parameters are when they say nothing: SHA-1 twice, and a salt of 20 bytes (RFC 8017, A.2.3). -/
def defaultLimits : PssLimits := { digest := 64, maskDigest := 64, saltLength := 20 }

/-- `ossl_rsa_pss_params_30_fromdata` -/
def limitsFrom (own : Option PssLimits) (context : Option Nat) (words : List Parameter) : M (Option (Option PssLimits)) := do
  if ["digest", "mgf", "mgf1-digest", "saltlen"].all fun name => (named words name).isNone then return some own
  let mut own := own.getD defaultLimits
  let query := (named words "properties").bind Groups.wordOf
  if let some word := named words "mgf" then
    let some name ← textOf word | return none
    if key name ≠ "mgf1" then return none
  for (name, isMask) in [("digest", false), ("mgf1-digest", true)] do
    if let some word := named words name then
      let some name ← textOf word | return none
      let some digest ← fetch .digest name query context | return none
      own := if isMask then { own with maskDigest := pssNumber digest } else { own with digest := pssNumber digest }
  if let some word := named words "saltlen" then
    let some n ← word.asSigned | return none
    own := { own with saltLength := n }
  return some (some own)
where
  textOf (word : Parameter) : M (Option String) := match Groups.wordOf word with
    | some own => return some own
    | none => do
      raise ofLibrary otherType
      return none

/-! ## A key from parameters -/

/-- `ERR_LIB_RSA`, `ERR_LIB_DH`, `ERR_LIB_DSA` -/
def ofRsa : Nat := 4
def ofDh : Nat := 5
def ofDsa : Nat := 10
/-- `PROV_R_INVALID_KEY_LENGTH`, `PROV_R_FAILED_TO_GENERATE_KEY`, `PROV_R_MISSING_KEY`, `PROV_R_INVALID_SEED_LENGTH`, `PROV_R_INVALID_KEY`, `PROV_R_NO_PARAMETERS_SET`, `PROV_R_NOT_A_PUBLIC_KEY` -/
def invalidKeyLength : Nat := 105
def failedToGenerate : Nat := 121
def missingKey : Nat := 128
def invalidSeedLength : Nat := 154
def invalidKey : Nat := 158
def noParameters : Nat := 177
def notPublic : Nat := 220

/-- The key before it has any numbers (`…_newdata`). -/
def emptyOf : Family → KeyData
  | .rsa isPss => .rsa { isPss }
  | .dsa | .dh _ => .ffc {}
  | .ec => .ec {}
  | .sm2 => .ec { group := (Groups.placeOf Groups.sm2).bind Groups.byPlace }
  | _ => .raw {}

/-- The names of an RSA key's numbers for each prime: factors, exponents, and coefficients, of which the first prime has none. -/
def factorNames : List String := (List.range 10).map fun i => s!"rsa-factor{i + 1}"
def exponentNames : List String := (List.range 10).map fun i => s!"rsa-exponent{i + 1}"
def coefficientNames : List String := (List.range 9).map fun i => s!"rsa-coefficient{i + 1}"

/-- Those of some names that are there. -/
def numbersNamed (words : List Parameter) (names : List String) : M (Option (List Nat)) := do
  let mut out := #[]
  for name in names do
    if let some word := named words name then
      let some n ← word.asBig | return none
      out := out.push n
  return some out.toList

/-- `ossl_rsa_fromdata`: n and e, and for a private key d with all its factors, or with none. From the third prime on the library takes them from the end. -/
def rsaFrom (own : RsaKey) (selection : Nat) (words : List Parameter) : M (Option RsaKey) := do
  let refuse : M (Option RsaKey) := do
    raise ofRsa (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
    return none
  let big (name : String) : M (Option Nat) := match named words name with
    | some word => word.asBig
    | none => return none
  let some n ← big "n" | return ← refuse
  let some e ← big "e" | return ← refuse
  let mut own := { own with n := some n, e := some e }
  if selects selection secretPart then
    if let some word := named words "rsa-derive-from-pq" then
      let some how ← word.asSigned | return none
      if how ≠ 0 then unsupported "an RSA key whose exponents are to be derived from its factors"
    if let some word := named words "d" then
      let some d ← word.asBig | return ← refuse
      let some factors ← numbersNamed words factorNames | return none
      let some exponents ← numbersNamed words exponentNames | return none
      let some coefficients ← numbersNamed words coefficientNames | return none
      own := { own with d := some d }
      let count := factors.length
      if count = 1 then return none
      let isWhole := count = exponents.length && count = coefficients.length + 1
      -- From the third factor on each takes an exponent and a coefficient from the end of their lists, and nothing may be left of these (`ossl_rsa_set0_all_params`).
      if count > 2 && !isWhole then
        let (left, right) := (exponents.length, coefficients.length)
        if left < count - 2 || right < count - 2 then return none
        if left = count - 2 && right = count - 2 then unsupported "an RSA key with exponents for its later factors alone"
        raise ofRsa (fatal 259) s!"There are 0, {left - (count - 2)}, {right - (count - 2)} elements left on our factors, exps, coeffs stacks\n"
        return none
      if count ≥ 2 then own := { own with factors := inOrder 2 factors }
      if isWhole && count ≥ 2 then own := { own with exponents := inOrder 2 exponents, coefficients := inOrder 1 coefficients }
      else if !(exponents ++ coefficients).isEmpty then
        raise ofRsa (fatal 259) s!"There are 0, {exponents.length}, {coefficients.length} elements left on our factors, exps, coeffs stacks\n"  -- `ERR_R_INTERNAL_ERROR`
        return none
      if ((d :: exponents) ++ factors ++ coefficients).any (len · > len n) then
        raise ofRsa 171 "RSA factors/exponents are too big for for n-modulus\n"  -- `RSA_R_INVALID_KEYPAIR`
        return none
  return some own
where
  inOrder (first : Nat) (all : List Nat) : List Nat := all.take first ++ (all.drop first).reverse

/-- The place of the group with a name whose numbers these are (`ossl_ffc_numbers_to_dh_named_group`). -/
def groupOf (p g : Nat) (q : Option Nat) : Option Nat := Gen.groups.findIdx? fun own => own.p = p && own.g = g && q.all (· = own.q)
def groupAt (place : Nat) : Option Gen.Group := Gen.groups[place]?
def groupNamed (name : String) : Option Gen.Group := Gen.groups.find? (key ·.name == key name)

/-- `ossl_dh_cache_named_group`: numbers of a group with a name have its order and its length of keys. -/
def withGroup (own : FfcDomain) : FfcDomain := match own.p, own.g with
  | some p, some g => match groupOf p g own.q with
    | some place => { own with group := some place, q := own.q <|> (groupAt place).map (·.q), keyLength := ((groupAt place).map (·.keyLength)).getD 0 }
    | none => { own with group := none }
  | _, _ => { own with group := none }

/-- `ossl_ffc_params_fromdata` -/
def domainFrom (own : FfcDomain) (words : List Parameter) : M (Option FfcDomain) := do
  let mut own := own
  if let some word := named words "group" then
    let some group := (Groups.wordOf word).bind groupNamed | return none
    own := { own with p := some group.p, q := some group.q, g := some group.g, keyLength := group.keyLength, group := none }
  let some numbers ← numbersOf words ["p", "q", "g"] | return none
  for (name, n) in numbers do
    own := if name = "p" then { own with p := some n } else if name = "q" then { own with q := some n } else { own with g := some n }
  for (name, set) in ([("gindex", fun own n => { own with index := n }), ("pcounter", fun own n => { own with counter := n })] : List (String × (FfcDomain → Int → FfcDomain))) do
    if let some word := named words name then
      let some n ← word.asSigned | return none
      own := set own n
  let some cofactor ← numbersOf words ["j"] | return none
  if let some word := named words "hindex" then
    let some n ← word.asSigned | return none
    own := { own with h := n }
  if let some word := named words "seed" then
    if word.kind != typeOfOctets then return none
    own := { own with seed := word.data.bind fun bytes => if bytes.isEmpty then none else some bytes }
  for (name, set) in ([("validate-pq", fun own b => { own with checksPrimes := b }), ("validate-g", fun own b => { own with checksGenerator := b }), ("validate-legacy", fun own b => { own with isOlder := b })] :
      List (String × (FfcDomain → Bool → FfcDomain))) do
    if let some word := named words name then
      let some n ← word.asSigned | return none
      own := set own (n ≠ 0)
  if let some word := named words "digest" then
    let some name := Groups.wordOf word | return none
    let properties ← match named words "properties" with
      | none => pure none
      | some word =>
        let some query := Groups.wordOf word | return none
        pure (some query)
    own := { own with digest := some name, properties }
  if let some (_, j) := cofactor.head? then own := { own with j := some j }
  return some own
where
  numbersOf (words : List Parameter) (names : List String) : M (Option (List (String × Nat))) := do
    let mut out := #[]
    for name in names do
      if let some word := named words name then
        let some n ← word.asBig | return none
        out := out.push (name, n)
    return some out.toList

/-- `dh_import` and `dsa_import`: the domain, for Diffie–Hellman the length of a private key, and the two numbers of the key. -/
def ffcFrom (own : FfcKey) (isDh : Bool) (selection : Nat) (words : List Parameter) : M (Option FfcKey) := do
  let some domain ← domainFrom own.domain words | return none
  let mut own := { own with domain := if isDh then withGroup domain else domain }
  if isDh then
    if let some word := named words "priv_len" then
      let some n ← word.asSigned | return none
      own := { own with length := n }
  if selects selection bothParts then
    if selects selection secretPart then
      if let some word := named words "priv" then
        let some n ← word.asBig | return none
        own := { own with privateKey := some n }
    if let some word := named words "pub" then
      let some n ← word.asBig | return none
      own := { own with publicKey := some n }
  return some own

/-- `ossl_ec_set_ecdh_cofactor_mode`: a curve without a cofactor stays as it is. -/
def withCofactor (own : EcKey) (mode : Int) : Option EcKey :=
  if mode < 0 || mode > 1 then none
  else match own.group with
    | some group => if group.domain.h = 1 then some own else some { own with usesCofactor := mode = 1 }
    | none => none

/-- `ec_import`: the curve has to be asked for, then the point and the number, and then how the key is used and written. -/
def ecFrom (own : EcKey) (isSm2 : Bool) (selection : Nat) (words : List Parameter) : M (Option EcKey) := do
  if !selects selection domainPart then return none
  let some group ← Groups.ofWords words | return none
  if (Groups.number group = Groups.sm2) != isSm2 then return none
  let mut own := { own with group := some group }
  if selects selection bothParts then
    if let some word := named words "pub" then
      let some bytes ← word.asOctets | return none
      let some (point, true) ← Curves.pointIn group.domain bytes | return none
      own := { own with publicKey := some point }
    if selects selection secretPart then
      if let some word := named words "priv" then
        let some n ← word.asBig | return none
        own := { own with privateKey := some n }
  if selects selection otherPart then
    if let some word := named words "use-cofactor-flag" then
      let some mode ← word.asSigned | return none
      let some next := withCofactor own mode | return none
      own := next
    if let some word := named words "include-public" then
      let some n ← word.asSigned | return none
      own := { own with isAlone := n = 0 }
    if let some word := named words "point-format" then
      let some form := (Groups.wordOf word).bind (Groups.find? Groups.forms) | return ← Curves.refuse Curves.invalidForm none
      own := { own with form, group := some { group with form } }
    if let some word := named words "group-check" then
      let some check := (Groups.wordOf word).bind (Groups.find? Groups.checks) | return none
      own := { own with check }
  return some own

/-- How many bytes each half of a key for X25519, X448, Ed25519 and Ed448 has. -/
def montgomerySize (is448 : Bool) : Nat := if is448 then 56 else 32
def edwardsSize (is448 : Bool) : Nat := if is448 then 57 else 32

def montgomeryPublic (is448 : Bool) (secret : ByteArray) : Option ByteArray :=
  if is448 then Crypto.X448.derive secret Crypto.X448.basePoint else Crypto.X25519.derive secret Crypto.X25519.basePoint
def edwardsPublic (is448 : Bool) (secret : ByteArray) : Option ByteArray := if is448 then Crypto.Ed448.publicKey secret else Crypto.Ed25519.publicKey secret

/-- `ossl_ecx_key_fromdata`: the public key comes from the private one when it isn't there. -/
def halvesFrom (size : Nat) (publicOf : ByteArray → Option ByteArray) (selection : Nat) (words : List Parameter) : M (Option RawKey) := do
  if !selects selection bothParts then return none
  let word := if selects selection secretPart then named words "priv" else none
  let shown := named words "pub"
  if word.isNone && shown.isNone then return none
  let secret ← match word with
    | none => pure none
    | some word =>
      let some own ← word.asOctets (some size) | return none
      if own.size ≠ size then return none
      pure (some own)
  match shown with
  | some word =>
    -- `MAX_KEYLEN`
    let some own ← word.asOctets (some 57) | return none
    if own.size ≠ size then return none
    return some { publicKey := some own, privateKey := secret }
  | none => return some { publicKey := secret.bind publicOf, privateKey := secret }

/-- Octets that are there, or nothing: of none at all nobody takes any notice. -/
def octetsNamed (words : List Parameter) (name : String) : M (Option (Option ByteArray)) := match named words name with
  | none => return some none
  | some word => do
    let some own ← word.octetsThere | return none
    return some (if own.isEmpty then none else some own)

/-- `ml_dsa_key_fromdata`: from a seed, which comes first, or from the private key, which has the public one in it, or the public key alone. What is there besides has to be the same. -/
def mlDsaFrom (P : Crypto.MlDsa.Params) (name : String) (selection : Nat) (words : List Parameter) : M (Option RawKey) := do
  if !selects selection bothParts then return none
  let refuse (reason : Nat) (text : String) : M (Option RawKey) := do
    raise ofProvider reason text
    return none
  let hasSecret := selects selection secretPart
  let some shown ← octetsNamed words "pub" | return none
  if shown.any (·.size ≠ P.publicKeySize) then return ← refuse invalidKeyLength s!"Invalid {name} public key length"
  -- A seed with a length and no place counts as one that nobody has said, and the library draws one (`ossl_ml_dsa_generate_key`).
  let isDrawn := hasSecret && (named words "seed").any fun word => word.kind == typeOfOctets && word.data.isNone && word.size ≠ 0
  let some seed ← if isDrawn then some <$> some <$> Modes.randomOf 32 else if hasSecret then octetsNamed words "seed" else pure (some none) | return none
  if seed.any (·.size ≠ 32) then return ← refuse invalidSeedLength ""
  let some secret ← if hasSecret then octetsNamed words "priv" else pure (some none) | return none
  if secret.any (·.size ≠ P.privateKeySize) then return ← refuse invalidKeyLength s!"Invalid {name} private key length"
  let own : RawKey ← match seed, secret, shown with
    | some seed, secret, _ =>
      let some (publicKey, privateKey) := Crypto.MlDsa.keyGen P seed | undefined "a seed of ML-DSA that gives no key"
      if secret.any (· != privateKey) then
        raise ofProvider invalidKey s!"explicit {name} private key does not match seed"
        return ← refuse failedToGenerate ""
      pure { publicKey := some publicKey, privateKey := some privateKey, seed := some seed }
    | none, some secret, _ =>
      if (Crypto.MlDsa.Secret.decode P secret).isNone then return none
      let some publicKey := Crypto.MlDsa.publicKeyOf? P secret | return ← refuse invalidKey s!"{name} private key does not match its pubkey part"
      pure { publicKey := some publicKey, privateKey := some secret }
    | none, none, some shown => return some { publicKey := some shown }
    | none, none, none => return ← refuse missingKey ""
  if shown.any fun shown => own.publicKey != some shown then return ← refuse invalidKey s!"explicit {name} public key does not match private"
  return some own

/-- `ml_kem_key_fromdata`, and the numbers of a key as `ossl_ml_kem_parse_public_key` and `ossl_ml_kem_parse_private_key` take them (FIPS 203, 7.2 and 7.3). -/
def mlKemFrom (P : Crypto.MlKem.Params) (name : String) (selection : Nat) (words : List Parameter) : M (Option RawKey) := do
  if !selects selection bothParts then return none
  let refuse (reason : Nat) (text : String) : M (Option RawKey) := do
    raise ofProvider reason text
    return none
  let (publicSize, secretSize, _, _) := P.sizes
  let hasSecret := selects selection secretPart
  let some seed ← if hasSecret then octetsNamed words "seed" else pure (some none) | return none
  if seed.any (·.size ≠ 64) then return ← refuse invalidSeedLength ""
  let some secret ← if hasSecret then octetsNamed words "priv" else pure (some none) | return none
  if secret.any (·.size ≠ secretSize) then return ← refuse invalidKeyLength ""
  let some shown ← octetsNamed words "pub" | return none
  if shown.any (·.size ≠ publicSize) then return ← refuse invalidKeyLength ""
  let within (secret : ByteArray) : ByteArray := secret.extract (384 * P.k) (384 * P.k + publicSize)
  if let (some shown, some secret) := (shown, secret) then
    if shown != within secret then return ← refuse invalidKey s!"explicit {name} public key does not match private"
  let areBelow (vector : ByteArray) : Bool := Crypto.MlKem.isEncapsulationKey P (vector.extract 0 (384 * P.k) ++ Crypto.ofNatBE 32 0)
  match seed, secret, shown with
  | some seed, secret, _ =>
    if secret.any fun secret => seed.extract 32 64 != secret.extract (secretSize - 32) secretSize then
      return ← refuse invalidKey s!"private {name} key implicit rejection secret does not match seed"
    let some (publicKey, privateKey) := Crypto.MlKem.keyGen P (seed.extract 0 32) (seed.extract 32 64) | undefined "a seed of ML-KEM that gives no key"
    if secret.any (· != privateKey) then return ← refuse invalidKey s!"explicit {name} private key does not match seed"
    return some { publicKey := some publicKey, privateKey := some privateKey, seed := some seed }
  | none, some secret, _ =>
    if !areBelow secret then return ← refuse invalidKey s!"{name} invalid private 's' vector"
    if !areBelow (within secret) then return ← refuse invalidKey s!"{name} invalid public 't' vector"
    if !Crypto.MlKem.isDecapsulationKey P secret then return ← refuse invalidKey s!"{name} public key hash mismatch"
    return some { publicKey := some (within secret), privateKey := some secret }
  | none, none, some shown =>
    if !areBelow shown then return ← refuse invalidKey s!"{name} invalid public 't' vector"
    return some { publicKey := some shown }
  | none, none, none => refuse missingKey ""

/-- `ossl_slh_dsa_key_fromdata`: the whole private key has the public one behind its secret half; of that half alone both have to be there. -/
def slhDsaFrom (P : Crypto.SlhDsa.Params) (selection : Nat) (words : List Parameter) : M (Option RawKey) := do
  if !selects selection bothParts then return none
  let half := 2 * P.n
  let secret ← match if selects selection secretPart then named words "priv" else none with
    | none => pure none
    | some word =>
      let some own ← word.asOctets (some (2 * half)) | return none
      if own.size = 2 * half then return some { publicKey := some (own.extract half (2 * half)), privateKey := some own }
      if own.size ≠ half then return none
      pure (some own)
  let some word := named words "pub" | return none
  let some shown ← word.asOctets (some half) | return none
  if shown.size ≠ half then return none
  return some { publicKey := some shown, privateKey := secret.map (· ++ shown) }

/-- What parameters make of a new key of a kind (`…_import`). -/
def ofParameters (kind : Nat) (context : Option Nat) (selection : Nat) (words : List Parameter) : M (Option KeyData) := do
  let (family, name) := (← familyAt kind, nameAt kind)
  match family, emptyOf family with
  | .rsa _, .rsa own => do
    if !selects selection (bothParts + otherPart) then return none
    let mut own := own
    if selects selection otherPart then
      let some limits ← limitsFrom own.limits context words | return none
      if !own.isPss && limits.isSome then return none
      own := { own with limits }
    if selects selection bothParts then return (← rsaFrom own selection words).map .rsa
    return some (.rsa own)
  | .dsa, .ffc own => return (← ffcFrom own false selection words).map .ffc
  | .dh _, .ffc own => return (← ffcFrom own true selection words).map .ffc
  | .ec, .ec own => return (← ecFrom own false selection words).map .ec
  | .sm2, .ec own => return (← ecFrom own true selection words).map .ec
  | .montgomery is448, _ => return (← halvesFrom (montgomerySize is448) (montgomeryPublic is448) selection words).map .raw
  | .edwards is448, _ => return (← halvesFrom (edwardsSize is448) (edwardsPublic is448) selection words).map .raw
  | .mlDsa P, _ => return (← mlDsaFrom P name selection words).map .raw
  | .mlKem P, _ => return (← mlKemFrom P name selection words).map .raw
  | .slhDsa P _, _ => return (← slhDsaFrom P selection words).map .raw
  | _, _ => undefined "a key of another kind"

/-! ## What a key has, and when two are the same -/

/-- `…_has` -/
def has (family : Family) (own : KeyData) (selection : Nat) : Bool :=
  let (wantsPublic, wantsSecret, wantsDomain) := (selects selection publicPart, selects selection secretPart, selects selection domainPart)
  match own with
  | .rsa own => (!selects selection bothParts || own.n.isSome) && (!wantsPublic || own.e.isSome) && (!wantsSecret || own.d.isSome)
  | .ffc own => (!wantsPublic || own.publicKey.isSome) && (!wantsSecret || own.privateKey.isSome) && (!wantsDomain || (own.domain.p.isSome && own.domain.g.isSome))
  | .ec own => (!wantsPublic || own.publicKey.isSome) && (!wantsSecret || own.privateKey.isSome) && (!wantsDomain || own.group.isSome)
  | .raw own =>
    -- A key for ML-DSA or SLH-DSA has the public half with the private one.
    let both := family matches .mlDsa _ | .slhDsa .. && selects selection bothParts
    (!(wantsPublic || both) || own.publicKey.isSome) && (!wantsSecret || own.privateKey.isSome)

/-- Whether two have the same public half, if both have one, or else the same private one; nothing when neither can be compared. -/
def sameHalf {α : Type} [BEq α] (selection : Nat) (a b : Option α × Option α) : Option Bool :=
  let same : Option α → Option α → Option Bool
    | some x, some y => some (x == y)
    | _, _ => none
  (if selects selection publicPart then same a.1 b.1 else none) <|> (if selects selection secretPart then same a.2 b.2 else none)

/-- `…_match` -/
def areSame (family : Family) (a b : KeyData) (selection : Nat) : Bool :=
  let halves {α : Type} [BEq α] (a b : Option α × Option α) : Bool := !selects selection bothParts || (sameHalf selection a b).getD false
  let wantsDomain := selects selection domainPart
  match a, b with
  | .rsa a, .rsa b => a.e = b.e && halves (a.n, a.d) (b.n, b.d)
  | .ffc a, .ffc b => halves (a.publicKey, a.privateKey) (b.publicKey, b.privateKey) && (!wantsDomain || (a.domain.p = b.domain.p && a.domain.g = b.domain.g))
  | .ec a, .ec b =>
    let isSameGroup := match a.group, b.group with
      | some x, some y => Groups.isSame x y
      | _, _ => false
    (!wantsDomain || isSameGroup) && (!selects selection bothParts ||
      match a.publicKey, b.publicKey, a.privateKey, b.privateKey with
      | some x, some y, c, d => if selects selection publicPart then decide (x = y) else c.isSome && c = d
      | _, _, some c, some d => selects selection secretPart && c = d
      | _, _, _, _ => false)
  | .raw a, .raw b => match family with
    | .mlKem _ => !selects selection bothParts || (a.publicKey.isSome = b.publicKey.isSome && a.publicKey == b.publicKey)
    | _ => halves (a.publicKey, a.privateKey) (b.publicKey, b.privateKey)
  | _, _ => false

/-! ## What a key says for a name -/

/-- The bits of security of a modulus (SP 800-56B, appendix D), in numbers with 18 bits behind the point, as `ossl_ifc_ffc_compute_security_bits` of
[`crypto/rsa/rsa_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_lib.c) computes them, with the values of the standard for the usual lengths. -/
def modulusStrength (bits : Nat) : Nat :=
  match ([(2048, 112), (3072, 128), (4096, 152), (6144, 176), (7680, 192), (8192, 200), (15360, 256)] : List (Nat × Nat)).lookup bits with
  | some own => own
  | none =>
    if bits ≥ 687737 then 1200 else if bits < 8 then 0
    else
      let most := if bits ≤ 7680 then 192 else if bits ≤ 15360 then 256 else 1200
      let scale := 2 ^ 18
      let times (a b : Nat) := a * b / scale
      let x := bits * 0x02c5c8
      let natural := logarithm x
      let y := (times 0x07b126 (cubeRoot (times (times x natural) natural)) - 0x12c28f) / 0x02c5c8
      min most ((y + 4) / 8 * 8)
where
  /-- Its natural logarithm, by halving and squaring. -/
  logarithm (v : Nat) : Nat :=
    let scale := 2 ^ 18
    let whole := Crypto.Number.len (v / scale) - 1
    let start := (v / 2 ^ whole, scale * whole)
    let (_, r) := (List.range 18).foldl (init := start) fun (v, r) i =>
      let v := v * v / scale
      if v ≥ 2 * scale then (v / 2, r + scale / 2 ^ (i + 1)) else (v, r)
    r * scale / 0x05c551
  cubeRoot (x : Nat) : Nat :=
    let (_, r) := (List.range 22).foldl (init := (x, 0)) fun (x, r) i =>
      let (s, r) := (63 - 3 * i, 2 * r)
      let b := 3 * r * (r + 1) + 1
      if x / 2 ^ s ≥ b then (x - b * 2 ^ s, r + 1) else (x, r)
    r * 2 ^ 12

#guard [512, 1024, 1536, 2047, 2049, 4097, 16384].map modulusStrength = [56, 80, 96, 112, 112, 152, 272]

/-- `BN_security_bits(3)` -/
def strengthOf (bits : Nat) (orderBits : Option Nat) : Nat :=
  let own := if bits ≥ 15360 then 256 else if bits ≥ 7680 then 192 else if bits ≥ 3072 then 128 else if bits ≥ 2048 then 112 else if bits ≥ 1024 then 80 else 0
  match orderBits with
  | none => own
  | some n => if n < 160 then 0 else min own (n / 2)

def sizeOf (n : Nat) : Nat := (len n + 7) / 8

def rsaSays (own : RsaKey) : Values :=
  let ofModulus (f : Nat → Nat) : Value := match own.n with
    | some n => .integer (f n)
    | none => .refused
  let big (n : Option Nat) : Value := match n with
    | some n => .number n
    | none => .refused (some (ofLibrary, fatal 258))
  let limits := if own.isPss then own.limits else none
  let strength (n : Nat) : Nat := if own.factors.length > 2 && own.factors.length > mostPrimes (len n) then 0 else modulusStrength (len n)
  let digestOf (n : Nat) : Option String := if n = 64 then none else pssDigests.lookup n
  let optional (name : String) (own : Option String) : Values := match own with
    | some own => [(name, .text own)]
    | none => []
  [("bits", ofModulus len), ("security-bits", ofModulus strength), ("max-size", ofModulus sizeOf)] ++
    (match limits with
    | none => [("default-digest", .text "SHA256")]
    | some limits => ("mandatory-digest", match pssDigests.lookup limits.digest with
        | some own => .text own
        | none => .refused) :: optional "digest" (digestOf limits.digest) ++ optional "mgf1-digest" (digestOf limits.maskDigest) ++ [("saltlen", .integer limits.saltLength)]) ++
    [("n", big own.n), ("e", big own.e)] ++
    match own.d with
    | none => []
    | some d => ("d", .number d) :: (factorNames.zip own.factors ++ exponentNames.zip own.exponents ++ coefficientNames.zip own.coefficients).map fun (name, n) => (name, .number n)
where
  /-- How many primes a modulus may have (`ossl_rsa_multip_cap`). -/
  mostPrimes (bits : Nat) : Nat := if bits < 1024 then 2 else if bits < 4096 then 3 else if bits < 8192 then 4 else 5

def ffcSays (own : FfcKey) (isDh : Bool) : Values :=
  let domain := own.domain
  let optional {α : Type} (name : String) (f : α → Value) (own : Option α) : Values := match own with
    | some own => [(name, f own)]
    | none => []
  let big := fun n => Value.number n
  let truth (b : Bool) : Value := .integer (if b then 1 else 0)
  let bits := match domain.p with
    | some p => (len p : Int)
    | none => -1
  let size : Int := if isDh then (match domain.p with | some p => sizeOf p | none => -1) else match domain.q with | some q => Groups.signatureSize q | none => -1
  let strength : Int := match domain.p, domain.q with
    | some p, some q => strengthOf (len p) (some (len q))
    | some p, none => if isDh then strengthOf (len p) (if own.length ≠ 0 then some own.length.toNat else none) else -1
    | none, _ => -1
  [("bits", .integer bits), ("security-bits", .integer strength), ("max-size", .integer size)] ++
    (if isDh then [("encoded-pub-key", match domain.p, own.publicKey with
      | some p, some n => if p = 0 || n = 0 then .refused (some (ofDh, 102)) else .encoded (Crypto.ofNatBE (sizeOf p) n) (some (ofDh, 129))  -- `DH_R_INVALID_PUBKEY`, `DH_R_INVALID_SIZE`
      | _, _ => .refused (some (ofDh, 102)))]
    else [("default-digest", .text "SHA256")]) ++
    optional "p" big domain.p ++ optional "q" big domain.q ++ optional "g" big domain.g ++ optional "j" big domain.j ++
    [("gindex", .integer domain.index), ("pcounter", .integer domain.counter), ("hindex", .integer domain.h)] ++ optional "seed" .octets domain.seed ++
    optional "group" .text ((domain.group.bind groupAt).map (·.name)) ++
    [("validate-pq", truth domain.checksPrimes), ("validate-g", truth domain.checksGenerator), ("validate-legacy", truth domain.isOlder)] ++
    optional "digest" .text domain.digest ++ optional "properties" .text domain.properties ++
    (if isDh && own.length > 0 then [("priv_len", .integer own.length 8)] else []) ++
    -- Diffie–Hellman answers with the private key first, DSA with the public one.
    (if isDh then optional "priv" big own.privateKey ++ optional "pub" big own.publicKey else optional "pub" big own.publicKey ++ optional "priv" big own.privateKey)

/-- The octets of a point, or the error of one at infinity where its numbers are asked for. -/
def encoded (domain : Crypto.Ec.Domain) (form : UInt32) (own : Crypto.Ec.Point) : ByteArray := domain.encode ((Curves.formOf form).getD .uncompressed) own

/-- The exponents of a field's polynomial between its highest one and 0, the greatest first. -/
def middleTerms (f m : Nat) : List Nat := ((List.range m).filter fun i => 0 < i && f.testBit i).reverse

def ecSays (own : EcKey) (isSm2 : Bool) : M (Option Values) := do
  let some group := own.group
    | raise ofProvider noParameters
      return none
  let domain := group.domain
  let bits := len domain.n
  let strength := if bits ≥ 512 then 256 else if bits ≥ 384 then 192 else if bits ≥ 256 then 128 else if bits ≥ 224 then 112 else if bits ≥ 160 then 80 else bits / 2
  let ofField : Values := match domain.field with
    | .prime _ => []
    | .binary m f =>
      let terms := middleTerms f m
      [("m", .integer m), ("basis-type", .text (if terms.length = 1 then "tpBasis" else "ppBasis"))] ++
        if terms.length = 1 then terms.map fun k => ("tp", .integer k) else ["k3", "k2", "k1"].zip (terms.map fun k => .integer k) |>.reverse
  let formName := ((Groups.forms.find? (·.2 == group.form)).map (·.1)).getD ""
  let ofGroup : Values := [("point-format", .text formName), ("encoding", .text (if group.isNamed then "named_curve" else "explicit")), ("decoded-from-explicit", .integer (if group.wasExplicit then 1 else 0)),
    ("p", .number (match domain.field with | .prime p => p | .binary m f => f ||| 2 ^ m)), ("a", .number domain.a), ("b", .number domain.b), ("order", .number domain.n),
    ("field-type", .text (if domain.field matches .prime _ then "prime-field" else "characteristic-two-field")), ("generator", .octets (encoded domain group.form domain.base)), ("cofactor", .number domain.h)] ++
    (match domain.seed with | some own => [("seed", .octets own)] | none => []) ++ (match Groups.name? group with | some own => [("group", .text own)] | none => [])
  let ofPublic : Values := match own.publicKey with
    | none => []
    | some point => ("pub", .octets (encoded domain own.form point)) :: match point with
      | .affine x y => [("qx", .number x), ("qy", .number y)]
      | .infinity => [("qx", .refused (some (ofCurves, Curves.atInfinity))), ("qy", .refused (some (ofCurves, Curves.atInfinity)))]
  let ofSecret : Values := match own.privateKey with
    | some n => [("priv", .number n (some ((bits + 7) / 8)))]
    | none => []
  return some ([("max-size", .integer (Groups.signatureSize domain.n)), ("bits", .integer bits), ("security-bits", .integer strength), ("decoded-from-explicit", .integer (if group.wasExplicit then 1 else 0)),
      ("default-digest", .text (if isSm2 then "SM3" else "SHA256"))] ++ (if isSm2 then [] else [("use-cofactor-flag", .integer (if own.usesCofactor then 1 else 0))]) ++
    [("encoded-pub-key", match own.publicKey with
      | some point => .encoded (encoded domain 4 point) (some (ofCurves, Curves.tooSmall))
      | none => .refused (some (ofProvider, notPublic)))] ++ ofField ++ ofGroup ++ ofPublic ++ ofSecret ++
    [("point-format", .text (((Groups.forms.find? (·.2 == own.form)).map (·.1)).getD "")), ("group-check", .text (((Groups.checks.find? (·.2 == own.check)).map (·.1)).getD ""))] ++
    (if own.isAlone then [("include-public", .integer 0)] else []) ++ [("use-cofactor-flag", .integer (if own.usesCofactor then 1 else 0))])

def rawSays (family : Family) (own : RawKey) : Values :=
  let optional (name : String) (own : Option ByteArray) : Values := match own with
    | some own => [(name, .octets own)]
    | none => []
  let sizes (bits strength size : Nat) : Values := [("bits", .integer bits), ("security-bits", .integer strength), ("max-size", .integer size)]
  let halves (size : Nat) : Values := ("pub", .octets (own.publicKey.getD (Crypto.ofNatBE size 0))) :: optional "priv" own.privateKey
  match family with
  | .montgomery is448 =>
    let size := montgomerySize is448
    sizes (if is448 then 448 else 253) (if is448 then 224 else 128) size ++ [("encoded-pub-key", .octets (own.publicKey.getD (Crypto.ofNatBE size 0)))] ++ halves size
  | .edwards is448 => sizes (if is448 then 456 else 256) (if is448 then 224 else 128) (if is448 then 114 else 64) ++ halves (edwardsSize is448) ++ [("mandatory-digest", .text "")]
  | .mlDsa P => sizes (8 * P.publicKeySize) P.lambda P.signatureSize ++ optional "seed" own.seed ++ optional "priv" own.privateKey ++ optional "pub" own.publicKey ++ [("mandatory-digest", .text "")]
  | .mlKem P =>
    let quiet (name : String) (own : Option ByteArray) : Values := match own with
      | some own => [(name, .encoded own)]
      | none => []
    sizes (256 * P.k) (64 * P.k) P.ciphertextSize ++ quiet "pub" own.publicKey ++ quiet "encoded-pub-key" own.publicKey ++ quiet "priv" own.privateKey ++ quiet "seed" own.seed
  | .slhDsa P size => sizes (16 * P.n) (8 * P.n) size ++ optional "priv" own.privateKey ++ optional "pub" own.publicKey ++ [("mandatory-digest", .text "")]
  | _ => []

/-- All that a key says, in the order in which its kind answers (`…_get_params`); nothing when it answers nobody. -/
def says (family : Family) (own : KeyData) : M (Option Values) := match own with
  | .rsa own => return some (rsaSays own)
  | .ffc own => return some (ffcSays own (family matches .dh _))
  | .ec own => ecSays own (family matches .sm2)
  | .raw own => return some (rawSays family own)

end NodeHost.Openssl.Keys
