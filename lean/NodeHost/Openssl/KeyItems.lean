import NodeHost.Openssl.KeyMaking

/-!
# A key as an object

`EVP_PKEY_new(3)`, `EVP_PKEY_get_bits(3)`, `EVP_PKEY_gettable_params(3)`, `EVP_PKEY_is_a(3)`, `EVP_PKEY_eq(3)` and `EVP_PKEY_new_raw_private_key_ex`: what somebody can ask of a key whatever its kind is. Which errors there are, and that a key keeps what it said of its size when it came about, is in
[`crypto/evp/p_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/p_lib.c) and [`crypto/evp/keymgmt_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/keymgmt_lib.c).
-/

namespace NodeHost.Openssl.KeyItems

open Node.Cpp
open NodeProgram.Gen (at_ossl_param_st_data at_ossl_param_st_data_size at_ossl_param_st_return_size size_of_ossl_param_st)
open Keys (Family publicPart secretPart bothParts domainPart parametersPart)

/-- `EVP_R_…` of `openssl/evperr.h` -/
def unknownBits : Nat := 166
def unknownSize : Nat := 167
def invalidKey : Nat := 163
def otherKinds : Nat := 101

def keyAt (p : Ptr) : M Key := do match ← itemAt p with
  | .key own => return own
  | _ => undefined "a key that is none"
/-- The key at a place, and nothing for null. -/
def keyAt? (p : Ptr) : M (Option Key) := if p == .null then return none else some <$> keyAt p

/-- `EVP_PKEY_new(3)` -/
def new : M Ptr := newItem (.key {})

/-- A key of a kind, with what it says of its bits and its size. One that doesn't say all three of them has 0, and the errors of the question stay (`evp_keymgmt_util_cache_keyinfo`). -/
def assigned (kind : Nat) (data : KeyData) : M Key := do
  let some says ← Keys.says (← Keys.familyAt kind) data | return { kind := some kind, data }
  let mut found := []
  for name in ["bits", "security-bits", "max-size"] do match says.lookup name with
    | some (.integer n _) => found := n :: found
    | some (.refused (some (part, reason))) =>
      raise part reason
      return { kind := some kind, data }
    | _ => return { kind := some kind, data }
  match found with
  | [size, _, bits] => return { kind := some kind, data, bits, size }
  | _ => return { kind := some kind, data }

/-- `EVP_PKEY_get_bits(3)` and `EVP_PKEY_get_size(3)` -/
def measure (reason : Nat) (f : Key → Int) (p : Ptr) : M Int32 := do
  let n := ((← keyAt? p).map f).getD 0
  if n ≤ 0 then
    raise ofDigests reason
    return 0
  return Int32.ofInt n
def bits : Ptr → M Int32 := measure unknownBits (·.bits)
def size : Ptr → M Int32 := measure unknownSize (·.size)

/-- `EVP_PKEY_get0_type_name(3)`: the first name of its kind. -/
def typeName (p : Ptr) : M Ptr := do match (← keyAt? p).bind (·.kind) with
  | some kind => textOf (Keys.nameAt kind)
  | none => return .null
/-- `EVP_PKEY_get0_provider(3)` -/
def providerOf (p : Ptr) : M Ptr := return if ((← keyAt? p).bind (·.kind)).isSome then provider else .null

/-- Whether a kind has a name, in any writing (`EVP_KEYMGMT_is_a(3)`). -/
def isKind (kind : Nat) (name : String) : M Bool := do
  let names ← names
  return names.number name ≠ 0 && names.number name = names.number (Keys.nameAt kind)

/-- The names that kinds had before there were providers (`evp_pkey_name2type`). -/
def olderNames : List String := ["rsa", "rsa-pss", "ec", "ed25519", "ed448", "x25519", "x448", "sm2", "dh", "x9.42 dh", "dhx", "dsa"]
/-- `EVP_PKEY_is_a(3)`. A key without a kind is of every kind that nobody knows. -/
def isA (p name : Ptr) : M Int32 := do
  let some own ← keyAt? p | return 0
  let name ← C.pathAt name
  let isRight ← match own.kind with
    | some kind => isKind kind name
    | none =>
      let isOlder := Gen.keyMethods.any fun own => key (shortName own.nid) == key name || key (longName own.nid) == key name
      pure (!olderNames.contains (key name) && !isOlder)
  return if isRight then 1 else 0

/-! ## What a key says -/

/-- `EVP_PKEY_get_params(3)` -/
def getParameters (p parameters : Ptr) : M Int32 := do
  let some own ← keyAt? p | refuse
  let some kind := own.kind | refuse
  let some says ← Keys.says (← Keys.familyAt kind) own.data | return 0
  return if ← answer parameters says then 1 else 0
where
  refuse : M Int32 := do
    raise ofDigests invalidKey
    return 0

/-- An array with one parameter and its end, for as long as somebody asks with it. -/
def withOne (kind : UInt32) (name data : Ptr) (size : UInt64) (ask : Ptr → M Int32) : M Int32 := do
  let all ← alloc (2 * size_of_ossl_param_st)
  construct kind all name data size
  constructEnd (all +ₚ size_of_ossl_param_st)
  let answer ← ask all
  Node.Cpp.free all
  return answer

def returned (one : Ptr) : M UInt64 := load UInt64 (one +ₚ at_ossl_param_st_return_size)

/-- `EVP_PKEY_get_bn_param(3)`: first with 2,048 bytes, then with as many as the key says that it needs. A number that is there already gets the value. -/
def numberFor (p name to_ : Ptr) : M Int32 := do
  if name == .null || to_ == .null then return 0
  let buffer ← alloc 2048
  let answer ← withOne typeOfUnsigned name buffer 2048 fun one => do
    if (← getParameters p one) == 0 then
      let needed ← returned one
      if needed == unmodified || needed == 0 then return 0
      let more ← alloc needed.toNat
      store (one +ₚ at_ossl_param_st_data) more
      store (one +ₚ at_ossl_param_st_data_size) needed
      let answer ← if (← getParameters p one) == 0 then pure 0 else read one
      Node.Cpp.free more
      return answer
    read one
  Node.Cpp.free buffer
  return answer
where
  /-- `OSSL_PARAM_get_BN(3)` -/
  read (one : Ptr) : M Int32 := do
    if (← returned one) == unmodified then return 0
    let some n ← (((← given one).head?).map (·.asBig)).getD (return none) | return 0
    let own ← load Ptr to_
    let own ← if own == .null then Numbers.new else pure own
    if !(← Numbers.put own n false) then return 0
    store to_ own
    return 1

/-- `EVP_PKEY_get_octet_string_param(3)` -/
def octetsFor (p name to_ : Ptr) (size : UInt64) (length : Ptr) : M Int32 := do
  if name == .null then return 0
  withOne typeOfOctets name to_ size fun one => do
    let isDone := (← getParameters p one) != 0
    let n ← returned one
    if !isDone || n == unmodified then return 0
    if length != .null then store length n
    return 1

/-- `EVP_PKEY_get_utf8_string_param(3)`: the zero behind a text has to have room too. Without a size the text that is there says it. -/
def textFor (p name to_ : Ptr) (size : UInt64) (length : Ptr) : M Int32 := do
  if name == .null then return 0
  let given ← if size == 0 && to_ != .null then (do return UInt64.ofNat (← C.pathAt to_).utf8ByteSize) else pure size
  withOne typeOfText name to_ given fun one => do
    let isDone := (← getParameters p one) != 0
    let n ← returned one
    if !isDone || n == unmodified then return 0
    if length != .null then store length n
    if n == size then return 0
    if to_ != .null then store (to_ +ₚ n.toNat) (0 : UInt8)
    return 1
/-- `EVP_PKEY_get_group_name(3)` -/
def groupName (p to_ : Ptr) (size : UInt64) (length : Ptr) : M Int32 := do textFor p (← textOf "group") to_ size length

/-- `EVP_PKEY_get_int_param(3)` -/
def integerFor (p name to_ : Ptr) : M Int32 := do
  if name == .null then return 0
  withOne typeOfInteger name to_ 4 fun one => do
    let isDone := (← getParameters p one) != 0
    return if isDone && (← returned one) != unmodified then 1 else 0

/-- `EVP_PKEY_get_raw_private_key(3)` and `EVP_PKEY_get_raw_public_key(3)`: the half of a key that is octets. Nothing is said of one that the key doesn't have, nor of a kind whose halves are numbers, but for the type of the parameter. -/
def rawHalf (isSecret : Bool) (p to_ length : Ptr) : M Int32 := do
  let own ← keyAt p
  let wrong (part reason : Nat) : M Int32 := do
    raise part reason
    return 0
  let some kind := own.kind | wrong ofDigests 150  -- `EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE`
  let half : Option ByteArray ← match own.data with
    | .raw data => match ← Keys.familyAt kind with
      | .mlKem _ =>
        if data.publicKey.isNone then return ← wrong ofProvider Keys.missingKey
        pure (if isSecret then data.privateKey else data.publicKey)
      | .montgomery is448 => pure (if isSecret then data.privateKey else some (data.publicKey.getD (Crypto.zeros (Keys.montgomerySize is448))))
      | .edwards is448 => pure (if isSecret then data.privateKey else some (data.publicKey.getD (Crypto.zeros (Keys.edwardsSize is448))))
      | _ => pure (if isSecret then data.privateKey else data.publicKey)
    -- A number is no octets; and a curve isn't exported without its numbers.
    | .ffc data => if (if isSecret then data.privateKey else data.publicKey).isSome then return ← wrong ofLibrary otherType else pure none
    | .rsa _ | .ec _ => pure none
  let some half := half | return 0
  if to_ == .null then
    store length (UInt64.ofNat half.size)
    return 1
  let room ← load UInt64 length
  store length (UInt64.ofNat half.size)
  if room.toNat < half.size then return ← wrong ofLibrary smallBuffer
  putBytes to_ half
  return 1

/-! ## Two keys -/

/-- `EVP_PKEY_eq(3)`: the numbers that keys have in common, and the public halves, or what there is of both halves when one of the keys has no public one. -/
def areSame (a b : Ptr) : M Int32 := do
  if a == b then return 1
  let (some own, some other) := (← keyAt? a, ← keyAt? b) | return 0
  match own.kind, other.kind with
  | none, none => return -2
  | some kind, some otherKind =>
    if kind ≠ otherKind then
      raise ofDigests otherKinds
      return -1
    let family ← Keys.familyAt kind
    let bothShown := Keys.has family own.data publicPart && Keys.has family other.data publicPart
    return if Keys.areSame family own.data other.data (domainPart + if bothShown then publicPart else bothParts) then 1 else 0
  | _, _ => return -1

/-- `EVP_PKEY_dup(3)` -/
def copy (p : Ptr) : M Ptr := do
  let some own ← keyAt? p
    | raise ofDigests (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
      return .null
  match own.kind with
  | none => new
  | some kind => newItem (.key (← assigned kind own.data))

/-- `EVP_PKEY_new_raw_private_key_ex(3)` and `EVP_PKEY_new_raw_public_key_ex(3)` -/
def ofRaw (isSecret : Bool) (library name properties data : Ptr) (n : UInt64) : M Ptr := do
  let context ← contextOf library
  let query ← if properties == .null then pure none else some <$> C.pathAt properties
  let some kind ← fetch .key (← C.pathAt name) query context | return .null
  let word := octets (if isSecret then "priv" else "pub") (← if data == .null then pure none else some <$> readBytes data n.toNat) n.toNat
  match ← Keys.ofParameters kind context (parametersPart + bothParts) [word] with
  | some own => newItem (.key (← assigned kind own))
  | none =>
    raise ofDigests 180  -- `EVP_R_KEY_SETUP_FAILED`
    return .null

end NodeHost.Openssl.KeyItems
