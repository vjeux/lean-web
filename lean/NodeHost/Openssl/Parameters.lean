import NodeHost.Openssl.Basic

/-!
# Parameters that somebody asks for, and those of any size

`NodeHost.Openssl.Basic` reads the array of `OSSL_PARAM(3)` with which somebody sets something. Here somebody asks with one: each has a name and a place, and who answers writes there and says how long the answer is (`OSSL_PARAM_int(3)`,
[`crypto/params.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/params.c)).
-/

namespace NodeHost.Openssl

open Node.Cpp
open NodeProgram.Gen (at_ossl_param_st_key at_ossl_param_st_data_type at_ossl_param_st_data at_ossl_param_st_data_size at_ossl_param_st_return_size size_of_ossl_param_st)

/-! ## Reading -/

/-- `ERR_R_BN_LIB` -/
def ofBigNumbers : Nat := common 3
/-- `CRYPTO_R_TOO_SMALL_BUFFER`, `CRYPTO_R_PARAM_OF_INCOMPATIBLE_TYPE` -/
def smallBuffer : Nat := 116
def otherType : Nat := 129

/-- A number of any size (`OSSL_PARAM_get_BN(3)`). The numbers of keys are never below zero. -/
def Parameter.asBig (own : Parameter) : M (Option Nat) := do
  let some bytes := own.data
    | raise ofLibrary (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
      return none
  let n := Crypto.toNatLE bytes
  if own.kind == typeOfUnsigned then return some n
  if own.kind == typeOfInteger then
    if bytes.size > 0 && n * 2 ≥ 2 ^ (8 * bytes.size) then undefined "a number of a key that is below zero"
    return some n
  raise ofLibrary otherType
  raise ofLibrary ofBigNumbers
  return none

/-- Octets, at most `room` of them when there is a place for so many (`OSSL_PARAM_get_octet_string(3)`). -/
def Parameter.asOctets (own : Parameter) (room : Option Nat := none) : M (Option ByteArray) := do
  if own.kind != typeOfOctets then
    raise ofLibrary otherType
    return none
  let some bytes := own.data
    | raise ofLibrary (fatal 258)
      return none
  if room.any (own.size > ·) then
    raise ofLibrary smallBuffer
    return none
  return some bytes

/-- Where octets are, and nothing of them when there is no place (`OSSL_PARAM_get_octet_string_ptr(3)`). -/
def Parameter.octetsThere (own : Parameter) : M (Option ByteArray) := do
  if own.kind != typeOfOctets then
    raise ofLibrary otherType
    return none
  match own.data with
  | some bytes => return some bytes
  | none =>
    if own.size ≠ 0 then undefined "octets of a key without a place"
    return some .empty

/-- A text as `OSSL_PARAM_get_utf8_string(3)` copies it to a place of `room` bytes. -/
def Parameter.asText (own : Parameter) (room : Option Nat := none) : M (Option String) := do
  if own.kind != typeOfText then
    raise ofLibrary otherType
    return none
  let some bytes := own.data
    | raise ofLibrary (fatal 258)
      return none
  if room.any (own.size > ·) then
    raise ofLibrary smallBuffer
    return none
  return some (.ofList (bytes.toList.map fun b => Char.ofNat b.toNat))

/-! ## Answering -/

/-- What somebody says for a name. -/
inductive Value where
  /-- A number of any size, or one in just so many bytes. -/
  | number (n : Nat) (size : Option Nat := none)
  /-- A number of C's type `int` or `long`, which has so many bytes. -/
  | integer (n : Int) (bytes : Nat := 4)
  | text (own : String)
  | octets (own : ByteArray)
  /-- Octets for which a kind of key looks by itself whether there is room, with an error of its own when there isn't, or none. -/
  | encoded (own : ByteArray) (tooSmall : Option (Nat × Nat) := none)
  /-- There is no answer: an error for who asks for it, or only a refusal. -/
  | refused (reason : Option (Nat × Nat) := none)

abbrev Values := List (String × Value)

/-- The places of an array, by their names. -/
def placesOf (all : Ptr) : M (List (String × Ptr)) := if all == .null then pure [] else go 1000000 all []
where
  go : Nat → Ptr → List (String × Ptr) → M (List (String × Ptr))
    | 0, _, _ => Node.Cpp.limit "parameters in one array"
    | fuel + 1, p, out => do
      let own ← load Ptr (p +ₚ at_ossl_param_st_key)
      if own == .null then return out.reverse
      go fuel (p +ₚ size_of_ossl_param_st) ((← C.pathAt own, p) :: out)

def says (p : Ptr) (size : Nat) : M Unit := store (p +ₚ at_ossl_param_st_return_size) (UInt64.ofNat size)

/-- The bits of a `double` that is a whole number (IEEE 754-2019, 3.4). -/
def doubleOf (n : Int) : Nat :=
  let m := n.natAbs
  let sign := if n < 0 then 2 ^ 63 else 0
  if m = 0 then 0 else sign + (1023 + m.log2) * 2 ^ 52 + (m * 2 ^ 52 / 2 ^ m.log2 - 2 ^ 52)

/-- Writes an answer where somebody asks for it, and whether it could be done. -/
def answerOne (p : Ptr) (own : Value) : M Bool := do
  let (kind, data) := (← load UInt32 (p +ₚ at_ossl_param_st_data_type), ← load Ptr (p +ₚ at_ossl_param_st_data))
  let size := (← load UInt64 (p +ₚ at_ossl_param_st_data_size)).toNat
  match own with
  | .refused reason =>
    if let some (part, reason) := reason then raise part reason
    return false
  | .number n (some bytes) =>
    if data == .null then
      says p bytes
      return true
    if bytes > size then
      raise ofLibrary smallBuffer
      return false
    store (p +ₚ at_ossl_param_st_data_size) (UInt64.ofNat bytes)
    big kind data bytes n
  | .number n none => big kind data size n
  | .integer n bytes =>
    says p 0
    let isBelow := n < 0
    if kind == typeOfInteger || (kind == typeOfUnsigned && !isBelow) then
      says p bytes
      if data == .null then return true
      let bound : Int := 2 ^ (8 * size - (if kind == typeOfInteger then 1 else 0))
      if size = 0 || n ≥ bound || (isBelow && n < -bound) then
        raise ofLibrary 126  -- `CRYPTO_R_PARAM_VALUE_TOO_LARGE_FOR_DESTINATION`
        return false
      putBytes data (Crypto.ofNatLE size (if isBelow then (2 ^ (8 * size) + n).toNat else n.toNat))
      says p size
      return true
    if kind == typeOfReal then
      says p 8
      if data == .null then return true
      if size ≠ 8 then
        raise ofLibrary 130  -- `CRYPTO_R_PARAM_UNSUPPORTED_FLOATING_POINT_FORMAT`
        return false
      if n.natAbs ≥ 2 ^ 53 then
        raise ofLibrary 123  -- `CRYPTO_R_PARAM_CANNOT_BE_REPRESENTED_EXACTLY`
        return false
      putBytes data (Crypto.ofNatLE 8 (doubleOf n))
      return true
    raise ofLibrary otherType
    return false
  | .text text => copied kind typeOfText data size text.toUTF8 (endsWithZero := true)
  | .octets bytes => copied kind typeOfOctets data size bytes
  | .encoded bytes tooSmall =>
    if kind != typeOfOctets then return false
    says p bytes.size
    if data == .null then return true
    if size < bytes.size then
      if let some (part, reason) := tooSmall then
        raise part reason
        says p 0
      return false
    putBytes data bytes
    return true
where
  /-- `OSSL_PARAM_set_BN(3)`: as many bytes as there are, and with a sign one more than the number needs. -/
  big (kind : UInt32) (data : Ptr) (size n : Nat) : M Bool := do
    says p 0
    let bytes := max 1 ((Crypto.Number.len n + 7) / 8 + (if kind == typeOfInteger then 1 else 0))
    if data == .null then
      says p bytes
      return true
    if size < bytes then
      says p bytes
      raise ofLibrary smallBuffer
      return false
    if kind != typeOfInteger && kind != typeOfUnsigned then
      raise ofLibrary otherType
      return false
    putBytes data (Crypto.ofNatLE size n)
    says p size
    return true
  copied (kind wanted : UInt32) (data : Ptr) (size : Nat) (bytes : ByteArray) (endsWithZero : Bool := false) : M Bool := do
    says p 0
    if kind != wanted then
      raise ofLibrary otherType
      return false
    says p bytes.size
    if data == .null then return true
    if size < bytes.size then
      raise ofLibrary smallBuffer
      return false
    putBytes data bytes
    if endsWithZero && size > bytes.size then store (data +ₚ bytes.size) (0 : UInt8)
    return true

/-- Answers in the order of who answers, each name once, and ends with the first that it cannot. -/
def answer (all : Ptr) (values : Values) : M Bool := do
  let places ← placesOf all
  for (name, own) in values do
    if let some p := places.lookup name then
      if !(← answerOne p own) then return false
  return true

end NodeHost.Openssl
