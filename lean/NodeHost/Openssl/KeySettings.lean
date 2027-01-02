import NodeHost.Openssl.KeyContexts
import NodeHost.Openssl.Objects

/-!
# Settings of an operation with a key

EVP_PKEY_CTX_set_params(3) and EVP_PKEY_CTX_ctrl(3), with the functions that each set one thing. Most of them make a parameter of it and refuse with -2 what the algorithm doesn't know. Which ones look at the operation first, and with which errors, is in
[`crypto/evp/pmeth_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/pmeth_lib.c), [`ctrl_params_translate.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/ctrl_params_translate.c), [`dh_ctrl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/dh_ctrl.c) and [`dsa_ctrl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/dsa_ctrl.c) beside it, and [`crypto/rsa/rsa_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_lib.c).
-/

namespace NodeHost.Openssl.KeySettings

open Node.Cpp
open KeyContexts

/-- `EVP_PKEY_CTX_set_params(3)`: 0 when there is no algorithm that takes any. -/
def setAll (p : Ptr) (words : List Parameter) : M Int32 := do
  let own ← operationAt p
  let family ← familyOf own
  let (isRight, state) ← match own.state with
    | .none => return 0
    | .making making => do
      let (making, isRight) ← KeyMaking.tell family own.library making words
      pure (isRight, .making making)
    | .signature place state => do
      let (isRight, state) ← Signing.setWords family own.library words state
      pure (isRight, .signature place state)
    | .exchange place state => do
      let (isRight, state) ← (Agreeing.setExchange family words).run state
      pure (isRight, .exchange place state)
    | .encryption place state => do
      let (isRight, state) ← (Agreeing.setEncryption own.library words).run state
      pure (isRight, .encryption place state)
    | .encapsulation place state => do
      let (isRight, state) ← (Agreeing.setEncapsulation family own.operation words).run state
      pure (isRight, .encapsulation place state)
  put p { own with state }
  return ofBool isRight
def setParameters (p parameters : Ptr) : M Int32 := do setAll p (← given parameters)

/-- What an operation takes, with the number of the array that describes it; nothing when it says nothing. A signature that has begun with a digest takes no other one (`settable_ctx_params_no_digest`). -/
def takes (own : KeyContext) : Option (Nat × List Gen.Setting) :=
  let of (constants place : Nat) (all : List Gen.Algorithm) : Option (Nat × List Gen.Setting) := match (all[place]?).map (·.settings) with
    | none | some [] => none
    | some settings => some (2 ^ 32 * constants + 2 * place, settings)
  let fixed (place : Nat) (names : List String) : Option (Nat × List Gen.Setting) :=
    (Gen.signatures[place]?).map fun says => (2 ^ 32 * providedSignature + 2 * place + 1, says.settings.filter (names.contains ·.1))
  match own.state with
  | .none => none
  | .making _ => own.kind.bind fun kind => (Gen.keys[kind]?).map fun says => (2 ^ 32 * providedKey + kind, says.forNew)
  | .signature place (.rsa state) => if state.takesDigest then of providedSignature place Gen.signatures else fixed place ["pad-mode", "mgf1-digest", "mgf1-properties", "saltlen"]
  | .signature place (.dsa state) => if state.takesDigest then of providedSignature place Gen.signatures else fixed place []
  | .signature place _ => of providedSignature place Gen.signatures
  | .exchange place _ => of providedExchange place Gen.exchanges
  | .encryption place _ => of providedEncryption place Gen.encryptions
  | .encapsulation place _ => of providedEncapsulation place Gen.encapsulations

/-- `EVP_PKEY_CTX_settable_params(3)` -/
def settable (p : Ptr) : M Ptr := do match takes (← operationAt p) with
  | some (number, all) => describe number all
  | none => return .null

/-- `evp_pkey_ctx_set_params_strict`: -2 for what the operation doesn't take. -/
def setKnown (p : Ptr) (words : List Parameter) : M Int32 := do
  let known := ((takes (← operationAt p)).map (·.2)).getD []
  if words.any fun word => !(known.any (·.1 == word.name)) then return -2
  setAll p words

/-! ## Parameters of one number or one text -/

def ofInteger (name : String) (n : Int32) : Parameter := ⟨name, typeOfInteger, some (Crypto.ofNatLE 4 n.toUInt32.toNat), 4⟩
def ofUnsigned (name : String) (n : Int32) : Parameter := ⟨name, typeOfUnsigned, some (Crypto.ofNatLE 4 n.toUInt32.toNat), 4⟩
/-- A C `int` as a `size_t`. -/
def ofSize (name : String) (n : Int32) : Parameter := ofNumber name n.toInt64.toUInt64.toNat
def ofText (name own : String) : Parameter := ⟨name, typeOfText, some own.toUTF8, own.utf8ByteSize⟩

def invalidOperation : Nat := 148
def noOperation : Nat := 149

/-- `EVP_PKEY_CTX_ctrl(3)`, for the operations that have such a setting. The ones of RSA that are looked for by the kind of the key are unknown commands for another kind. -/
def control (p : Ptr) (isOfKind : Bool) (operations : Option Nat) (word : Parameter) : M Int32 := do
  if p == .null then return ← refuse unknownCommand (-2)
  let own ← operationAt p
  if own.operation = 0 then return ← refuse noOperation (-1)
  if operations.any (own.operation &&& · = 0) then return ← refuse invalidOperation (-1)
  if own.state matches .none then return ← refuse unknownCommand (-2)
  if isOfKind && !["RSA", "RSA-PSS"].contains (Keys.nameAt (← kindOf own)) then return ← refuse unknownCommand (-2)
  setKnown p [word]

/-- The name of a digest as a setting has it: for none the one of no object. -/
def digestName (digest : Ptr) : M String := if digest == .null then return "UNDEF" else return (← Digests.says digest).name

/-- `EVP_PKEY_CTX_set_rsa_padding(3)`. It is looked for by its number alone, and that one belongs to another setting for another kind of key (`evp_pkey_ctx_translations`). -/
def setPadding (p : Ptr) (padding : Int32) : M Int32 := do
  let kind ← if p == .null then pure "" else do
    let own ← operationAt p
    if own.operation = 0 then pure "" else Keys.nameAt <$> kindOf own
  let word ← match kind with
    | "EC" | "SM2" => do pure (ofText "group" (((← Objects.find padding).map (·.short)).getD ""))
    | "DH" | "DHX" | "DSA" => pure (ofUnsigned "pbits" padding)
    | "" | "RSA" | "RSA-PSS" => pure (ofInteger "pad-mode" padding)
    | _ => pure (octets "secret" none padding.toInt64.toUInt64.toNat)
  control p false none word
/-- `EVP_PKEY_CTX_set_rsa_pss_saltlen(3)`: a text, whose number the algorithm reads. -/
def setSaltLength (p : Ptr) (n : Int32) : M Int32 :=
  control p true (some anySignature) (ofText "saltlen" (if n == -1 then "digest" else if n == -3 then "max" else if n == -2 then "auto" else toString (toInt n)))
/-- `EVP_PKEY_CTX_set_rsa_mgf1_md(3)` -/
def setMask (p digest : Ptr) : M Int32 := do control p true (some (anySignature + anyCipher)) (ofText "mgf1-digest" (← digestName digest))
/-- `EVP_PKEY_CTX_set_rsa_oaep_md(3)` -/
def setOaepDigest (p digest : Ptr) : M Int32 := do
  if !(← isA (← operationAt p) "RSA") then return -1
  control p false (some anyCipher) (ofText "digest" (← digestName digest))
/-- `EVP_PKEY_CTX_set0_rsa_oaep_label(3)`, which gives the label's memory back when all went well. -/
def setLabel (p label : Ptr) (n : Int32) : M Int32 := do
  if p == .null then return ← refuse unknownCommand (-2)
  let own ← operationAt p
  if own.operation &&& anyCipher = 0 then return ← refuse unknownCommand (-2)
  if !(← isA own "RSA") then return -1
  -- A length below zero is a large one, for which there is no memory.
  if n < 0 && label != .null then
    raise ofLibrary (fatal 256)  -- `ERR_R_MALLOC_FAILURE`
    return 0
  let bytes ← if label == .null then pure (if n == 0 then some .empty else none) else some <$> readBytes label n.toNatClampNeg
  let answer ← setKnown p [octets "oaep-label" bytes n.toNatClampNeg]
  if answer ≤ 0 then return answer
  Node.Cpp.free label
  return 1

/-- `EVP_PKEY_CTX_set_signature_md(3)`. A name of none is the empty one. The library looks into the context before it looks whether there is one. -/
def setSignatureDigest (p digest : Ptr) : M Int32 := do
  if p == .null then undefined "the digest of a signature for no context"
  let own ← operationAt p
  if own.operation &&& anySignature = 0 then return ← refuse unknownCommand (-2)
  setAll p [ofText "digest" (← if digest == .null then pure "" else digestName digest)]

/-- Whether a context is to make a key, as `dh_paramgen_check` and `dsa_paramgen_check` ask it. -/
def forMaking (p : Ptr) (f : KeyContext → M Int32) : M Int32 := do
  if p == .null then return ← refuse unknownCommand (-2)
  let own ← operationAt p
  if own.operation &&& anyMaking = 0 then refuse unknownCommand (-2) else f own

/-- `EVP_PKEY_CTX_set_rsa_keygen_bits(3)` -/
def setBits (p : Ptr) (n : Int32) : M Int32 := forMaking p fun own => do
  if !(← isA own "RSA") && !(← isA own "RSA-PSS") then return -1
  setKnown p [ofSize "bits" n]
/-- `EVP_PKEY_CTX_set1_rsa_keygen_pubexp(3)` -/
def setExponent (p number : Ptr) : M Int32 := do
  if number == .null then return ← control p false (some toMakeKey) (ofUnsigned "e" 0)
  let n := (← Numbers.at_ number).magnitude
  let bytes := Crypto.ofNatLE (Keys.sizeOf n) n
  control p false (some toMakeKey) ⟨"e", typeOfUnsigned, if bytes.isEmpty then none else some bytes, bytes.size⟩
/-- `EVP_PKEY_CTX_set_rsa_pss_keygen_md(3)`, `EVP_PKEY_CTX_set_rsa_pss_keygen_mgf1_md(3)` -/
def setRestriction (name : String) (p digest : Ptr) : M Int32 := do control p false (some toMakeKey) (ofText name (← digestName digest))
/-- `EVP_PKEY_CTX_set_rsa_pss_keygen_saltlen(3)` -/
def setLeastSalt (p : Ptr) (n : Int32) : M Int32 := forMaking p fun own => do if ← isA own "RSA-PSS" then setKnown p [ofInteger "saltlen" n] else return -1

/-- `EVP_PKEY_CTX_set_dh_paramgen_prime_len(3)`, `EVP_PKEY_CTX_set_dh_paramgen_generator(3)` -/
def setPrimeLength (p : Ptr) (n : Int32) : M Int32 := forMaking p fun _ => setKnown p [ofSize "pbits" n]
def setGenerator (p : Ptr) (n : Int32) : M Int32 := forMaking p fun _ => setKnown p [ofInteger "safeprime-generator" n]
/-- `EVP_PKEY_CTX_set_dsa_paramgen_bits(3)`, `EVP_PKEY_CTX_set_dsa_paramgen_q_bits(3)` -/
def setDsaBits (name : String) (p : Ptr) (n : Int32) : M Int32 := forMaking p fun _ => setAll p [ofSize name n]
/-- `EVP_PKEY_CTX_set_dh_pad(3)` -/
def setDhPadding (p : Ptr) (n : Int32) : M Int32 := do
  if p == .null then return ← refuse unknownCommand (-2)
  if (← operationAt p).operation ≠ toDerive then refuse unknownCommand (-2) else setKnown p [ofUnsigned "pad" n]

/-- `EVP_PKEY_CTX_ctrl_str(3)`, with the one name that Node has for it. Of another operation or kind the name is none that it takes. -/
def controlByName (p name value : Ptr) : M Int32 := do
  if p == .null then return ← refuse unknownCommand (-2)
  let (name, value) := (← C.pathAt name, ← C.pathAt value)
  if name ≠ "rsa_pkcs1_implicit_rejection" then unsupported s!"the setting {name} of an operation with a key by its name"
  let own ← operationAt p
  if own.state matches .none then return ← refuse unknownCommand (-2)
  if !(own.state matches .encryption ..) || Keys.nameAt (← kindOf own) ≠ "RSA" then return ← refuse unknownCommand (-2) s!"[action:2, state:4] name={name}, value={value}"
  let some n := value.toNat? | unsupported "a number of a setting that is not written with digits alone"
  setKnown p [⟨"implicit-rejection", typeOfUnsigned, some (Crypto.ofNatLE 4 n), 4⟩]

/-! ## Signatures that somebody asks for by their names: `EVP_SIGNATURE_fetch(3)` -/

def signature (library name query : Ptr) : M Ptr := fetched providedSignature .signature library name query
/-- `EVP_SIGNATURE_settable_ctx_params`: one with its digest in its name takes nothing. -/
def signatureTakes (own : Ptr) : M Ptr := do
  let some found := fetched? providedSignature own | return .null
  match (Gen.signatures[found.place]?).map (·.settings) with
  | none | some [] => return .null
  | some settings => describe (2 ^ 32 * providedSignature + 2 * found.place) settings

end NodeHost.Openssl.KeySettings
