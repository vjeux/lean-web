import NodeHost.Openssl.Agreeing
import NodeHost.Openssl.KeyItems

/-!
# Operations with keys

An `EVP_PKEY_CTX` has a key or the kind of one, and one operation at a time: EVP_PKEY_CTX_new(3), EVP_PKEY_keygen(3), EVP_PKEY_fromdata(3), EVP_PKEY_check(3), EVP_PKEY_sign(3), EVP_PKEY_verify(3), EVP_PKEY_verify_recover(3), EVP_PKEY_encrypt(3), EVP_PKEY_decrypt(3), EVP_PKEY_derive(3),
EVP_PKEY_encapsulate(3) and EVP_PKEY_decapsulate(3). Each asks the provider for the algorithm that belongs to the kind of its key. Which errors there are, and when an operation is over after one, is in [`crypto/evp/pmeth_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/pmeth_lib.c),
[`pmeth_gn.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/pmeth_gn.c), [`pmeth_check.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/pmeth_check.c), [`signature.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/signature.c), [`asymcipher.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/asymcipher.c), [`exchange.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/exchange.c) and [`kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/kem.c) beside it.
-/

namespace NodeHost.Openssl.KeyContexts

open Node.Cpp
open Keys (Family publicPart secretPart bothParts domainPart parametersPart)
open KeyItems (keyAt keyAt? isKind)

/-- `EVP_R_…` of `openssl/evperr.h` -/
def notInitialized : Nat := 151
def notForThisKind : Nat := 150
def noKey : Nat := 154
def notBegun : Nat := 134
def unknownAlgorithm : Nat := 156
def unknownCommand : Nat := 147
/-- `ERR_R_PASSED_NULL_PARAMETER` -/
def nullGiven : Nat := fatal 258

/-- `EVP_PKEY_OP_…` of `openssl/evp.h`, besides those that `NodeHost.Openssl.Signing` and `NodeHost.Openssl.Agreeing` have. -/
def toMakeDomain : Nat := 2 ^ 1
def toMakeKey : Nat := 2 ^ 2
def fromData : Nat := 2 ^ 3
def toSignAll : Nat := 2 ^ 7
def toVerifyAll : Nat := 2 ^ 8
def toDerive : Nat := 2 ^ 11
/-- `EVP_PKEY_OP_TYPE_SIG`, `EVP_PKEY_OP_TYPE_CRYPT`, `EVP_PKEY_OP_TYPE_GEN` -/
def anySignature : Nat := Signing.toSign + Signing.toVerify + Signing.toRecover + toSignAll + toVerifyAll + Signing.toSignMessage + Signing.toVerifyMessage
def anyCipher : Nat := Agreeing.toEncrypt + Agreeing.toDecrypt
def anyMaking : Nat := toMakeDomain + toMakeKey

def refuse (reason : Nat) (answer : Int32 := 0) (text : String := "") : M Int32 := do
  raise ofDigests reason text
  return answer

def ofBool (b : Bool) : Int32 := if b then 1 else 0

def operationAt (p : Ptr) : M KeyContext := do match ← itemAt p with
  | .keyContext own => return own
  | _ => undefined "a context of a key that is none"
def put (p : Ptr) (own : KeyContext) : M Unit := setItem p (.keyContext own)

/-! ## Contexts -/

/-- `EVP_PKEY_CTX_new(3)`. A key without a kind has the name `UNDEF`, which no kind has. -/
def ofKey (library : Option Nat) (key : Ptr) (properties : Option String) : M Ptr := do
  let some own ← keyAt? key
    | raise ofDigests unknownAlgorithm
      return .null
  let kind ← match own.kind with
    | some kind => pure (some kind)
    | none => fetch .key "UNDEF" properties library
  let some kind := kind | return .null
  let _ ← shareItem key
  newItem (.keyContext { kind := some kind, library, properties, key })
def new (key engine : Ptr) : M Ptr := do
  if engine != .null then undefined "an engine, and nobody has one"
  ofKey none key none

/-- The name by which a kind is fetched: the short one of its object, when it had a number before there were providers. -/
def olderName (name : String) : String :=
  let known := ([("rsa", 6), ("rsa-pss", 912), ("ec", 408), ("ed25519", 1087), ("ed448", 1088), ("x25519", 1034), ("x448", 1035), ("sm2", 1172), ("dh", 28), ("x9.42 dh", 920), ("dhx", 920), ("dsa", 116)] : List (String × Nat)).lookup (key name)
  let found := Gen.keyMethods.find? fun own => shortName own.nid == name || longName own.nid == name
  match known <|> found.map (·.base) with
  | some nid => shortName nid
  | none => name

/-- `EVP_PKEY_CTX_new_from_name(3)` -/
def ofName (library name properties : Ptr) : M Ptr := do
  if name == .null then
    raise ofDigests unknownAlgorithm
    return .null
  let context ← contextOf library
  let query ← if properties == .null then pure none else some <$> C.pathAt properties
  match ← fetch .key (olderName (← C.pathAt name)) query context with
  | some kind => newItem (.keyContext { kind := some kind, library := context, properties := query })
  | none => return .null

/-- `EVP_PKEY_CTX_free(3)`: with its shares in two keys. -/
def free (p : Ptr) : M Unit := do
  if p == .null then return
  let own ← operationAt p
  freeItem own.key
  freeItem own.peer
  freeItem p

/-- `EVP_PKEY_CTX_dup(3)` of a context whose operation is a signature, or that has none. -/
def copy (p : Ptr) : M Ptr := do
  let own ← operationAt p
  let peer ← match own.state, own.operation with
    | .signature .., _ => pure .null
    | .none, 0 => pure own.peer
    | _, _ => unsupported "a copy of a context whose operation is no signature"
  if own.key != .null then let _ ← shareItem own.key
  if peer != .null then let _ ← shareItem peer
  newItem (.keyContext { own with peer })

def kindOf (own : KeyContext) : M Nat := match own.kind with
  | some kind => return kind
  | none => undefined "a context without a kind of key"
def familyOf (own : KeyContext) : M Family := do Keys.familyAt (← kindOf own)
/-- `EVP_PKEY_CTX_is_a(3)` -/
def isA (own : KeyContext) (name : String) : M Bool := do isKind (← kindOf own) name

/-! ## The algorithms of a kind -/

/-- The name of the algorithm that a kind has for an operation (`…_query_operation_name`). -/
def nameFor (kind : Kind) (of : Nat) : String := match Keys.nameAt of, kind with
  | "RSA-PSS", _ => "RSA"
  | "DHX", _ => "DH"
  | "EC", .exchange => "ECDH"
  | "EC", .signature => "ECDSA"
  | name, _ => name

/-- What its errors say of an algorithm: its first name, and behind a colon the description. -/
def saying (all : List Gen.Algorithm) (place : Nat) (what : String) : String :=
  let own := (all[place]?).getD default
  s!"{own.names.headD ""} {what}:{own.description}"

/-- The algorithm of a context for an operation that it begins: without one, the operation stays named and can do nothing. -/
def algorithmFor (kind : Kind) (own : KeyContext) : M (Option Nat) := do
  let _ ← mark
  let found ← fetch kind (nameFor kind (← kindOf own)) own.properties own.library
  let _ ← popToMark
  return found

/-- `ERR_set_mark(3)` around a step: when it fails without having said why, there is an error that it has failed. -/
def telling {α : Type} (reason : Nat) (text : String) (hasFailed : α → Bool) (step : M α) : M α := do
  let _ ← mark
  let answer ← step
  if hasFailed answer && (← countToMark) = 0 then raise ofDigests reason text
  clearMark
  return answer

/-! ## New keys, and keys from numbers: [`pmeth_gn.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/pmeth_gn.c) -/

/-- `EVP_PKEY_paramgen_init(3)`, `EVP_PKEY_keygen_init(3)` -/
def beginMaking (operation : Nat) (p : Ptr) : M Int32 := do
  if p == .null then return ← refuse notForThisKind (-2)
  let own ← operationAt p
  match KeyMaking.beginning (← familyOf own) (if operation = toMakeDomain then parametersPart else bothParts) with
  | some making =>
    put p { own with operation, state := .making making }
    return 1
  | none =>
    put p { own with operation := 0, state := .none }
    refuse notBegun

/-- A key at a place that somebody gives: the one that is there, or a new one, which goes again when nothing comes of it. -/
def into (to_ : Ptr) (make : M (Option Key)) : M Int32 := do
  if to_ == .null then return -1
  let before ← load Ptr to_
  let p ← if before == .null then KeyItems.new else pure before
  store to_ p
  match ← make with
  | some own =>
    setItem p (.key own)
    return 1
  | none =>
    if before == .null then
      store to_ Ptr.null
      freeItem p
    return 0

/-- What the key of a context gives to one that is made with it (`…_gen_set_template`): its domain or its curve. Nothing for a key that has no curve. -/
def withTemplate (own : Making) : KeyData → Option Making
  | .ffc key => some { own with domain := some key.domain }
  | .ec key => key.group.map fun group => { own with curve := some group }
  | _ => some own

/-- `EVP_PKEY_paramgen(3)`, `EVP_PKEY_keygen(3)` -/
def make (operation : Nat) (p to_ : Ptr) : M Int32 := do
  let own ← operationAt p
  let .making making := own.state | refuse notInitialized (-1)
  if own.operation ≠ operation then return ← refuse notInitialized (-1)
  into to_ do
    let making? ← if own.key == .null then pure (some making) else withTemplate making <$> (·.data) <$> keyAt own.key
    let some making := making? | return none
    let kind ← kindOf own
    let says := (Gen.keys[kind]?).getD default
    let made ← telling 233 s!"{says.names.headD ""} key generation:{says.description}" Option.isNone (KeyMaking.make (← familyOf own) making own.library)  -- `EVP_R_PROVIDER_KEYMGMT_FAILURE`
    made.mapM (KeyItems.assigned kind)

/-- `EVP_PKEY_fromdata_init(3)` -/
def beginFromData (p : Ptr) : M Int32 := do
  if p == .null then return ← refuse notForThisKind (-2)
  put p { ← operationAt p with operation := fromData, state := .none }
  return 1
/-- `EVP_PKEY_fromdata(3)` -/
def ofData (p to_ : Ptr) (selection : Int32) (parameters : Ptr) : M Int32 := do
  if p == .null then return ← refuse notForThisKind (-2)
  let own ← operationAt p
  if own.operation ≠ fromData then return ← refuse notForThisKind (-2)
  into to_ do
    let kind ← kindOf own
    let made ← Keys.ofParameters kind own.library selection.toNatClampNeg (← given parameters)
    made.mapM (KeyItems.assigned kind)

/-! ## Checks: [`pmeth_check.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/pmeth_check.c) -/

/-- `EVP_PKEY_check(3)`, `EVP_PKEY_private_check(3)`, `EVP_PKEY_public_check(3)`, `EVP_PKEY_public_check_quick(3)` -/
def check (selection : Nat) (isQuick : Bool) (p : Ptr) : M Int32 := do
  let own ← operationAt p
  if own.key == .null then return ← refuse noKey
  return ofBool (← KeyChecks.isRight (← kindOf own) own.library (← keyAt own.key).data selection isQuick)

/-! ## Signatures of digests: [`signature.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/signature.c) -/

/-- Whether an algorithm takes a message only as a whole, and no digest of it: ML-DSA and SLH-DSA. -/
def takesOnlyMessages (family : Family) : Bool := family matches .mlDsa _ | .slhDsa ..

/-- `EVP_PKEY_sign_init(3)`, `EVP_PKEY_verify_init(3)`, `EVP_PKEY_verify_recover_init(3)` -/
def beginSignature (operation : Nat) (p : Ptr) : M Int32 := do
  if p == .null then return ← refuse nullGiven (-1)
  let own := { ← operationAt p with operation, state := .none }
  let ends (answer : Int32) : M Int32 := do
    put p { own with operation := 0 }
    return answer
  if own.key == .null then
    raise ofDigests noKey
    return ← ends 0
  let some place ← algorithmFor .signature own
    | put p own
      refuse notForThisKind (-2)
  let family ← familyOf own
  if takesOnlyMessages family || (operation = Signing.toRecover && !family matches .rsa _) then
    let what := if operation = Signing.toSign then "sign_init" else if operation = Signing.toVerify then "verify_init" else "verify_recover_init"
    raise ofDigests 237 (saying Gen.signatures place what)  -- `EVP_R_PROVIDER_SIGNATURE_NOT_SUPPORTED`
    return ← ends (-2)
  let (isRight, state) ← Signing.beginDigest family own.library (some (← keyAt own.key).data) operation [] (← Signing.start family own.properties)
  if !isRight then return ← ends 0
  put p { own with state := .signature place state }
  return 1

/-- A step of a signature that has begun as one of these operations. A failure is told after all that the algorithm says of it. -/
def onSignature (operations : List Nat) (what : String) (p : Ptr) (step : Family → SignatureState → M (Int32 × SignatureState)) : M Int32 := do
  if p == .null then return ← refuse nullGiven (-1)
  let own ← operationAt p
  if own.operation ∉ operations then return ← refuse notInitialized (-1)
  let .signature place state := own.state | refuse notForThisKind (-2)
  let (answer, state) ← step (← familyOf own) state
  put p { own with state := .signature place state }
  if answer ≤ 0 then raise ofDigests 234 (saying Gen.signatures place what)  -- `EVP_R_PROVIDER_SIGNATURE_FAILURE`
  return answer

/-- The room at a place, by the number at another one, and no room without a place. -/
def roomAt (to_ size : Ptr) : M (Option Nat) := do if to_ == .null then return none else return some (← load UInt64 size).toNat
/-- Puts what somebody has asked for at its place, and its length at the other one. -/
def give (to_ size : Ptr) (own : Option (Nat × Option ByteArray)) : M Int32 := do
  let some (n, bytes) := own | return 0
  if let some bytes := bytes then putBytes to_ bytes
  store size (UInt64.ofNat n)
  return 1

/-- `EVP_PKEY_sign(3)` -/
def sign (p to_ size data : Ptr) (n : UInt64) : M Int32 := onSignature [Signing.toSign, Signing.toSignMessage] "sign" p fun family state => do
  let room ← roomAt to_ size
  let (own, state) ← Signing.signAtOnce family room (← if room.isNone then pure .empty else readBytes data n.toNat) state
  return (← give to_ size own, state)
/-- `EVP_PKEY_verify(3)` -/
def verify (p signature : Ptr) (size : UInt64) (data : Ptr) (n : UInt64) : M Int32 := onSignature [Signing.toVerify, Signing.toVerifyMessage] "verify" p fun family state => do
  Signing.verifyAtOnce family (← readBytes signature size.toNat) (← readBytes data n.toNat) state
/-- `EVP_PKEY_verify_recover(3)` -/
def recover (p to_ size signature : Ptr) (n : UInt64) : M Int32 := onSignature [Signing.toRecover] "verify_recover" p fun _ state => do
  let .rsa own := state | undefined "what is in a signature that is none of RSA"
  match ← roomAt to_ size with
  | none =>
    store size (UInt64.ofNat (← RsaOperations.modulusOf (own.key.getD {})).2)
    return (1, state)
  | some room =>
    let (found, own) ← (Signing.recoverRsa (some room) (← readBytes signature n.toNat)).run own
    return (← give to_ size (found.map Signing.whole), .rsa own)

/-! ## Ciphers: [`asymcipher.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/asymcipher.c) -/

/-- `EVP_PKEY_encrypt_init(3)`, `EVP_PKEY_decrypt_init(3)` -/
def beginCipher (operation : Nat) (p : Ptr) : M Int32 := do
  if p == .null then return ← refuse notForThisKind (-2)
  let own := { ← operationAt p with operation, state := .none }
  if own.key == .null then
    put p { own with operation := 0 }
    return ← refuse noKey
  let some place ← algorithmFor .encryption own
    | put p own
      refuse notForThisKind (-2)
  let (isRight, state) ← (Agreeing.beginEncryption own.library (← keyAt own.key).data operation []).run {}
  put p (if isRight then { own with state := .encryption place state } else { own with operation := 0 })
  return ofBool isRight

/-- What an operation gives, at the place for it. -/
def deliver (to_ size : Ptr) (own : Agreeing.Outcome) : M Int32 := match own with
  | .ok own => give to_ size (some own)
  | .error own => return own.answer

/-- `EVP_PKEY_encrypt(3)`, `EVP_PKEY_decrypt(3)` -/
def cipher (operation : Nat) (p to_ size data : Ptr) (n : UInt64) : M Int32 := do
  if p == .null then return ← refuse notForThisKind (-2)
  let own ← operationAt p
  if own.operation ≠ operation then return ← refuse notInitialized (-1)
  let .encryption place state := own.state | refuse notForThisKind (-2)
  let isEncryption := operation = Agreeing.toEncrypt
  telling 232 (saying Gen.encryptions place (if isEncryption then "encrypt" else "decrypt")) (· ≤ 0) do  -- `EVP_R_PROVIDER_ASYM_CIPHER_FAILURE`
    let room ← roomAt to_ size
    let text ← if room.isNone then pure .empty else readBytes data n.toNat
    let (given, state) ← ((if isEncryption then Agreeing.encrypt else Agreeing.decrypt) own.library room text).run state
    put p { own with state := .encryption place state }
    deliver to_ size given

/-! ## Agreement: [`exchange.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/exchange.c) -/

/-- `EVP_PKEY_derive_init(3)`. A context without a key gets an empty one. What its algorithm refuses is a beginning all the same. -/
def beginDerivation (p : Ptr) : M Int32 := do
  if p == .null then return ← refuse nullGiven (-2)
  let own := { ← operationAt p with operation := toDerive, state := .none }
  let own ← if own.key != .null then pure own else do
    let key ← newItem (.key { kind := own.kind, data := Keys.emptyOf (← familyOf own) })
    pure { own with key }
  let some place ← algorithmFor .exchange own
    | put p own
      refuse notForThisKind (-2)
  let (isRight, state) ← (Agreeing.beginExchange (← familyOf own) (← keyAt own.key).data []).run {}
  put p { own with state := .exchange place state }
  return ofBool isRight

/-- `EVP_PKEY_derive_set_peer(3)`: the public half of the other key has to be right. -/
def setPeer (p peer : Ptr) : M Int32 := do
  if p == .null then return ← refuse nullGiven (-1)
  let own ← operationAt p
  let .exchange place state := own.state | refuse notForThisKind (-2)
  let checked ← ofKey own.library peer own.properties
  if checked == .null then return -1
  let isRight ← check publicPart false checked
  free checked
  if isRight ≤ 0 then return -1
  let other ← keyAt peer
  if other.kind ≠ own.kind then return ← refuse notForThisKind (-2)
  let (isRight, state) ← (Agreeing.setPeer other.data).run state
  if !isRight then return 0
  let _ ← shareItem peer
  freeItem own.peer
  put p { own with peer, state := .exchange place state }
  return 1

/-- `EVP_PKEY_derive(3)` -/
def derive (p to_ size : Ptr) : M Int32 := do
  if p == .null || size == .null then return ← refuse nullGiven (-1)
  let own ← operationAt p
  if own.operation ≠ toDerive then return ← refuse notInitialized (-1)
  let .exchange place state := own.state | refuse notForThisKind (-2)
  let (given, state) ← (Agreeing.derive (← roomAt to_ size)).run state
  put p { own with state := .exchange place state }
  deliver to_ size given

/-! ## Encapsulation: [`kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/kem.c) -/

/-- `EVP_PKEY_encapsulate_init(3)`, `EVP_PKEY_decapsulate_init(3)` -/
def beginEncapsulation (operation : Nat) (p parameters : Ptr) : M Int32 := do
  if p == .null then return ← refuse notBegun
  let own := { ← operationAt p with operation, state := .none }
  let ends (answer : Int32) : M Int32 := do
    put p { own with operation := 0 }
    return answer
  if own.key == .null then
    raise ofDigests noKey
    return ← ends 0
  -- The library context is asked, and then the provider of the key: each says that it has none.
  let ask := fetch .encapsulation (nameFor .encapsulation (← kindOf own)) own.properties own.library
  let some place ← (do match ← ask with | some place => return some place | none => ask)
    | raise ofDigests notForThisKind
      ends (-2)
  let (answer, state) ← (Agreeing.beginEncapsulation (← familyOf own) (← keyAt own.key).data operation (← given parameters)).run {}
  if answer ≤ 0 then return ← ends answer
  put p { own with state := .encapsulation place state }
  return 1

def lengthAt (p : Ptr) : M (Option Nat) := if p == .null then return none else return some (← load UInt64 p).toNat

/-- `EVP_PKEY_encapsulate(3)`: a secret and its ciphertext, or how long both are. -/
def encapsulate (p to_ size secret secretSize : Ptr) : M Int32 := do
  if p == .null then return 0
  let own ← operationAt p
  if own.operation ≠ Agreeing.toEncapsulate then return ← refuse notInitialized (-1)
  let .encapsulation place state := own.state | refuse notForThisKind (-2)
  if to_ != .null && secret == .null then return 0
  let rooms ← if to_ == .null then pure none else do
    let (first, second) := (← lengthAt size, ← lengthAt secretSize)
    pure (some (first, second))
  let (given, state) ← (Agreeing.encapsulate (← familyOf own) rooms).run state
  put p { own with state := .encapsulation place state }
  match given with
  | .error answer => return answer
  | .ok (n, secretN, both) =>
    if both.isNone && size == .null && secretSize == .null then return 0
    if let some (ciphertext, agreed) := both then
      putBytes to_ ciphertext
      putBytes secret agreed
    if size != .null then store size (UInt64.ofNat n)
    if secretSize != .null then store secretSize (UInt64.ofNat secretN)
    return 1

/-- `EVP_PKEY_decapsulate(3)` -/
def decapsulate (p secret size data : Ptr) (n : UInt64) : M Int32 := do
  if p == .null || data == .null || n == 0 || (secret == .null && size == .null) then return 0
  let own ← operationAt p
  if own.operation ≠ Agreeing.toDecapsulate then return ← refuse notInitialized (-1)
  let .encapsulation place state := own.state | refuse notForThisKind (-2)
  let room ← if secret == .null then pure none else lengthAt size
  let (given, state) ← (Agreeing.decapsulate (← familyOf own) (secret == .null) room (← readBytes data n.toNat)).run state
  put p { own with state := .encapsulation place state }
  let (answer, n, bytes) : Int32 × Option Nat × Option ByteArray := match given with
    | .error own => (own.answer, own.left.map (·.size), own.left)
    | .ok (n, bytes) => (1, some n, bytes)
  if let some bytes := bytes then putBytes secret bytes
  if let some n := n then if size != .null then store size (UInt64.ofNat n)
  return answer

end NodeHost.Openssl.KeyContexts
