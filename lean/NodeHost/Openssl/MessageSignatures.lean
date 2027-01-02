import NodeHost.Openssl.KeySettings

/-!
# Signatures of messages

EVP_DigestSignInit(3), EVP_DigestVerifyInit(3) and what follows them: a context of a digest has the context of a key, in which the provider hashes the message and signs it. When such a context begins anew without a key, and which errors say that a step has failed, is in
[`crypto/evp/m_sigver.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/m_sigver.c); what the functions for digests do with such a context is in [`crypto/evp/digest.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/digest.c).
-/

namespace NodeHost.Openssl.MessageSignatures

open Node.Cpp
open KeyContexts (operationAt put refuse noKey notBegun toSignAll toVerifyAll saying telling)

/-- `EVP_R_FINAL_ERROR`, `EVP_R_UPDATE_ERROR`, `EVP_R_PROVIDER_SIGNATURE_FAILURE`, `EVP_R_PROVIDER_SIGNATURE_NOT_SUPPORTED` -/
def endFailed : Nat := 188
def moreFailed : Nat := 189
def stepFailed : Nat := 234
def noSuchStep : Nat := 237

/-- The digest that a key names, when somebody has named none: the one that it has to have, or the usual one (`evp_keymgmt_util_get_deflt_digest_name`). An empty name stands for none. -/
def digestOf (kind : Nat) (data : KeyData) : M (Option String) := do
  let some says ← Keys.says (← Keys.familyAt kind) data | return none
  return match says.lookup "mandatory-digest" <|> says.lookup "default-digest" with
    | some (.text own) => if own.isEmpty then none else some own
    | _ => none

/-- `do_sigver_init`: for signing, or for verifying, with a digest of the library or the name of one. A context that has begun already goes on with its key and its algorithm when somebody gives neither. -/
def beginning (verifies : Bool) (p inner digest : Ptr) (name : Option String) (library properties key : Ptr) (words : List Parameter) : M Int32 := do
  let own := { ← Digests.hashingAt p with hasEnded := false, state := none }
  let before := own.signing
  let context ← if before != .null then pure before else do
    let query ← if properties == .null then pure none else some <$> C.pathAt properties
    KeyContexts.ofKey (← contextOf library) key query
  let own := { own with signing := context }
  Digests.change p own
  if context == .null then return 0
  let signing ← operationAt context
  let operation := if verifies then toVerifyAll else toSignAll
  let fails (signing : KeyContext) : M Int32 := do
    put context { signing with operation := 0, state := .none }
    return 0
  if signing.key == .null then
    raise ofDigests noKey
    return ← fails signing
  let goesOn := before != .null && key == .null && signing.operation = operation && !(signing.state matches .none)
  let query ← if properties == .null then pure signing.properties else some <$> C.pathAt properties
  let data := (← KeyItems.keyAt signing.key).data
  let family ← KeyContexts.familyOf signing
  let signing ← if goesOn then pure signing else do
    let some place ← KeyContexts.algorithmFor .signature signing
      | put context { signing with state := .none }
        return ← refuse KeyContexts.notForThisKind
    pure { signing with operation, state := .signature place (← Signing.start family query) }
  put context signing
  let .signature place state := signing.state | undefined "a signature without an algorithm"
  if inner != .null then store inner context
  let known (name : String) : Option String := if name = "UNDEF" then none else some name
  -- The name of the digest, and what the context says that it was given.
  let (name, own) ← if digest != .null then do
      pure (name <|> known (← Digests.says digest).name, { own with given := digest })
    else do
      let name ← match name with
        | some name => pure (some name)
        | none =>
          if goesOn then (if own.given == .null then pure none else return known (← Digests.says own.given).name)
          else digestOf (← KeyContexts.kindOf signing) data
      match name with
      | none => pure (none, own)
      | some name =>
        let _ ← mark
        let found ← fetch .digest name query signing.library
        let given ← match found with
          | some place => pure (constant providedDigest place)
          | none => match ← olderBy .digest olderDigestPlaces name with
            | some place => pure (constant olderDigest place)
            | none => pure .null
        if given == .null then clearMark else let _ ← popToMark
        pure (some name, { own with given, digest := found })
  Digests.change p own
  if name.isSome && own.given == .null then
    raise ofDigests notBegun
    return ← fails signing
  let (isRight, state) ← Signing.beginWhole family signing.library name (if goesOn then none else some data) verifies words state
  put context { signing with state := .signature place state }
  if isRight then return 1
  if name.isSome then return 0
  if digest == .null then raise ofDigests 158  -- `EVP_R_NO_DEFAULT_DIGEST`
  raise ofDigests stepFailed (saying Gen.signatures place (if verifies then "digest_verify_init" else "digest_sign_init"))
  fails signing

/-- `EVP_DigestSignInit(3)`, `EVP_DigestVerifyInit(3)` -/
def beginWith (verifies : Bool) (p inner digest engine key : Ptr) : M Int32 := do
  if engine != .null then undefined "an engine, and nobody has one"
  beginning verifies p inner digest none .null .null key []
/-- `EVP_DigestSignInit_ex(3)`, `EVP_DigestVerifyInit_ex(3)` -/
def beginByName (verifies : Bool) (p inner name library properties key parameters : Ptr) : M Int32 := do
  beginning verifies p inner .null (← if name == .null then pure none else some <$> C.pathAt name) library properties key (← given parameters)

/-- The signature of a context that is on its way for this operation: its algorithm's place, its family and its state. -/
def signatureAt (own : Hashing) (operation : Nat) : M (Option (KeyContext × Nat × SignatureState)) := do
  if own.signing == .null then return none
  let signing ← operationAt own.signing
  match signing.state with
  | .signature place state => return if signing.operation = operation then some (signing, place, state) else none
  | _ => return none

/-- `EVP_DigestSignUpdate(3)`, `EVP_DigestVerifyUpdate(3)`; a context that has no such operation on its way hashes. -/
def moreFor (operation : Nat) (p data : Ptr) (n : UInt64) : M Int32 := do
  let own ← Digests.hashingAt p
  if own.hasEnded then return ← refuse moreFailed
  let some (signing, place, state) ← signatureAt own operation | Digests.update p data n
  let what := saying Gen.signatures place (if operation = toSignAll then "digest_sign_update" else "digest_verify_update")
  if state matches .pure _ then return ← refuse noSuchStep 0 what
  telling stepFailed what (· ≤ 0) do
    let (isRight, state) ← Signing.more (← readBytes data n.toNat) state
    put own.signing { signing with state := .signature place state }
    return KeyContexts.ofBool isRight
def more : (p data : Ptr) → (n : UInt64) → M Int32 := moreFor toSignAll

/-- `EVP_DigestSignFinal(3)`: the signature of what has come, which changes nothing, so that more can come and be signed again. -/
def signEnd (p to_ size : Ptr) : M Int32 := do
  let own ← Digests.hashingAt p
  if own.hasEnded then return ← refuse endFailed
  let some (_, place, state) ← signatureAt own toSignAll | refuse notBegun
  if state matches .pure _ then return ← refuse noSuchStep 0 (saying Gen.signatures place "digest_sign_final")
  telling stepFailed (saying Gen.signatures place "digest_sign_final") (· == 0) do
    let (given, after) ← Signing.signEnd (← KeyContexts.roomAt to_ size) state
    -- Only the question for the size is asked of the context itself.
    if to_ == .null then put own.signing { ← operationAt own.signing with state := .signature place after }
    KeyContexts.give to_ size given

/-- `EVP_DigestSign(3)`: the whole message at once. -/
def sign (p to_ size data : Ptr) (n : UInt64) : M Int32 := do
  let own ← Digests.hashingAt p
  if own.signing == .null then return ← refuse notBegun
  if own.hasEnded then return ← refuse endFailed
  let inSteps : M Int32 := do
    if to_ != .null then if (← more p data n) ≤ 0 then return 0
    signEnd p to_ size
  let some (signing, place, state) ← signatureAt own toSignAll | inSteps
  if !(state matches .pure _) then return ← inSteps
  if to_ != .null then Digests.change p { own with hasEnded := true }
  telling stepFailed (saying Gen.signatures place "digest_sign") (· ≤ 0) do
    let room ← KeyContexts.roomAt to_ size
    let (given, state) ← Signing.signAtOnce (← KeyContexts.familyOf signing) room (← if room.isNone then pure .empty else readBytes data n.toNat) state
    put own.signing { signing with state := .signature place state }
    KeyContexts.give to_ size given

/-- `EVP_DigestVerify(3)`: the whole message at once. -/
def verify (p signature : Ptr) (size : UInt64) (data : Ptr) (n : UInt64) : M Int32 := do
  let own ← Digests.hashingAt p
  if own.signing == .null then return ← refuse notBegun (-1)
  if own.hasEnded then return ← refuse endFailed
  if let some (signing, place, state) ← signatureAt own toVerifyAll then
    if state matches .pure _ then
      Digests.change p { own with hasEnded := true }
      return ← telling stepFailed (saying Gen.signatures place "digest_verify") (· ≤ 0) do
        let (answer, state) ← Signing.verifyAtOnce (← KeyContexts.familyOf signing) (← readBytes signature size.toNat) (← readBytes data n.toNat) state
        put own.signing { signing with state := .signature place state }
        return answer
  if (← moreFor toVerifyAll p data n) ≤ 0 then return -1
  -- `EVP_DigestVerifyFinal(3)`: what has come stays as it is.
  let some (_, place, state) ← signatureAt own toVerifyAll | refuse notBegun
  telling stepFailed (saying Gen.signatures place "digest_verify_final") (· == 0) do return (← Signing.verifyEnd (← readBytes signature size.toNat) state).1

/-! ## The context of a digest that has one of a key -/

/-- The signature that a context has on its way, which then gets what the functions for digests are asked. -/
def onItsWay (p : Ptr) : M (Option Nat) := do
  let own ← Digests.hashingAt p
  if (← signatureAt own toSignAll).isSome then return some toSignAll
  return if (← signatureAt own toVerifyAll).isSome then some toVerifyAll else none
/-- `EVP_DigestInit_ex(3)` -/
def beginDigest (p digest engine : Ptr) : M Int32 := do match ← onItsWay p with
  | some operation => beginWith (operation = toVerifyAll) p .null digest engine .null
  | none => Digests.begin_ p digest engine
/-- `EVP_DigestUpdate(3)` -/
def moreOfDigest (p data : Ptr) (n : UInt64) : M Int32 := do
  if n == 0 then return 1
  match ← onItsWay p with
  | some operation => moreFor operation p data n
  | none => Digests.update p data n

/-- `EVP_MD_CTX_free(3)` -/
def free (p : Ptr) : M Unit := do
  if p == .null then return
  KeyContexts.free (← Digests.hashingAt p).signing
  freeItem p

/-- `EVP_MD_CTX_copy(3)`: the signature is copied too. -/
def copy (to_ from_ : Ptr) : M Int32 := do
  if to_ != .null then KeyContexts.free (← Digests.hashingAt to_).signing
  let answer ← Digests.copy to_ from_
  if answer == 0 || from_ == .null then return answer
  let own ← Digests.hashingAt to_
  if own.signing != .null then Digests.change to_ { own with signing := ← KeyContexts.copy own.signing }
  return answer

end NodeHost.Openssl.MessageSignatures
