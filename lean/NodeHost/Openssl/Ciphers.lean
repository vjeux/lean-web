import NodeHost.Openssl.Modes

/-!
# OpenSSL's ciphers

`EVP_EncryptInit(3)` over the ciphers of `NodeHost.Openssl.Modes`. As with digests, a cipher is known by the older functions (`EVP_get_cipherbyname(3)`) and from the provider (`EVP_CIPHER_fetch(3)`), and an older one leads to the
provider's of the same name once it is used. What the page leaves open is from the library's own files: what a context does in [`crypto/evp/evp_enc.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_enc.c), and what a cipher says of itself in
[`crypto/evp/evp_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_lib.c). `NodeHost.Calls.CiphersTest` holds it to the release.
-/

namespace NodeHost.Openssl.Ciphers

open Node.Cpp (M Ptr load store undefined unsupported)

/-- The reasons of this part, `EVP_R_…` of `openssl/evperr.h`. -/
def invalidKeyLength : Nat := 130
def noCipherSet : Nat := 131
def controlNotImplemented : Nat := 133
def updateError : Nat := 189
def invalidLength : Nat := 221

/-! ## The older ones, and those of the provider -/

/-- What the library adds when it begins, where a name that leads to another one is no cipher, and behind it `EVP_enc_null(3)`. -/
def older : Array (Option Cipher) := (Gen.addedCiphers.map fun
  | .method own => some (ofOlderCipher own)
  | .alias .. => none).toArray.push (some (ofOlderCipher Gen.nullCipher))

def provided : Array Gen.Cipher := Gen.ciphers.toArray

/-- `EVP_get_cipherbyname(3)` -/
def byName (name : Ptr) : M Ptr := do match ← olderBy .cipher olderCipherPlaces (← C.pathAt name) with
  | some i => return constant olderCipher i
  | none => return .null
/-- `EVP_enc_null(3)` -/
def null : Ptr := constant olderCipher (older.size - 1)

/-- `EVP_CIPHER_do_all_sorted` in [`crypto/evp/names.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/names.c): a name that leads to another one comes without a cipher, and with the other one. -/
def allByName (call : (f own from_ to_ data : Ptr) → M Unit) (f data : Ptr) : M Unit := do
  for own in olderInOrder .cipher do
    let from_ ← textOf own.name
    match own.leads with
    | .inl i => call f (constant olderCipher i) from_ .null data
    | .inr to_ => call f .null from_ (← textOf to_) data

/-- `EVP_CIPHER_fetch(3)`: nobody gives one back, for it is always the same. -/
def fetch (library name query : Ptr) : M Ptr := do match fetched? providedCipher (← fetched providedCipher .cipher library name query) with
  | some own => return constant providedCipher own.place
  | none => return .null

/-- `EVP_CIPHER_do_all_provided(3)` -/
def allProvided (call : (f own data : Ptr) → M Unit) (library f data : Ptr) : M Unit := do for i in ← inOrder .cipher (← contextOf library) do call f (constant providedCipher i) data

/-! ## What they say of themselves -/

/-- What a pointer leads to, if it is a cipher. -/
def says? (own : Ptr) : Option Cipher := match constant? olderCipher own with
  | some i => (older[i]?).join
  | none => (constant? providedCipher own).bind (ciphers[·]?)
def says (own : Ptr) : M Cipher := match says? own with
  | some says => return says
  | none => undefined "a cipher that is none"
/-- Something that a cipher says, and something else for none. -/
@[inline] def orNone {α : Type} (own : Ptr) (none_ : α) (f : Cipher → α) : M α := if own == .null then return none_ else return f (← says own)

/-- `EVP_CIPHER_get_block_size(3)` and the others. That a key has no length for no cipher nobody says. -/
def blockSize (own : Ptr) : M Int32 := orNone own 0 fun own => Int32.ofNat own.blockSize
def vectorSize (own : Ptr) : M Int32 := orNone own 0 fun own => Int32.ofNat own.ivSize
def keySize (own : Ptr) : M Int32 := return Int32.ofNat (← says own).keySize
def flags (own : Ptr) : M UInt64 := orNone own 0 fun own => UInt64.ofNat own.flags
def type (own : Ptr) : M Int32 := orNone own 0 fun own => Int32.ofNat own.nid
/-- `EVP_CIPHER_get_mode(3)`: the bits of the flags that have it. -/
def mode (own : Ptr) : M Int32 := return ((← flags own) &&& 0xF0007).toUInt32.toInt32
/-- `EVP_CIPHER_get0_name(3)`: the first one of its list, and of an older one the short name of its object. -/
def name (own : Ptr) : M Ptr := do textOf (← says own).name
/-- `EVP_CIPHER_get0_provider(3)`: an older one has none. -/
def providerOf (own : Ptr) : M Ptr := do
  let _ ← says own
  return if (constant? providedCipher own).isSome then provider else .null
/-- `EVP_CIPHER_is_a(3)`: whether both names have one number, as with digests. -/
def isA (own name : Ptr) : M Int32 := do
  if own == .null then return 0
  let names ← names
  return if names.number (← C.pathAt name) = names.number (← says own).name then 1 else 0
/-- `EVP_CIPHER_names_do_all(3)`: an older one has no names to say. -/
def allNames (call : (f name data : Ptr) → M Unit) (own f data : Ptr) : M Int32 := do
  let says ← says own
  let names ← names
  if (constant? providedCipher own).isSome then
    for name in names.named (names.number says.name) do call f (← textOf name) data
  return 1

/-! ## A cipher on its way: what becomes of what a context has -/

/-- What a context has for its cipher, and what the provider says of that. -/
def stateOf (own : Ciphering) : M (CipherState × Gen.Cipher) := match own.state, own.cipher.bind (provided[·]?) with
  | some state, some about => return (state, about)
  | _, _ => undefined "a context without a cipher"

/-- `EVP_CIPHER_CTX_get_key_length(3)`: the cipher is asked once, and then what it said counts. -/
def keyLength (own : Ciphering) : M (Ciphering × Nat) := do
  if own.cipher.isNone then return (own, 0)
  if own.keyLength > 0 then return (own, own.keyLength.toNatClampNeg)
  let n := Modes.keySize (← stateOf own).1
  return ({ own with keyLength := Int32.ofNat n }, n)
/-- `EVP_CIPHER_CTX_get_iv_length(3)`, in the same way. -/
def vectorLength (own : Ciphering) : M (Ciphering × Nat) := do
  if own.cipher.isNone then return (own, 0)
  if own.vectorLength ≥ 0 then return (own, own.vectorLength.toNatClampNeg)
  let (state, about) ← stateOf own
  let n := (Modes.vectorSize state).getD (about.ivBits / 8)
  return ({ own with vectorLength := Int32.ofNat n }, n)

/-- Parameters for the cipher (`evp_do_ciph_ctx_setparams`), and whether all went well. -/
def tellOn (own : Ciphering) (words : List Parameter) : M (Ciphering × Bool) := do
  if own.cipher.isNone then return (own, false)
  let (state, about) ← stateOf own
  let (state, isRight) ← Modes.set state about words
  return ({ own with state := some state }, isRight)

/-- `EVP_CIPHER_CTX_set_padding(3)` -/
def padOn (own : Ciphering) (pads : Int32) : M (Ciphering × Bool) :=
  tellOn { own with flags := if pads == 0 then own.flags ||| 0x100 else own.flags &&& ~~~0x100 } [⟨"padding", typeOfUnsigned, some (Crypto.ofNatLE 4 pads.toUInt32.toNat), 4⟩]

/-- `EVP_CipherInit_ex(3)`, by `evp_cipher_init_internal`. A cipher that comes to a context that has one begins with nothing of that but its direction and its flags, and an older one is fetched by the name of its object, `EVP_enc_null(3)` as
`NULL`, without any query. The key and the vector are as long as the context says by then, and are read with that length. -/
def beginOn (own : Ciphering) (cipher : Ptr) (key vector : Option (Nat → M ByteArray)) (encrypts : Int32) : M (Ciphering × Bool) := do
  let encrypts := if encrypts == -1 then own.encrypts else encrypts != 0
  let own := { own with encrypts }
  if cipher == .null && own.cipher.isNone then
    raise ofDigests noCipherSet
    return (own, false)
  let own ← if cipher == .null then pure own else do
    let own : Ciphering := if own.cipher.isSome then { encrypts, flags := own.flags } else own
    let i ← match constant? providedCipher cipher with
      | some i => pure i
      | none =>
        let says ← says cipher
        let some i ← Openssl.fetch .cipher (if says.nid = 0 then "NULL" else says.name) (some "") | return (own, false)
        pure i
    pure { own with cipher := some i }
  let some about := own.cipher.bind (provided[·]?) | undefined "a cipher that is none"
  let own := { own with state := own.state <|> some (Modes.new about) }
  let (own, isRight) ← if own.flags &&& 0x100 != 0 then padOn own 0 else pure (own, true)
  if !isRight then return (own, false)
  let (own, key) ← match key with
    | none => pure (own, none)
    | some read => do
      let (own, n) ← keyLength own
      pure (own, some (← read n))
  let (own, vector) ← match vector with
    | none => pure (own, none)
    | some read => do
      let (own, n) ← vectorLength own
      pure (own, some (← read n))
  let (state, isRight) ← Modes.begin_ (← stateOf own).1 about key vector encrypts
  return ({ own with state := some state }, isRight)

/-- What an update or an end gives, unless it says a length that no `int` has. -/
def sized (own : Ciphering) (state : CipherState) (done : Modes.Given) (tooLong : Nat) : M (Ciphering × Modes.Given) := do
  let own := { own with state := some state }
  if done.any (·.2 ≥ 2 ^ 31) then
    raise ofDigests tooLong
    return (own, none)
  return (own, done)

/-- `EVP_CipherUpdate(3)`: a text of so many bytes, or bits, and whether there is a place for what comes out. -/
def updateOn (own : Ciphering) (text : Option ByteArray) (n : Nat) (hasPlace : Bool) : M (Ciphering × Modes.Given) := do
  if own.cipher.isNone then
    raise ofDigests noCipherSet
    return (own, none)
  let (state, about) ← stateOf own
  let (state, done) ← Modes.update state about text n hasPlace
  sized own state done updateError
/-- `EVP_CipherFinal_ex(3)` -/
def finalOn (own : Ciphering) : M (Ciphering × Modes.Given) := do
  if own.cipher.isNone then
    raise ofDigests noCipherSet
    return (own, none)
  let (state, about) ← stateOf own
  let (state, done) ← Modes.final state about
  sized own state done 188  -- `EVP_R_FINAL_ERROR`

/-- `EVP_CTRL_AEAD_SET_IVLEN`: a length for the vector. -/
def lengthOn (own : Ciphering) (n : Int32) : M (Ciphering × Bool) := do
  if own.cipher.isNone then
    raise ofDigests noCipherSet
    return (own, false)
  if n < 0 then return (own, false)
  if own.vectorLength == n then return (own, true)
  tellOn { own with vectorLength := -1 } [ofNumber "ivlen" n.toNatClampNeg]
/-- `EVP_CTRL_AEAD_GET_TAG`: the tag that was made, of so many bytes. -/
def tagOn (own : Ciphering) (n : Nat) : M (Ciphering × Option ByteArray) := do
  let (state, _) ← stateOf own
  let (state, tag) ← Modes.tag state n
  return ({ own with state := some state }, tag)

/-! ## The same for a context that somebody has -/

def cipheringAt (context : Ptr) : M Ciphering := do match ← itemAt context with
  | .ciphering own => return own
  | _ => undefined "a context of a cipher that is none"
def change (context : Ptr) (own : Ciphering) : M Unit := setItem context (.ciphering own)
@[inline] def onContext {α : Type} (context : Ptr) (f : Ciphering → M (Ciphering × α)) : M α := do
  let (own, done) ← f (← cipheringAt context)
  change context own
  return done
def ofBool (isRight : Bool) : Int32 := if isRight then 1 else 0

/-- `EVP_CIPHER_CTX_new(3)` -/
def newContext : M Ptr := newItem (.ciphering {})
/-- `EVP_CIPHER_CTX_reset(3)` -/
def reset (context : Ptr) : M Int32 := do
  if context != .null then change context {}
  return 1

/-- `EVP_CIPHER_CTX_get0_cipher(3)` -/
def cipherOf (context : Ptr) : M Ptr := if context == .null then return .null else return ((← cipheringAt context).cipher.map (constant providedCipher)).getD .null
def contextBlockSize (context : Ptr) : M Int32 := do blockSize (← cipherOf context)
def contextType (context : Ptr) : M Int32 := do type (← cipherOf context)

/-- `EVP_CIPHER_CTX_set_padding(3)`. The page says that it always gives 1; without a cipher it gives 0. -/
def setPadding (context : Ptr) (pads : Int32) : M Int32 := ofBool <$> onContext context (padOn · pads)
def tell (context : Ptr) (words : List Parameter) : M Int32 := ofBool <$> onContext context (tellOn · words)

/-- `EVP_CIPHER_CTX_set_flags(3)`: the cipher hears of only one, that the length of a text is in bits. Node sets the one that allows a key wrap, which nobody asks for any more. -/
def setFlags (context : Ptr) (more : Int32) : M Unit := do
  let own ← cipheringAt context
  change context { own with flags := own.flags ||| more.toUInt32 }
  if more.toUInt32 &&& 0x2000 != 0 && own.flags &&& 0x2000 == 0 then let _ ← tell context [⟨"use-bits", typeOfUnsigned, some (Crypto.ofNatLE 4 1), 4⟩]

/-- `EVP_CipherInit_ex(3)` -/
def begin_ (context cipher engine key vector : Ptr) (encrypts : Int32) : M Int32 := do
  if engine != .null then undefined "an engine, and nobody has one"
  let reader (p : Ptr) : Option (Nat → M ByteArray) := if p == .null then none else some (readBytes p)
  ofBool <$> onContext context (beginOn · cipher (reader key) (reader vector) encrypts)

/-- What an update or an end gives, written where somebody wants it. -/
def give (to_ size : Ptr) (done : Modes.Given) : M Int32 := do
  let some (out, n) := done | return 0
  putBytes to_ out
  store size (Int32.ofNat n)
  return 1

/-- `EVP_CipherUpdate(3)` -/
def update (context to_ size from_ : Ptr) (n : Int32) : M Int32 := do
  if n < 0 then
    raise ofDigests invalidLength
    return 0
  if size == .null then
    raise ofDigests (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
    return 0
  store size (0 : Int32)
  let own ← cipheringAt context
  let isOfBits := match own.state, own.cipher.bind (provided[·]?) with
    | some state, some about => Modes.takesBits state about
    | _, _ => false
  let text ← if from_ == .null || own.cipher.isNone then pure none else some <$> readBytes from_ (if isOfBits then (n.toNatClampNeg + 7) / 8 else n.toNatClampNeg)
  let done ← onContext context (updateOn · text n.toNatClampNeg (to_ != .null))
  -- Of the last byte only the bits of the text are written, and the others stay.
  let rest := n.toNatClampNeg % 8
  let done ← if isOfBits && rest ≠ 0 then match done with
      | some (out, n) => do
        let last := out.size - 1
        let mask : UInt8 := (0xFF >>> rest.toUInt8)
        pure (some ((out.extract 0 last).push ((out[last]! &&& ~~~mask) ||| ((← load UInt8 (to_ +ₚ last)) &&& mask)), n))
      | none => pure none
    else pure done
  give to_ size done

/-- `EVP_CipherFinal_ex(3)` -/
def final (context to_ size : Ptr) : M Int32 := do
  if size == .null then
    raise ofDigests (fatal 258)
    return 0
  store size (0 : Int32)
  give to_ size (← onContext context finalOn)

/-- `EVP_CIPHER_CTX_set_key_length(3)`: a length that a cipher doesn't have is refused, and by whom depends on whether it takes any. -/
def setKeyLength (context : Ptr) (n : Int32) : M Int32 := do
  let now ← onContext context keyLength
  let (_, about) ← stateOf (← cipheringAt context)
  if n.toInt = now then return 1
  if !about.settings.any (·.1 == "keylen") then
    raise ofDigests invalidKeyLength
    return 0
  if n < 0 then
    raise ofLibrary 129  -- `CRYPTO_R_PARAM_OF_INCOMPATIBLE_TYPE`
    return 0
  if (← tell context [ofNumber "keylen" n.toNatClampNeg]) == 0 then return 0
  change context { ← cipheringAt context with keyLength := n }
  return 1

/-- `EVP_CIPHER_CTX_ctrl(3)`: each question is a parameter for the cipher ("CONTROLS"). One that the library doesn't know is an error. -/
def control (context : Ptr) (command number : Int32) (place : Ptr) : M Int32 := do
  let own ← if context == .null then pure {} else cipheringAt context
  if own.cipher.isNone then
    raise ofDigests noCipherSet
    return 0
  match command with
  | 0 => return 1 -- `EVP_CTRL_INIT`
  | 1 => -- `EVP_CTRL_SET_KEY_LENGTH`
    if number < 0 then return 0
    if own.keyLength == number then return 1
    change context { own with keyLength := -1 }
    tell context [ofNumber "keylen" number.toNatClampNeg]
  | 9 => ofBool <$> onContext context (lengthOn · number)
  | 0x14 => -- `EVP_CTRL_CCM_SET_L`
    if number < 2 || number > 8 then return 0
    change context { own with vectorLength := -1 }
    tell context [ofNumber "ivlen" (15 - number.toNatClampNeg)]
  | 0x11 => -- `EVP_CTRL_AEAD_SET_TAG`
    if number < 0 then undefined "a tag whose length is below zero"
    tell context [octets "tag" (← if place == .null then pure none else some <$> readBytes place number.toNatClampNeg) number.toNatClampNeg]
  | 0x10 => -- `EVP_CTRL_AEAD_GET_TAG`
    if number < 0 then undefined "a tag whose length is below zero"
    let some tag ← onContext context (tagOn · number.toNatClampNeg) | return 0
    putBytes place tag
    return 1
  | 0x27 => -- `EVP_CTRL_SET_SPEED`
    if number < 0 then return 0
    tell context [⟨"speed", typeOfUnsigned, some (Crypto.ofNatLE 4 number.toNatClampNeg), 4⟩]
  | 2 | 3 | 4 | 5 => return 1 -- The ciphers of RC2 and RC5 are not in this provider, and the others don't know these.
  | 6 => -- `EVP_CTRL_RAND_KEY`, which only Triple DES answers: each byte has an odd number of bits.
    let (state, about) ← stateOf own
    if (blocksOf about).startsWith "des" then
      let key ← Modes.randomOf (Modes.keySize state)
      let odd (b : UInt8) : UInt8 := if ((List.range 7).countP fun i => b.toNat.testBit (i + 1)) % 2 = 0 then b ||| 1 else b &&& 0xFE
      putBytes place ⟨key.data.map odd⟩
    return 1
  | 0x12 | 0x13 | 0x16 | 0x17 | 0x18 | 0x19 | 0x1A | 0x1C => unsupported "a cipher for the records of OpenSSL's own TLS"
  | _ =>
    raise ofDigests controlNotImplemented
    return 0

/-- `EVP_CIPHER_CTX_set_params(3)`, and the lengths that the context keeps besides. -/
def setParameters (context all : Ptr) : M Int32 := do
  if (← cipheringAt context).cipher.isNone then return 0
  let words ← given all
  if (← tell context words) == 0 then return 0
  for (name, isKey) in [("keylen", true), ("ivlen", false)] do
    if let some word := named words name then
      let n ← word.asNumber (2 ^ 31)
      let own ← cipheringAt context
      let length : Int32 := (n.map Int32.ofNat).getD (-1)
      change context (if isKey then { own with keyLength := length } else { own with vectorLength := length })
      if n.isNone then return 0
  return 1

/-- `EVP_CIPHER_CTX_settable_params(3)` -/
def settable (context : Ptr) : M Ptr := do
  if context == .null then return .null
  let own ← cipheringAt context
  let (_, about) ← stateOf own
  let some i := own.cipher | return .null
  describe (2 ^ 32 * providedCipher + i) about.settings

end NodeHost.Openssl.Ciphers
