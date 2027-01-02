import Crypto.Der.Write
import Crypto.Rsa.More
import NodeHost.Openssl.Keys

/-!
# RSA with a key and a padding

`RSA_private_encrypt(3)` and its like, which the signatures and ciphers of the provider call: RSASP1 and RSADP, RSAVP1 and RSAEP (RFC 8017, 5), with the paddings of RFC 8017 and of ANSI X9.31, and an error for each thing that can be wrong. The order of the checks is that of
[`crypto/rsa/rsa_ossl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_ossl.c), [`rsa_pk1.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_pk1.c), [`rsa_none.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_none.c), [`rsa_x931.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_x931.c), [`rsa_pss.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_pss.c), [`rsa_oaep.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_oaep.c) and [`rsa_sign.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/rsa/rsa_sign.c) beside it.
-/

namespace NodeHost.Openssl.RsaOperations

open Node.Cpp
open Crypto.Number (len)
open Keys (ofRsa)

/-- `RSA_R_…` of `openssl/rsaerr.h` -/
def badExponent : Nat := 101
def badFixedHeader : Nat := 102
def badPadCount : Nat := 103
def badSignature : Nat := 104
def largeModulus : Nat := 105
def notBlockType1 : Nat := 106
def longerThanModulus : Nat := 108
def tooLarge : Nat := 109
def largeForKey : Nat := 110
def tooSmall : Nat := 111
def digestTooBig : Nat := 112
def nullMissing : Nat := 113
def paddingFailed : Nat := 114
def unknownObject : Nat := 116
def unknownPadding : Nat := 118
def wrongLength : Nat := 119
def smallForKey : Nat := 122
def decodingError : Nat := 121
def invalidMessageLength : Nat := 131
def largeForModulus : Nat := 132
def firstOctet : Nat := 133
def lastOctet : Nat := 134
def saltRecovery : Nat := 135
def saltCheck : Nat := 136
def invalidHeader : Nat := 137
def invalidPadding : Nat := 138
def invalidTrailer : Nat := 139
def invalidDigestLength : Nat := 143
def decryptionError : Nat := 159
def missingSecret : Nat := 179

/-- The paddings, `RSA_…_PADDING` of `openssl/rsa.h`; the last one is the first, whose errors are told. -/
def pkcs1 : Int := 1
def unpadded : Int := 3
def oaep : Int := 4
def x931 : Int := 5
def pss : Int := 6
def ofTls : Int := 7
def pkcs1Told : Int := 8

def refuse {α : Type} (reason : Nat) (text : String := "") : M (Option α) := do
  raise ofRsa reason text
  return none

/-- The modulus and its size. A key without numbers has none. -/
def modulusOf (key : RsaKey) : M (Nat × Nat) := match key.n with
  | some n => return (n, Keys.sizeOf n)
  | none => undefined "an RSA key without numbers"

/-! ## The operations themselves -/

/-- `rsa_ossl_mod_exp`: by the factors, when they are all there, and by the private exponent when that gives something else than the number that goes back to the one before. -/
def secretPower (key : RsaKey) (n c : Nat) : M (Option Nat) := do
  let (isWhole, d) := (!key.exponents.isEmpty, key.d)
  let byExponent : M (Option Nat) := do
    let some d := d | return ← refuse missingSecret
    let m := Nat.powMod c d n
    let e := key.e.getD 0
    if Nat.powMod m e n = c % n then return some m
    -- The library hides its number behind a random one r, c · rᵉ for c, and takes r away again (`rsa_blinding_convert`). That changes nothing unless the exponents don't belong together.
    for _ in [0:1000] do
      let some r ← Numbers.randomBelow n | return none
      if let some inverse := Crypto.Number.inverse r n then return some (Nat.powMod (c * Nat.powMod r e n) d n * inverse % n)
    Node.Cpp.limit "random numbers without an inverse"
  match key.factors, key.exponents, key.coefficients with
  | [p, q], [dP, dQ], [qInv] =>
    let m := (Crypto.Rsa.dp (.crt p q dP dQ qInv []) c).getD 0
    if key.e.any fun e => Nat.powMod m e n = c % n then return some m else byExponent
  | _, _, _ => if isWhole || d.isSome then byExponent else refuse missingSecret

/-- The public operation, whose key is looked at first. -/
def publicPower (key : RsaKey) (m : Nat) : M (Option Nat) := do
  let (n, _) ← modulusOf key
  return some (Nat.powMod m (key.e.getD 0) n)

/-- `OPENSSL_RSA_MAX_MODULUS_BITS`, `OPENSSL_RSA_SMALL_MODULUS_BITS`, `OPENSSL_RSA_MAX_PUBEXP_BITS`: whether the public half is one that somebody computes with. -/
def isUsable (key : RsaKey) : M Bool := do
  let (n, _) ← modulusOf key
  let e := key.e.getD 0
  if len n > 16384 then
    raise ofRsa largeModulus
    return false
  if n ≤ e || (len n > 3072 && len e > 64) then
    raise ofRsa badExponent
    return false
  return true

def x931Trailers : List (Nat × UInt8) := [(64, 0x33), (672, 0x34), (673, 0x36), (674, 0x35)]

/-- `RSA_private_encrypt(3)` -/
def privateEncrypt (key : RsaKey) (text : ByteArray) (padding : Int) : M (Option ByteArray) := do
  let (n, k) ← modulusOf key
  let some block ← pad k | return none
  let c := Crypto.toNatBE block
  if c ≥ n then return ← refuse largeForModulus
  let some m ← secretPower key n c | return none
  let m := if padding = x931 then min m (n - m) else m
  return some (Crypto.ofNatBE k m)
where
  pad (k : Nat) : M (Option ByteArray) := do
    let size := text.size
    if padding = pkcs1 then
      if size + 11 > k then return ← refuse largeForKey
      return some (⟨#[0, 1]⟩ ++ ⟨Array.replicate (k - 3 - size) 0xFF⟩ ++ ⟨#[0]⟩ ++ text)
    if padding = x931 then
      if size + 2 > k then return ← refuse largeForKey
      let j := k - size - 2
      return some ((if j = 0 then ⟨#[0x6A]⟩ else ⟨#[0x6B]⟩ ++ ⟨Array.replicate (j - 1) 0xBB⟩ ++ ⟨#[0xBA]⟩) ++ text ++ ⟨#[0xCC]⟩)
    if padding = unpadded then
      if size > k then return ← refuse largeForKey
      if size < k then return ← refuse smallForKey
      return some text
    refuse unknownPadding

/-- What stands in a block of type 1 behind its padding (`RSA_padding_check_PKCS1_type_1`). -/
def open1 (block : ByteArray) : Except Nat ByteArray := do
  if block[0]? ≠ some 0 then throw invalidPadding
  if block[1]? ≠ some 1 then throw notBlockType1
  let rest := block.extract 2 block.size
  let some i := (List.range rest.size).find? fun i => rest[i]? ≠ some 0xFF | throw nullMissing
  if rest[i]? ≠ some 0 then throw badFixedHeader
  if i < 8 then throw badPadCount
  return rest.extract (i + 1) rest.size

/-- What stands in a block of ANSI X9.31 (`RSA_padding_check_X931`). One with nothing in it has its trailer looked for a byte too early, so that nobody takes back what the library itself has made. -/
def openX931 (block : ByteArray) : Except Nat ByteArray := do
  let (first, size) := (block[0]?, block.size)
  if first ≠ some 0x6A && first ≠ some 0x6B then throw invalidHeader
  let start ← if first = some 0x6A then pure 1 else do
    match (List.range (size - 3)).find? fun i => block[i + 1]? ≠ some 0xBB with
    | some i =>
      if block[i + 1]? ≠ some 0xBA || i = 0 then throw invalidPadding
      pure (i + 2)
    | none => if size ≤ 3 then throw invalidPadding else if block[size - 2]? ≠ some 0xCC then throw invalidTrailer else return .empty
  if block[size - 1]? ≠ some 0xCC then throw invalidTrailer
  return block.extract start (size - 1)

/-- `RSA_public_decrypt(3)` -/
def publicDecrypt (key : RsaKey) (text : ByteArray) (padding : Int) : M (Option ByteArray) := do
  if !(← isUsable key) then return none
  let (n, k) ← modulusOf key
  if text.size > k then return ← refuse longerThanModulus
  let c := Crypto.toNatBE text
  if c ≥ n then return ← refuse largeForModulus
  let some m ← publicPower key c | return none
  let m := if padding = x931 && m % 16 ≠ 12 then n - m else m
  let block := Crypto.ofNatBE k m
  let opened ← if padding = pkcs1 then pure (open1 block) else if padding = x931 then pure (openX931 block) else if padding = unpadded then pure (.ok block) else return ← refuse unknownPadding
  match opened with
  | .ok own => return some own
  | .error reason =>
    raise ofRsa reason
    refuse paddingFailed

/-- `RSA_public_encrypt(3)`. OAEP comes in a block of its own (`oaepBlock`). -/
def publicEncrypt (key : RsaKey) (text : ByteArray) (padding : Int) : M (Option ByteArray) := do
  if !(← isUsable key) then return none
  let (n, k) ← modulusOf key
  let size := text.size
  let block ← if padding = pkcs1 then do
      if size + 11 > k then return ← refuse largeForKey
      pure (⟨#[0, 2]⟩ ++ (← nonzero (k - 3 - size)) ++ ⟨#[0]⟩ ++ text)
    else if padding = unpadded then do
      if size > k then return ← refuse largeForKey
      if size < k then return ← refuse smallForKey
      pure text
    else return ← refuse unknownPadding
  let m := Crypto.toNatBE block
  if m ≥ n then return ← refuse largeForModulus
  return (← publicPower key m).map (Crypto.ofNatBE k)
where
  /-- Random bytes, of which none is 0. -/
  nonzero (count : Nat) : M ByteArray := do
    let mut own ← Modes.randomOf count
    for _ in [0:100000] do
      if !own.data.any (· == 0) then return own
      let more ← Modes.randomOf count
      own := Crypto.tabulate count fun i => if own[i]! == 0 then more[i]! else own[i]!
    Node.Cpp.limit "random bytes that are 0"

/-- What went well, behind an error that is taken back at once, so that both ways take the same time (`err_clear_last_constant_time`). -/
def quietly (reason : Nat) (own : ByteArray) : M (Option ByteArray) := do
  raise ofRsa reason
  onLatest fun fault => { fault with isTakenBack := true }
  return some own

/-- `RSA_private_decrypt(3)`. Of a text that is nothing but a wrong padding PKCS #1 v1.5 gives another text and no error (rsa-guidance, 7.2), and with `pkcs1Told` an error. -/
def privateDecrypt (key : RsaKey) (text : ByteArray) (padding : Int) : M (Option ByteArray) := do
  let (n, k) ← modulusOf key
  if text.size > k then return ← refuse longerThanModulus
  if text.size < 1 then return ← refuse tooSmall
  let c := Crypto.toNatBE text
  if c ≥ n then return ← refuse largeForModulus
  let some m ← secretPower key n c | return none
  let block := Crypto.ofNatBE k m
  if padding = unpadded then return ← quietly paddingFailed block
  if padding = pkcs1Told then
    if k < 11 then return ← refuse decryptionError
    match Crypto.Rsa.pkcs1Unpad block with
    | some own =>
      let _ ← quietly decryptionError own
      return ← quietly paddingFailed own
    | none =>
      raise ofRsa decryptionError
      return ← refuse paddingFailed
  if padding = pkcs1 then
    let some d := key.d | return ← refuse missingSecret
    match Crypto.Rsa.pkcs1Unpad block <|> Crypto.Rsa.rejectionMessage k d text with
    | some own => return ← quietly paddingFailed own
    | none => return ← refuse paddingFailed
  refuse unknownPadding

/-! ## PKCS #1 v1.5 (RFC 8017, 9.2) -/

/-- A digest with its algorithm, by the number of the digest's object; for SM3 with the identifier that the library has for it. -/
def digestInfo (nid : Nat) (digest : ByteArray) : Option ByteArray :=
  let arcs := if nid = 1143 then some [1, 2, 156, 10197, 1, 504] else if nid ∈ [3, 95, 117, 257, 4, 64, 675, 672, 673, 674, 1094, 1095, 1096, 1097, 1098, 1099] then (objectsByNumber[nid]?).map (·.arcs) else none
  arcs.map fun arcs => Crypto.Der.sequence [Crypto.Der.sequence [Crypto.Der.objectIdentifier arcs, Crypto.Der.null], Crypto.Der.octetString digest]

/-- `NID_md5_sha1`: two digests together, of which nothing says what they are (RFC 4346, 7.4.3). -/
def md5Sha1 : Nat := 114

/-- `RSA_sign(3)` -/
def sign (key : RsaKey) (nid : Nat) (digest : ByteArray) : M (Option ByteArray) := do
  let (_, k) ← modulusOf key
  let text ← if nid = md5Sha1 then
      if digest.size ≠ 36 then return ← refuse invalidMessageLength
      pure digest
    else
      let some own := digestInfo nid digest | return ← refuse unknownObject
      pure own
  if text.size + 11 > k then return ← refuse digestTooBig
  privateEncrypt key text pkcs1

/-- The sizes of digests that a signature can be opened for (`digest_sz_from_nid`). -/
def recoverable : List (Nat × Nat) := [(257, 16), (4, 16), (117, 20), (64, 20), (675, 28), (672, 32), (673, 48), (674, 64), (1094, 28), (1095, 32), (1096, 28), (1097, 32), (1098, 48), (1099, 64)]

/-- `RSA_verify(3)`, and without a digest to compare with the digest that is in the signature (`ossl_rsa_verify`). -/
def verify (key : RsaKey) (nid : Nat) (digest : Option ByteArray) (signature : ByteArray) : M (Option ByteArray) := do
  let (_, k) ← modulusOf key
  if signature.size ≠ k then return ← refuse wrongLength
  let some text ← publicDecrypt key signature pkcs1 | return none
  if text.isEmpty then return none
  if nid = md5Sha1 then
    if text.size ≠ 36 then return ← refuse badSignature
    let some digest := digest | return some text
    if digest.size ≠ 36 then return ← refuse invalidMessageLength
    return ← if digest == text then pure (some text) else refuse badSignature
  let digest ← match digest with
    | some own => pure own
    | none =>
      let some size := recoverable.lookup nid | return none
      if size > text.size then return ← refuse invalidDigestLength
      pure (text.extract (text.size - size) text.size)
  let some whole := digestInfo nid digest | refuse unknownObject
  if whole == text then return some digest else refuse badSignature

/-! ## RSASSA-PSS (RFC 8017, 9.1) -/

/-- How long a salt is, by what somebody has said of it: -1 as long as the digest, -2 and -3 as long as it can be, -4 that, but no longer than the digest. -/
def saltFor (said : Int) (digestSize room : Nat) : Nat := if said = -1 then digestSize else if said = -4 then min room digestSize else if said < 0 then room else said.toNat

def mask (hash : Crypto.Hash) (seed own : ByteArray) : ByteArray := Crypto.xor own ((Crypto.Rsa.mgf1 hash seed own.size).getD .empty)

/-- EMSA-PSS-ENCODE, from a digest on, in a block as long as the modulus (`ossl_rsa_padding_add_PKCS1_PSS_mgf1`). -/
def pssBlock (key : RsaKey) (hash maskHash : Crypto.Hash) (digest : ByteArray) (said : Int) : M (Option ByteArray) := do
  let (n, k) ← modulusOf key
  let h := hash.outputSize
  if said < -4 then return ← refuse saltCheck
  let bits := (len n - 1) % 8
  let size := if bits = 0 then k - 1 else k
  if size < h + 2 then return ← refuse largeForKey
  let room := size - h - 2
  let saltSize := saltFor said h room
  if saltSize > room then return ← refuse largeForKey
  let salt ← if saltSize = 0 then pure .empty else Modes.randomOf saltSize
  let own := hash.digest (Crypto.zeros 8 ++ digest ++ salt)
  let masked := mask maskHash own (Crypto.zeros (room - saltSize) ++ ⟨#[1]⟩ ++ salt)
  let masked := if bits = 0 then masked else Crypto.Rsa.clearLeft masked (8 - bits)
  return some ((if bits = 0 then ⟨#[0]⟩ else .empty) ++ masked ++ own ++ ⟨#[0xBC]⟩)

/-- EMSA-PSS-VERIFY, from a digest on (`ossl_rsa_verify_PKCS1_PSS_mgf1`). -/
def pssVerify (key : RsaKey) (hash maskHash : Crypto.Hash) (digest block : ByteArray) (said : Int) : M Bool := do
  let wrong (reason : Nat) (text : String := "") : M Bool := do
    raise ofRsa reason text
    return false
  let (n, _) ← modulusOf key
  let h := hash.outputSize
  if said < -4 then return ← wrong saltCheck
  let bits := (len n - 1) % 8
  if (block[0]!).toNat / 2 ^ bits ≠ 0 then return ← wrong firstOctet
  let em := if bits = 0 then block.extract 1 block.size else block
  if em.size < h + 2 then return ← wrong tooLarge
  let room := em.size - h - 2
  let wanted : Int := if said = -1 then h else if said = -3 then room else said
  if wanted > room then return ← wrong tooLarge
  if em[em.size - 1]! != 0xBC then return ← wrong lastOctet
  let own := em.extract (room + 1) (room + 1 + h)
  let opened := mask maskHash own (em.extract 0 (room + 1))
  let opened := if bits = 0 then opened else Crypto.Rsa.clearLeft opened (8 - bits)
  let start := ((List.range opened.size).find? fun i => opened[i]! != 0).getD room
  if opened[start]! != 1 then return ← wrong saltRecovery
  let salt := opened.extract (start + 1) opened.size
  if wanted ≥ 0 && wanted ≠ salt.size then return ← wrong saltCheck s!"expected: {wanted} retrieved: {salt.size}"
  if hash.digest (Crypto.zeros 8 ++ digest ++ salt) == own then return true else wrong badSignature

/-! ## RSAES-OAEP (RFC 8017, 7.1) -/

/-- EME-OAEP encoding (`ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex`) -/
def oaepBlock (k : Nat) (hash maskHash : Crypto.Hash) (text label : ByteArray) : M (Option ByteArray) := do
  let h := hash.outputSize
  if text.size + 2 * h + 2 > k then return ← refuse largeForKey
  let seed ← Modes.randomOf h
  let data := mask maskHash seed (hash.digest label ++ Crypto.zeros (k - 2 - 2 * h - text.size) ++ ⟨#[1]⟩ ++ text)
  return some (⟨#[0]⟩ ++ mask maskHash data seed ++ data)

/-- EME-OAEP decoding (`RSA_padding_check_PKCS1_OAEP_mgf1`): one error for everything that is wrong. -/
def oaepOpen (block : ByteArray) (hash maskHash : Crypto.Hash) (label : ByteArray) (room : Nat) : M (Option ByteArray) := do
  let h := hash.outputSize
  if block.size < 2 * h + 2 then return ← refuse decodingError
  let data := block.extract (h + 1) block.size
  let opened := mask maskHash (mask maskHash data (block.extract 1 (h + 1))) data
  let rest := opened.extract h opened.size
  let start := ((List.range rest.size).find? fun i => rest[i]! != 0).getD 0
  let text := rest.extract (start + 1) rest.size
  if block[0]! != 0 || opened.extract 0 h != hash.digest label || rest[start]? ≠ some 1 || text.size > room then return ← refuse decodingError
  quietly decodingError text

end NodeHost.Openssl.RsaOperations
