import Crypto.Der.Write
import Crypto.Hash.Function
import Crypto.Rsa.Primitive

/-!
# RSA's schemes

RFC 8017: encryption with OAEP (7.1) and PKCS #1 v1.5 (7.2), and signatures with PSS (8.1, 9.1) and PKCS #1 v1.5 (8.2, 9.2), with
MGF1 (B.2.1). What is random is an argument (spec 063 FR14): OAEP's seed, the padding of PKCS #1 v1.5's encryption, and PSS's
salt.
-/

namespace Crypto.Rsa

/-- MGF1 (B.2.1): the first `maskLen` bytes of Hash(seed || counter) for the counters from 0 on, as 4 bytes each. `none` when
`maskLen` is more than 2^32 digests ("mask too long"). -/
def mgf1 (hash : Hash) (seed : ByteArray) (maskLen : Nat) : Option ByteArray :=
  if maskLen ≤ 2 ^ 32 * hash.outputSize then
    let count := (maskLen + hash.outputSize - 1) / hash.outputSize
    some (((List.range count).foldl (fun t counter => t ++ hash.digest (seed ++ ofNatBE 4 counter)) .empty).extract 0 maskLen)
  else none

/-- A mask generation function: MGF1 with a hash function (B.2.1), or SHAKE128 or SHAKE256 itself, as FIPS 186-5, 5.4 lets
RSASSA-PSS use them. -/
inductive Mgf where
  | mgf1 (hash : Hash)
  | shake128
  | shake256

/-- A mask of `length` bytes from a seed. -/
def Mgf.mask : Mgf → (seed : ByteArray) → (length : Nat) → Option ByteArray
  | .mgf1 hash, seed, length => Rsa.mgf1 hash seed length
  | .shake128, seed, length => some (Sha3.shake128 seed (8 * length))
  | .shake256, seed, length => some (Sha3.shake256 seed (8 * length))

/-- The length in bits of the modulus. -/
def modBits (n : Nat) : Nat := n.log2 + 1

/-! ## RSAES-OAEP -/

/-- EME-OAEP encoding (7.1.1, steps 1 and 2) to `k` bytes, with the random seed of hLen bytes: 0x00, the masked seed and the
masked DB, where DB is the label's digest, zeros, 0x01 and the message. `none` for a message of more than k - 2 hLen - 2 bytes, or
a seed of another length. The label's limit, 2^61 - 1 bytes for SHA-1, is more than any computer holds. -/
def oaepEncode (hash : Hash) (mgf : Mgf) (message label seed : ByteArray) (k : Nat) : Option ByteArray :=
  let hLen := hash.outputSize
  if message.size + 2 * hLen + 2 ≤ k ∧ seed.size = hLen then
    let db := hash.digest label ++ (zeros (k - message.size - 2 * hLen - 2) ++ ByteArray.empty.push 1 ++ message)
    (mgf.mask seed (k - hLen - 1)).bind fun dbMask =>
      (mgf.mask (xor db dbMask) hLen).bind fun seedMask =>
        some (ByteArray.empty.push 0 ++ xor seed seedMask ++ xor db dbMask)
  else none

/-- What comes after some zeros, maybe none, and a byte 1: PS, 0x01 and M in OAEP's DB (7.1.2, step 3.g). `none` when the first
byte that is not 0 is not 1 either, or there is none. -/
def afterOne (x : ByteArray) : Option ByteArray := go x.size 0
where
  /-- From the byte at `i` on, with `n` bytes left. -/
  go : (n i : Nat) → Option ByteArray
    | 0, _ => none
    | n + 1, i => if x[i]! = 0 then go n (i + 1) else if x[i]! = 1 then some (x.extract (i + 1) x.size) else none

/-- EME-OAEP decoding (7.1.2, step 3) of k bytes: `none` for any "decryption error". -/
def oaepDecode (hash : Hash) (mgf : Mgf) (em label : ByteArray) : Option ByteArray :=
  let hLen := hash.outputSize
  if 2 * hLen + 2 ≤ em.size then
    let maskedDb := em.extract (hLen + 1) em.size
    (mgf.mask maskedDb hLen).bind fun seedMask =>
      (mgf.mask (xor (em.extract 1 (hLen + 1)) seedMask) (em.size - hLen - 1)).bind fun dbMask =>
        let db := xor maskedDb dbMask
        -- [draft-irtf-cfrg-rsa-guidance: 7/1, 2]
        if em[0]! = 0 ∧ db.extract 0 hLen = hash.digest label then afterOne (db.extract hLen db.size) else none
  else none

/-- RSAES-OAEP-ENCRYPT (7.1.1) with a label, the hash function, a mask generation function and the random seed. -/
def oaepEncrypt (key : PublicKey) (hash : Hash) (mgf : Mgf) (message label seed : ByteArray) : Option ByteArray :=
  (oaepEncode hash mgf message label seed (byteLength key.n)).bind fun em =>
    (ep key (os2ip em)).bind fun c => i2osp c (byteLength key.n)

/-- RSAES-OAEP-DECRYPT (7.1.2): `none` for any "decryption error". -/
def oaepDecrypt (key : PrivateKey) (hash : Hash) (mgf : Mgf) (ciphertext label : ByteArray) : Option ByteArray :=
  if ciphertext.size = byteLength key.modulus then
    (dp key (os2ip ciphertext)).bind fun m => (i2osp m (byteLength key.modulus)).bind fun em => oaepDecode hash mgf em label
  else none

/-! ## RSAES-PKCS1-v1_5 -/

/-- EME-PKCS1-v1_5 encoding (7.2.1, steps 1 and 2) to `k` bytes, with the random padding PS: 0x00, 0x02, PS, 0x00 and the message.
`none` for a message of more than k - 11 bytes, or a padding that is not of k - mLen - 3 bytes that are all other than 0. -/
def pkcs1Pad (message ps : ByteArray) (k : Nat) : Option ByteArray :=
  if message.size + 11 ≤ k ∧ ps.size = k - message.size - 3 ∧ ∀ i < ps.size, ps[i]! ≠ 0 then
    some ((ByteArray.empty.push 0).push 2 ++ (ps ++ ByteArray.empty.push 0 ++ message))
  else none

/-- What comes before the first byte 0, and what after it: PS and M (7.2.2, step 3). -/
def atZero (x : ByteArray) : Option (ByteArray × ByteArray) := go x.size 0
where
  /-- From the byte at `i` on, with `n` bytes left. -/
  go : (n i : Nat) → Option (ByteArray × ByteArray)
    | 0, _ => none
    | n + 1, i => if x[i]! = 0 then some (x.extract 0 i, x.extract (i + 1) x.size) else go n (i + 1)

/-- EME-PKCS1-v1_5 decoding (7.2.2, step 3): `none` for any "decryption error": the first two bytes other than 0 and 2, no 0 after
the padding, or a padding of fewer than 8 bytes. -/
def pkcs1Unpad (em : ByteArray) : Option ByteArray :=
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/44]
  (atZero (em.extract 2 em.size)).bind fun (ps, message) =>
    -- [draft-irtf-cfrg-rsa-guidance: 7.2/45, 46; B.1.9/1; B.1.10/1; B.1.12/1; B.2.9/1; B.2.10/1; B.2.12/1; B.3.9/1; B.3.10/1; B.3.12/1; B.4.9/1; B.4.10/1; B.4.12/1]
    if em[0]! = 0 ∧ em[1]! = 2 ∧ 8 ≤ ps.size then some message else none

/-- RSAES-PKCS1-V1_5-ENCRYPT (7.2.1) with the random padding PS. -/
def pkcs1Encrypt (key : PublicKey) (message ps : ByteArray) : Option ByteArray :=
  (pkcs1Pad message ps (byteLength key.n)).bind fun em => (ep key (os2ip em)).bind fun c => i2osp c (byteLength key.n)

/-- RSAES-PKCS1-V1_5-DECRYPT (7.2.2): `none` for any "decryption error". -/
def pkcs1Decrypt (key : PrivateKey) (ciphertext : ByteArray) : Option ByteArray :=
  if ciphertext.size = byteLength key.modulus ∧ 11 ≤ byteLength key.modulus then
    (dp key (os2ip ciphertext)).bind fun m => (i2osp m (byteLength key.modulus)).bind pkcs1Unpad
  else none

/-! ## RSASSA-PKCS1-v1_5 -/

/-- A hash function with its object identifier, which DigestInfo names (9.2; see A.2.4). -/
structure DigestAlgorithm where
  hash : Hash
  /-- Its object identifier, and no number for the two digests that stand by themselves. -/
  oid : List Nat

/-- [RFC 3370: 7/7] -/
def DigestAlgorithm.md5 : DigestAlgorithm := ⟨.md5, [1, 2, 840, 113549, 2, 5]⟩
/-- "In RSA signing, a 36-byte structure of two hashes (one SHA and one MD5) is signed", "encoded with PKCS #1 block type 1" (see RFC 4346, 4.7): the digests stand in the encoding by themselves. -/
def DigestAlgorithm.md5Sha1 : DigestAlgorithm := ⟨.md5Sha1, []⟩
/-- [RFC 3370: 7/6] -/
def DigestAlgorithm.sha1 : DigestAlgorithm := ⟨.sha1, [1, 3, 14, 3, 2, 26]⟩
/-- RIPEMD-160 by the identifier that the signatures of Node 26.15.1 have for it: `crypto.publicDecrypt` of one gives the DigestInfo (spec 063 FR19). -/
def DigestAlgorithm.ripemd160 : DigestAlgorithm := ⟨.ripemd160, [1, 3, 36, 3, 2, 1]⟩
/-- SM3 as Node signs and verifies with it, by OpenSSL: in place of an identifier of the hash function (see 9.2, step 2) it has that of the signature algorithm, `id-dsa-rsasm3` (see draft-sca-cfrg-sm3, 8.1.3; docs/disagreements.md). -/
def DigestAlgorithm.sm3 : DigestAlgorithm := ⟨.sm3, [1, 2, 156, 10197, 1, 504]⟩
def DigestAlgorithm.sha224 : DigestAlgorithm := ⟨.sha224, [2, 16, 840, 1, 101, 3, 4, 2, 4]⟩
def DigestAlgorithm.sha256 : DigestAlgorithm := ⟨.sha256, [2, 16, 840, 1, 101, 3, 4, 2, 1]⟩
def DigestAlgorithm.sha384 : DigestAlgorithm := ⟨.sha384, [2, 16, 840, 1, 101, 3, 4, 2, 2]⟩
def DigestAlgorithm.sha512 : DigestAlgorithm := ⟨.sha512, [2, 16, 840, 1, 101, 3, 4, 2, 3]⟩
def DigestAlgorithm.sha512_224 : DigestAlgorithm := ⟨.sha512_224, [2, 16, 840, 1, 101, 3, 4, 2, 5]⟩
def DigestAlgorithm.sha512_256 : DigestAlgorithm := ⟨.sha512_256, [2, 16, 840, 1, 101, 3, 4, 2, 6]⟩
def DigestAlgorithm.sha3_224 : DigestAlgorithm := ⟨.sha3_224, [2, 16, 840, 1, 101, 3, 4, 2, 7]⟩
def DigestAlgorithm.sha3_256 : DigestAlgorithm := ⟨.sha3_256, [2, 16, 840, 1, 101, 3, 4, 2, 8]⟩
def DigestAlgorithm.sha3_384 : DigestAlgorithm := ⟨.sha3_384, [2, 16, 840, 1, 101, 3, 4, 2, 9]⟩
def DigestAlgorithm.sha3_512 : DigestAlgorithm := ⟨.sha3_512, [2, 16, 840, 1, 101, 3, 4, 2, 10]⟩

/-- The DER of a message's DigestInfo (9.2, step 2): the algorithm with parameters NULL, and the digest. Without `hasNull` the parameters are not there: nobody
is to write that (see B.1, the exception for EMSA-PKCS1-v1_5), and `pkcs1Verify` can accept it. -/
def digestInfo (algorithm : DigestAlgorithm) (message : ByteArray) (hasNull : Bool := true) : ByteArray :=
  if algorithm.oid.isEmpty then algorithm.hash.digest message else
  -- [RFC 3279: 2.2.1/5 to 8; RFC 4055: 5/10 to 12; RFC 2315: 9.4/1]
  Der.sequence [Der.sequence (Der.objectIdentifier algorithm.oid :: if hasNull then [Der.null] else []), Der.octetString (algorithm.hash.digest message)]

/-- EMSA-PKCS1-v1_5-ENCODE (9.2): `none` when emLen is less than tLen + 11. -/
def pkcs1Encode (algorithm : DigestAlgorithm) (message : ByteArray) (emLen : Nat) (hasNull : Bool := true) : Option ByteArray :=
  let t := digestInfo algorithm message hasNull
  if t.size + 11 ≤ emLen then
    some (ByteArray.empty.push 0 |>.push 1 |>.append (tabulate (emLen - t.size - 3) fun _ => 0xff) |>.push 0 |>.append t)
  else none

/-- RSASSA-PKCS1-V1_5-SIGN (8.2.1). `hasNull` is for a signer that departs from it, as `digestInfo` has it. -/
def pkcs1Sign (key : PrivateKey) (algorithm : DigestAlgorithm) (message : ByteArray) (hasNull : Bool := true) : Option ByteArray := do
  let k := byteLength key.modulus
  let em ← pkcs1Encode algorithm message k hasNull
  i2osp (← dp key (os2ip em)) k

/-- RSASSA-PKCS1-V1_5-VERIFY (8.2.2): the encoding that the signature opens to is the message's, byte for byte. A modulus too short for
any encoding, for which step 3 has an error of its own, verifies nothing.

With `takesAbsent` it accepts a DigestInfo whose algorithm has no parameters, too. "[I]mplementations MUST accept both without parameters and with NULL parameters" (RFC 5246,
4.7), and so say B.1 for the SHA functions and RFC 4055, 2.1. The steps of 8.2.2 compare with the encoding that has NULL and refuse it, which is what Web Crypto asks for and what
BoringSSL, NSS and OpenSSL do there (docs/disagreements.md). So who verifies says by which of the two. -/
def pkcs1Verify (key : PublicKey) (algorithm : DigestAlgorithm) (message signature : ByteArray) (takesAbsent : Bool := false) : Bool :=
  -- [RFC 4055: 8/35]
  let k := byteLength key.n
  signature.size = k && (do
    let em ← i2osp (← ep key (os2ip signature)) k
    return pkcs1Encode algorithm message k == some em || takesAbsent && pkcs1Encode algorithm message k false == some em).getD false

/-! ## RSASSA-PSS -/

/-- The bytes with their leftmost `bits` bits 0, for fewer than 8 bits (9.1.1, step 11; 9.1.2, steps 6 and 9). -/
def clearLeft (bytes : ByteArray) (bits : Nat) : ByteArray :=
  tabulate bytes.size fun i => if i = 0 then bytes[0]! &&& (0xff >>> bits.toUInt8) else bytes[i]!

/-- EMSA-PSS-ENCODE (9.1.1) with the salt: `none` when emLen is less than hLen + sLen + 2 ("encoding error"). -/
def pssEncode (hash : Hash) (mgf : Mgf) (message : ByteArray) (emBits : Nat) (salt : ByteArray) : Option ByteArray := do
  let hLen := hash.outputSize
  let emLen := (emBits + 7) / 8
  if hLen + salt.size + 2 ≤ emLen then
    let h := hash.digest (zeros 8 ++ hash.digest message ++ salt)
    let db := zeros (emLen - salt.size - hLen - 2) ++ ByteArray.empty.push 1 ++ salt
    let maskedDb := clearLeft (xor db (← mgf.mask h (emLen - hLen - 1))) (8 * emLen - emBits)
    some (maskedDb ++ h |>.push 0xbc)
  else none

/-- The salt of `sLen` bytes and the digest H in an encoded message (9.1.2, steps 3 to 11): `none` where these steps say
"inconsistent", when it is too short, does not end with 0xbc, or its DB does not begin with zeros and the byte 1. -/
def pssOpen (mgf : Mgf) (hLen sLen : Nat) (em : ByteArray) (emBits : Nat) : Option (ByteArray × ByteArray) :=
  let emLen := (emBits + 7) / 8
  let dbLen := emLen - hLen - 1
  let left := 8 * emLen - emBits
  let maskedDb := em.extract 0 dbLen
  let h := em.extract dbLen (emLen - 1)
  if em.size = emLen ∧ hLen + sLen + 2 ≤ emLen ∧ em[emLen - 1]! = 0xbc ∧ clearLeft maskedDb left = maskedDb then
    (mgf.mask h dbLen).bind fun mask =>
      let db := clearLeft (xor maskedDb mask) left
      if (∀ i < dbLen - sLen - 1, db[i]! = 0) ∧ db[dbLen - sLen - 1]! = 1 then some (db.extract (dbLen - sLen) dbLen, h)
      else none
  else none

/-- EMSA-PSS-VERIFY (9.1.2) with a salt of `sLen` bytes: whether an encoded message is "consistent", which it is when H is the
digest of eight zeros, the message's digest and the salt (steps 12 to 14). -/
def pssVerifyEncoding (hash : Hash) (mgf : Mgf) (message em : ByteArray) (emBits sLen : Nat) : Bool :=
  match pssOpen mgf hash.outputSize sLen em emBits with
  | some (salt, h) => h == hash.digest (zeros 8 ++ hash.digest message ++ salt)
  | none => false

/-- RSASSA-PSS-SIGN (8.1.1) with the salt. -/
def pssSign (key : PrivateKey) (hash : Hash) (mgf : Mgf) (message salt : ByteArray) : Option ByteArray := do
  let em ← pssEncode hash mgf message (modBits key.modulus - 1) salt
  -- [RFC 4055: 3.2/1]
  i2osp (← dp key (os2ip em)) (byteLength key.modulus)

/-- RSASSA-PSS-VERIFY (8.1.2) with a salt of `sLen` bytes. -/
def pssVerify (key : PublicKey) (hash : Hash) (mgf : Mgf) (message signature : ByteArray) (sLen : Nat) : Bool :=
  let emBits := modBits key.n - 1
  -- [RFC 4055: 8/35]
  signature.size = byteLength key.n && (do
    let em ← i2osp (← ep key (os2ip signature)) ((emBits + 7) / 8)
    return pssVerifyEncoding hash mgf message em emBits sLen).getD false

/-! ## Whether a result is one that some random value gives -/

/-- Whether a ciphertext is one that RSAES-OAEP gives for a message with some seed (spec 063 FR14): the private key tells. -/
def isOaepCiphertext (key : PrivateKey) (hash : Hash) (mgf : Mgf) (message label ciphertext : ByteArray) : Bool :=
  oaepDecrypt key hash mgf ciphertext label == some message

/-- Whether a ciphertext is one that RSAES-PKCS1-v1_5 gives for a message with some padding. -/
def isPkcs1Ciphertext (key : PrivateKey) (message ciphertext : ByteArray) : Bool := pkcs1Decrypt key ciphertext == some message

end Crypto.Rsa
