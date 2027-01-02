import Crypto.Mac.Hmac
import Crypto.Number.Draws
import Crypto.Number.Modular
import Crypto.Rsa.Schemes

/-!
# More of RSA that Node has

Decryption that says nothing of a wrong padding (draft-irtf-cfrg-rsa-guidance, 7; Node decrypts RSAES-PKCS1-v1_5 that way), a secret value that is as long as the modulus (SP 800-56B, 7.2.1), signatures with the padding of ANS X9.31
(FIPS 186-4, 5.4), and the operations without any padding, which Node calls `RSA_NO_PADDING`.
-/

namespace Crypto.Rsa

/-! ## Implicit rejection -/

/-- IRPRF, the pseudorandom function: HMAC with SHA-256 of a counter of two octets, the label and the length in bits, again and again until there are enough octets ("IRPRF (KDK, label, length)", rsa-guidance, 7.1). "If KDK is not 32
octets long, or if length is larger than 8192 return error and stop." The bits of 8192 octets are 65536, which don't fit into the two octets that they have, so that length is an error too. [draft-irtf-cfrg-rsa-guidance: 7.1/4] -/
def irprf (kdk label : ByteArray) (length : Nat) : Option ByteArray :=
  if kdk.size ≠ 32 ∨ 8192 < length then none
  -- [draft-irtf-cfrg-rsa-guidance: 7.1/15]
  else if 256 ^ 2 ≤ 8 * length then none
  -- [draft-irtf-cfrg-rsa-guidance: 7.1/5 to 7, 12, 13, 15, 16, 18, 20]
  else some (((List.range ((length + 31) / 32)).foldl (fun out i => out ++ hmac .sha256 kdk (ofNatBE 2 i ++ label ++ ofNatBE 2 (8 * length))) .empty).extract 0 length)

/-- The key for what a wrong padding gives: HMAC of the ciphertext, with zeros in front when it is shorter than the modulus, by the digest of the private exponent (rsa-guidance, 7.2, step 3.1): "KDK = HMAC (DH, C, SHA256)". `none` for an
exponent that is too large for as many octets as the modulus has. -/
def rejectionKey (k d : Nat) (ciphertext : ByteArray) : Option ByteArray :=
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/20, 21, 24, 26, 27; B.1.7/1; B.2.7/1; B.3.7/1; B.4.7/1]
  (i2osp d k).map fun exponent => hmac .sha256 (Hash.sha256.digest exponent) (zeros (k - ciphertext.size) ++ ciphertext)

/-- The length of the other message: the last of 128 numbers of two octets, each cut to as many bits as the longest message's length has, that is not above it, and 0 when none is (rsa-guidance, 7.2, steps 3.2 and 3.3). -/
def rejectionLength (k : Nat) (candidates : ByteArray) : Nat :=
  let most := k - 11
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/39]
  (List.range 128).foldl (fun length i =>
    -- [draft-irtf-cfrg-rsa-guidance: 7.2/32, 40]
    let own := toNatBE (candidates.extract (2 * i) (2 * i + 2)) % 2 ^ Number.len most
    -- [draft-irtf-cfrg-rsa-guidance: 7.2/41; B.1.8/1; B.2.8/1; B.3.8/1; B.4.8/1]
    if own ≤ most then own else length) 0

/-- The message that stands for a wrong padding: the last octets of a string that only the private key and the ciphertext say (rsa-guidance, 7.2, steps 3 and 5). -/
def rejectionMessage (k d : Nat) (ciphertext : ByteArray) : Option ByteArray := do
  let kdk ← rejectionKey k d ciphertext
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/31, 33, 42]
  let length := rejectionLength k (← irprf kdk "length".toUTF8 256)
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/35]
  let message ← irprf kdk "message".toUTF8 k
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/51; B.1.5/3; B.1.6/4; B.1.7/5; B.1.8/5; B.1.9/5; B.1.10/5; B.1.11/4; B.1.12/5; B.1.13/4; B.2.5/2; B.2.6/4; B.2.7/5; B.2.8/5; B.2.9/5; B.2.10/5; B.2.11/4; B.2.12/5; B.2.13/4; B.3.5/3; B.3.6/4; B.3.7/4; B.3.8/5; B.3.9/4; B.3.10/5; B.3.11/4; B.3.12/5; B.3.13/4; B.4.5/3; B.4.6/4; B.4.7/5; B.4.8/5; B.4.9/5; B.4.10/5; B.4.11/4; B.4.12/4; B.4.13/4]
  return message.extract (k - length) k

/-- RSAES-PKCS1-V1_5-DECRYPT with "an implicit rejection mechanism that completely hides from the calling code whether the padding check failed or not" (rsa-guidance, 7 and 7.2): `none` only for a ciphertext that everybody can see to be
wrong, by its length or because its number is not below the modulus, and for a key that gives no other message. That one is made first, so an error of it says nothing of the padding. Node takes shorter ciphertexts too, which
`takesShort` is for. `d` is the private exponent "as-is", for two that decrypt alike give two different messages. [draft-irtf-cfrg-rsa-guidance: 7.2/22] -/
def pkcs1DecryptImplicitly (key : PrivateKey) (d : Nat) (ciphertext : ByteArray) (takesShort : Bool := false) : Option ByteArray :=
  let k := byteLength key.modulus
  -- [draft-irtf-cfrg-rsa-guidance: 7.2/5; B.1.4/2; B.2.4/2; B.3.4/2; B.4.4/2]
  if (ciphertext.size = k ∨ takesShort ∧ 0 < ciphertext.size ∧ ciphertext.size < k) ∧ 11 ≤ k then
    -- [draft-irtf-cfrg-rsa-guidance: 7/8; 7.2/7, 8, 10, 12, 14, 51; B.1.1/1; B.1.2/2, 4; B.1.3/2, 3; B.1.4/4; B.1.5/2; B.1.6/2; B.1.7/3; B.1.8/3; B.1.9/3; B.1.10/3; B.1.11/2; B.1.12/3; B.1.13/2; B.2.1/1; B.2.2/2, 4; B.2.3/2, 3; B.2.4/4; B.2.5/2; B.2.6/2; B.2.7/3; B.2.8/3; B.2.9/3; B.2.10/3; B.2.11/2; B.2.12/3; B.2.13/2; B.3.1/1; B.3.2/2, 4; B.3.3/2, 3; B.3.4/4; B.3.5/2; B.3.6/2; B.3.7/3; B.3.8/3; B.3.9/3; B.3.10/3; B.3.11/2; B.3.12/3; B.3.13/2; B.4.1/2; B.4.2/2, 4; B.4.3/2, 3; B.4.4/4; B.4.5/2; B.4.6/2; B.4.7/3; B.4.8/3; B.4.9/3; B.4.10/3; B.4.11/2; B.4.12/3; B.4.13/2]
    (dp key (os2ip ciphertext)).bind fun m => (i2osp m k).bind fun em => (rejectionMessage k d ciphertext).map fun other => (pkcs1Unpad em).getD other
  else none

/-! ## RSASVE -/

/-- The decryption primitive of SP 800-56B, which refuses more than RFC 8017's: "If the ciphertext c does not satisfy 1 < c < (n – 1), output an indication that the ciphertext is out of range" (SP 800-56B, 7.1.2.1, 7.1.2.2 and 7.1.2.3). -/
def strictDp (key : PrivateKey) (c : Nat) : Option Nat := if 1 < c ∧ c < key.modulus - 1 then dp key c else none

/-- Its encryption primitive: "If m does not satisfy 1 < m < (n – 1), output an indication that m is out of range" (SP 800-56B, 7.1.1). -/
def strictEp (key : PublicKey) (m : Nat) : Option Nat := if 1 < m ∧ m < key.n - 1 then ep key m else none

/-- RSASVE.GENERATE (SP 800-56B, 7.2.1.2): a secret value Z as long as the modulus, drawn until its number is between 1 and n - 1, and its ciphertext. -/
def secretValue (key : PublicKey) : Draws (ByteArray × ByteArray) :=
  let size := byteLength key.n
  Draws.again do
    let z ← Draws.bits (8 * size)
    return (strictEp key z).map fun c => (ofNatBE size z, ofNatBE size c)

/-- RSASVE.RECOVER (SP 800-56B, 7.2.1.3): the secret value of a ciphertext; "an indication of a decryption error" for one of another length, and for a number that is out of range. -/
def recoverValue (key : PrivateKey) (ciphertext : ByteArray) : Option ByteArray :=
  let size := byteLength key.modulus
  if ciphertext.size = size then (strictDp key (os2ip ciphertext)).bind (i2osp · size) else none

/-! ## Without a padding -/

/-- The public operation on a whole block: the octets are a number below the modulus, and there are as many of them as the modulus has (RFC 8017, 5.1.1). -/
def rawEncrypt (key : PublicKey) (block : ByteArray) : Option ByteArray :=
  if block.size = byteLength key.n then (ep key (os2ip block)).bind (i2osp · (byteLength key.n)) else none

/-- The private one, which signs and decrypts (RFC 8017, 5.1.2). A shorter block is the number that it is. -/
def rawDecrypt (key : PrivateKey) (block : ByteArray) : Option ByteArray :=
  if block.size ≤ byteLength key.modulus then (dp key (os2ip block)).bind (i2osp · (byteLength key.modulus)) else none

/-! ## X9.31 -/

/-- The first octet of the trailer by the name of the hash function, as the parts of ISO/IEC 10118 count them: the first four are all that OpenSSL has, and the other three stand in the signatures of NIST's files. -/
def x931Trailers : List (String × Hash × UInt8) :=
  [("SHA-1", .sha1, 0x33), ("SHA-256", .sha256, 0x34), ("SHA-384", .sha384, 0x36), ("SHA-512", .sha512, 0x35), ("SHA-224", .sha224, 0x38), ("SHA-512/224", .sha512_224, 0x39), ("SHA-512/256", .sha512_256, 0x40)]

/-- What is signed: 6, as many B as there is room for and A, each of four bits, the digest, and a trailer of two octets, as long as the modulus. OpenSSL's `RSA_padding_add_X931` makes it; `none` where there is no room for the first octet. -/
def x931Encode (digest : ByteArray) (trailer : UInt8) (k : Nat) : Option ByteArray :=
  if k < digest.size + 3 then none
  else
    let room := k - digest.size - 3
    let head := if room = 0 then ByteArray.empty.push 0x6a else (ByteArray.empty.push 0x6b ++ tabulate (room - 1) fun _ => 0xbb).push 0xba
    some (((head ++ digest).push trailer).push 0xcc)

/-- A signature: the encoded digest under the private key, or n less that, whichever is smaller. -/
def x931SignDigest (key : PrivateKey) (digest : ByteArray) (trailer : UInt8) : Option ByteArray := do
  let n := key.modulus
  let em ← x931Encode digest trailer (byteLength n)
  let s ← dp key (os2ip em)
  i2osp (min s (n - s)) (byteLength n)

def x931Sign (key : PrivateKey) (hash : Hash) (trailer : UInt8) (message : ByteArray) : Option ByteArray := x931SignDigest key (hash.digest message) trailer

/-- Whether a signature is right: its public operation gives IR', or n less that, where the last four bits of IR' are 12, and IR' is what signing makes of the message. So the digest is where FIPS 186-4, 5.4 takes it from: it "immediately
precedes the two bytes of trailer information", and behind the "last byte of padding", with "only two bytes containing the expected trailer value" after it. -/
def x931Verify (key : PublicKey) (hash : Hash) (trailer : UInt8) (message signature : ByteArray) : Bool :=
  (do
    let k := byteLength key.n
    if signature.size ≠ k then none
    let own ← ep key (os2ip signature)
    let own := if own % 16 = 12 then own else key.n - own
    return some (← i2osp own k) == x931Encode (hash.digest message) trailer k).getD false

end Crypto.Rsa
