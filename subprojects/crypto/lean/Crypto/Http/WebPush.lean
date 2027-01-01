import Crypto.Curve.Ecdh
import Crypto.Curve.Encoding
import Crypto.Curve.Nist
import Crypto.Http.Aes128Gcm

/-!
# Messages of Web Push

RFC 8291: a push message that only the user agent can read, in one record of the content coding `aes128gcm`, with a key that an exchange on P-256 gives.
-/

namespace Crypto.WebPush

open Curves (P256)

/-- What the subscription has (3.1, 3.2): the user agent's private key, its public key as 65 octets, and the authentication secret of 16 octets. -/
structure Receiver where
  secretKey : Nat
  publicKey : ByteArray
  authSecret : ByteArray

/-- key_info (3.4): a text, an octet 0, the user agent's public key and the application server's. -/
def keyInfo (uaPublic asPublic : ByteArray) : ByteArray := "WebPush: info".toUTF8.push 0 ++ uaPublic ++ asPublic

/-- The input-keying material (3.3): HKDF with the authentication secret as its salt, for the shared secret of ECDH and the two public keys, each in the uncompressed form. -/
def keyingMaterial (ecdhSecret authSecret uaPublic asPublic : ByteArray) : Option ByteArray :=
  Hkdf.derive .sha256 ecdhSecret authSecret (keyInfo uaPublic asPublic) 32

/-- The shared secret of a private key and a public one (3.1). "The user agent and application MUST verify that the public key they receive is on the P-256 curve" (7): a point that is not on it is none. -/
def sharedSecret (own : Nat) (other : ByteArray) : Option ByteArray := do
  if other.size ≠ 65 then none
  let q : Point P256 ← Point.decode other
  if q.isValid then Ecdh.derive P256 own q else none

/-- A push message decrypted (3.4, 4). The header's `keyid` is the application server's public key and nothing else. Of several records the first is not the last one, for which the delimiter is another: "values other than 0x02 MUST cause the message to be discarded". A user agent "MAY ignore the "rs" parameter", and here it
counts. -/
def decrypt (receiver : Receiver) (body : ByteArray) : Option ByteArray := do
  let (h, start) ← Aes128Gcm.readHeader body
  if body.size - start > h.recordSize ∨ receiver.authSecret.size ≠ 16 then none
  let secret ← sharedSecret receiver.secretKey h.keyId
  let ikm ← keyingMaterial secret receiver.authSecret receiver.publicKey h.keyId
  Aes128Gcm.decode (fun _ => some ikm) body

/-- A push message of an application server (4): one record, whose size is greater than all that it has. The key pair and the salt are drawn by who calls. -/
def encrypt (asPrivate : Nat) (salt uaPublic authSecret plaintext : ByteArray) (padding : Nat := 0) (recordSize : Nat := 4096) : Option ByteArray := do
  let asPublic := Point.encode false (← P256.publicKey asPrivate)
  let secret ← sharedSecret asPrivate uaPublic
  let ikm ← keyingMaterial secret authSecret uaPublic asPublic
  if recordSize ≤ plaintext.size + padding + 17 ∨ authSecret.size ≠ 16 then none
  Aes128Gcm.encode ⟨salt, recordSize, asPublic⟩ ikm plaintext fun _ => padding

end Crypto.WebPush
