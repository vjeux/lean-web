import Crypto.Cipher.Ccm
import Crypto.Cipher.ChaCha20Poly1305
import Crypto.Cipher.Gcm
import Crypto.Cipher.GcmSiv
import Crypto.Cipher.Named
import Crypto.Cipher.Ocb
import Crypto.Cipher.Siv

/-!
# The authenticated ciphers by their names

The registry "AEAD Algorithms" that RFC 5116, 6 opened: a name, a number, and how many octets the key has. Every algorithm of it that a text in scope defines is here.
-/

namespace Crypto

/-- An entry of the registry (RFC 5116, 6): its name and its number, the one length of its keys (RFC 5116, 2.1), and the algorithm under a key. -/
structure NamedAead where
  name : String
  number : Nat
  keySize : Nat
  /-- The algorithm under a key, with nonces of some size where it has more than one. -/
  under : (key : ByteArray) → (nonceSize : Nat) → Option Aead

/-- The algorithm under a key of its own length, with nonces of `nonceSize` octets; `none` for a key of another length. -/
def NamedAead.withKey (own : NamedAead) (key : ByteArray) (nonceSize : Nat := 12) : Option Aead :=
  if key.size = own.keySize then own.under key nonceSize else none

/-- The registry. GCM and CCM with AES (RFC 5116, 5.1 to 5.4); CCM with a tag of 8 octets (RFC 6655, 6.1 and 6.2); SIV with CMAC (RFC 5297, 6.1 to 6.3); OCB with tags of 16, 12 and 8 octets (RFC 7253, 3.1 and 6); ChaCha20-Poly1305 (RFC 8439, 2.8); GCM-SIV (RFC 8452, 6); and
GCM and CCM with SM4 (RFC 8998, 3.5.1 and 3.5.2), which have no number there. -/
def namedAeads : List NamedAead :=
  let aes (name : String) (number keySize : Nat) (mode : BlockCipher → Nat → Aead) : NamedAead := ⟨name, number, keySize, fun key n => (Aes.withKey key).map (mode · n)⟩
  let siv (name : String) (number keySize : Nat) : NamedAead := ⟨name, number, keySize, fun key n => (Siv.withKey Aes.withKey key).map fun (k1, k2) => Siv.aead k1 k2 n⟩
  let sm4 (name : String) (mode : BlockCipher → Nat → Aead) : NamedAead := ⟨name, 0, 16, fun key n => (Sm4.withKey key).map (mode · n)⟩
  [aes "AEAD_AES_128_GCM" 1 16 fun c _ => Gcm.aead c, aes "AEAD_AES_256_GCM" 2 32 fun c _ => Gcm.aead c,
   aes "AEAD_AES_128_CCM" 3 16 fun c _ => Ccm.aead c, aes "AEAD_AES_256_CCM" 4 32 fun c _ => Ccm.aead c,
   aes "AEAD_AES_128_CCM_8" 18 16 fun c _ => Ccm.aead c 12 8, aes "AEAD_AES_256_CCM_8" 19 32 fun c _ => Ccm.aead c 12 8,
   siv "AEAD_AES_SIV_CMAC_256" 15 32, siv "AEAD_AES_SIV_CMAC_384" 16 48, siv "AEAD_AES_SIV_CMAC_512" 17 64] ++
  ([(128, 16), (192, 24), (256, 32)].zipIdx.flatMap fun ((bits, keySize), i) => [16, 12, 8].zipIdx.map fun (tag, j) =>
    aes s!"AEAD_AES_{bits}_OCB_TAGLEN{8 * tag}" (20 + 3 * i + j) keySize fun c n => Ocb.aead c n tag) ++
  [⟨"AEAD_CHACHA20_POLY1305", 29, 32, fun key _ => some (ChaCha20Poly1305.aead key)⟩, ⟨"AEAD_AES_128_GCM_SIV", 30, 16, fun key _ => some (GcmSiv.aead key)⟩,
   ⟨"AEAD_AES_256_GCM_SIV", 31, 32, fun key _ => some (GcmSiv.aead key)⟩, sm4 "AEAD_SM4_GCM" fun c _ => Gcm.aead c, sm4 "AEAD_SM4_CCM" fun c _ => Ccm.aead c]

end Crypto
