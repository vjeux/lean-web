import Crypto.Cms.Inverse
import Crypto.Pkcs12.Password

/-!
# What is encrypted in a file comes back

The password that has encrypted a part or a key of a file decrypts it, whatever the scheme, its salt, its iterations and its vector are (RFC 7292, C; RFC 8018, 6.2).
-/

namespace Crypto.Pkcs12

/-- spec 063 FR19: each of PBES2's ciphers and of the six of PKCS #12 gives the message back under the password that it was encrypted with. -/
theorem Encryption.decrypt_encrypt {own : Encryption} {password : Password} {message ciphertext : ByteArray} (h : own.encrypt password message = some ciphertext) : own.decrypt password ciphertext = some message := by
  cases own with
  | pbes2 own =>
    have back (length : Option Nat) (derive : Nat → Option ByteArray) (h : (length.bind fun n => (derive n).bind (own.cipher.encrypt · message)) = some ciphertext) :
        (length.bind fun n => (derive n).bind (own.cipher.decrypt · ciphertext)) = some message := by
      obtain ⟨n, isLength, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨key, derived, encrypted⟩ := Option.bind_eq_some_iff.mp rest
      simp only [isLength, Option.bind_some, derived, Cms.ContentCipher.decrypt_encrypt encrypted]
    exact back own.keyLength? (fun n => (own.derivation.derive password.text n).toOption) h
  | pbe own =>
    simp only [encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨cipher, key⟩, made, h⟩ := h
    simp only [decrypt, Option.bind_eq_bind, made, Option.bind_some]
    exact Cms.ContentCipher.decrypt_encrypt h

end Crypto.Pkcs12
