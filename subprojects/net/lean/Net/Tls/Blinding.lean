import Crypto.Rsa.Encryption

/-!
# A server's RSA key that decrypts

"It is now known that remote timing-based attacks on TLS are possible, at least when the client and server are on the same LAN. Accordingly,
implementations that use static RSA keys MUST use RSA blinding or some other anti-timing technique" (RFC 5246, 7.4.7.1). So the number that the
private key works on is not the one that the client has sent, but that one times a random one, which comes out again in the end.
-/

namespace Net.Tls

open Crypto

/-- RSAES-PKCS1-v1_5 with blinding: the private key is used on `c * r ^ e`, and what comes out is divided by r, a number made from `random`. `none`
for whatever is wrong, as in `Crypto.Rsa.pkcs1Decrypt`. A number without an inverse would have a prime of the key in it; then there is none to
divide by, and the key works on `c` itself. -/
def decryptBlinded (key : Rsa.PublicKey) (own : Rsa.PrivateKey) (random encrypted : ByteArray) : Option ByteArray :=
  let r := toNatBE random % key.n
  match Rsa.inverse? r key.n with
  | none => Rsa.pkcs1Decrypt own encrypted
  | some back =>
    let c := Rsa.os2ip encrypted
    if encrypted.size = Rsa.byteLength own.modulus ∧ 11 ≤ Rsa.byteLength own.modulus ∧ c < key.n then
      (Rsa.dp own (c * Nat.powMod r key.e key.n % key.n)).bind fun m =>
        (Rsa.i2osp (m * back % key.n) (Rsa.byteLength own.modulus)).bind Rsa.pkcs1Unpad
    else none

/-- spec 069 FR10, spec 069 FR23: with blinding comes out what comes out without, whatever the random number is. -/
theorem decryptBlinded_eq {key : Rsa.PublicKey} {own : Rsa.PrivateKey} (h : Rsa.Belongs key own) (random encrypted : ByteArray) :
    decryptBlinded key own random encrypted = Rsa.pkcs1Decrypt own encrypted := by
  simp only [decryptBlinded]
  split
  · rfl
  · rename_i back inverse
    obtain ⟨large, inverse⟩ := Rsa.inverse?_spec inverse
    generalize toNatBE random % key.n = r at inverse
    unfold Rsa.pkcs1Decrypt
    by_cases small : Rsa.os2ip encrypted < key.n
    · by_cases sized : encrypted.size = Rsa.byteLength own.modulus ∧ 11 ≤ Rsa.byteLength own.modulus
      · rw [ite_eq_left ⟨sized.1, sized.2, small⟩, ite_eq_left sized]
        -- The ciphertext is the encryption of a number m, and the blinded one that of m * r.
        have back' := Rsa.ep_dp h small
        obtain ⟨m, opened, closed⟩ := Option.bind_eq_some_iff.mp back'
        have least : m < key.n := by
          unfold Rsa.ep at closed
          split at closed
          · assumption
          · cases closed
        have number : Nat.powMod m key.e key.n = Rsa.os2ip encrypted := by
          unfold Rsa.ep at closed
          rw [ite_eq_left least] at closed
          exact Option.some.inj closed
        have pos : 0 < key.n := by omega
        have blinded : Rsa.ep key (m * r % key.n) = some (Rsa.os2ip encrypted * Nat.powMod r key.e key.n % key.n) := by
          unfold Rsa.ep
          rw [ite_eq_left (Nat.mod_lt _ pos), ← number]
          simp only [Nat.powMod_def, Option.some.injEq]
          rw [← Nat.pow_mod, Nat.mul_pow, ← Nat.mul_mod]
        have unblinded := Rsa.dp_ep h (Nat.mod_lt (m * r) pos)
        rw [blinded, Option.bind_some] at unblinded
        have same : m * r % key.n * back % key.n = m := by
          rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, inverse, Nat.mul_one, Nat.mod_eq_of_lt least]
        rw [unblinded, opened]
        simp only [Option.bind_some, same]
      · rw [ite_eq_right (fun all => sized ⟨all.1, all.2.1⟩), ite_eq_right sized]
    · rw [ite_eq_right (fun all => small all.2.2)]
      split
      · have none_ : Rsa.dp own (Rsa.os2ip encrypted) = none := by
          cases found : Rsa.dp own (Rsa.os2ip encrypted) with
          | none => rfl
          | some m => exact absurd (by rw [← h.modulus]; exact Rsa.lt_of_dp found) small
        rw [none_]
        rfl
      · rfl

end Net.Tls
