import Crypto.Pkix.PrivateKeys

/-!
# Two keys, one secret

The agreement of a private key with a public one, by the algorithm that both are for: ECDH on every curve that is here (SEC 1, 3.3.1; SP 800-56A, 5.7.1.2), X25519 and X448 (RFC 7748, 6), and Diffie-Hellman (SP 800-56A, 5.7.1.1;
PKCS #3, 8). What a protocol makes of the secret is that protocol's.
-/

namespace Crypto.Pkix

/-- The shared secret, or `none`: for keys of different algorithms or curves, a public key that is not valid, and an X25519 or X448 key of small order, whose secret is all zeros: "Both MAY check, without leaking
extra information about the value of K, whether K is the all-zero value and abort if so" (RFC 7748, 6.1), which `takesZeros` leaves out. -/
def agree? (own : PrivateKey) (other : PublicKey) (takesZeros : Bool := false) : Option ByteArray :=
  let checked (secret : Option ByteArray) : Option ByteArray := secret.filter fun one => takesZeros || one.toList.any (· != 0)
  match own, other with
  | .ec use curve key, .ec otherUse otherCurve point => do
    guard (use != .mqv && otherUse != .mqv)
    -- "[T]he cofactor MUST be included in ECDH public key parameters" (RFC 3279, 2.3.5).
    if let .written _ false := otherCurve then none
    let (domain, other) := (← curve.domain?, ← otherCurve.domain?)
    -- The private key is "associated with T", and the public one is "associated with T" too (SEC 1, 3.3.1): one T, however each key says it, by a name or written out. A seed says only where T came from.
    guard ({ domain with seed := none } = { other with seed := none })
    let point ← domain.decode point
    -- "Valid" is the full check of a point, that n times it is the point at infinity (SEC 1, 3.2.2.1, step 4), which matters where the cofactor is not 1.
    guard (domain.isPublicKey point)
    domain.agree (← key.number? domain) point
  | .x25519 key, .x25519 u => checked (X25519.derive key u)
  | .x448 key, .x448 u => checked (X448.derive key u)
  | .dh parameters x, .dh of y =>
    let group : Group.Domain := ⟨parameters.p, parameters.q, parameters.g⟩
    -- The other key has to be one of the group, "[i]n order to resist small subgroup attacks" (RFC 2631, 2.3).
    -- [RFC 2631: 2.3/5; 2.4/5]
    if parameters == of && group.isPublicKey y then group.agree x y else none
  | .dhKeyAgreement parameters x, .dhKeyAgreement of y => do
    -- Both have the same prime and base. A length is only for who makes a private value, and a number that is too large for its octets is none of the range.
    guard (parameters.p = of.p ∧ parameters.g = of.g ∧ Group.isInRange of.p y)
    parameters.secretKey x (ofNatBE parameters.size y)
  | _, _ => none

end Crypto.Pkix
