import Crypto.Curve.Point
import Crypto.Number.Primes

/-!
# P-256, P-384 and P-521

The curves of SP 800-186, 3.2.1, with a = -3, h = 1, and their parameters as the standard gives them. Their moduli are prime by
the certificates of `Crypto.Number.Primes`, and so are the orders of their groups, but that of P-521, which is not certified yet.
-/

namespace Crypto.Curves

/-- The modulus of P-256 (SP 800-186, 3.2.1.3). -/
abbrev p256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

set_option exponentiation.threshold 600 in
instance : IsPrime p256 := ⟨Primes.p256⟩

set_option maxRecDepth 100000 in
/-- P-256 (SP 800-186, 3.2.1.3). -/
def P256 : Curve where
  p := p256
  three_mod_four := by decide +kernel
  a := -3
  b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  on_curve := by decide +kernel
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/19]
  n := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  one_lt := by decide +kernel
  h := 1

/-- The modulus of P-384 (SP 800-186, 3.2.1.4). -/
abbrev p384 : Nat := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

set_option exponentiation.threshold 600 in
instance : IsPrime p384 := ⟨Primes.p384⟩

set_option maxRecDepth 100000 in
/-- P-384 (SP 800-186, 3.2.1.4). -/
def P384 : Curve where
  p := p384
  three_mod_four := by decide +kernel
  a := -3
  b := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  gx := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7
  gy := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f
  on_curve := by decide +kernel
  -- [draft-irtf-cfrg-concrete-hybrid-kems: 3.1.1/20]
  n := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
  one_lt := by decide +kernel
  h := 1

/-- The modulus of P-521 (SP 800-186, 3.2.1.5). -/
abbrev p521 : Nat := 2 ^ 521 - 1

set_option exponentiation.threshold 600 in
instance : IsPrime p521 := ⟨Primes.p521⟩

set_option maxRecDepth 100000 in
/-- P-521 (SP 800-186, 3.2.1.5). -/
def P521 : Curve where
  p := p521
  three_mod_four := by decide +kernel
  a := -3
  b := 0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
  gx := 0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
  gy := 0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
  on_curve := by decide +kernel
  n := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
  one_lt := by decide +kernel
  h := 1

/-- The orders of the three groups are prime. -/
instance : IsPrime P256.n := ⟨Primes.n256⟩
instance : IsPrime P384.n := ⟨Primes.n384⟩
instance : IsPrime P521.n := ⟨Primes.n521⟩

end Crypto.Curves
