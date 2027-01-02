import Crypto.Curve.Encoding

/-!
# Keys of curves, and ECDH

SEC 1, 3.2.2.1 for whether a public key is valid, and 3.3.1 for the shared secret.
-/

namespace Crypto

/-- Whether a public key is valid (SEC 1, 3.2.2.1): not the point at infinity, and of the order of the group, since n·Q is the
point at infinity. That its coordinates are below `p` and that it is on the curve, steps 2 and 3, a `Point` is already. -/
def Point.isValid {c : Curve} (q : Point c) : Bool := q != .infinity && q.mul c.n == .infinity

/-- The public key of a private key `d`, which is from 1 to n - 1 (SEC 1, 3.2.1). -/
def Curve.publicKey (c : Curve) (d : Nat) : Option (Point c) :=
  if 0 < d ∧ d < c.n then some ((Point.base c).mul d) else none

namespace Ecdh

/-- The shared secret of a private key and the other party's public key (SEC 1, 3.3.1): the x-coordinate of d·Q, in as many bytes
as a coordinate has (see SEC 1, 2.3.5). `none` when `d` is not from 1 to n - 1, or when d·Q is the point at infinity. That Q is valid is
for the caller to have checked, as SEC 1 asks of the input. [SEC 1: 3.3.1/1, 4, 8, 9] -/
def derive (c : Curve) (d : Nat) (q : Point c) : Option ByteArray :=
  -- [SEC 1: 3.3.1/6]
  if 0 < d ∧ d < c.n then
    -- [SEC 1: 3.3.1/12]
    match q.mul d with
    -- [SEC 1: 3.3.1/14]
    | .infinity => none
    -- [SEC 1: 3.3.1/16]
    | .affine x _ _ => some (ofNatBE c.fieldSize x.val)
  else none

end Ecdh

end Crypto
