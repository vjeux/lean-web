import Crypto.Curve.Gen.Brainpool
import Crypto.Curve.Gen.Fips186
import Crypto.Curve.Gen.OpenSsl
import Crypto.Curve.Gen.Sec2
import Crypto.Curve.Gen.Sec2V1
import Crypto.Curve.Gen.Sm2
import Crypto.Curve.Gen.Sp800186
import Crypto.Curve.Gen.Wtls
import Crypto.Curve.Ed448

/-!
# The parameters of all curves

What texts print of a curve holds together, and the texts agree with each other and with OpenSSL. These are some 160 multiples of points, so the compiled program says whether they hold
(`Crypto.Test.Held`).
-/

namespace Crypto.Test.Curves

open Crypto.Ec

/-- Whether two forms of a number are the same, or have the same remainder. -/
def isAgain : Int × Int × Nat → Bool
  | (one, other, modulus) => if modulus = 0 then one == other else (one - other) % modulus == 0

/-- What is wrong with a curve that a text prints, by the name of what doesn't hold. -/
def wrong (own : Printed) : List String :=
  let T := own.domain
  let F := T.field
  let checks : List (String × Bool) := [
    ("again", own.again.all isAgain),
    ("the base point is on the curve", T.isOn T.base),
    ("the base point has the order n", T.mul T.n T.base == .infinity),
    ("h", T.h == Domain.cofactorOf F.order T.n),
    ("the strings", own.strings == [] || own.strings == [T.encode .compressed T.base, T.encode .uncompressed T.base]),
    ("the strings are read", own.strings.all fun bytes => T.decode bytes == some T.base),
    ("the compressed point is read", T.decode (T.encode .compressed T.base) == some T.base),
    ("the bit of y", own.bit.all (· == T.bitOf T.gx T.gy)),
    ("the trace", own.trace.all (· == (F.order : Int) + 1 - T.h * T.n)),
    ("the field", match F with
      | .prime _ => true
      | .binary m f => Number.len f == m + 1)]
  (checks.filter (!·.2)).map (·.1)

/-- The names of the curves of a text with what is wrong with them. -/
def allWrong (curves : List Printed) : List (String × List String) := (curves.map fun own => (own.name, wrong own)).filter (!·.2.isEmpty)


/-- All of them, by their texts. -/
def texts : List (List Printed) :=
  [Sec2.curves, Sec2V1.curves, Fips186.curves, Sp800186.curves, Brainpool.curves, Sm2.curves, Wtls.curves]

/-- spec 063 FR19: every curve that a text prints holds together: each number that is there twice is the same both times, the base point is on the curve and has the order n, and its
strings of bytes are those that SEC 1 makes of it and are read as it. -/
def curves_hold (_ : Unit) : Bool := texts.flatMap allWrong == []

/-- spec 063 FR19: the same for edwards448, the only curve here of Edwards' shape. -/
def edwards448_holds (_ : Unit) : Bool :=
  let own := Sp800186.edwards448
  let T := own.domain
  own.again.all isAgain && T.isOn T.base && T.mul T.n T.base == (0, 1) && own.trace.all (· == (T.p : Int) + 1 - T.h * T.n)

/-- The curves that OpenSSL has from ANSI X9.62, which nobody can read for free, and from RFC 2409, which none of these texts prints. -/
def inNoText : List String := ["prime192v2", "prime192v3", "prime239v1", "prime239v2", "prime239v3", "c2pnb163v2", "c2pnb163v3", "c2pnb176v1", "c2tnb191v1", "c2tnb191v2", "c2tnb191v3",
  "c2pnb208w1", "c2tnb239v1", "c2tnb239v2", "c2tnb239v3", "c2pnb272w1", "c2pnb304w1", "c2tnb359v1", "c2pnb368w1", "c2tnb431r1", "Oakley-EC2N-3", "Oakley-EC2N-4"]

/-- Whether OpenSSL's curves over fields of this kind are right, and the same as those of a text wherever one has them. -/
def agree (isMeant : BaseField → Bool) (many : Nat) : Bool :=
  let all := texts.flatten.map fun own => { own.domain with seed := none }
  let own := OpenSsl.curves.filter fun (_, T) => isMeant T.field
  own.length == many && own.all fun (name, T) => (wrong { name, domain := T }).isEmpty && all.contains { T with seed := none } != inNoText.contains name

/-- spec 063 FR19: each curve that OpenSSL knows by name holds together, and is one of these texts' but for the 22 others. -/
def openssl_agrees (_ : Unit) : Bool := agree (many := 40) fun | .prime _ => true | .binary .. => false
@[inherit_doc openssl_agrees] def openssl_agrees_on_binary_ones (_ : Unit) : Bool := agree (many := 37) fun | .prime _ => false | .binary m _ => m < 400
@[inherit_doc openssl_agrees] def openssl_agrees_on_long_ones (_ : Unit) : Bool := agree (many := 5) fun | .prime _ => false | .binary m _ => 400 ≤ m

/-- spec 063 FR19: OpenSSL's two curves of RFC 2409 are the third and the fourth group there, by the field, a, b and the x-coordinate of the base point. The order that the RFC prints is that of
all points, h n, and n is even in both, so ECDSA has no signatures on them (see RFC 2409, 6.3 and 6.4). -/
def oakley_groups (_ : Unit) : Bool :=
  let printed : List (String × Nat × List Nat × Nat × Nat × Nat) := [
    ("Oakley-EC2N-3", 155, [155, 62, 0], 0x07338f, 0x7b, 0x0800000000000000000057db5698537193aef944),
    ("Oakley-EC2N-4", 185, [185, 69, 0], 0x1ee9, 0x18, 0x01ffffffffffffffffffffffdbf2f889b73e484175f94ebc)]
  printed.all fun (name, m, exponents, b, x, order) => (OpenSsl.curves.lookup name).any fun T =>
    T.field == .binary m (BinaryPolynomial.ofExponents exponents) && T.a == 0 && T.b == b && T.gx == x && T.h * T.n == order && T.n % 2 == 0 &&
      (Ecdsa.signNumber T 1 5 1).isNone && !Ecdsa.verifyNumber T 1 T.base x 1

/-- spec 063 FR19: each identifier of OpenSSL's stands for one of its curves, and for one alone. -/
def openssl_identifiers (_ : Unit) : Bool :=
  let ids := OpenSsl.identifiers.map (·.2)
  ids.eraseDups.length == ids.length && OpenSsl.identifiers.all fun (name, _) => (OpenSsl.curves.lookup name).isSome

end Crypto.Test.Curves
