import Crypto.Curve.General

/-!
# Curves as texts print them

What `curve-gen` writes for each curve of a text: its parameters, and beside them what the text gives a second time or in another way, for a test to hold them to each other.
Montgomery's and Edwards' curves have parameters of their own here (SP 800-186, 2.1.2 and 2.1.3).
-/

namespace Crypto.Ec

/-- What a text prints beside the parameters of a curve. -/
structure Beside where
  name : String
  /-- A number that the text has in another form, and the one that was taken, times what the other form is divided by: the two are the same, or have the same remainder by the
  modulus when that is not 0. -/
  again : List (Int × Int × Nat) := []
  /-- The base point as strings of bytes. -/
  strings : List ByteArray := []
  /-- The trace q + 1 - h n (see SP 800-186, 3.2.1.1). -/
  trace : Option Int := none
  /-- What the hash function makes of the seed (see SP 800-186, 3.2.1.1). -/
  c : Option Nat := none
  /-- The number that takes a point to the twisted curve (RFC 5639, 2.2). -/
  z : Option Nat := none
  /-- The bit that stands for y. -/
  bit : Option Nat := none

/-- A curve y² = x³ + a x + b, or y² + x y = x³ + a x² + b. -/
structure Printed extends Beside where
  domain : Domain

/-- The parameters of a curve B v² = u³ + A u² + u (SP 800-186, 2.1.2). -/
structure Montgomery where
  (p a b gu gv n h : Nat)
deriving DecidableEq, Repr

structure PrintedMontgomery extends Beside where
  domain : Montgomery

/-- The parameters of a curve a x² + y² = 1 + d x² y² (see SP 800-186, 2.1.3). -/
structure Edwards where
  (p a d gx gy n h : Nat)
deriving DecidableEq, Repr

structure PrintedEdwards extends Beside where
  domain : Edwards

end Crypto.Ec
