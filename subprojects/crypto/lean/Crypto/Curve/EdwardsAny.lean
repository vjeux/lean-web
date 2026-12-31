import Crypto.Curve.Printed

/-!
# Edwards' curves of any parameters

SP 800-186, 2.1.3 and A.1.3, and RFC 8032, 5.2.4: how the points of such a curve add up. `Crypto.Ed448` uses it. `Crypto.Ed25519` has its curve with the proofs about its sums.
-/

namespace Crypto.Ec

namespace Edwards

def field (T : Edwards) : BaseField := .prime T.p

def base (T : Edwards) : Nat × Nat := (T.gx, T.gy)

/-- Whether a x² + y² = 1 + d x² y² (see SP 800-186, 2.1.3), with coordinates below p. -/
def isOn (T : Edwards) (q : Nat × Nat) : Bool :=
  let F := T.field
  let (xx, yy) := (F.square q.1, F.square q.2)
  decide (q.1 < T.p) && decide (q.2 < T.p) && F.add (F.mul T.a xx) yy == F.add 1 (F.mul T.d (F.mul xx yy))

/-- The sum of two points, by one formula for all of them (see SP 800-186, A.1.3; RFC 8032, 3). -/
def add (T : Edwards) (p q : Nat × Nat) : Nat × Nat :=
  let F := T.field
  let ((x1, y1), (x2, y2)) := (p, q)
  let product := F.mul T.d (F.mul (F.mul x1 x2) (F.mul y1 y2))
  (F.div (F.add (F.mul x1 y2) (F.mul x2 y1)) (F.add 1 product), F.div (F.sub (F.mul y1 y2) (F.mul T.a (F.mul x1 x2))) (F.sub 1 product))

/-- A point with x = X / Z and y = Y / Z, which needs no inverse until the end (see RFC 8032, 5.2.4). -/
structure Projective where
  (x y z : Nat)

/-- The sum in these coordinates, by the formula for any a and d. -/
def addProjective (T : Edwards) (p q : Projective) : Projective :=
  let F := T.field
  let a := F.mul p.z q.z
  let b := F.square a
  let c := F.mul p.x q.x
  let d := F.mul p.y q.y
  let e := F.mul T.d (F.mul c d)
  let f := F.sub b e
  let g := F.add b e
  let cross := F.sub (F.mul (F.add p.x p.y) (F.add q.x q.y)) (F.add c d)
  ⟨F.mul (F.mul a f) cross, F.mul (F.mul a g) (F.sub d (F.mul T.a c)), F.mul f g⟩

def mulRounds (T : Edwards) (k : Nat) (q : Projective) : (i : Nat) → (sum : Projective) → Projective
  | 0, sum => sum
  | i + 1, sum =>
    let sum := T.addProjective sum sum
    mulRounds T k q i (if k.testBit i then T.addProjective sum q else sum)

/-- [k]Q. -/
def mul (T : Edwards) (k : Nat) (q : Nat × Nat) : Nat × Nat :=
  let ⟨x, y, z⟩ := T.mulRounds k ⟨q.1, q.2, 1⟩ (Number.len k) ⟨0, 1, 1⟩
  (T.field.div x z, T.field.div y z)

end Edwards

end Crypto.Ec
