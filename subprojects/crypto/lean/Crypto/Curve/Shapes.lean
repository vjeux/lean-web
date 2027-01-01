import Crypto.Curve.Printed

/-!
# Montgomery's and Edwards' curves

SP 800-186, 2.1.2, 2.1.3 and its appendices A and D for these two shapes of any parameters: how points add up, and which of them are public keys; and RFC 7748's maps, which take a point from one
of its curves to another. `Crypto.Ed25519` has the first of Edwards' curves with the proofs about its sums.
-/

namespace Crypto.Ec

namespace Montgomery

def field (T : Montgomery) : BaseField := .prime T.p

def base (T : Montgomery) : Point := .affine T.gu T.gv

/-- Whether B v² = u (u² + A u + 1) (SP 800-186, 2.1.2), with coordinates below p. -/
def isOn (T : Montgomery) : Point → Bool
  | .infinity => true
  | .affine u v =>
    let F := T.field
    decide (u < T.p) && decide (v < T.p) && F.mul T.b (F.square v) == F.mul u (F.add (F.add (F.square u) (F.mul T.a u)) 1)

/-- (u, -v) (SP 800-186, A.1.2). -/
def neg (T : Montgomery) : Point → Point
  | .infinity => .infinity
  | .affine u v => .affine u (T.field.neg v)

/-- The sum of two points (SP 800-186, A.1.2). -/
def add (T : Montgomery) : Point → Point → Point
  | .infinity, q => q
  | p, .infinity => p
  | .affine u1 v1, .affine u2 v2 =>
    let F := T.field
    if u1 = u2 ∧ F.add v1 v2 = 0 then .infinity
    else
      let l := if u1 = u2 then
          F.div (F.add (F.add (F.mul (F.ofNat 3) (F.square u1)) (F.mul (F.add T.a T.a) u1)) 1) (F.mul (F.add T.b T.b) v1)
        else F.div (F.sub v2 v1) (F.sub u2 u1)
      let u := F.sub (F.sub (F.sub (F.mul T.b (F.square l)) T.a) u1) u2
      .affine u (F.sub (F.mul l (F.sub u1 u)) v1)

def mulRounds (T : Montgomery) (k : Nat) (q : Point) : (i : Nat) → (sum : Point) → Point
  | 0, sum => sum
  | i + 1, sum =>
    let sum := T.add sum sum
    mulRounds T k q i (if k.testBit i then T.add sum q else sum)

/-- [k]Q. -/
def mul (T : Montgomery) (k : Nat) (q : Point) : Point := T.mulRounds k q (Number.len k) .infinity

/-- Whether a point is one of the curve and not at infinity (SP 800-186, D.1.2.1). -/
def isPublicKeyInPart (T : Montgomery) (q : Point) : Bool := q != .infinity && T.isOn q

/-- Whether a point has the order n (SP 800-186, D.1.2.2). -/
def isPublicKey (T : Montgomery) (q : Point) : Bool := T.isPublicKeyInPart q && T.mul T.n q == .infinity

end Montgomery

namespace Edwards

def field (T : Edwards) : BaseField := .prime T.p

/-- The neutral point (0, 1). -/
def zero : Nat × Nat := (0, 1)

def base (T : Edwards) : Nat × Nat := (T.gx, T.gy)

/-- Whether a x² + y² = 1 + d x² y² (SP 800-186, 2.1.3), with coordinates below p. -/
def isOn (T : Edwards) (q : Nat × Nat) : Bool :=
  let F := T.field
  let (xx, yy) := (F.square q.1, F.square q.2)
  decide (q.1 < T.p) && decide (q.2 < T.p) && F.add (F.mul T.a xx) yy == F.add 1 (F.mul T.d (F.mul xx yy))

/-- (-x, y) (SP 800-186, A.1.3). -/
def neg (T : Edwards) (q : Nat × Nat) : Nat × Nat := (T.field.neg q.1, q.2)

/-- The sum of two points, by one formula for all of them (SP 800-186, A.1.3; RFC 8032, 3). -/
def add (T : Edwards) (p q : Nat × Nat) : Nat × Nat :=
  let F := T.field
  let ((x1, y1), (x2, y2)) := (p, q)
  let product := F.mul T.d (F.mul (F.mul x1 x2) (F.mul y1 y2))
  (F.div (F.add (F.mul x1 y2) (F.mul x2 y1)) (F.add 1 product), F.div (F.sub (F.mul y1 y2) (F.mul T.a (F.mul x1 x2))) (F.sub 1 product))

/-- A point with x = X / Z and y = Y / Z, which needs no inverse until the end (RFC 8032, 5.2.4). -/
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

/-- Whether a pair is a point of the curve (SP 800-186, D.1.3.1). -/
def isPublicKeyInPart (T : Edwards) (q : Nat × Nat) : Bool := T.isOn q

/-- Whether a point has the order n (SP 800-186, D.1.3.2). -/
def isPublicKey (T : Edwards) (q : Nat × Nat) : Bool := T.isOn q && q != zero && T.mul T.n q == zero

end Edwards

/-! ## RFC 7748's maps

Each as it stands there. The text gives them as quotients, which leave out the few points where they divide by 0: what stands for these is what makes each map one of the whole group, where it is one. -/

/-- Edwards25519's point for one of Curve25519: (sqrt(-486664) u / v, (u - 1) / (u + 1)) (RFC 7748, 4.1). Of the two roots it's the one that takes one base point to the other. -/
def toEdwards25519 (F : BaseField) (root : Nat) : Point → Nat × Nat
  | .infinity => (0, 1)
  | .affine u v => if u = 0 ∧ v = 0 then (0, F.neg 1) else (F.mul root (F.div u v), F.div (F.sub u 1) (F.add u 1))

/-- Curve25519's point for one of Edwards25519: ((1 + y) / (1 - y), sqrt(-486664) u / x) (RFC 7748, 4.1). -/
def ofEdwards25519 (F : BaseField) (root : Nat) (q : Nat × Nat) : Point :=
  if q = (0, 1) then .infinity
  else if q.1 = 0 then .affine 0 0
  else
    let u := F.div (F.add 1 q.2) (F.sub 1 q.2)
    .affine u (F.mul root (F.div u q.1))

/-- The point for one of Curve448 on the curve x² + y² = 1 + d x² y² to which that is birationally equivalent: (sqrt(156324) u / v, (1 + u) / (1 - u)) (RFC 7748, 4.2). It takes the point at infinity to (0, -1) and not to the neutral (0, 1), so
that a sum comes to the sum and (0, -1); and it takes the base point of order n to one of order 2 n, which the text prints (`docs/spec-issues/`). -/
def toEdwardsOf448 (F : BaseField) (root : Nat) : Point → Nat × Nat
  | .infinity => (0, F.neg 1)
  | .affine u v => if u = 0 ∧ v = 0 then (0, 1) else (F.mul root (F.div u v), F.div (F.add 1 u) (F.sub 1 u))

/-- Curve448's point for one of that curve: ((y - 1) / (y + 1), sqrt(156324) u / x) (RFC 7748, 4.2). -/
def ofEdwardsOf448 (F : BaseField) (root : Nat) (q : Nat × Nat) : Point :=
  if q.1 = 0 then (if q.2 = 1 then .affine 0 0 else .infinity)
  else
    let u := F.div (F.sub q.2 1) (F.add q.2 1)
    .affine u (F.mul root (F.div u q.1))

/-- Curve448's point for one of Edwards448: (y² / x², (2 - x² - y²) y / x³) (RFC 7748, 4.2). -/
def ofEdwards448 (F : BaseField) (q : Nat × Nat) : Point :=
  if q.1 = 0 then .infinity
  else
    let (xx, yy) := (F.square q.1, F.square q.2)
    .affine (F.div yy xx) (F.div (F.mul (F.sub (F.sub (F.ofNat 2) xx) yy) q.2) (F.mul xx q.1))

/-- Edwards448's point for one of Curve448 (RFC 7748, 4.2). -/
def toEdwards448 (F : BaseField) : Point → Nat × Nat
  | .infinity => (0, 1)
  | .affine u v =>
    let two := F.ofNat 2
    let (uu, vv) := (F.square u, F.square v)
    let u4 := F.square uu
    let x := F.div (F.mul (F.ofNat 4) (F.mul v (F.sub uu 1))) (F.add (F.add (F.sub u4 (F.mul two uu)) (F.mul (F.ofNat 4) vv)) 1)
    let above := F.add (F.sub (F.sub (F.mul u4 u) (F.mul two (F.mul uu u))) (F.mul (F.ofNat 4) (F.mul u vv))) u
    let below := F.add (F.sub (F.sub (F.sub (F.mul u4 u) (F.mul two (F.mul uu vv))) (F.mul two (F.mul uu u))) (F.mul two vv)) u
    (x, F.div (F.neg above) below)

end Crypto.Ec
