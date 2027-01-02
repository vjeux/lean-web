import IsoC.Floating.Elementary

/-!
# The functions of a complex number

What the functions of <complex.h> are (C23 7.3.5 to 7.3.8), by formulas with real numbers whose parts are rounded one by one, and with what Annex G says for zeros, infinities and NaNs (C23 G.6). Where a sign of a result is left open there, `isMinus` is
the answer.
-/

namespace IsoC.Floating

namespace Elementary

/-- A result with two parts, and whether an exception “invalid” can come with it or not (C23 G.6.2.1p1/5). -/
structure Pair where
  re : Answer
  im : Answer
  mayBeInvalid : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace Pair

/-- The conjugate. -/
def conj (own : Pair) : Pair := { own with im := { own.im with value := own.im.value.negate } }
/-- Times −1. -/
def negate (own : Pair) : Pair := { own with re := { own.re with value := own.re.value.negate }, im := { own.im with value := own.im.value.negate } }
/-- Real and imaginary part, the one for the other: what one gets by multiplying the argument and the result with i (C23 G.6.1p8). -/
def swap (own : Pair) : Pair := { own with re := own.im, im := own.re }

end Pair

variable (at_ : Place)

def newNan : Number := .nan at_.mode.isNanNegative false 0
/-- NaN + iNaN, by a NaN that an argument has if there is one (C23 5.3.5.3.3p10/2). -/
def nans (x y : Number) (isInvalid : Bool := false) : Pair :=
  let own := if x.isNan then x.quiet else if y.isNan then y.quiet else newNan at_
  ⟨⟨own, { invalid := isInvalid }, if isInvalid then .domain else .none⟩, exactly own, (x.isNan || y.isNan) && !(x.isNan && y.isNan) && !isInvalid⟩

/-- An infinity and a zero as an exact part of a result. -/
def inf (isNegative : Bool := false) : Answer := exactly (.infinity isNegative)
def nil (isNegative : Bool := false) : Answer := exactly (.zero at_.format isNegative)

/-- A part of a product: one that is zero or one, or a real number with its bounds. -/
inductive Factor where
  | zero (isNegative : Bool)
  | one
  | real (bounds : Nat → Bounds)

/-- The product of two parts, rounded once. -/
def product (a b : Factor) : Answer :=
  match a, b with
  | .zero s, .zero s' => nil at_ (s != s')
  | .zero s, .one | .one, .zero s => nil at_ s
  | .one, .one => exactly (one at_)
  | .zero s, .real f | .real f, .zero s => nil at_ (s != decide ((f 64).interval.hi ≤ 0))
  | .one, .real f | .real f, .one => Elementary.real at_ f
  | .real f, .real g => Elementary.real at_ fun n => times n (f n) (g n)

/-- Whether a part is a zero of either sign. -/
def isZero : Number → Bool := Number.isZero

/-- Whether the third power of a number is far less than it. -/
def relative (x : Nat × Nat) (n : Nat) (own : Interval) : Bounds :=
  -- The number itself with what is uncertain of it, when it is very small: that is good enough then.
  let less := -size x
  if 40 < less && at_.format.precision + 8 < less then
    let near := ofParts n x
    { near with interval := near.interval.widen (2 ^ (n + 4 - min (n + 4) (2 * less).toNat)) }
  else .of n own

/-- The functions of a finite number as such parts. -/
def sine (y : Number) : Factor :=
  let own := parts at_ y
  if y.isZero then .zero y.isNegative else .real fun n => negative y.isNegative (relative at_ own n (Interval.sinCosOf n own.1 own.2).1)
def cosine (y : Number) : Factor :=
  let own := parts at_ y
  if y.isZero then .one else .real fun n => .of n (Interval.sinCosOf n own.1 own.2).2
def sineh (x : Number) : Factor :=
  let own := parts at_ x
  if x.isZero then .zero x.isNegative
  else if isLarge at_ own then .real fun n => let whole := powerOf .e false own n; negative x.isNegative ⟨⟨whole.interval.lo - 1, whole.interval.hi⟩, whole.exponent - 1⟩
  else .real fun n => let (up, down) := both (n + 1) own; negative x.isNegative (relative at_ own n ((up - down).lower 2))
def cosineh (x : Number) : Factor :=
  let own := parts at_ x
  if x.isZero then .one
  else if isLarge at_ own then .real fun n => let whole := powerOf .e false own n; ⟨⟨whole.interval.lo, whole.interval.hi + 1⟩, whole.exponent - 1⟩
  else .real fun n => let (up, down) := both (n + 1) own; .of n ((up + down).lower 2)
def power (x : Number) : Factor :=
  let own := parts at_ x
  if x.isZero then .one else .real (powerOf .e x.isNegative own)

/-- ∞ or 0 times cos y + i sin y for a finite y (C23 G.6.1p10). -/
def turned (size : Bool → Answer) (y : Number) : Pair :=
  let sign (own : Factor) : Bool := match own with
    | .zero s => s
    | .one => false
    | .real f => (f 64).interval.hi ≤ 0
  ⟨size (sign (cosine at_ y)), size (sign (sine at_ y)), false⟩

/-! ## Exponential and hyperbolic functions -/

/-- C23 7.3.7.1, G.6.4.1, 7.3.7.1p2, 7.3.7.1p3, G.6.4.1p1/1 to G.6.4.1p1/7, G.6.4.1p1/9, G.6.4.1p1/11 to G.6.4.1p1/14 -/
def cexp (isMinus : Bool) (x y : Number) : Pair :=
  match x, y with
  | .finite .., .finite .. => ⟨product at_ (power at_ x) (cosine at_ y), product at_ (power at_ x) (sine at_ y), false⟩
  | .finite .., .infinity _ => nans at_ x y true
  | .finite .., .nan .. => nans at_ x y
  | .infinity false, .finite .. => if y.isZero then ⟨inf, exactly y, false⟩ else turned at_ (fun s => inf s) y
  | .infinity true, .finite .. => turned at_ (fun s => nil at_ s) y
  -- The sign of the imaginary part is open by itself (C23 G.6.4.1p1/8, G.6.4.1p1/10): `hasOpenSigns`.
  | .infinity true, _ => ⟨nil at_ isMinus, nil at_, false⟩
  | .infinity false, .infinity _ => ⟨{ inf isMinus with flags := { invalid := true }, trouble := .domain }, exactly (newNan at_), false⟩
  | .infinity false, .nan .. => ⟨inf isMinus, exactly y.quiet, false⟩
  | .nan .., _ => if y.isZero then ⟨exactly x.quiet, exactly y, false⟩ else nans at_ x y

/-- Whether the signs of both parts of `cexp` are open, each by itself (C23 G.6.4.1p1/8, G.6.4.1p1/10). -/
def hasOpenSigns (x y : Number) : Bool := match x with | .infinity true => !y.isFinite | _ => false

/-- C23 7.3.6.5, G.6.3.5, 7.3.6.5p2, 7.3.6.5p3, G.6.3.5p1/1 to G.6.3.5p1/13: an odd function of both parts. -/
def csinh (isMinus : Bool) (x y : Number) : Pair :=
  match x, y with
  | .finite .., .finite .. => ⟨product at_ (sineh at_ x) (cosine at_ y), product at_ (cosineh at_ x) (sine at_ y), false⟩
  | .finite .., .infinity _ => if x.isZero then ⟨{ nil at_ isMinus with flags := { invalid := true }, trouble := .domain }, exactly (newNan at_), false⟩ else nans at_ x y true
  | .finite .., .nan .. => if x.isZero then ⟨nil at_ isMinus, exactly y.quiet, false⟩ else nans at_ x y
  | .infinity s, .finite .. =>
    if y.isZero then ⟨inf s, exactly y, false⟩
    else let own := turned at_ (fun s => inf s) y; if s then { own with re := { own.re with value := own.re.value.negate } } else own
  | .infinity _, .infinity _ => ⟨{ inf isMinus with flags := { invalid := true }, trouble := .domain }, exactly (newNan at_), false⟩
  | .infinity _, .nan .. => ⟨inf isMinus, exactly y.quiet, false⟩
  | .nan .., _ => if y.isZero then ⟨exactly x.quiet, exactly y, false⟩ else nans at_ x y

/-- C23 7.3.6.4, G.6.3.4, 7.3.6.4p2, 7.3.6.4p3, G.6.3.4p1/1 to G.6.3.4p1/13: an even one. -/
def ccosh (isMinus : Bool) (x y : Number) : Pair :=
  match x, y with
  | .finite .., .finite .. => ⟨product at_ (cosineh at_ x) (cosine at_ y), product at_ (sineh at_ x) (sine at_ y), false⟩
  | .finite .., .infinity _ => if x.isZero then ⟨{ exactly (newNan at_) with flags := { invalid := true }, trouble := .domain }, nil at_ isMinus, false⟩ else nans at_ x y true
  | .finite .., .nan .. => if x.isZero then ⟨exactly y.quiet, nil at_ isMinus, false⟩ else nans at_ x y
  | .infinity s, .finite .. =>
    if y.isZero then ⟨inf, nil at_ (s != y.isNegative), false⟩
    else let own := turned at_ (fun s => inf s) y; if s then { own with im := { own.im with value := own.im.value.negate } } else own
  | .infinity _, .infinity _ => ⟨{ inf isMinus with flags := { invalid := true }, trouble := .domain }, exactly (newNan at_), false⟩
  | .infinity _, .nan .. => ⟨inf, exactly y.quiet, false⟩
  | .nan .., _ => if y.isZero then ⟨exactly x.quiet, nil at_ isMinus, false⟩ else nans at_ x y

/-- C23 7.3.6.6, G.6.3.6, 7.3.6.6p2, 7.3.6.6p3, G.6.3.6p1/1 to G.6.3.6p1/12: (sinh 2x + i sin 2y)/(cosh 2x + cos 2y). -/
def ctanh (isMinus : Bool) (x y : Number) : Pair :=
  match x, y with
  | .finite s _ _, .finite s' _ _ =>
    if x.isZero then ⟨exactly x, tan at_ y, false⟩
    else if y.isZero then ⟨tanh at_ x, exactly y, false⟩
    else
      let (a, b) := (parts at_ x, parts at_ y)
      let (a, b) := ((2 * a.1, a.2), (2 * b.1, b.2))
      if isLarge at_ a then
        -- 1 but for 2e⁻²ˣ·cos 2y, and 4e⁻²ˣ·sin y·cos y.
        let isLess := (Interval.sinCosOf 64 b.1 b.2).2.hi ≤ 0
        ⟨near at_ ((one at_).withSign s) (!isLess), real at_ fun n => negative s' (let own := times n (powerOf .e true a n) (.of n (Interval.sinCosOf n b.1 b.2).1); { own with exponent := own.exponent + 1 }), false⟩
      else
        -- The sum is never near zero unless both parts are so: then more digits say it.
        let below (n : Nat) : Interval := let (up, down) := both n a; let c := (Interval.sinCosOf n b.1 b.2).2; (up + down) + c.times 2
        ⟨real at_ fun n => let (up, down) := both n a; negative s (.of n ((up - down).div n (below n))), real at_ fun n => negative s' (.of n ((((Interval.sinCosOf n b.1 b.2).1).times 2).div n (below n))), false⟩
  | .finite .., .infinity _ => if x.isZero then ⟨exactly x, { exactly (newNan at_) with flags := { invalid := true }, trouble := .domain }, false⟩ else nans at_ x y true
  | .finite .., .nan .. => if x.isZero then ⟨exactly x, exactly y.quiet, false⟩ else nans at_ x y
  | .infinity s, .finite .. =>
    let doubled : Number := match y with | .finite s c q => if at_.format.base = 2 then .finite s c (q + 1) else .finite s (2 * c) q | other => other
    let isNegative := match sine at_ doubled with
      | .zero s => s
      | .one => false
      | .real f => (f 64).interval.hi ≤ 0
    ⟨exactly ((one at_).withSign s), nil at_ isNegative, false⟩
  | .infinity s, _ => ⟨exactly ((one at_).withSign s), nil at_ isMinus, false⟩
  | .nan .., _ => if y.isZero then ⟨exactly x.quiet, exactly y, false⟩ else nans at_ x y

/-! ## Logarithm and root -/

/-- x² + y² as a fraction. -/
def squares (x y : Number) : Nat × Nat :=
  let (a, b) := (parts at_ x, parts at_ y)
  lowest (a.1 * a.1 * (b.2 * b.2) + b.1 * b.1 * (a.2 * a.2), a.2 * a.2 * (b.2 * b.2))

/-- C23 7.3.7.2, G.6.4.2, 7.3.3p1/2, 7.3.3p1/3, 7.3.7.2p2, 7.3.7.2p3, G.6.4.2p1/1 to G.6.4.2p1/13: half of the logarithm of the square of the absolute value, and the angle. -/
def clog (x y : Number) : Pair :=
  match x, y with
  | .finite .., .finite .. =>
    if x.isZero && y.isZero then ⟨poleError true, atan2 at_ false y x, false⟩
    else
      let own := squares at_ x y
      ⟨if own.1 = own.2 then nil at_ else real at_ fun n => ⟨.log n own.1 own.2, -n - 1⟩, atan2 at_ false y x, false⟩
  | .nan .., .infinity _ => ⟨inf, exactly x.quiet, false⟩
  | .infinity _, .nan .. => ⟨inf, exactly y.quiet, false⟩
  | .nan .., _ | _, .nan .. => nans at_ x y
  | _, _ => ⟨inf, atan2 at_ false y x, false⟩

/-- C23 7.3.8.3, G.6.5.2: the greater part is the root of (|z| + |x|)/2, and the other one |y| divided by twice that (C23 7.3.8.3p2, 7.3.8.3p3, G.6.5.2p1/1 to G.6.5.2p1/10). -/
def csqrt (isMinus : Bool) (x y : Number) : Pair :=
  let s := y.isNegative
  match x, y with
  | _, .infinity _ => ⟨inf, exactly y, false⟩
  | .finite .., .finite .. =>
    if x.isZero && y.isZero then ⟨nil at_, exactly y, false⟩
    else if y.isZero then
      let root := squareRootOf at_ (parts at_ x)
      if x.isNegative then ⟨nil at_, { root with value := root.value.withSign s }, false⟩ else ⟨root, exactly y, false⟩
    else
      let (a, b) := (parts at_ x, parts at_ y)
      let own := squares at_ x y
      let sum (r : Nat × Nat) : Nat × Nat := lowest (r.1 * a.2 + a.1 * r.2, 2 * r.2 * a.2)
      let (great, small) : (Bool → Answer) × (Bool → Answer) :=
        match (rootOfParts 2 own).bind fun r => rootOfParts 2 (sum r) with
        | some root => (fun s => ratio at_ s root.1 root.2, fun s => ratio at_ s (b.1 * root.2) (2 * b.2 * root.1))
        | none =>
          -- As much is taken out of both as the greater one has, so that the digits are where the number is.
          let shift := (max (size a) (size b)).fdiv 2
          let scaled (own : Nat × Nat) (k : Int) : Nat × Nat := if 0 ≤ k then (own.1, own.2 * 2 ^ k.toNat) else (own.1 * 2 ^ (-k).toNat, own.2)
          let root (n : Nat) : Interval :=
            let w := 2 * n + 8
            let absolute := (let own := scaled own (4 * shift); Interval.ofRatio w own.1 own.2).sqrt w
            let first := let own := scaled a (2 * shift); Interval.ofRatio w own.1 own.2
            ((absolute + first).over 2 |>.sqrt w).lower (n + 8)
          (fun s => real at_ fun n => negative s ⟨root n, shift - n⟩,
            fun s => real at_ fun n => negative s (let own := quotient n (ofParts n b) ⟨root n, shift - n⟩; { own with exponent := own.exponent - 1 }))
      if x.isNegative && !x.isZero then ⟨small false, great s, false⟩ else ⟨great false, small s, false⟩
  | .infinity true, .finite .. => ⟨nil at_, inf s, false⟩
  | .infinity false, .finite .. => ⟨inf, nil at_ s, false⟩
  | .infinity true, .nan .. => ⟨exactly y.quiet, inf isMinus, false⟩
  | .infinity false, .nan .. => ⟨inf, exactly y.quiet, false⟩
  | _, _ => nans at_ x y

/-! ## Inverse functions -/

/-- Half of |z + 1| + |z − 1|, which is at least 1, for z = x + iy by their fractions without signs. -/
def halfSum (n : Nat) (a b : Nat × Nat) : Interval :=
  let w := 2 * n + 4
  let below := a.2 * b.2
  let (x, y) := (a.1 * b.2, b.1 * a.2)
  let distance (d : Nat) : Interval := (Interval.ofRatio w (d * d + y * y : Nat) (below * below)).sqrt w
  let d := if x < below then below - x else x - below
  ((distance (x + below) + distance d).over 2).lower (n + 4)

/-- The parts of the arc sine for the first quadrant, neither of which is zero: asin(x/a) and ln(a + √(a² − 1)) for that a. -/
def arcParts (a b : Nat × Nat) : (Nat → Bounds) × (Nat → Bounds) :=
  (fun n =>
    let w := 2 * n
    let sum := halfSum w a b
    let quotient := (Interval.ofRatio w a.1 a.2).div w sum
    let one := Interval.ofInt w 1
    let rest := one - quotient.mul w quotient
    -- The arc sine by the arc tangent, and that from the other end when the sine is near 1.
    if rest.lo ≤ 0 then .of n ⟨0, 2 ^ (n + 1)⟩
    else .of n ((Interval.atan w (quotient.div w (rest.sqrt w))).lower n),
    fun n =>
    let w := 2 * n
    let sum := halfSum w a b
    let one := Interval.ofInt w 1
    let sum : Interval := ⟨max one.lo sum.lo, max one.lo sum.hi⟩
    let rest := (sum.mul w sum) - one
    let rest : Interval := ⟨max 0 rest.lo, max 0 rest.hi⟩
    .of n ((Interval.logOf w (sum + rest.sqrt w)).lower n))

/-- π/2, and other parts of π. -/
def eighth (count : Nat) (s : Bool) : Answer := eighths at_ false s count

/-- C23 7.3.5.2 for finite numbers, by the signs of both parts. -/
def casinFinite (x y : Number) : Pair :=
  let (a, b) := (parts at_ x, parts at_ y)
  let (s, s') := (x.isNegative, y.isNegative)
  if x.isZero then ⟨exactly x, asinh at_ y, false⟩
  else if y.isZero then
    if a.1 ≤ a.2 then ⟨asin at_ false x, exactly y, false⟩
    else let own := acosh at_ (x.withSign false); ⟨eighth at_ 2 s, { own with value := own.value.withSign s' }, false⟩
  else let (re, im) := arcParts a b; ⟨real at_ fun n => negative s (re n), real at_ fun n => negative s' (im n), false⟩

/-- C23 7.3.5.1, G.6.2.1, 7.3.5.1p2, 7.3.5.1p3, G.6.2.1p1/1 to G.6.2.1p1/4, G.6.2.1p1/6 to G.6.2.1p1/9, G.6.2.1p1/11 to G.6.2.1p1/13 -/
def cacos (isMinus : Bool) (x y : Number) : Pair :=
  let s' := y.isNegative
  match x, y with
  | .finite s _ _, .finite .. =>
    if x.isZero then let own := asinh at_ y; ⟨eighth at_ 2 false, { own with value := own.value.negate }, false⟩
    else if y.isZero then
      let a := parts at_ x
      if a.1 ≤ a.2 then ⟨acos at_ false x, exactly y.negate, false⟩
      else let own := acosh at_ (x.withSign false); ⟨if s then eighth at_ 4 false else nil at_, { own with value := own.value.withSign (!s') }, false⟩
    else
      let (re, im) := arcParts (parts at_ x) (parts at_ y)
      ⟨real at_ fun n => let own := (re n).interval; .of n ((Interval.pi n).over 2 + (if s then own else own.neg)), real at_ fun n => negative (!s') (im n), false⟩
  | .finite .., .infinity s' => ⟨eighth at_ 2 false, inf (!s'), false⟩
  | .finite .., .nan .. => if x.isZero then ⟨eighth at_ 2 false, exactly y.quiet, false⟩ else nans at_ x y
  | .infinity s, .finite .. => ⟨if s then eighth at_ 4 false else nil at_, inf (!s'), false⟩
  | .infinity s, .infinity s' => ⟨eighth at_ (if s then 3 else 1) false, inf (!s'), false⟩
  | .infinity _, .nan .. => ⟨exactly y.quiet, inf isMinus, false⟩
  | .nan .., .infinity s' => ⟨exactly x.quiet, inf (!s'), false⟩
  | .nan .., _ => nans at_ x y

/-- C23 7.3.6.1, G.6.3.1, 7.3.6.1p2, 7.3.6.1p3, G.6.3.1p1/1 to G.6.3.1p1/13: the same with the parts the one for the other, so that the real one isn't negative. -/
def cacosh (isMinus : Bool) (x y : Number) : Pair :=
  let own := cacos at_ false x y
  let im := own.re
  let isNegative := if y.isNan then isMinus else y.isNegative
  ⟨{ own.im with value := if own.im.value.isNan then own.im.value else own.im.value.withSign false }, if im.value.isNan then im else { im with value := im.value.withSign isNegative }, own.mayBeInvalid⟩

/-- C23 7.3.6.2, G.6.3.2, 7.3.6.2p2, 7.3.6.2p3, G.6.3.2p1/1 to G.6.3.2p1/12 -/
def casinh (isMinus : Bool) (x y : Number) : Pair :=
  match x, y with
  | .finite .., .finite .. => (casinFinite at_ y x).swap
  | .finite s _ _, .infinity s' => ⟨inf s, eighth at_ 2 s', false⟩
  | .infinity s, .finite s' _ _ => ⟨inf s, nil at_ s', false⟩
  | .infinity s, .infinity s' => ⟨inf s, eighth at_ 1 s', false⟩
  | .infinity s, .nan .. => ⟨inf s, exactly y.quiet, false⟩
  | .nan .., .infinity _ => ⟨inf isMinus, exactly x.quiet, false⟩
  | .nan .., .finite .. => if y.isZero then ⟨exactly x.quiet, exactly y, false⟩ else nans at_ x y
  | _, .nan .. => nans at_ x y

/-- C23 7.3.6.3, G.6.3.3: a quarter of ln(((1 + x)² + y²)/((1 − x)² + y²)), and half the angle of 1 − x² − y² + 2iy (C23 7.3.6.3p2, 7.3.6.3p3, G.6.3.3p1/1 to G.6.3.3p1/12). -/
def catanh (isMinus : Bool) (x y : Number) : Pair :=
  match x, y with
  | .finite s _ _, .finite s' _ _ =>
    let (a, b) := (parts at_ x, parts at_ y)
    if x.isZero then ⟨exactly x, atan at_ false y, false⟩
    else if y.isZero && a.1 = a.2 then ⟨poleError s, exactly y, false⟩
    else
      let below := a.2 * b.2
      let (u, v) := (a.1 * b.2, b.1 * a.2)
      let least := if u < below then below - u else u - below
      let (top, bottom) := ((below + u) * (below + u) + v * v, least * least + v * v)
      let re := real at_ fun n => negative s ⟨.log n top bottom, -n - 2⟩
      let im :=
        if y.isZero then (if a.1 < a.2 then exactly y else eighth at_ 2 s')
        else
          let (one, rest) := (below * below, u * u + v * v)
          let isBehind := one < rest
          let other := if isBehind then rest - one else one - rest
          if other = 0 then eighth at_ 1 s'
          else real at_ fun n =>
            let own := Interval.atan (n + 1) (.ofRatio (n + 1) (2 * v * below : Nat) other)
            negative s' (.of n ((if isBehind then Interval.pi (n + 1) - own else own).lower 2))
      ⟨re, im, false⟩
  | .infinity s, .nan .. => ⟨nil at_ s, exactly y.quiet, false⟩
  | .nan .., .infinity s' => ⟨nil at_ isMinus, eighth at_ 2 s', false⟩
  | .finite s _ _, .nan .. => if x.isZero then ⟨nil at_ s, exactly y.quiet, false⟩ else nans at_ x y
  | .nan .., _ => nans at_ x y
  | _, _ => ⟨nil at_ x.isNegative, eighth at_ 2 y.isNegative, false⟩

/-! ## Powers -/

/-- x^n for a whole number n, exactly, where that isn't too long: real and imaginary part as whole numbers over one denominator. -/
def wholePower (x y : Number) (n : Nat) : Option (Int × Int × Nat) :=
  let (a, b) := (parts at_ x, parts at_ y)
  let below := Nat.lcm a.2 b.2
  let sign (own : Number) (n : Nat) : Int := if own.isNegative then -(n : Int) else n
  let (u, v) := (sign x (a.1 * (below / a.2)), sign y (b.1 * (below / b.2)))
  if 20000 < n * (Nat.log2 (u.natAbs + v.natAbs + below) + 1) then none
  else
    let (re, im) := (List.range n).foldl (fun (re, im) _ => (re * u - im * v, re * v + im * u)) ((1 : Int), (0 : Int))
    some (re, im, below ^ n)

/-- C23 7.3.8.2 for numbers that are finite, the first one not zero: e to the power y·ln x. A whole power is exact before it is rounded. -/
def cpowFinite (x y u v : Number) : Pair :=
  let exact? := if v.isZero then
      let own := parts at_ u
      if own.1 % own.2 = 0 && own.1 / own.2 < 5000 then (wholePower at_ x y (own.1 / own.2)).map fun own => (u.isNegative, own) else none
    else none
  let signed (n : Int) (d : Nat) (sign : Bool) : Answer := if n = 0 then nil at_ sign else ratio at_ (n < 0) n.natAbs d
  match exact? with
  | some (isBelow, re, im, d) =>
    if isBelow then
      -- 1/(re + i·im) for the denominator d.
      let size := (re * re + im * im).toNat
      ⟨signed (re * d) size false, signed (-im * d) size false, false⟩
    else ⟨signed re d false, signed im d false, false⟩
  | none =>
    let own := squares at_ x y
    let angle (n : Nat) : Interval :=
      if y.isZero then (if x.isNegative then (if y.isNegative then (Interval.pi n).neg else .pi n) else ⟨0, 0⟩)
      else if x.isZero then (let half := (Interval.pi n).over 2; if y.isNegative then half.neg else half)
      else
        let (a, b) := (parts at_ x, parts at_ y)
        let own := Interval.atan n (.ofRatio n (b.1 * a.2 : Nat) (b.2 * a.1))
        let own := if x.isNegative then Interval.pi n - own else own
        if y.isNegative then own.neg else own
    let (c, d) := (parts at_ u, parts at_ v)
    let more := (max 0 (max (Elementary.size c) (Elementary.size d))).toNat + 20
    let signed (own : Number) (i : Interval) : Interval := if own.isNegative then i.neg else i
    -- The exponent, in units of 2⁻ⁿ.
    let real_ (n : Nat) : Interval :=
      let w := n + more
      let log := (Interval.log w own.1 own.2).over 2
      (signed u (((log.times c.1).over c.2)) - signed v (((angle w).times d.1).over d.2)).lower more
    let imaginary (n : Nat) : Interval :=
      let w := n + more
      let log := (Interval.log w own.1 own.2).over 2
      (signed v (((log.times d.1).over d.2)) + signed u (((angle w).times c.1).over c.2)).lower more
    let size (n : Nat) : Bounds := .exp n real_
    let turned (n : Nat) : Interval × Interval :=
      let own := imaginary (n + 8)
      -- Both bounds are whole numbers over a power of two: between them the functions change by no more than they differ.
      let (s, c) := Interval.sinCosOf n own.lo (2 ^ (n + 8))
      let width := (own.hi - own.lo).toNat / 256 + 2
      (s.widen width, c.widen width)
    ⟨real at_ (fun n => times n (size n) (.of n (turned n).2)) 5, real at_ (fun n => times n (size n) (.of n (turned n).1)) 5, false⟩

end Elementary

end IsoC.Floating
