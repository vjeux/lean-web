import Raster.CodePoints
import Raster.Color.Icc.Profile

/-!
# The curves of ICC profiles (ICC.1:2022, 10.6, 10.18 and Annex F.1; ICC.1:2001-04, 6.5.3)

A curve goes from a number between 0 and 1 to another one. It is a power, values at even distances with lines between them, or one of five formulas. `Curve.at_` has its value and `Curve.inverse?` the number that it
is the value of, each between two bounds (`Raster.Real.Interval`), for most of them are no fractions.
-/

namespace Raster.Icc

open Real (Interval)

/-- Numbers in so many bytes each, the most significant byte first: whole ones in one or two bytes, which stand for a part of the largest one, and `float32Number`s in four. -/
structure Numbers where
  data : ByteArray
  start : Nat
  width : Nat
  count : Nat
deriving DecidableEq

namespace Numbers

/-- So many numbers, if the bytes are there, and where each has four of them if all are `float32Number`s (4.3). -/
def read? (data : ByteArray) (start width count : Nat) : Option Numbers := do
  guard (start + width * count ≤ data.size)
  guard (width ≠ 4 || (List.range count).all fun k => isReal (bigEndian data (start + 4 * k) 4))
  return { data, start, width, count }

/-- A number as it stands there. -/
def raw (own : Numbers) (k : Nat) : Nat := bigEndian own.data (own.start + own.width * k) own.width

/-- What the largest one stands for 1 with. [ICC.1:2022: 10.10/32, 33, 35; 10.11/29, 30, 32; 10.12.1/18, 19; 10.13.1/18, 19; A.4/5, 6; ICC.1:2001-04: 6.5.3/10; A.2/5 to 8] -/
def most (own : Numbers) : Nat := if own.width = 4 then 1 else 256 ^ own.width - 1

/-- A number before it is divided by `most`. Those of four bytes are all numbers (`read?`). -/
def scaled (own : Numbers) (k : Nat) : Dyadic := if own.width = 4 then ((Real.binary32.ofBits (own.raw k)).getD 0) else .ofInt (own.raw k)

end Numbers

inductive Curve where
  /-- `curveType` with one number, or with none, which is 1. -/
  | power (exponent : Rat)
  /-- `curveType` with more, and the tables of `lut8Type` and `lut16Type`. -/
  | sampled (values : Numbers)
  /-- `parametricCurveType`: `(a * x + b) ^ g + e` from `d` on, and `c * x + f` below it. The five kinds have some of these numbers and say the others by their form. -/
  | formula (g a b c d e f : Rat)
deriving DecidableEq

namespace Curve

/-- How many numbers each kind of formula has (10.18, Table 68). -/
def parameters : List Nat := [1, 3, 4, 5, 7]

/-- The formula of a kind. In the kinds 1 and 2 the two parts meet where `a * x + b` is 0, so there is none where `a` is 0. [ICC.1:2022: 10.18/28] -/
def ofKind? : (kind : Nat) → List Rat → Option Curve
  -- [ICC.1:2022: 10.18/9]
  | 0, [g] => some (.formula g 1 0 0 0 0 0)
  -- [ICC.1:2022: 10.18/10, 11]
  | 1, [g, a, b] => if a = 0 then none else some (.formula g a b 0 (-b / a) 0 0)
  -- [ICC.1:2022: 10.18/12 to 14]
  | 2, [g, a, b, c] => if a = 0 then none else some (.formula g a b 0 (-b / a) c c)
  -- [ICC.1:2022: 10.18/15 to 19]
  | 3, [g, a, b, c, d] => some (.formula g a b c d 0 0)
  -- [ICC.1:2022: 10.18/20]
  | 4, [g, a, b, c, d, e, f] => some (.formula g a b c d e f)
  | _, _ => none

/-- A curve of either type at some place, and where it ends (10.6, 10.18). Its first four bytes say the type, and the next four are for later. -/
def read? (data : ByteArray) (i : Nat) : Option (Curve × Nat) := do
  guard (i + 12 ≤ data.size)
  let type := bigEndian data i 4
  if type = code "curv" then
    -- [ICC.1:2022: 10.6/1; ICC.1:2001-04: 6.5.3/1]
    let count := bigEndian data (i + 8) 4
    let values ← Numbers.read? data (i + 12) 2 count
    return (match count with
      -- [ICC.1:2022: 10.6/11; ICC.1:2001-04: 6.5.3/7]
      | 0 => .power 1
      -- [ICC.1:2022: 10.6/8, 12, 13; ICC.1:2001-04: 6.5.3/8, 9]
      | 1 => .power (smallFixed data (i + 12))
      -- [ICC.1:2022: 10.6/4; ICC.1:2001-04: 6.5.3/4 to 6]
      | _ => .sampled values, i + 12 + 2 * count)
  else
    -- [ICC.1:2022: 10.18/4]
    guard (type = code "para")
    -- [ICC.1:2022: 10.18/1, 5]
    let kind := bigEndian data (i + 8) 2
    -- [ICC.1:2022: 10.18/6]
    let count ← parameters[kind]?
    guard (i + 12 + 4 * count ≤ data.size)
    -- [ICC.1:2022: 10.18/7, 21]
    return (← ofKind? kind ((List.range count).map fun k => fixed data (i + 12 + 4 * k)), i + 12 + 4 * count)

/-! ## Its values -/

/-- The part of an interval that is between two numbers, and the nearer one of them where none is. -/
def clip (low high : Rat) (p : Nat) (x : Interval) : Interval :=
  let (low, high) := (Real.ofRat p low, Real.ofRat p high)
  ⟨Real.least (Real.greatest x.low low.low) high.high, Real.least (Real.greatest x.high low.low) high.high⟩

/-- A number to some power. Below 0 there is one only for whole powers, and for 0 none where the power is not above 0. -/
def raised (p : Nat) (x : Interval) (y : Rat) : Option Interval :=
  if x.low < 0 && y.den = 1 && y ≠ 0 then do
    -- On one side of 0 the numbers of a whole power rise and on the other they do so too or fall.
    let power (x : Interval) : Option Interval := if 0 < y then Coded.power p x y else if x.low ≤ 0 then none else (Coded.power p x (-y)).bind fun v => if v.low ≤ 0 then none else some (Interval.div p (.point 1) v)
    let below ← power ⟨Real.greatest (-x.high) 0, -x.low⟩
    let below := if y.num % 2 = 0 then below else below.neg
    if x.high < 0 then return below
    return below.hull (← power ⟨0, x.high⟩)
  else if 0 < y then Coded.power p x y
  else if x.low ≤ 0 then none
  else if y = 0 then some (.point 1)
  else (Coded.power p x (-y)).bind fun v => if v.low ≤ 0 then none else some (Interval.div p (.point 1) v)

/-- Between two neighbors a line: the value for a number that is no interval, times `most`. -/
def between (values : Numbers) (x : Dyadic) : Dyadic :=
  let place := x * .ofInt (values.count - 1)
  let k := (Real.floor place).toNat
  if values.count ≤ k + 1 then values.scaled (values.count - 1)
  else values.scaled k + (values.scaled (k + 1) - values.scaled k) * (place - .ofInt k)

/-- All values of such a curve for the numbers of an interval between 0 and 1: those at its ends, and those of the table in between. -/
def sampledAt (p : Nat) (values : Numbers) (x : Interval) : Interval :=
  -- [ICC.1:2022: 10.6/18]
  let (first, last) := (between values x.low, between values x.high)
  -- [ICC.1:2022: 10.6/16; 10.10/27 to 29; 10.11/22, 23, 25; 10.12.1/15, 16; 10.13.1/15, 16; ICC.1:2001-04: 6.5.7/11 to 13; 6.5.8/11, 12]
  let (from_, to) := (Real.ceil (x.low * .ofInt (values.count - 1)), Real.floor (x.high * .ofInt (values.count - 1)))
  -- [ICC.1:2001-04: 6.5.7/15; 6.5.8/15]
  let inside := (List.range (to + 1 - from_).toNat).map fun k => values.scaled (from_.toNat + k)
  let all : Interval := inside.foldl (fun i v => i.hull (.point v)) ⟨Real.least first last, Real.greatest first last⟩
  -- [ICC.1:2022: 10.6/17]
  all.div p (.point (.ofInt values.most))

/-- The value of a formula, before it is cut: for numbers on both sides of the joint those of both parts. None where it has none. -/
def formulaAt (p : Nat) (g a b c d e f : Rat) (x : Interval) : Option Interval :=
  let of (q : Rat) := Real.ofRat p q
  -- [ICC.1:2022: 10.17/42, 43; 10.18/9, 12, 15, 17, 20, 24 to 26]
  let upper (x : Interval) : Option Interval := (raised p (((of a).mul x).add (of b)) g).map (·.add (of e))
  -- [ICC.1:2022: 10.18/11, 14, 19]
  let lower (x : Interval) : Interval := ((of c).mul x).add (of f)
  let joint := of d
  -- [ICC.1:2022: 10.18/16]
  if joint.high ≤ x.low then upper x
  -- [ICC.1:2022: 10.18/10, 13, 18]
  else if x.high < joint.low then some (lower x)
  -- At the joint itself the upper part counts.
  else if x.isPoint && x.low.toRat = d then upper x
  else do return (lower ⟨x.low, Real.least x.high joint.high⟩).hull (← upper ⟨Real.greatest x.low joint.low, Real.greatest x.high joint.high⟩)

/-- The value for a number between 0 and 1, which is between them too: what would be outside is cut (10.6, 10.18). None where the numbers of a formula have no value, of which the text says nothing. [ICC.1:2022: 10.6/9] -/
def at_ (own : Curve) (p : Nat) (x : Interval) : Option Interval :=
  -- [ICC.1:2022: 10.6/10; 10.12.1/14; 10.13.1/14; 10.18/22]
  let x := clip 0 1 p x
  match own with
  | .power exponent => (raised p x exponent).map (clip 0 1 p)
  -- [ICC.1:2022: 10.10/31; 10.11/28; ICC.1:2001-04: 6.5.7/16, 18; 6.5.8/16, 18]
  | .sampled values => some (sampledAt p values x)
  -- [ICC.1:2022: 10.12.5/7; 10.13.3/7; 10.18/23]
  | .formula g a b c d e f => (formulaAt p g a b c d e f x).map (clip 0 1 p)

/-! ## Its inverse (Annex F.1) -/

/-- Whether some numbers never fall, or never rise, and are not all the same: then there is an inverse, and this says which way they go. -/
def risesOf? (values : Numbers) : Option Bool :=
  let pairs := (List.range (values.count - 1)).map fun k => compare (values.raw k) (values.raw (k + 1))
  if pairs.all (· != .gt) then if pairs.any (· = .lt) then some true else none
  else if pairs.all (· != .lt) then some false else none

/-- The number for a value of a table that never falls, or for the nearest value that it has: the last line that is not flat and begins at the value or before it has it. So where a part of the curve is flat it is the last
number there, and the first one where that part goes to the end. -/
def sampledInverse (p : Nat) (values : Numbers) (isRising : Bool) (y : Dyadic) : Interval :=
  let sign (v : Dyadic) : Dyadic := if isRising then v else -v
  let value (k : Nat) := sign (values.scaled k)
  let y := Real.greatest (sign (y * .ofInt values.most)) (value 0)
  let rec find : (k : Nat) → Nat
    | 0 => 0
    | k + 1 => if value k ≤ y && value k < value (k + 1) then k else find k
  let k := find (values.count - 1)
  let (a, b) := (value k, value (k + 1))
  let part := if a < b then Interval.div p (.point (Real.least y b - a)) (.point (b - a)) else .point 0
  (part.add (.point (.ofInt k))).div p (.point (.ofInt (values.count - 1)))

/-- The number whose value this is, or whose value is nearest to it. None for a curve that is flat everywhere, or rises and falls. [ICC.1:2022: F.1/3] -/
def inverse? (own : Curve) (p : Nat) (y : Interval) : Option Interval := do
  -- [ICC.1:2022: F.1/6]
  let y := clip 0 1 p y
  match own with
  -- [ICC.1:2022: F.1/2]
  | .power exponent => guard (0 < exponent); raised p y (1 / exponent)
  | .sampled values =>
    -- [ICC.1:2022: F.1/1; F.2/9, 10; F.3/14, 15]
    let isRising ← risesOf? values
    -- [ICC.1:2022: F.1/4, 5]
    return (sampledInverse p values isRising y.low).hull (sampledInverse p values isRising y.high)
  | .formula g a b c d e f =>
    guard (g ≠ 0 && a ≠ 0)
    let of (q : Rat) := Real.ofRat p q
    let isRising := 0 < a * g
    let joint := max 0 (min 1 d)
    -- The value of the upper part at the joint, and that which the lower one goes to; they have to go the same way.
    let first ← (raised p (of (max 0 (a * joint + b))) g).map (·.add (of e))
    let last := of (c * joint + f)
    guard (d ≤ 0 || (if isRising then 0 ≤ c && last.low ≤ first.high else c ≤ 0 && first.low ≤ last.high))
    let isUpper := d ≤ 0 || !(if isRising then y.less first else first.less y).getD false
    if isUpper then
      let root ← raised p ⟨Real.greatest (y.sub (of e)).low 0, Real.greatest (y.sub (of e)).high 0⟩ (1 / g)
      return clip joint 1 p ((root.sub (of b)).div p (of a))
    -- Where the lower part is flat, its last number is the joint.
    if c = 0 then return of joint
    return clip 0 joint p ((y.sub (of f)).div p (of c))

end Curve

end Raster.Icc
