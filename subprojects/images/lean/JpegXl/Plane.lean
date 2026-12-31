import Raster.Elementary

/-!
# Real samples (ISO/IEC 18181-1, 4.2 and 5.2)

The text computes with real numbers. Here they are numbers of IEEE 754 with 64 bits, and a function that these don't have themselves is computed from sums, products and
quotients alone, so that it gives the same on every machine.
-/

namespace JpegXl

/-- Real samples in rows. -/
structure Plane where
  width : Nat
  height : Nat
  samples : FloatArray
deriving Inhabited

/-- A number of an array, 0 where there is none. -/
@[inline] def _root_.FloatArray.at_ (a : FloatArray) (i : Nat) : Float := if h : i < a.size then a.get i h else 0
@[inline] def _root_.FloatArray.put (a : FloatArray) (i : Nat) (v : Float) : FloatArray := if h : i < a.size then a.set i v h else a
@[inline] def _root_.FloatArray.add (a : FloatArray) (i : Nat) (v : Float) : FloatArray := if h : i < a.size then a.set i (a.get i h + v) h else a

def zeros (count : Nat) : FloatArray := count.fold (init := FloatArray.emptyWithCapacity count) fun _ _ all => all.push 0

/-- `Mirror` for one coordinate (5.2). A sample that is as far outside as the image is large needs it more than once. -/
def mirror (size : Nat) (at_ : Int) : Nat :=
  if 0 ≤ at_ && at_ < size then at_.toNat else
  let i := (at_ % (2 * size)).toNat
  if i < size then i else 2 * size - 1 - i

namespace Plane

@[inline] def at_ (own : Plane) (x y : Nat) : Float := own.samples.at_ (y * own.width + x)

/-- The sample at a place, or the one that a mirror at the edge shows there. -/
@[inline] def near (own : Plane) (x y : Int) : Float := own.at_ (mirror own.width x) (mirror own.height y)

@[inline] def make (width height : Nat) (sample : Nat → Nat → Float) : Plane :=
  { width, height, samples := height.fold (init := FloatArray.emptyWithCapacity (width * height)) fun y _ all => width.fold (init := all) fun x _ all => all.push (sample x y) }

def empty (width height : Nat) : Plane := make width height fun _ _ => 0

/-- As much of a plane as another size has, with 0 where the plane has nothing. -/
def cut (own : Plane) (width height : Nat) : Plane :=
  if own.width = width && own.height = height then own else make width height fun x y => if x < own.width then own.at_ x y else 0

@[inline] def map (own : Plane) (f : Float → Float) : Plane := make own.width own.height fun x y => f (own.at_ x y)

end Plane

/-! ## Functions of real numbers -/

namespace Real

def ln2 : Float := 0.6931471805599453
def pi : Float := 3.141592653589793

/-! What a series multiplies its terms by. A number that is written in a loop would be read from its digits each time, so these have names. -/

private def t3 : Float := 1 / 3
private def t5 : Float := 1 / 5
private def t7 : Float := 1 / 7
private def t9 : Float := 1 / 9
private def t11 : Float := 1 / 11
private def t13 : Float := 1 / 13
private def t15 : Float := 1 / 15
private def t17 : Float := 1 / 17
private def t19 : Float := 1 / 19
private def t21 : Float := 1 / 21
private def t2 : Float := 1 / 2
private def t4 : Float := 1 / 4
private def t6 : Float := 1 / 6
private def t8 : Float := 1 / 8
private def t10 : Float := 1 / 10
private def t12 : Float := 1 / 12
private def t14 : Float := 1 / 14
private def one : Float := 1
private def rootOf2 : Float := 1.4142135623730951
private def perLn2 : Float := 1 / ln2

/-- ln x for a positive number: of m 2ᵉ with m near 1 it is e ln 2 + 2 artanh ((m - 1) / (m + 1)), whose series needs eleven terms. -/
def ln (x : Float) : Float :=
  let bits := x.toBits
  let e : Int := Int.ofNat ((bits >>> 52) &&& 0x7FF).toNat - 1023
  let m := Float.ofBits ((bits &&& 0xFFFFFFFFFFFFF) ||| 0x3FF0000000000000)
  let isMore := m > rootOf2
  let m := if isMore then m * t2 else m
  let e := if isMore then e + 1 else e
  let s := (m - one) / (m + one)
  let q := s * s
  let sum := (((((((((t21 * q + t19) * q + t17) * q + t15) * q + t13) * q + t11) * q + t9) * q + t7) * q + t5) * q + t3) * q + one
  Float.ofInt e * ln2 + (s + s) * sum

/-- eˣ: of k ln 2 + r it is 2ᵏ eʳ, whose series needs fifteen terms. -/
def exp (x : Float) : Float :=
  let k := (x * perLn2 + t2).floor
  let r := x - k * ln2
  let sum := one + r * t8 * (one + r * t9 * (one + r * t10 * (one + r * t11 * (one + r * t12 * (one + r * t13 * (one + r * t14))))))
  let sum := one + r * (one + r * t2 * (one + r * t3 * (one + r * t4 * (one + r * t5 * (one + r * t6 * (one + r * t7 * sum))))))
  let n : Int := if k < 0 then -Int.ofNat (-k).toUInt64.toNat else Int.ofNat k.toUInt64.toNat
  Float.scaleB sum n

/-- A positive number to the power of another. 0 to it is 0. -/
def pow (x y : Float) : Float := if x ≤ 0 then 0 else exp (y * ln x)

/-- The error function: 2/√π e^(-x²) times the sum of 2ⁿ x²ⁿ⁺¹ / (1 · 3 · … · (2n + 1)), whose terms are all positive. From 6 on it is 1. -/
def erf (x : Float) : Float :=
  let a := x.abs
  if a ≥ 6 then (if x < 0 then -1 else 1) else
  let q := 2 * a * a
  let (sum, _) := (List.range 160).foldl (init := (a, a)) (fun (sum, term) n =>
    let term := term * q / Float.ofNat (2 * n + 3)
    (sum + term, term))
  let size := 2 / pi.sqrt * exp (-(a * a)) * sum
  if x < 0 then -size else size

end Real

/-! ## Cosine transforms (I.7) -/

/-- For sizes 1, 2, 4, up to 256, row by row for each frequency n, what a coefficient adds to each sample k: 1, or √2 cos (π n (k + ½) / s) (I.2). -/
structure Cosines where
  inverse : Array (Thunk FloatArray)
deriving Inhabited

/-- They are all parts of one circle with 1024 steps, a quarter of which is computed. -/
def Cosines.new (_ : Unit) : Cosines :=
  let quarter : Thunk FloatArray := Thunk.mk fun _ => (List.range 257).foldl (init := .emptyWithCapacity 257) fun all j =>
    all.push (Raster.Elementary.cos (Real.pi * Float.ofNat j / 512))
  let cos (j : Nat) : Float :=
    let j := j % 1024
    let j := if j > 512 then 1024 - j else j
    if j > 256 then -(quarter.get.at_ (512 - j)) else quarter.get.at_ j
  { inverse := (Array.range 9).map fun log => Thunk.mk fun _ =>
      let s := 2 ^ log
      s.fold (init := .emptyWithCapacity (s * s)) fun n _ all => s.fold (init := all) fun k _ all =>
        all.push (if n = 0 then 1 else Float.sqrt 2 * cos (n * (2 * k + 1) * (256 / s))) }

/-- `IDCT_2D` (I.7.3): of `rows` times `columns` samples, whose coefficients stand in as many rows as the smaller of the two says. -/
def Cosines.samples (own : Cosines) (rows columns : Nat) (coefficients : FloatArray) : FloatArray :=
  let across := (own.inverse.getD (Nat.log2 columns) default).get
  let down := (own.inverse.getD (Nat.log2 rows) default).get
  -- One row for each frequency down, already with a number for each column.
  let half := rows.fold (init := zeros (rows * columns)) fun v _ half => columns.fold (init := half) fun u _ half =>
    let c := coefficients.at_ (if columns > rows then v * columns + u else u * rows + v)
    if c == 0 then half else columns.fold (init := half) fun k _ half => half.add (v * columns + k) (c * across.at_ (u * columns + k))
  rows.fold (init := zeros (rows * columns)) fun v _ out =>
    if (List.range columns).all fun k => half.at_ (v * columns + k) == 0 then out else
    rows.fold (init := out) fun r _ out =>
      let w := down.at_ (v * rows + r)
      columns.fold (init := out) fun k _ out => out.add (r * columns + k) (w * half.at_ (v * columns + k))

/-- `DCT_2D` (I.7.3), the other way (I.1). -/
def Cosines.coefficients (own : Cosines) (rows columns : Nat) (samples : FloatArray) : FloatArray :=
  let across := (own.inverse.getD (Nat.log2 columns) default).get
  let down := (own.inverse.getD (Nat.log2 rows) default).get
  let half := rows.fold (init := zeros (rows * columns)) fun v _ half => columns.fold (init := half) fun k _ half =>
    half.put (v * columns + k) (rows.fold (init := 0) fun r _ sum => sum + samples.at_ (r * columns + k) * down.at_ (v * rows + r))
  rows.fold (init := zeros (rows * columns)) fun v _ out => columns.fold (init := out) fun u _ out =>
    let sum := columns.fold (init := 0) fun k _ sum => sum + half.at_ (v * columns + k) * across.at_ (u * columns + k)
    out.put (if columns > rows then v * columns + u else u * rows + v) (sum / Float.ofNat (rows * columns))

end JpegXl
