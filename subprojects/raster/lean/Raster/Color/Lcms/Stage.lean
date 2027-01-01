import Raster.Color.Lcms.Curve

/-!
# The stages of Little CMS

A way from one device to another is a row of stages (`cmslut.c`): sets of curves, matrices, tables with colors at the corners of a grid, and the way between X, Y, Z and Lab. Between them colors are binary32 numbers from 0 to 1, where X, Y and Z stand for 1 + 32767/32768 times as much, and Lab as in
version 4 of ICC.1.

Converted from Little CMS 2.16, from these files:

* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmslut.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsintrp.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsmtrx.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmspcs.c>
-/

namespace Raster.Lcms

/-- `cmsMAT3`: three rows of three numbers. -/
structure Matrix where
  rows : Array (Array Float)
deriving Inhabited

namespace Matrix

def at_ (m : Matrix) (r c : Nat) : Float := (m.rows.getD r #[]).getD c 0
def of (f : (r c : Nat) → Float) : Matrix := ⟨(Array.range 3).map fun r => (Array.range 3).map (f r)⟩

/-- a · b − c · d, as the compiler has it: the first product isn't rounded by itself. -/
@[inline] def minus (a b c d : Float) : Float := a.fma b (-(c * d))

/-- `_cmsMAT3per` -/
def times (a b : Matrix) : Matrix := .of fun r c => (a.at_ r 2).fma (b.at_ 2 c) ((a.at_ r 0).fma (b.at_ 0 c) (a.at_ r 1 * b.at_ 1 c))

/-- `_cmsMAT3eval` -/
def eval (m : Matrix) (x y z : Float) : Array Float := (Array.range 3).map fun r => (m.at_ r 2).fma z ((m.at_ r 0).fma x (m.at_ r 1 * y))

/-- `_cmsMAT3inverse` -/
def inverse? (m : Matrix) : Option Matrix :=
  let a := m.at_
  let c0 := minus (a 1 1) (a 2 2) (a 1 2) (a 2 1)
  let c1 := (-(a 1 0)).fma (a 2 2) (a 1 2 * a 2 0)
  let c2 := minus (a 1 0) (a 2 1) (a 1 1) (a 2 0)
  let det := (a 0 2).fma c2 ((a 0 0).fma c0 (a 0 1 * c1))
  if det.abs < tolerance then none else
    let p (i j k l m n o q : Nat) : Float := minus (a i j) (a k l) (a m n) (a o q) / det
    some ⟨#[#[c0 / det, p 0 2 2 1 0 1 2 2, p 0 1 1 2 0 2 1 1], #[c1 / det, p 0 0 2 2 0 2 2 0, p 0 2 1 0 0 0 1 2], #[c2 / det, p 0 1 2 0 0 0 2 1, p 0 0 1 1 0 1 1 0]]⟩

/-- Whether each number is so near to that of the matrix that changes nothing. -/
def isOne (m : Matrix) (within : Float) : Bool := (List.range 3).all fun r => (List.range 3).all fun c => ((if r = c then 1 else 0) - m.at_ r c).abs < within

end Matrix

/-! ## Grids -/

/-- A table with a color at each corner of a grid, whose axes have so many places each. -/
structure Grid (α : Type) where
  places : List Nat
  outputs : Nat
  values : Array α
deriving Inhabited

/-- How far apart two neighbors on each axis are in the table. -/
def strides : (places : List Nat) → (outputs : Nat) → List Nat
  | [], _ => []
  | _ :: places, outputs => places.foldl (· * ·) outputs :: strides places outputs

/-- The corners on the way through a cell, and the order of the three axes: the axis with the longest way is gone first. -/
def route {α : Type} [LE α] [DecidableLE α] (rx ry rz : α) : Nat × Nat × Nat :=
  if ry ≤ rx then if rz ≤ ry then (0, 1, 2) else if rz ≤ rx then (0, 2, 1) else (2, 0, 1)
  else if rz ≤ rx then (1, 0, 2) else if rz ≤ ry then (1, 2, 0) else (2, 1, 0)

/-- `TetrahedralInterp16` and `PrelinEval8`: between four corners of a cell. The sum is a 32-bit number, and goes around where corners are far apart. -/
def tetrahedral (g : Grid UInt16) (place : Nat × Nat × Nat) (part : Nat × Nat × Nat) : Array UInt16 :=
  match strides g.places g.outputs with
  | [sx, sy, sz] =>
    let ((x, y, z), (rx, ry, rz)) := (place, part)
    let start := sx * x + sy * y + sz * z
    let step : Nat → Nat × Nat := fun | 0 => (sx, rx) | 1 => (sy, ry) | _ => (sz, rz)
    let (a, b, c) := route rx ry rz
    let ((sa, ra), (sb, rb), (sc, rc)) := (step a, step b, step c)
    (Array.range g.outputs).map fun k =>
      let at_ (i : Nat) : Int32 := ((g.values.getD (i + k) 0).toUInt32).toInt32
      let (v0, v1, v2, v3) := (at_ start, at_ (start + sa), at_ (start + sa + sb), at_ (start + sa + sb + sc))
      let rest := (v1 - v0) * ra.toInt32 + (v2 - v1) * rb.toInt32 + (v3 - v2) * rc.toInt32 + 0x8001
      (v0 + ((rest + (rest >>> 16)) >>> 16)).toUInt32.toUInt16
  | _ => #[]

/-- `TrilinearInterp16`, for the tables of device links: one axis after the other, and a word each time. -/
def trilinear (g : Grid UInt16) (place : Nat × Nat × Nat) (part : Nat × Nat × Nat) : Array UInt16 :=
  match strides g.places g.outputs with
  | [sx, sy, sz] =>
    let ((x, y, z), (rx, ry, rz)) := (place, part)
    let start := sx * x + sy * y + sz * z
    (Array.range g.outputs).map fun k =>
      let at_ (i : Nat) : UInt16 := g.values.getD (start + i + k) 0
      let alongX (i : Nat) : UInt16 := between rx (at_ i) (at_ (sx + i))
      let alongY (i : Nat) : UInt16 := between ry (alongX i) (alongX (sy + i))
      between rz (alongY 0) (alongY sz)
  | _ => #[]

/-- A color of three words, by either way. -/
def Grid.look (g : Grid UInt16) (isTrilinear : Bool) (x y z : UInt16) : Array UInt16 :=
  let (i, ri) := placeOf (g.places.getD 0 1 - 1) x
  let (j, rj) := placeOf (g.places.getD 1 1 - 1) y
  let (k, rk) := placeOf (g.places.getD 2 1 - 1) z
  (if isTrilinear then trilinear else tetrahedral) g (i, j, k) (ri, rj, rk)

/-- `_cmsQuickFloor`, for a small number that isn't negative. -/
def quickFloor (x : Float32) : Nat := (((widen x + 103079215104).toBits >>> 16).toUInt16).toNat

/-- The interpolations of binary32 numbers: `LinLerp1Dfloat`, `BilinearInterpFloat`, `TetrahedralInterpFloat`, and from four axes on `Eval4InputsFloat` and the others, which go along the first axis between two smaller grids. -/
def lookFloats (values : Array Float32) (outputs : Nat) : (start : Nat) → (places : List Nat) → (color : List Float32) → Array Float32
  | start, [count], [x] =>
    let x := clamp x
    let at_ (i k : Nat) : Float32 := values.getD (start + i * outputs + k) 0
    if x == 1 then (Array.range outputs).map (at_ (count - 1))
    else
      let x := x * (count - 1).toFloat32
      let (low, high) := (x.floor, x.ceil)
      (Array.range outputs).map fun k => let a := at_ low.toUInt32.toNat k; (at_ high.toUInt32.toNat k - a).fma (x - low) a
  | start, [m, n], [x, y] =>
    let (px, py) := (clamp x * (m - 1).toFloat32, clamp y * (n - 1).toFloat32)
    let (i, j) := (quickFloor px, quickFloor py)
    let (fx, fy) := (px - i.toFloat32, py - j.toFloat32)
    let (i1, j1) := (min (i + 1) (m - 1), min (j + 1) (n - 1))
    (Array.range outputs).map fun k =>
      let at_ (i j : Nat) : Float32 := values.getD (start + (i * n + j) * outputs + k) 0
      let a := (at_ i1 j - at_ i j).fma fx (at_ i j)
      let b := (at_ i1 j1 - at_ i j1).fma fx (at_ i j1)
      (b - a).fma fy a
  | start, [l, m, n], [x, y, z] =>
    let place (x : Float32) (count : Nat) : Nat × Float32 := let p := clamp x * (count - 1).toFloat32; (p.floor.toUInt32.toNat, p - p.floor)
    let ((i, rx), (j, ry), (k, rz)) := (place x l, place y m, place z n)
    let start := start + ((i * m + j) * n + k) * outputs
    let step (x : Float32) (by_ : Nat) : Nat := if 1 ≤ clamp x then 0 else by_ * outputs
    let (sx, sy, sz) := (step x (m * n), step y n, step z 1)
    (Array.range outputs).map fun o =>
      let at_ (i : Nat) : Float32 := values.getD (start + i + o) 0
      let (c1, c2, c3) := match route rx ry rz with
        | (0, 1, _) => (at_ sx - at_ 0, at_ (sx + sy) - at_ sx, at_ (sx + sy + sz) - at_ (sx + sy))
        | (0, _, _) => (at_ sx - at_ 0, at_ (sx + sy + sz) - at_ (sx + sz), at_ (sx + sz) - at_ sx)
        | (2, 0, _) => (at_ (sx + sz) - at_ sz, at_ (sx + sy + sz) - at_ (sx + sz), at_ sz - at_ 0)
        | (1, 0, _) => (at_ (sx + sy) - at_ sy, at_ sy - at_ 0, at_ (sx + sy + sz) - at_ (sx + sy))
        | (1, _, _) => (at_ (sx + sy + sz) - at_ (sy + sz), at_ sy - at_ 0, at_ (sy + sz) - at_ sy)
        | _ => (at_ (sx + sy + sz) - at_ (sy + sz), at_ (sy + sz) - at_ sz, at_ sz - at_ 0)
      c3.fma rz (c2.fma ry (c1.fma rx (at_ 0)))
  | start, count :: places, x :: color =>
    let p := clamp x * (count - 1).toFloat32
    let i := quickFloor p
    let rest := p - i.toFloat32
    let size := places.foldl (· * ·) outputs
    let a := lookFloats values outputs (start + i * size) places color
    let b := if count ≤ i + 1 then a else lookFloats values outputs (start + (i + 1) * size) places color
    (Array.range outputs).map fun k => (b.getD k 0 - a.getD k 0).fma rest (a.getD k 0)
  | _, _, _ => #[]

/-! ## Stages -/

/-- `MAX_ENCODEABLE_XYZ` -/
def most : Float := 1 + 32767 / 32768

/-- `cmsD50_XYZ` -/
def white : Float × Float × Float := (0.9642, 1, 0.8249)

/-- `cmsStage` -/
inductive Stage where
  | curves (own : Array Curve)
  /-- Rows of numbers, and a number for each that is added. `isPlain` is false for the matrices that stand for a change of how X, Y, Z or Lab are written, which are never multiplied with another one. -/
  | matrix (rows : Array (Array Float)) (inputs : Nat) (offsets? : Option (Array Float)) (isPlain : Bool)
  | words (grid : Grid UInt16) (isTrilinear : Bool)
  | floats (grid : Grid Float32)
  | labToXyz
  | xyzToLab
deriving Inhabited

/-- `f` and `f_1` of `cmspcs.c` -/
def toLab (t : Float) : Float :=
  let limit : Float := 24 / 116 * (24 / 116) * (24 / 116)
  if t ≤ limit then t.fma (841 / 108) (16 / 116) else Libm.powWide t (1 / 3)
def ofLab (t : Float) : Float :=
  let limit : Float := 24 / 116
  if t ≤ limit then (t - 16 / 116) * (108 / 841) else t * t * t

namespace Stage

def inputs : Stage → Nat
  | .curves own => own.size
  | .matrix _ n .. => n
  | .words g _ => g.places.length
  | .floats g => g.places.length
  | _ => 3

def outputs : Stage → Nat
  | .curves own => own.size
  | .matrix rows .. => rows.size
  | .words g _ => g.outputs
  | .floats g => g.outputs
  | _ => 3

def eval (s : Stage) (v : Array Float32) : Array Float32 :=
  let at_ (i : Nat) : Float32 := v.getD i 0
  match s with
  | .curves own => own.mapIdx fun i c => c.eval (at_ i)
  | .matrix rows _ offsets? _ => rows.mapIdx fun r row =>
    let sum := row.size.fold (init := (0 : Float)) fun c _ sum => sum + widen (at_ c) * row.getD c 0
    narrow (match offsets? with | some offsets => sum + offsets.getD r 0 | none => sum)
  | .words g isTrilinear =>
    let to (x : Float32) : UInt16 := word (widen x)
    (g.look isTrilinear (to (at_ 0)) (to (at_ 1)) (to (at_ 2))).map ofWord
  | .floats g => lookFloats g.values g.outputs 0 g.places ((List.range g.places.length).map at_)
  | .labToXyz =>
    let (l, a, b) := (widen (at_ 0) * 100, (widen (at_ 1)).fma 255 (-128), (widen (at_ 2)).fma 255 (-128))
    let y := (l + 16) / 116
    let (xn, yn, zn) := white
    #[narrow (ofLab (a.fma 0.002 y) * xn / most), narrow (ofLab y * yn / most), narrow (ofLab ((-b).fma 0.005 y) * zn / most)]
  | .xyzToLab =>
    let (xn, yn, zn) := white
    let (x, y, z) := (toLab (widen (at_ 0) * most / xn), toLab (widen (at_ 1) * most / yn), toLab (widen (at_ 2) * most / zn))
    #[narrow (y.fma 116 (-16) / 100), narrow ((500 * (x - y) + 128) / 255), narrow ((200 * (y - z) + 128) / 255)]

/-- `BlessLUT`: whether each stage takes as many colors as the one before gives. -/
def fit : List Stage → Bool
  | a :: b :: rest => a.outputs = b.inputs && fit (b :: rest)
  | _ => true

end Stage

/-- `cmsPipelineEvalFloat` -/
def run (stages : List Stage) (v : Array Float32) : Array Float32 := stages.foldl (fun v s => s.eval v) v

end Raster.Lcms
