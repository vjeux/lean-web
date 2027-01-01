import Raster.Libm
import Raster.Skia.Path

/-!
# Matrices

`SkMatrix` (`src/core/SkMatrix.cpp`) without perspective. It moves points in one of four ways, by what is in it, for the fewest
operations round the least.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkMatrix.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/core/SkMatrix.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathData.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathPriv.cpp>
-/

namespace Raster.Skia

/-- What takes (x, y) to (sx·x + kx·y + tx, ky·x + sy·y + ty). -/
structure Matrix where
  sx : Float32 := 1
  kx : Float32 := 0
  tx : Float32 := 0
  ky : Float32 := 0
  sy : Float32 := 1
  ty : Float32 := 0
deriving Inhabited, Repr, BEq

namespace Matrix

/-- `kAffine_Mask` -/
def hasSkew (m : Matrix) : Bool := m.kx != 0 || m.ky != 0

/-- `kScale_Mask`, of a matrix without skew. -/
def hasScale (m : Matrix) : Bool := m.sx != 1 || m.sy != 1

/-- `kTranslate_Mask` -/
def hasShift (m : Matrix) : Bool := m.tx != 0 || m.ty != 0

def isIdentity (m : Matrix) : Bool := !m.hasSkew && !m.hasScale && !m.hasShift

/-- `kRectStaysRect_Mask`: whether horizontal and vertical lines stay so. -/
def keepsRectangles (m : Matrix) : Bool :=
  if m.hasSkew then m.sx == 0 && m.sy == 0 && m.kx != 0 && m.ky != 0 else m.sx != 0 && m.sy != 0

def scale (sx sy : Float32) : Matrix := { sx, sy }

def shift (tx ty : Float32) : Matrix := { tx, ty }

/-- `setSinCos` -/
def turn (sin cos : Float32) : Matrix := { sx := cos, kx := -sin, ky := sin, sy := cos }

/-- `postTranslate` -/
def thenShift (m : Matrix) (dx dy : Float32) : Matrix := { m with tx := m.tx + dx, ty := m.ty + dy }

/-- `preScale` -/
def afterScale (m : Matrix) (sx sy : Float32) : Matrix :=
  if sx == 1 && sy == 1 then m else { m with sx := m.sx * sx, ky := m.ky * sx, kx := m.kx * sy, sy := m.sy * sy }

/-- `muladdmul`: a·b + c·d, in binary64. -/
def sum (a b c d : Float32) : Float32 := narrow (widen a * widen b + widen c * widen d)

/-- `setConcat`: the matrix that does what `b` does and then what `a` does. -/
def concat (a b : Matrix) : Matrix :=
  if a.isIdentity then b
  else if b.isIdentity then a
  else if !a.hasSkew && !b.hasSkew then
    { sx := a.sx * b.sx, sy := a.sy * b.sy, tx := a.sx * b.tx + a.tx, ty := a.sy * b.ty + a.ty }
  else
    { sx := sum a.sx b.sx a.kx b.ky, kx := sum a.sx b.kx a.kx b.sy, tx := sum a.sx b.tx a.kx b.ty + a.tx
      ky := sum a.ky b.sx a.sy b.ky, sy := sum a.ky b.kx a.sy b.sy, ty := sum a.ky b.tx a.sy b.ty + a.ty }

/-- `SkM44::preTranslate`: the matrix that moves and then does what `m` does, in the numbers of a canvas, whose matrix has four
rows and four columns. -/
def afterShift (m : Matrix) (x y : Float32) : Matrix :=
  { m with tx := m.sx * x + (m.kx * y + m.tx), ty := m.ky * x + (m.sy * y + m.ty) }

/-- `SkM44::setConcat`: the matrix that does what `b` does and then what `a` does, in the same numbers. The products with the zeros
of the other rows are left out: they are not 0 only when `a` has a number that is not finite, and then nothing is drawn. -/
def join (a b : Matrix) : Matrix :=
  { sx := a.sx * b.sx + a.kx * b.ky, kx := a.sx * b.kx + a.kx * b.sy, tx := a.sx * b.tx + (a.kx * b.ty + a.tx)
    ky := a.ky * b.sx + a.sy * b.ky, sy := a.ky * b.kx + a.sy * b.sy, ty := a.ky * b.tx + (a.sy * b.ty + a.ty) }

/-- `mapPoints`: where a point goes, by the function for matrices of this kind. -/
def map (m : Matrix) (p : FPoint) : FPoint :=
  if m.hasSkew then ⟨p.x * m.sx + p.y * m.kx + m.tx, p.y * m.sy + p.x * m.ky + m.ty⟩
  else if m.hasScale then ⟨p.x * m.sx + m.tx, p.y * m.sy + m.ty⟩
  else if m.hasShift then ⟨p.x + m.tx, p.y + m.ty⟩
  else p

/-- `mapPointAffine`: the same for one point, by all of the matrix. -/
def mapOne (m : Matrix) (p : FPoint) : FPoint := ⟨p.x * m.sx + p.y * m.kx + m.tx, p.x * m.ky + p.y * m.sy + m.ty⟩

/-- `mapRect`: the smallest rectangle around where a rectangle goes. It has no numbers if a corner is turned too far away. -/
def mapRect (m : Matrix) (r : FRect) : FRect :=
  if m.hasSkew then
    let corners := r.corners.map m.map
    if corners.all FPoint.isFinite then
      let side (pick : Float32 → Float32 → Float32) (of : FPoint → Float32) : Float32 :=
        match corners with
        | p :: rest => rest.foldl (fun x p => pick x (of p)) (of p)
        | [] => 0
      ⟨side least (·.x), side least (·.y), side greatest (·.x), side greatest (·.y)⟩
    else let nan := .ofBits 0x7FC00000; ⟨nan, nan, nan, nan⟩
  else
    let (p, q) := (m.map ⟨r.left, r.top⟩, m.map ⟨r.right, r.bottom⟩)
    ⟨least q.x p.x, least q.y p.y, greatest p.x q.x, greatest p.y q.y⟩

/-- `mapVector`: where a direction goes, which does not move. -/
def mapVector (m : Matrix) (p : FPoint) : FPoint := { m with tx := 0, ty := 0 }.map p

/-- `invert`: the matrix that undoes this one, if there is one and its numbers are finite. -/
def inverse (m : Matrix) : Option Matrix :=
  let i : Matrix :=
    if !m.hasSkew then
      if m.hasScale then
        let (x, y) := (1 / m.sx, 1 / m.sy)
        { sx := x, sy := y, tx := -m.tx * x, ty := -m.ty * y }
      else shift (-m.tx) (-m.ty)
    else
      let cross (a b c d : Float32) : Float := widen a * widen b - widen c * widen d
      let det := cross m.sx m.sy m.kx m.ky
      let i := if (narrow det).abs ≤ 1.4551915228366852e-11 then 0 / 0 else 1 / det
      let part (x : Float32) : Float32 := narrow (widen x * i)
      { sx := part m.sy, kx := part (-m.kx), tx := narrow (cross m.kx m.ty m.sy m.tx * i)
        ky := part (-m.ky), sy := part m.sx, ty := narrow (cross m.ky m.tx m.sx m.ty * i) }
  if i.sx.isFinite && i.kx.isFinite && i.tx.isFinite && i.ky.isFinite && i.sy.isFinite && i.ty.isFinite then some i else none

/-- `ComputeResScaleForStroking`: how much larger something gets, at most. -/
def growth (m : Matrix) : Float32 :=
  let (x, y) := (FPoint.length ⟨m.sx, m.ky⟩, FPoint.length ⟨m.kx, m.sy⟩)
  let most := greatest x y
  if x.isFinite && y.isFinite && 0 < most then most else 1

end Matrix

/-- `SkPathData::MakeTransform`: the path that is drawn under a matrix. Whether it is convex is known afterwards only when all of
it is horizontal and vertical and stays so. That goes for ovals and rounded rectangles, too: the path of a clip is moved by another
function (`SkPathData::makeTransform`), which still knows after a quarter turn that they are convex.

A matrix that keeps rectangles moves the rectangle around the path, and only that has to be finite. A last `move` is not in it, so
one that would get a number too large is no matter: it stays where it is. -/
def Path.transform (p : Path) (m : Matrix) : Path :=
  if m.isIdentity then p
  else
    let convexity := if p.convexity == some true && (m.hasSkew || !p.isAxisAligned) then none else p.convexity
    let verbs := p.verbs.map (Verb.map m.map)
    let verbs := match p.verbs.getLast? with
      | some (.move q) => if m.keepsRectangles && !(m.map q).isFinite then verbs.dropLast ++ [.move q] else verbs
      | _ => verbs
    { p with verbs, convexity }

end Raster.Skia
