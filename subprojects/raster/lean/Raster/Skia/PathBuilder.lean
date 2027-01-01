import Raster.Elementary
import Raster.Skia.Matrix

/-!
# Making paths

`SkPathBuilder` (`src/core/SkPathBuilder.cpp`): the calls that make a path, step by step or by whole shapes. An arc of an ellipse
becomes conics, a quarter of the ellipse each, which are exact (`SkConic::BuildUnitArc` in `src/core/SkGeometry.cpp`).

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathBuilder.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathRawShapes.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathMakers.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkGeometry.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPoint.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/core/SkScalar.h>
-/

namespace Raster.Skia

/-- A path that is being made. -/
structure PathBuilder where
  verbs : Array Verb := #[]
  /-- The point that was added last. Closing a part does not change it. -/
  last : FPoint := ⟨0, 0⟩
  /-- Where the last part began. -/
  start : FPoint := ⟨0, 0⟩
  /-- Whether the path is convex, where that is known: it is one shape. -/
  convexity : Option Bool := none
deriving Inhabited, Repr

/-- The nearest binary32 number to the middle between two (`sk_float_midpoint`). -/
def middle (a b : Float32) : Float32 := narrow (0.5 * (widen a + widen b))

/-- `SkScalarNearlyZero` -/
def isNearZero (x : Float32) : Bool := x.abs ≤ 0.000244140625

/-- Whether two points are the same but for 1/4096. -/
def isNear (p q : FPoint) : Bool := isNearZero (p.x - q.x) && isNearZero (p.y - q.y)

/-- `setLength`: a vector in its direction with this length, or none. -/
def FPoint.withLength (p : FPoint) (length : Float32) : FPoint :=
  let (x, y) := (widen p.x, widen p.y)
  let scale := widen length / (x * x + y * y).sqrt
  let q : FPoint := ⟨narrow (x * scale), narrow (y * scale)⟩
  if q.isFinite then q else ⟨0, 0⟩

/-- `SkConic::BuildUnitArc`: conics along the unit circle from one of its points to another, moved by a matrix. There are none
when the two are too close to each other. -/
def unitArc (start stop : FPoint) (clockwise : Bool) (m : Matrix) : List Conic :=
  -- turned so that the arc starts at (1, 0) and goes clockwise
  let x := start.dot stop
  let y := start.cross stop
  if isNearZero y && 0 < x && (if clockwise then 0 ≤ y else y ≤ 0) then []
  else
    let y := if clockwise then y else -y
    let quarters : Nat :=
      if y == 0 then 2
      else if x == 0 then (if 0 < y then 1 else 3)
      else (if y < 0 then 2 else 0) + (if decide (x < 0) != decide (y < 0) then 1 else 0)
    let corners : List FPoint := [⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨1, 0⟩]
    let corner (i : Nat) : FPoint := corners[i]?.getD ⟨0, 0⟩
    let whole := (List.range quarters).map fun i =>
      ({ p₀ := corner (2 * i), p₁ := corner (2 * i + 1), p₂ := corner (2 * i + 2), w := 0.707106781 } : Conic)
    let from_ := corner (2 * quarters)
    let cosine := from_.dot ⟨x, y⟩
    if cosine.isNaN then []
    else
      let rest : List Conic :=
        if cosine < 1 then
          let half := ((1 + cosine) / 2).sqrt
          let far := FPoint.withLength ⟨from_.x + x, from_.y + y⟩ (1 / half)
          if isNear from_ far then [] else [{ p₀ := from_, p₁ := far, p₂ := ⟨x, y⟩, w := half }]
        else []
      let turn := Matrix.turn start.y start.x
      let m := m.concat (if clockwise then turn else turn.afterScale 1 (-1))
      (whole ++ rest).map fun c => { c with p₀ := m.map c.p₀, p₁ := m.map c.p₁, p₂ := m.map c.p₂ }

namespace PathBuilder

/-- `moveTo`: begins a new part. It takes the place of a `move` right before it. -/
def moveTo (b : PathBuilder) (p : FPoint) : PathBuilder :=
  match b.verbs.back? with
  | some (.move _) => { b with verbs := b.verbs.pop.push (.move p), last := p, start := p }
  | _ => { verbs := b.verbs.push (.move p), last := p, start := p }

/-- `ensureMove`: a step that has no `move` before it goes on from where the last part began, or from (0, 0). -/
def ensureMove (b : PathBuilder) : PathBuilder :=
  match b.verbs.back? with
  | none => b.moveTo ⟨0, 0⟩
  | some .close => b.moveTo b.start
  | _ => b

def lineTo (b : PathBuilder) (p : FPoint) : PathBuilder :=
  let b := b.ensureMove
  { b with verbs := b.verbs.push (.line p), last := p }

def quadTo (b : PathBuilder) (p q : FPoint) : PathBuilder :=
  let b := b.ensureMove
  { b with verbs := b.verbs.push (.quad p q), last := q }

def cubicTo (b : PathBuilder) (p q r : FPoint) : PathBuilder :=
  let b := b.ensureMove
  { b with verbs := b.verbs.push (.cubic p q r), last := r }

/-- `conicTo`: a conic, or what it is with a weight that makes it something simpler. -/
def conicTo (b : PathBuilder) (p q : FPoint) (w : Float32) : PathBuilder :=
  if w ≤ 0 then b.lineTo q
  else if w == 1 then b.quadTo p q
  else if w.isFinite then
    let b := b.ensureMove
    { b with verbs := b.verbs.push (.conic p q w), last := q }
  else (b.lineTo p).lineTo q

def close (b : PathBuilder) : PathBuilder :=
  match b.verbs.back? with
  | none | some .close => b
  | _ => { b with verbs := b.verbs.push .close }

/-- A step, by its name. -/
def step (b : PathBuilder) : Verb → PathBuilder
  | .move p => b.moveTo p
  | .line p => b.lineTo p
  | .quad p q => b.quadTo p q
  | .conic p q w => b.conicTo p q w
  | .cubic p q r => b.cubicTo p q r
  | .close => b.close

/-- `snapshot`: the path that has been made. -/
def path (b : PathBuilder) (rule : FillRule := .nonzero) : Path := ⟨b.verbs.toList, rule, b.convexity⟩

/-- `transform` -/
def transform (b : PathBuilder) (m : Matrix) : PathBuilder :=
  if m.isIdentity || b.verbs.isEmpty then b
  else
    let keeps := m.keepsRectangles && b.path.isAxisAligned
    { verbs := b.verbs.map (Verb.map m.map), last := m.map b.last, start := m.map b.start
      convexity := if b.convexity == some true && !keeps then none else b.convexity }

/-! ## Whole shapes -/

/-- `addRaw` for a convex shape: the path knows that it is convex when there was nothing before it. -/
def addShape (b : PathBuilder) (steps : List Verb) : PathBuilder :=
  let wasEmpty := b.verbs.isEmpty || (b.verbs.size == 1 && match b.verbs.back? with | some (.move _) => true | _ => false)
  let b := steps.foldl step b
  if wasEmpty then { b with convexity := some true } else b

/-- Some points around a shape in either direction, from one of them on. -/
def around (points : List FPoint) (clockwise : Bool) (first count : Nat) : List FPoint :=
  let n := points.length
  (List.range count).map fun i => points[(first + (if clockwise then i else (n - 1) * i)) % n]?.getD ⟨0, 0⟩

/-- `addRect`, from the corner with this number on. -/
def addRect (b : PathBuilder) (r : FRect) (clockwise : Bool := true) (first : Nat := 0) : PathBuilder :=
  match around r.corners clockwise first 4 with
  | p :: rest => b.addShape (.move p :: rest.map .line ++ [.close])
  | [] => b

/-- `addOval`: the ellipse in a rectangle, from its top (0), its right side (1), its bottom or its left side on. -/
def addOval (b : PathBuilder) (r : FRect) (clockwise : Bool := true) (first : Nat := 1) : PathBuilder :=
  let (x, y) := (middle r.left r.right, middle r.top r.bottom)
  let ends := around [⟨x, r.top⟩, ⟨r.right, y⟩, ⟨x, r.bottom⟩, ⟨r.left, y⟩] clockwise first 5
  let corners := (around r.corners clockwise (first + if clockwise then 0 else 1) 5).tail
  match ends with
  | p :: rest => b.addShape (.move p :: (corners.zip rest).map (fun (c, q) => .conic c q 0.707106781) ++ [.close])
  | [] => b

/-! ## Arcs -/

/-- `SkDegreesToRadians` -/
def radians (degrees : Float32) : Float32 := degrees * (3.14159265 / 180)

/-- A point of the unit circle, on an axis if it is close to it. -/
def onCircle (angle : Float32) : FPoint :=
  let snap (x : Float32) : Float32 := if x.abs ≤ 0.0000152587890625 then 0 else x
  ⟨snap (Libm.cos angle), snap (Libm.sin angle)⟩

/-- `arcTo` with an oval: a part of the ellipse in a rectangle, from an angle in degrees on, clockwise if `sweep` is positive.
A line goes to its start from where the path is, or a new part begins there if `begins`. -/
def arcTo (b : PathBuilder) (oval : FRect) (start sweep : Float32) (begins : Bool) : PathBuilder :=
  let (width, height) := (oval.right - oval.left, oval.bottom - oval.top)
  if width < 0 || height < 0 then b
  else
    let start := fmod start 360
    let begins := begins || b.verbs.isEmpty
    let (x, y) := (middle oval.left oval.right, middle oval.top oval.bottom)
    let goTo (b : PathBuilder) (p : FPoint) : PathBuilder := if begins then b.moveTo p else b.lineTo p
    if sweep == 0 && (start == 0 || start == 360) then goTo b ⟨oval.right, y⟩
    else if width == 0 && height == 0 then goTo b ⟨oval.right, oval.top⟩
    else
      let goNear (b : PathBuilder) (p : FPoint) : PathBuilder := if !begins && isNear b.last p then b else goTo b p
      let stopAngle := radians (start + sweep)
      let (from_, to) := (onCircle (radians start), onCircle stopAngle)
      -- almost all of an ellipse, which has to stay so: a little less of it, which is another point at once
      let to :=
        if from_ == to && sweep.abs < 360 && 359 < sweep.abs then
          onCircle (stopAngle - (if sweep < 0 then -(1 / 512) else 1 / 512))
        else to
      if from_ == to then
        goNear b ⟨x + width / 2 * Libm.cos stopAngle, y + height / 2 * Libm.sin stopAngle⟩
      else
        let m := (Matrix.scale (width / 2) (height / 2)).thenShift x y
        match unitArc from_ to (decide (0 < sweep)) m with
        | [] => goNear b (m.mapOne to)
        | c :: conics => (c :: conics).foldl (fun b c => b.conicTo c.p₁ c.p₂ c.w) (goNear b c.p₀)

/-- `arcTo` with two tangents: a line towards `p₁` and an arc of a circle that touches it and the line from `p₁` to `p₂`. -/
def arcBetween (b : PathBuilder) (p₁ p₂ : FPoint) (radius : Float32) : PathBuilder :=
  let b := b.ensureMove
  if radius == 0 then b.lineTo p₁
  else
    let direction (p q : FPoint) : Float × Float :=
      let (x, y) := (widen (q.x - p.x), widen (q.y - p.y))
      let length := (x * x + y * y).sqrt
      (x / length, y / length)
    let (u, v) := (direction b.last p₁, direction p₁ p₂)
    let cosine := u.1 * v.1 + u.2 * v.2
    let sine := u.1 * v.2 - u.2 * v.1
    if !(u.1.isFinite && u.2.isFinite && v.1.isFinite && v.2.isFinite) || isNearZero (narrow sine) then b.lineTo p₁
    else
      let far := (narrow (widen radius * (1 - cosine) / sine)).abs
      let back (p : Float32) (d : Float) : Float32 := narrow (widen p - widen far * d)
      let after := FPoint.withLength ⟨narrow v.1, narrow v.2⟩ far
      (b.lineTo ⟨back p₁.x u.1, back p₁.y u.2⟩).conicTo p₁ ⟨p₁.x + after.x, p₁.y + after.y⟩ (narrow (0.5 + cosine * 0.5)).sqrt

end PathBuilder

/-- `SkCanvas::drawArc` and `SkPathPriv::CreateDrawArcPath`: the path of a part of an ellipse, and nothing for one without a
width, a height or an angle. From 360 degrees on it is all of the ellipse if it is filled, and else goes around as often as the
angle says, ten times at most. -/
def Path.ofArc (oval : FRect) (start sweep : Float32) (isFilled : Bool := true) : Option Path :=
  if !(oval.left < oval.right && oval.top < oval.bottom) || sweep == 0 then none
  else
    let sweep := if 3600 < sweep.abs then (if sweep < 0 then -3600 else 3600) + fmod sweep 360 else sweep
    if isFilled && 360 ≤ sweep.abs then some (({} : PathBuilder).addOval oval).path
    else
      let half : Float32 := if sweep < 0 then -180 else 180
      let rec around : (left : Nat) → PathBuilder → (start sweep : Float32) → (begins : Bool) → PathBuilder
        | left + 1, b, start, sweep, begins =>
          if 360 ≤ sweep.abs then
            around left ((b.arcTo oval start half begins).arcTo oval (start + half) half false) (start + half + half)
              (sweep - half * 2) false
          else b.arcTo oval start sweep begins
        | 0, b, _, _, _ => b
      some { (around 12 {} start sweep true).path with convexity := some (sweep.abs ≤ 360) }

/-- The path that some steps make. -/
def Path.ofSteps (steps : List Verb) (rule : FillRule := .nonzero) : Path :=
  (steps.foldl PathBuilder.step {}).path rule

end Raster.Skia
