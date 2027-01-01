import Raster.Skia.Curves
import Raster.Skia.Pen

/-!
# The two sides of a curve

A pen that goes along a curve leaves two sides, at half of its width from the curve. They are no curves of its kind. Skia puts
quadratic curves there, each of which is near enough to the side at its middle, and halves the range where one is not
(`SkPathStroker` in `src/core/SkStroke.cpp`).

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkStroke.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkStroke.h>
-/

namespace Raster.Skia

/-- A curve that is stroked: where it is at a place, and in which direction it goes there. -/
inductive Curve where
  | quad (q : Quad)
  | conic (c : Conic)
  | cubic (c : Cubic)

/-- `quadPerpRay`, `conicPerpRay`, `cubicPerpRay`: a point of the curve and the direction there. Where the curve stands still, its
direction is looked for in the points around. -/
def Curve.ray (c : Curve) (t : Float32) : FPoint × FPoint :=
  match c with
  | .quad q => (q.eval t, let v := q.tangentAt t; if v.isZero then q.p₂ - q.p₀ else v)
  | .conic c => (c.eval t, let v := c.tangentAt t; if v.isZero then c.p₂ - c.p₀ else v)
  | .cubic c =>
    let v := c.tangentAt t
    let or (v w : FPoint) : FPoint := if v.isZero then w else v
    (c.eval t, or v <|
      if isNearZero t then or (c.p₂ - c.p₀) (c.p₃ - c.p₀)
      else if isNearZero (1 - t) then or (c.p₃ - c.p₁) (c.p₃ - c.p₀)
      else
        let (part, _) := c.chop t
        or (part.p₃ - part.p₂) (or (part.p₃ - part.p₁) (part.p₃ - part.p₀)))

/-- A part of one side of a curve, and the quadratic curve that shall be there (`SkQuadConstruct`). -/
structure Piece where
  quad : Quad := default
  /-- The directions at both ends, as long as the pen's radius. -/
  from_ : FPoint := ⟨0, 0⟩
  to : FPoint := ⟨0, 0⟩
  start : Float32
  middle : Float32
  stop : Float32
  hasStart : Bool := false
  hasEnd : Bool := false
  /-- Whether the directions at the ends are opposite, where they are on one line. -/
  isOpposite : Bool := false

/-- `SkQuadConstruct::init`. -/
def Piece.new (start stop : Float32) : Piece := { start, middle := (start + stop) * 0.5, stop }

/-- Whether the middle is another place than the ends. -/
def Piece.isRange (p : Piece) : Bool := p.start < p.middle && p.middle < p.stop

/-- `initWithStart`: the first half. -/
def Piece.first (p : Piece) : Piece :=
  { Piece.new p.start p.middle with quad := { p.quad with p₁ := ⟨0, 0⟩, p₂ := ⟨0, 0⟩ }, from_ := p.from_, hasStart := true }

/-- `initWithEnd`: the second half. -/
def Piece.second (p : Piece) : Piece :=
  { Piece.new p.middle p.stop with quad := { p.quad with p₀ := ⟨0, 0⟩, p₁ := ⟨0, 0⟩ }, to := p.to, hasEnd := true }

/-- What is to be done with a piece. -/
inductive Verdict where
  /-- `kSplit_ResultType` -/
  | split
  /-- `kDegenerate_ResultType`: a line does. -/
  | line
  /-- `kQuad_ResultType`: a quadratic curve does. -/
  | quad
deriving DecidableEq

/-- `pt_to_line`: the square of the distance of a point from a line, or from where it starts when no point of it is beside. -/
def squareToLine (p start stop : FPoint) : Float32 :=
  let v := stop - start
  let t := v.dot (p - start) / v.dot v
  if 0 ≤ t && t ≤ 1 then (start * (1 - t) + stop * t).squaredDistance p else p.squaredDistance start

/-- `pt_to_tangent_line` -/
def squareToTangent (p start v : FPoint) : Float32 :=
  let t := v.dot (p - start) / v.dot v
  if 0 ≤ t && t ≤ 1 then (start + v * t).squaredDistance p else p.squaredDistance start

/-- `sharp_angle`: whether the control point sees both ends in the same direction, more or less. -/
def Quad.isSharp (q : Quad) : Bool :=
  let (v, w) := (q.p₁ - q.p₀, q.p₁ - q.p₂)
  let (a, b) := (v.dot v, w.dot w)
  let (v, w, size) := if b < a then (w, v, a) else (v, w, b)
  let v := v.withLength size
  !v.isZero && 0 < v.dot w

/-- How exact a side of a curve is made. -/
structure Side where
  radius : Float32
  /-- `fInvResScale`: a quarter of a pixel, in the path's coordinates. -/
  error : Float32
  /-- Whether it is the left one of the curve. -/
  isOuter : Bool
  /-- How many steps the path that it is put behind may have. It is not finished when there are more. -/
  most : Nat

namespace Side

/-- `setRayPts`: the point of the side beside a point of the curve, and the direction there. -/
def beside (s : Side) (ray : FPoint × FPoint) : FPoint × FPoint :=
  let v := ray.2.withLength s.radius
  let v := if v.isZero then ⟨s.radius, 0⟩ else v
  let p := ray.1
  (if s.isOuter then ⟨p.x + v.y, p.y - v.x⟩ else ⟨p.x + -1 * v.y, p.y - -1 * v.x⟩, v)

/-- `quadQuadEnds`, `conicQuadEnds`, `cubicQuadEnds`: both ends of a piece. -/
def ends (s : Side) (c : Curve) (p : Piece) : Piece :=
  let p := if p.hasStart then p
    else let (q, v) := s.beside (c.ray p.start); { p with quad.p₀ := q, from_ := v, hasStart := true }
  if p.hasEnd then p
  else let (q, v) := s.beside (c.ray p.stop); { p with quad.p₂ := q, to := v, hasEnd := true }

/-- `intersectRay`: where the lines through the ends of a piece meet, and what that says about it. -/
def meet (s : Side) (p : Piece) : Verdict × Piece :=
  let (start, stop) := (p.quad.p₀, p.quad.p₂)
  let straight : Verdict × Piece := (.line, { p with isOpposite := p.from_.dot p.to < 0 })
  let denom := p.from_.cross p.to
  if denom == 0 || !denom.isFinite then straight
  else
    let p := { p with isOpposite := false }
    let v := start - stop
    let a := p.to.cross v
    let b := p.from_.cross v
    if decide (0 ≤ a) == decide (0 ≤ b) then
      -- they meet beyond an end: a line does if each end is close to the line through the other one
      let far := greatest (squareToTangent start stop p.to) (squareToTangent stop start p.from_)
      (if far ≤ s.error * s.error then .line else .split, p)
    else
      let a := a / denom
      if a - 1 < a then (.quad, { p with quad.p₁ := start + p.from_ * a }) else straight

/-- `ptInQuadBounds`, `points_within_dist` and `strokeCloseEnough`: whether a quadratic curve is near enough to the side at its
middle, where the side is at `p` beside the point `on` of the curve. -/
def isClose (s : Side) (q : Quad) (p on : FPoint) : Bool :=
  let isWithin (p q : FPoint) (limit : Float32) : Bool := p.squaredDistance q ≤ limit * limit
  let lowest (of : FPoint → Float32) : Float32 := least (least (of q.p₀) (of q.p₁)) (of q.p₂)
  let highest (of : FPoint → Float32) : Float32 := greatest (greatest (of q.p₀) (of q.p₁)) (of q.p₂)
  let isBeside (of : FPoint → Float32) : Bool := of p + s.error < lowest of || highest of < of p - s.error
  if isWithin p (q.eval 0.5) s.error then !q.isSharp
  else if isBeside (·.x) || isBeside (·.y) then false
  else
    -- where the line from the curve to its side goes through the quadratic one
    let v := on - p
    let (a, b, c) := (v.cross (q.p₂ - p), v.cross (q.p₁ - p), v.cross (q.p₀ - p))
    match unitRoots (a + (c - 2 * b)) (2 * (b - c)) c with
    | [t] => isWithin p (q.eval t) (s.error * (1 - (t - 0.5).abs * 2)) && !q.isSharp
    | _ => false

/-- `compareQuadQuad`, `compareQuadConic`, `compareQuadCubic`: what is to be done with a piece. -/
def judge (s : Side) (c : Curve) (p : Piece) : Verdict × Piece :=
  let (verdict, p) := s.meet (s.ends c p)
  if verdict == .quad then
    let ray := c.ray p.middle
    (if s.isClose p.quad (s.beside ray).1 ray.1 then .quad else .split, p)
  else (verdict, p)

/-- `addDegenerateLine` -/
def line (b : PathBuilder) (p : Piece) : PathBuilder := b.lineTo p.quad.p₂

/-- `quadStroke`, `conicStroke`: one side of a curve that is not a cubic one. It stops where a number is too large, and where there
are too many steps. -/
def walk (s : Side) (c : Curve) : (left : Nat) → PathBuilder → Piece → PathBuilder × Bool
  | left, b, p =>
    let (verdict, p) := s.judge c p
    match verdict with
    | .quad => (b.quadTo p.quad.p₁ p.quad.p₂, true)
    | .line => (line b p, true)
    | .split =>
      if !p.quad.p₂.isFinite || s.most < b.verbs.size then (b, false)
      else match left with
        | 0 => (line b p, true)
        | left + 1 =>
          if !p.first.isRange then (line b p, true)
          else
            let (b, isDone) := walk s c left b p.first
            if !isDone then (b, false)
            else if !p.second.isRange then (line b p, true)
            else walk s c left b p.second

/-- `cubicMidOnLine`: whether the side at the middle of a piece is on the line between its ends. -/
def isStraight (s : Side) (c : Curve) (p : Piece) : Bool :=
  squareToLine (s.beside (c.ray p.middle)).1 p.quad.p₀ p.quad.p₂ < s.error * s.error

/-- How often the pieces of a cubic curve can be halved, once the directions at the ends of one have met. -/
def mostHalvings : Nat := 24

/-- `cubicStroke`: one side of a cubic curve. `hasMet` says whether the directions at the ends of a piece have met: only 15
halvings may pass until they do. -/
def walkCubic (s : Side) (c : Curve) : (left : Nat) → PathBuilder → (hasMet : Bool) → Piece → PathBuilder × Bool × Bool
  | left, b, hasMet, p =>
    let p := s.ends c p
    let (verdict, met) := s.meet p
    let isShort : Bool := p.quad.p₀.squaredDistance p.quad.p₂ ≤ s.error * s.error
    -- the control point is not kept here
    let p := { p with isOpposite := met.isOpposite }
    if !hasMet && verdict != .quad && (verdict == .line || isShort) && s.isStraight c p then (line b p, hasMet, true)
    else
      let hasMet := hasMet || verdict == .quad
      let (verdict, p) := if hasMet then s.judge c p else (.split, p)
      if verdict == .quad then (b.quadTo p.quad.p₁ p.quad.p₂, hasMet, true)
      else if verdict == .line && !p.isOpposite then (line b p, hasMet, true)
      else if !p.quad.p₂.isFinite || s.most < b.verbs.size then (b, hasMet, false)
      else match left with
        | 0 => (line b p, hasMet, true)
        | left + 1 =>
          if (!hasMet && left < mostHalvings - 15) || !p.first.isRange then (line b p, hasMet, true)
          else
            let (b, hasMet, isDone) := walkCubic s c left b hasMet p.first
            if !isDone then (b, hasMet, false)
            else if !p.second.isRange then (line b p, hasMet, true)
            else walkCubic s c left b hasMet p.second

end Side

end Raster.Skia
