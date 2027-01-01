import Raster.Skia.RoundRect
import Raster.Skia.Side

/-!
# Strokes

`SkStroke` with `SkPathStroker` (`src/core/SkStroke.cpp`, `src/core/SkStrokerPriv.cpp`): the outline of a path that is drawn
with a pen. Two paths run beside the given one, at half of the pen's width: `outer` on its left and `inner` on its right. Where
the path turns, one of them goes around the corner as the pen's join says, and the other one through the corner itself. In the
end `inner` is put behind `outer`, backwards.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkStroke.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkStroke.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkStrokerPriv.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathPriv.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathBuilder.cpp>
-/

namespace Raster.Skia

/-! ## Putting paths together -/

namespace PathBuilder

/-- `setLastPoint`: the last step ends somewhere else, or the one before it where that one closes the path. -/
def setLast (b : PathBuilder) (p : FPoint) : PathBuilder :=
  let i := match b.verbs.back? with
    | some .close => b.verbs.size - 2
    | _ => b.verbs.size - 1
  { b with
    last := p
    verbs := b.verbs.modify i fun
      | .move _ => .move p
      | .line _ => .line p
      | .quad a _ => .quad a p
      | .conic a _ w => .conic a p w
      | .cubic a b _ => .cubic a b p
      | .close => .close }

/-- `privateReversePathTo`: goes on with the last part of another path, backwards. -/
def backwards (b : PathBuilder) (other : PathBuilder) : PathBuilder :=
  go b other.verbs.toList.reverse
where
  /-- Each step goes to where the one before it ended. -/
  go (b : PathBuilder) : List Verb → PathBuilder
    | [] | .move _ :: _ => b
    | v :: vs =>
      let start := ((vs.find? fun | .close => false | _ => true).bind fun v => v.points.getLast?).getD ⟨0, 0⟩
      go (match v with
        | .line _ => b.lineTo start
        | .quad p _ => b.quadTo p start
        | .conic p _ w => b.conicTo p start w
        | .cubic p q _ => b.cubicTo q p start
        | _ => b) vs

/-- `addPath`: another path behind this one. -/
def append (b other : PathBuilder) : PathBuilder :=
  if other.verbs.isEmpty then b
  else if b.verbs.size ≤ 1 then other
  else
    let verbs := match b.verbs.back? with | some (.move _) => b.verbs.pop | _ => b.verbs
    { verbs := verbs ++ other.verbs, last := other.last, start := other.start }

/-- `privateReverseAddPath`: another path behind this one, backwards. -/
def appendBackwards (b other : PathBuilder) : PathBuilder :=
  go b true false other.verbs.toList.reverse
where
  go (b : PathBuilder) (needsMove needsClose : Bool) : List Verb → PathBuilder
    | [] => b
    | v :: vs =>
      let last (vs : List Verb) : FPoint := ((vs.find? fun | .close => false | _ => true).bind fun v => v.points.getLast?).getD ⟨0, 0⟩
      let b := if needsMove then b.moveTo (last (v :: vs)) else b
      match v with
      | .move _ => go (if needsClose then b.close else b) true false vs
      | .close => go b false true vs
      | .line _ => go (b.lineTo (last vs)) false needsClose vs
      | .quad p _ => go (b.quadTo p (last vs)) false needsClose vs
      | .conic p _ w => go (b.conicTo p (last vs) w) false needsClose vs
      | .cubic p q _ => go (b.cubicTo q p (last vs)) false needsClose vs

/-- All points of a path. -/
def points (b : PathBuilder) : List FPoint := b.verbs.toList.flatMap Verb.points

/-- Whether the smallest rectangle around a path has all of that around another one. -/
def isAround (b other : PathBuilder) : Bool :=
  match b.path.bounds, other.path.bounds with
  | some r, some s =>
    s.left < s.right && s.top < s.bottom && r.left < r.right && r.top < r.bottom &&
      r.left ≤ s.left && r.top ≤ s.top && s.right ≤ r.right && s.bottom ≤ r.bottom
  | _, _ => false

end PathBuilder

/-- What `SkPath::Iter` gives of a path: its steps with the points that they start at, and a line before `close` where the path
is somewhere else than at its start. -/
inductive Leg where
  | move (p : FPoint)
  | along (s : Segment)
  | close
deriving Inhabited

/-- `SkPath::Iter`: the legs of a path, without a last `move`. -/
def Path.legs (p : Path) : List Leg :=
  go [] ⟨0, 0⟩ ⟨0, 0⟩ p.verbs
where
  /-- Those of the steps that are left, behind the ones before, the last one first. -/
  go (done : List Leg) (start here : FPoint) : List Verb → List Leg
    | [] | [.move _] => done.reverse
    | .move p :: vs => go (.move p :: done) p p vs
    | .line p :: vs => go (.along (.line here p) :: done) start p vs
    | .quad p q :: vs => go (.along (.quad ⟨here, p, q⟩) :: done) start q vs
    | .conic p q w :: vs => go (.along (.conic ⟨here, p, q, w⟩) :: done) start q vs
    | .cubic p q r :: vs => go (.along (.cubic ⟨here, p, q, r⟩) :: done) start r vs
    | .close :: vs => go (.close :: if here == start then done else .along (.line here start) :: done) start start vs

/-- What comes out of a drawing depends on more than what is drawn. -/
structure Setup where
  /-- What the C library's arccosine is, which Skia calls to stroke a cubic curve. -/
  acos : Float32 → Float32 := Libm.acos
  /-- How many steps the outline of a stroke may have. Skia has no such limit: it makes millions of them for a curve that is a hundred
  thousand times larger than a pixel, and then draws what can be seen of it. -/
  mostSteps : Nat := 1000000
deriving Inhabited

/-! ## Along a path -/

/-- Where the stroke of a path is (`SkPathStroker`). -/
structure Stroker where
  pen : Pen
  radius : Float32
  /-- `fResScale`: how much larger the path will be drawn than it is here. -/
  scale : Float32
  /-- `fCanIgnoreCenter`: whether only the larger side of a closed path matters, since what is inside is filled. -/
  ignoresCenter : Bool
  setup : Setup
  outer : PathBuilder := {}
  inner : PathBuilder := {}
  /-- Circles around the points where curves turn back. -/
  cusps : PathBuilder := {}
  /-- How many steps `outer` had when this part of the path began. -/
  begun : Nat := 0
  first : FPoint := ⟨0, 0⟩
  here : FPoint := ⟨0, 0⟩
  firstOuter : FPoint := ⟨0, 0⟩
  /-- The normals where the part began and where the last segment ended, with the length 1. -/
  firstUnit : FPoint := ⟨0, 0⟩
  lastUnit : FPoint := ⟨0, 0⟩
  /-- The same, as long as the radius. -/
  firstNormal : FPoint := ⟨0, 0⟩
  lastNormal : FPoint := ⟨0, 0⟩
  /-- How many segments this part has, if there is one. -/
  segments : Option Nat := none
  isLine : Bool := false
  hasJoined : Bool := false

namespace Stroker

/-- `fInvResScale` -/
def error (s : Stroker) : Float32 := 1 / (s.scale * 4)

/-- Changes both sides. They are taken out first: an array that something else holds would be copied each time it grows. -/
@[inline] def change (s : Stroker) (f : (outer inner : PathBuilder) → PathBuilder × PathBuilder) : Stroker :=
  let { outer, inner, .. } := s
  let s := { s with outer := {}, inner := {} }
  let (outer, inner) := f outer inner
  { s with outer, inner }

/-- `set_normal_unitnormal`: the vector to the left of a direction, with the length 1 and as long as the radius. -/
def normal (s : Stroker) (v : FPoint) : Option (FPoint × FPoint) :=
  let v := v.withLength 1
  if v.isZero then none else let v : FPoint := ⟨v.y, -v.x⟩; some (v, v * s.radius)

/-- `HandleInnerJoin`: the inner side of a corner goes through the corner. -/
def throughCorner (side : PathBuilder) (corner after : FPoint) : PathBuilder := (side.lineTo corner).lineTo (corner - after)

/-- `MiterJoiner`, `RoundJoiner`, `BluntJoiner`: what the two sides do where the path turns to the direction whose normal is
`after`. `isLine` says whether a line follows. -/
def turn (s : Stroker) (join : Join) (after : FPoint) (isLine : Bool) : Stroker :=
  let (before, corner, radius, wasLine) := (s.lastUnit, s.here, s.radius, s.isLine)
  let (miterLimit, cosine) := (s.pen.miterLimit, before.dot after)
  let isRight : Bool := before.y * after.x < before.x * after.y
  -- the normals look away from the corner on its outer side, which is the first one here
  let flip (v : FPoint) : FPoint := if isRight then v else ⟨-v.x, -v.y⟩
  let isStraight := 0 ≤ cosine && isNearZero (1 - cosine)
  let around (out in_ : PathBuilder) : PathBuilder × PathBuilder :=
    match if join == .miter && miterLimit ≤ 1 then .bevel else join with
    | .bevel =>
      let after := flip (after * radius)
      (out.lineTo (corner + after), throughCorner in_ corner after)
    | .round =>
      if isStraight then (out, in_)
      else
        let m := (Matrix.scale radius radius).thenShift corner.x corner.y
        match unitArc (flip before) (flip after) isRight m with
        | [] => (out, in_)
        | arcs => (arcs.foldl (fun b c => b.conicTo c.p₁ c.p₂ c.w) out, throughCorner in_ corner (flip after * radius))
    | .miter =>
      let least := 1 / miterLimit
      if isStraight then (out, in_)
      else
        let (before, after) := (flip before, flip after)
        let sine := ((1 + cosine) / 2).sqrt
        let isSquare := cosine == 0 && least ≤ 0.707106781
        let rest (out in_ : PathBuilder) (isLine : Bool) : PathBuilder × PathBuilder :=
          let after := after * radius
          (if isLine then out else out.lineTo (corner + after), throughCorner in_ corner after)
        if !isSquare && sine < least then rest out in_ false
        else
          let tip :=
            if isSquare then (before + after) * radius
            else
              let v : FPoint :=
                if cosine < 0 then
                  let v : FPoint := ⟨after.y - before.y, before.x - after.x⟩
                  if isRight then v else ⟨-v.x, -v.y⟩
                else before + after
              v.withLength (radius / sine)
          rest (if wasLine then out.setLast (corner + tip) else out.lineTo (corner + tip)) in_ isLine
  s.change fun outer inner =>
    if join == .miter && !(miterLimit ≤ 1) && cosine < 0 && isNearZero (1 + cosine) then
      -- the path turns back, for which the sides are not looked at
      let after := after * radius
      (outer.lineTo (corner + after), throughCorner inner corner after)
    else if isRight then around outer inner
    else let (inner, outer) := around inner outer; (outer, inner)

/-- `preJoinTo`: the sides begin, or turn into the direction to a point; and the normal there, with the length 1 and as long as the
radius. There is no direction to the same point: a pen whose ends are not cut off takes it as one to the right, and the other
pens draw nothing. -/
def turnTo (s : Stroker) (join : Join) (p : FPoint) (isLine : Bool) : Stroker × Option (FPoint × FPoint) :=
  let found := s.normal ⟨(p.x - s.here.x) * s.scale, (p.y - s.here.y) * s.scale⟩
  match found, s.pen.cap with
  | none, .butt => (s, none)
  | _, _ =>
    let (unit, normal) := found.getD (⟨1, 0⟩, ⟨s.radius, 0⟩)
    let s := if s.segments == some 0 then
        let here := s.here
        let s := s.change fun outer inner => (outer.moveTo (here + normal), inner.moveTo (here - normal))
        { s with firstNormal := normal, firstUnit := unit, firstOuter := here + normal }
      else s.turn join unit isLine
    ({ s with isLine }, some (unit, normal))

/-- `postJoinTo` -/
def arrive (s : Stroker) (p unit normal : FPoint) : Stroker :=
  { s with hasJoined := true, here := p, lastUnit := unit, lastNormal := normal, segments := s.segments.map (· + 1) }

/-- `RoundCapper`, `SquareCapper`, `ButtCapper`: the end of an open path at `p`, from the side with the normal to the point
`stop` of the other side. -/
def end_ (cap : Cap) (b : PathBuilder) (p normal stop : FPoint) (isLine : Bool) : PathBuilder :=
  let along : FPoint := ⟨-normal.y, normal.x⟩
  match cap with
  | .butt => b.lineTo stop
  | .round =>
    let tip := p + along
    (b.conicTo (tip + normal) tip 0.707106781).conicTo (tip - normal) stop 0.707106781
  | .square =>
    if isLine then (b.setLast (p + normal + along)).lineTo (p - normal + along)
    else ((b.lineTo (p + normal + along)).lineTo (p - normal + along)).lineTo stop

/-- `finishContour`: the end of a part of the path, whose sides become one path, or two if it is closed. -/
def finish (s : Stroker) (closes isLine : Bool) : Stroker :=
  let s := match s.segments, s.inner.verbs.isEmpty with
    | some (_ + 1), false =>
      let s := if closes then s.turn s.pen.join s.firstUnit isLine else s
      let (cap, ignoresCenter, cusps) := (s.pen.cap, s.ignoresCenter, s.cusps)
      let (first, firstNormal, firstOuter, wasLine) := (s.first, s.firstNormal, s.firstOuter, s.isLine)
      let (here, lastNormal) := (s.here, s.lastNormal)
      { s with cusps := {} }.change fun outer inner =>
        let outer :=
          if closes then
            let outer := outer.close
            if ignoresCenter then if inner.isAround outer then inner else outer
            else ((outer.moveTo inner.last).backwards inner).close
          else
            let outer := (end_ cap outer here lastNormal inner.last isLine).backwards inner
            (end_ cap outer first ⟨-firstNormal.x, -firstNormal.y⟩ firstOuter wasLine).close
        (outer.append cusps, inner)
    | _, _ => s
  { s with inner := {}, segments := none, begun := s.outer.verbs.size }

/-- `moveTo` -/
def moveTo (s : Stroker) (p : FPoint) : Stroker :=
  let s := match s.segments with | some (_ + 1) => s.finish false false | _ => s
  { s with segments := some 0, first := p, here := p, hasJoined := false }

/-- `lineTo`. A line that is next to nothing counts only where nothing else says how the path goes: `goesOn` says whether
something does, and is a function so that it is only asked then. -/
def lineTo (s : Stroker) (join : Join) (p : FPoint) (goesOn : Unit → Bool := fun _ => false) : Stroker :=
  let limit := 0.000244140625 * s.error
  let isTiny := (s.here.x - p.x).abs ≤ limit && (s.here.y - p.y).abs ≤ limit
  if isTiny && (s.pen.cap == .butt || s.hasJoined || goesOn ()) then s
  else match s.turnTo join p true with
    | (s, none) => s
    | (s, some (unit, normal)) =>
      (s.change fun outer inner => (outer.lineTo (p + normal), inner.lineTo (p - normal))).arrive p unit normal

/-- `quad_in_line`: whether the middle one of three points is on the line between the two that are farthest from each other. -/
def isLineOfThree (a b c : FPoint) : Bool :=
  let far (p q : FPoint) : Float32 := greatest (q.x - p.x).abs (q.y - p.y).abs
  let (d, start, stop, middle) := (far a b, a, b, c)
  let (d, start, stop, middle) := if d < far a c then (far a c, a, c, b) else (d, start, stop, middle)
  let (d, start, stop, middle) := if d < far b c then (far b c, b, c, a) else (d, start, stop, middle)
  squareToLine middle start stop ≤ d * d * 0.000005

/-- `cubic_in_line`: the same for four points. -/
def isLineOfFour (a b c d : FPoint) : Bool :=
  let far (p q : FPoint) : Float32 := greatest (q.x - p.x).abs (q.y - p.y).abs
  -- each pair with the other two, in Skia's order
  let pairs : List (FPoint × FPoint × FPoint × FPoint) :=
    [(a, b, c, d), (a, c, b, d), (a, d, b, c), (b, c, a, d), (b, d, a, c), (c, d, a, b)]
  let (size, p, q, r, s) := pairs.foldl (init := ((-1 : Float32), a, b, c, d)) fun best (p, q, r, s) =>
    if best.1 < far p q then (far p q, p, q, r, s) else best
  let limit := size * size * 0.00001
  squareToLine r p q ≤ limit && squareToLine s p q ≤ limit

/-- `degenerate_vector`, `!SkPointPriv::CanNormalize`: whether two points have no direction from one to the other. -/
def isSame (p q : FPoint) : Bool := let v := q - p; !v.isFinite || v.isZero

/-- Goes to and fro along a line, which a curve does whose points are all on one: a corner there is round. -/
def fold (s : Stroker) (turns : List FPoint) (stop : FPoint) : Stroker :=
  match turns with
  | [] => s.lineTo s.pen.join stop
  | p :: ps => (ps.foldl (fun s p => s.lineTo .round p) (s.lineTo s.pen.join p)).lineTo .round stop

/-- Both sides of a curve that is not a cubic one: `quadTo`, `conicTo` after what they do with a curve that is a line. -/
def bend (s : Stroker) (c : Curve) (p q : FPoint) : Stroker :=
  match s.turnTo s.pen.join p false with
  | (s, none) => s.lineTo s.pen.join q
  | (s, some (unit, normal)) =>
    let (unit, normal) := (s.normal ⟨(q.x - p.x) * s.scale, (q.y - p.y) * s.scale⟩).getD (unit, normal)
    let (radius, error, most) := (s.radius, s.error, s.setup.mostSteps)
    let run (isOuter : Bool) (b : PathBuilder) : PathBuilder := (({ radius, error, isOuter, most } : Side).walk c 16 b (.new 0 1)).1
    (s.change fun outer inner => (run true outer, run false inner)).arrive q unit normal

/-- `quadTo` -/
def quadTo (s : Stroker) (p q : FPoint) : Stroker :=
  let c : Quad := ⟨s.here, p, q⟩
  if isSame c.p₀ p || isSame p q then s.lineTo s.pen.join q
  else if !isLineOfThree c.p₀ p q then s.bend (.quad c) p q
  else
    let t := c.sharpest
    if t == 0 || t == 1 then s.lineTo s.pen.join q else s.fold [c.eval t] q

/-- `conicTo` -/
def conicTo (s : Stroker) (p q : FPoint) (w : Float32) : Stroker :=
  let c : Conic := ⟨s.here, p, q, w⟩
  if isSame c.p₀ p || isSame p q then s.lineTo s.pen.join q
  else if !isLineOfThree c.p₀ p q then s.bend (.conic c) p q
  else
    -- where the quadratic curve with these points bends most is near enough
    let t := (⟨c.p₀, p, q⟩ : Quad).sharpest
    if t == 0 || t.isNaN then s.lineTo s.pen.join q else s.fold [c.eval t] q

/-- `cubicTo` -/
def cubicTo (s : Stroker) (p q r : FPoint) : Stroker :=
  let c : Cubic := ⟨s.here, p, q, r⟩
  let same := [isSame c.p₀ p, isSame p q, isSame q r]
  if 2 ≤ same.count true then s.lineTo s.pen.join r
  else if isLineOfFour c.p₀ p q r then
    s.fold (((c.sharpest s.setup.acos).filter fun t => 0 < t && t < 1).map c.eval |>.filter fun p => p != c.p₀ && p != r) r
  else match s.turnTo s.pen.join (if isSame c.p₀ p then q else p) false with
    | (s, none) => s.lineTo s.pen.join r
    | (s, some (unit, normal)) =>
      let (radius, error, most) := (s.radius, s.error, s.setup.mostSteps)
      let places := c.inflections
      let run (isOuter : Bool) (b : PathBuilder) : PathBuilder :=
        ((0 :: places).zip (places ++ [1])).foldl (init := b) fun b (start, stop) =>
          (({ radius, error, isOuter, most } : Side).walkCubic (.cubic c) Side.mostHalvings b false (.new start stop)).1
      let s := s.change fun outer inner => (run true outer, run false inner)
      let s := match c.cusp s.setup.acos with
        | some t =>
          let p := c.eval t
          let { cusps, .. } := s
          let s := { s with cusps := {} }
          { s with cusps := cusps.addOval ⟨p.x - radius, p.y - radius, p.x + radius, p.y + radius⟩ }
        | none => s
      -- the normal at the end is that of the last points that are not the same
      let last :=
        if isSame c.p₀ p && isSame q r then none
        else if (isSame c.p₀ p && isSame c.p₀ q) || (isSame q r && isSame p r) then none
        else s.normal (if isSame q r then r - p else r - q)
      let (unit, normal) := last.getD (unit, normal)
      s.arrive r unit normal

/-- `isCurrentContourEmpty`: whether this part has nothing but one point on each side. -/
def isPoint (s : Stroker) : Bool :=
  let isOne : List FPoint → Bool
    | [] => true
    | p :: ps => ps.all (· == p)
  let verbs := s.outer.verbs
  isOne s.inner.points && isOne ((verbs.extract s.begun verbs.size).toList.flatMap Verb.points)

end Stroker

/-! ## Whole paths -/

/-- `SkStroke::strokeRect`: the stroke of a rectangle whose corners are in order. -/
def Pen.strokeRect (pen : Pen) (r : FRect) (clockwise : Bool) : PathBuilder :=
  let radius := pen.width / 2
  let big := r.outset radius radius
  let outer : PathBuilder := match if pen.join == .miter && pen.miterLimit < 1.41421356 then .bevel else pen.join with
    | .miter => ({} : PathBuilder).addRect big clockwise
    | .round => ({} : PathBuilder).addRoundRect (.ofRadii big radius radius) clockwise (if clockwise then 6 else 7)
    | .bevel =>
      let points : List FPoint := [⟨r.left, big.top⟩, ⟨r.right, big.top⟩, ⟨big.right, r.top⟩, ⟨big.right, r.bottom⟩,
        ⟨r.right, big.bottom⟩, ⟨r.left, big.bottom⟩, ⟨big.left, r.bottom⟩, ⟨big.left, r.top⟩]
      match if clockwise then points else points.reverse with
      | p :: ps => (ps.foldl PathBuilder.lineTo (({} : PathBuilder).moveTo p)).close
      | [] => {}
  if pen.width < least (r.right - r.left) (r.bottom - r.top) && !pen.isFilled then
    outer.addRect (r.outset (-radius) (-radius)) !clockwise
  else outer

/-- `SkPathPriv::ComputeFirstDirection`: whether the part of a path that goes down farthest turns to the right there, if it turns
anywhere. -/
def Path.firstDirection (p : Path) : Option Bool :=
  -- the points of each part, and the parts, the last one first
  let parts := p.verbs.foldl (init := []) fun (parts : List (List FPoint)) v => match v, parts with
    | .move p, _ => [p] :: parts
    | v, part :: parts => (v.points.reverse ++ part) :: parts
    | _, [] => []
  let start := (((p.bounds.map (·.top)).getD 0), (0 : Float32))
  let (_, cross) := parts.reverse.foldl (init := start) fun (lowest, cross) points =>
    let a := points.reverse.toArray
    let n := a.size
    let at_ (i : Nat) : FPoint := a[i]?.getD ⟨0, 0⟩
    let i := (List.range n).foldl (fun i j => if (at_ i).y < (at_ j).y then j else i) 0
    if n < 3 || (at_ i).y < lowest then (lowest, cross)
    else
      let here := at_ i
      -- the places farthest to the left and to the right of those after it at the same height
      let level := ((List.range (n - i)).map (i + ·)).takeWhile fun j => (at_ j).y == here.y
      let left := level.foldl (fun i j => if (at_ j).x < (at_ i).x then j else i) i
      let right := level.foldl (fun i j => if (at_ i).x < (at_ j).x then j else i) i
      let found : Float32 :=
        if (at_ ((i + 1) % n)).y == here.y && left != right then .ofInt ((left : Int) - (right : Int))
        else
          let other (step : Nat) : Option FPoint := ((List.range n).map fun k => at_ ((i + (k + 1) * step) % n)).find? (· != here)
          match other (n - 1), other 1 with
          | some before, some after =>
            let exact : Float := (widen here.x - widen before.x) * (widen after.y - widen before.y)
              - (widen here.y - widen before.y) * (widen after.x - widen before.x)
            let cross := (here - before).cross (after - before)
            let cross := if cross == 0 then narrow exact else cross
            if cross == 0 && before.y == here.y && after.y == here.y then here.x - after.x else cross
          | _, _ => 0
      if found == 0 then (lowest, cross) else (here.y, found)
  if cross == 0 then none else some (decide (0 < cross))

/-- `SkStroke::strokePath` after `FillPathWithPaint`: what a pen that has some width leaves of a path, to be filled. `scale` is
how much larger it is drawn than it is here. There is nothing for a path with a number that is not finite, and for one whose stroke
would have one. -/
def Path.stroke (p : Path) (pen : Pen) (scale : Float32) (setup : Setup := {}) : Except Gap Path :=
  let radius := pen.width / 2
  let made : PathBuilder :=
    if radius ≤ 0 || p.bounds.isNone then {}
    else match p.rectangle? with
      | some (r, true, clockwise) => pen.strokeRect r clockwise
      | _ =>
        let hasLine := p.verbs.any fun | .line _ => true | _ => false
        let ignoresCenter := pen.isFilled && hasLine && p.isPolygon && p.verbs.getLast? == some .close && p.isConvex
        let s : Stroker := { pen, radius, scale, setup, ignoresCenter }
        let (s, isLine) := go s false p.legs
        let b := (s.finish false isLine).outer
        if pen.isFilled && !ignoresCenter then
          let whole : PathBuilder := ⟨p.verbs.toArray, (p.points.getLast?).getD ⟨0, 0⟩, ⟨0, 0⟩, p.convexity⟩
          if p.firstDirection == some false then b.appendBackwards whole else b.append whole
        else b
  if setup.mostSteps < made.verbs.size then .error .tooLongAnOutline
  else .ok (if made.points.all FPoint.isFinite then made.path else { verbs := [] })
where
  /-- The legs of the path, with whether the last one was a line. After too many steps nothing is added any more. -/
  go (s : Stroker) (isLine : Bool) : List Leg → Stroker × Bool
    | [] => (s, isLine)
    | leg :: legs =>
      if s.setup.mostSteps < s.outer.verbs.size + s.inner.verbs.size then (s, isLine)
      else let (s, isLine) := step s isLine leg legs; go s isLine legs
  /-- One leg, before others. -/
  step (s : Stroker) (isLine : Bool) (leg : Leg) (legs : List Leg) : Stroker × Bool :=
    match leg with
    | .move p => (s.moveTo p, isLine)
    | .along (.line _ p) => (s.lineTo s.pen.join p fun _ => goesOn legs, true)
    | .along (.quad q) => (s.quadTo q.p₁ q.p₂, false)
    | .along (.conic c) => (s.conicTo c.p₁ c.p₂ c.w, false)
    | .along (.cubic c) => (s.cubicTo c.p₁ c.p₂ c.p₃, false)
    | .close =>
      if s.pen.cap == .butt then (s.finish true isLine, isLine)
      -- a point has ends, too, if the pen does
      else if s.segments == some 0 then (s.lineTo s.pen.join s.first, true)
      else if s.isPoint then (s, true)
      else (s.finish true isLine, isLine)
  /-- `has_valid_tangent`: whether a leg goes somewhere before this part ends. -/
  goesOn : List Leg → Bool
    | .along (.line p q) :: legs => p != q || goesOn legs
    | .along (.quad q) :: legs => q.p₀ != q.p₁ || q.p₀ != q.p₂ || goesOn legs
    | .along (.conic c) :: legs => c.p₀ != c.p₁ || c.p₀ != c.p₂ || goesOn legs
    | .along (.cubic c) :: legs => c.p₀ != c.p₁ || c.p₀ != c.p₂ || c.p₀ != c.p₃ || goesOn legs
    | _ => false

end Raster.Skia
