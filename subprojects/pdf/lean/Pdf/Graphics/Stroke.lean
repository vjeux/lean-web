import Pdf.Gen.Data.Graphics
import Pdf.Graphics.Path

/-!
# Strokes (ISO 32000-2, 8.4.3 and 8.5.3.2)

`S` paints a line along the current path (table 59, 0x5b1cc5bd; 0xd03617ca). Which points are in it follows from how far they are from the
path in user space (0xf05c3d96, 0xa359e5ab), and at the ends and the corners from the styles of the pen (0x3593c712). All of this is asked
with fractions: a distance is compared by its square. Only the lengths of dashes and the parts of a curve are near what they are.
-/

namespace Pdf

open Raster (Point Transform Segment Contour)

/-- What an end of a line looks like (table 53). -/
inductive LineCap where
  /-- It ends where the path does (0x583e88cc, 0x2b4d527c). -/
  | butt
  /-- Half a circle around the end (0x7b6197be). -/
  | round
  /-- Half of the width more (0x071e28d7). -/
  | square
deriving Repr, DecidableEq, Inhabited

/-- What a corner of a line looks like (table 54). -/
inductive LineJoin where
  /-- The outer edges go on until they meet (0xd1894368). -/
  | miter
  /-- A slice of a disk around the corner, between the outer edges of both segments (0x0692861e, 0x74069979). -/
  | round
  /-- A triangle between the ends of both segments (0xf37826cd). -/
  | bevel
deriving Repr, DecidableEq, Inhabited

/-- The styles by their numbers. -/
def LineCap.of? : Object → Option LineCap
  | .integer 0 => some .butt
  | .integer 1 => some .round
  | .integer 2 => some .square
  | _ => none

def LineJoin.of? : Object → Option LineJoin
  | .integer 0 => some .miter
  | .integer 1 => some .round
  | .integer 2 => some .bevel
  | _ => none

/-- spec 070 FR12: every cap and every join of tables 53 and 54 is read. -/
theorem styles_are_those_of_the_tables :
    (Gen.lineCapStyles.all fun one => (LineCap.of? (.integer one.number)).isSome) ∧
    (Gen.lineJoinStyles.all fun one => (LineJoin.of? (.integer one.number)).isSome) := by decide

/-- The parameters of the graphics state that a stroke depends on, with the values that they begin with (table 51: 0x958f566d, 0x6830797d,
0xe046c202, 0xbad32fbb, 0x92763ad9, 0xc5a2d866, 0x9ac7d415, 0x83296ada, 0x82484519, 0x58dac185). -/
structure Pen where
  /-- In units of user space, and not negative (8.4.3.2, 0xf05c3d96). -/
  width : Rat := 1
  cap : LineCap := .butt
  join : LineJoin := .miter
  /-- How long a miter can be, in widths (8.4.3.5, 0xc6796298). -/
  miterLimit : Rat := 10
  /-- The lengths of dashes and gaps by turns (8.4.3.6: 0x78fb7ef2, 0xf352b3b8, 0x437c6069), in user space (0x1c103f02). Without any the
  line is solid (0x2db9d0ae). -/
  dashes : List Rat := []
  /-- Where in the pattern a line begins (0x3460bc8c). -/
  phase : Rat := 0
  /-- How many times as thick a line is on the device as its width says, one that goes up and one that goes along a row (10.7.5, `Look.adjusted`). -/
  stretch : Rat × Rat := (1, 1)
deriving Repr, DecidableEq, Inhabited

/-- Dashes that a pen can have: none of them is negative, and not all are 0 (0x437c6069). -/
def Pen.areDashes (dashes : List Rat) : Bool := dashes.isEmpty || dashes.all (0 ≤ ·) && dashes.any (0 < ·)

namespace Stroke

def minus (p q : Point) : Point := ⟨p.x - q.x, p.y - q.y⟩
def dot (p q : Point) : Rat := p.x * q.x + p.y * q.y
def cross (p q : Point) : Rat := p.x * q.y - p.y * q.x

/-- Whether `√a + √b ≤ c`, for numbers that are not negative. -/
def rootsAtMost (a b c : Rat) : Bool :=
  let left := c * c - a - b
  0 ≤ left && 4 * a * b ≤ left * left

/-- Whether `m / √n` is at least `k`, for a positive `n`. -/
def quotientAtLeast (m n k : Rat) : Bool :=
  if 0 ≤ m then k ≤ 0 || k * k * n ≤ m * m else k < 0 && m * m ≤ k * k * n

/-- Whether a point is in the piece of a stroke that goes along a segment: `half` is half of its width. -/
def isAlong (half : Rat) (p q x : Point) : Bool :=
  let (d, v) := (minus q p, minus x p)
  let along := dot v d
  0 ≤ along && along ≤ dot d d && cross v d ^ 2 ≤ half ^ 2 * dot d d

def isNear (half : Rat) (p x : Point) : Bool := let v := minus x p; dot v v ≤ half ^ 2

/-- Whether a point is in the cap at `p` of a line that goes away from there in a direction. -/
def isInCap (cap : LineCap) (half : Rat) (p direction x : Point) : Bool :=
  match cap with
  | .butt => false
  | .round => isNear half p x && dot (minus x p) direction ≤ 0
  | .square =>
    let v := minus x p
    dot v direction ≤ 0 && dot v direction ^ 2 ≤ half ^ 2 * dot direction direction
        && cross v direction ^ 2 ≤ half ^ 2 * dot direction direction

/-- Whether the miter of a corner is no longer than its limit allows, for the directions in which the path comes and goes (8.4.3.5): the
miter is `1 / sin (φ/2)` widths long, where `φ` is the angle between both segments (Figure 15). -/
def hasMiter (limit : Rat) (comes goes : Point) : Bool :=
  0 < limit && quotientAtLeast (dot comes goes) (dot comes comes * dot goes goes) (2 / (limit * limit) - 1)

/-- Whether a point is in the join at `p`, on the outer side of the corner. A miter that is too long is a bevel (table 54, 0x62377ce1; table
51, 0x690f9f37; 8.4.3.5, 0xc6796298). -/
def isInJoin (join : LineJoin) (limit half : Rat) (p comes goes x : Point) : Bool :=
  let v := minus x p
  let turn := cross comes goes
  -- Perpendicular to the segments, away from the side to which the path turns.
  let side : Rat := if 0 < turn then 1 else -1
  let (u₁, u₂) : Point × Point := (⟨side * comes.y, -(side * comes.x)⟩, ⟨side * goes.y, -(side * goes.x)⟩)
  let isInBevel :=
    turn ≠ 0 &&
      let (a, b) := (cross v u₂ / cross u₁ u₂, cross u₁ v / cross u₁ u₂)
      0 ≤ a && 0 ≤ b && rootsAtMost (a * a * dot u₁ u₁) (b * b * dot u₂ u₂) half
  let isBefore (u : Point) := dot v u ≤ 0 || dot v u ^ 2 ≤ half ^ 2 * dot u u
  match join with
  -- Ahead of the end of the first segment and behind the beginning of the second one.
  | .round => isNear half p x && 0 ≤ dot v comes && dot v goes ≤ 0
  | .bevel => isInBevel
  | .miter =>
    isInBevel || turn ≠ 0 && hasMiter limit comes goes && 0 ≤ dot v comes && dot v goes ≤ 0 && 0 ≤ dot v u₁ + dot v u₂ && isBefore u₁
        && isBefore u₂

/-- Points one after the other, each connected with the next, and whether it is inside of a curve: there is no corner then. -/
structure Line where
  points : List (Point × Bool)
  /-- The last one is connected with the first. -/
  isClosed : Bool

/-- Whether a point is in the stroke of a line: along its segments, at its corners, and at its ends (8.5.3.2: 0xdef330e2, 0xff398996,
0x3a938251). -/
def Line.has (line : Line) (pen : Pen) (half : Rat) (x : Point) : Bool :=
  let points := line.points
  let next := points.drop 1 ++ (if line.isClosed then points.take 1 else [])
  let pairs := points.zip next
  let isAt (one other : (Point × Bool) × Point × Bool) : Bool :=
    let ((p, _), (q, isInCurve), _, r, _) := (one.1, one.2, other)
    isInJoin (if isInCurve then .round else pen.join) pen.miterLimit half q (minus q p) (minus r q) x
  let corners := pairs.zip (pairs.drop 1 ++ (if line.isClosed then pairs.take 1 else []))
  let isAtEnd := !line.isClosed && match pairs.head?, pairs.getLast? with
    | some ((p, _), q, _), some ((r, _), s, _) => isInCap pen.cap half p (minus q p) x || isInCap pen.cap half s (minus r s) x
    | _, _ => false
  pairs.any (fun ((p, _), q, _) => isAlong half p q x) || corners.any (fun (one, other) => isAt one other) || isAtEnd

/-! ## From a path to lines -/

/-- How many straight parts stand for a curve in user space: as many as a fill has for it on the device (`halvings`), where `matrix` leads,
and 64 at least, since the end of a wide line stands across the last of them. -/
def parts (matrix : Transform) (c : Raster.Cubic) : Nat :=
  2 ^ max 6 (halvings mostHalvings (sag ⟨matrix.apply c.p₀, matrix.apply c.p₁, matrix.apply c.p₂, matrix.apply c.p₃⟩))

/-- The points of a contour, without one that is right where the one before it is. -/
def pointsOf (matrix : Transform) (contour : Contour) : List (Point × Bool) :=
  let step (before : List (Point × Bool)) (segment : Segment) : List (Point × Bool) :=
    let p₀ := (before.head?.map (·.1)).getD contour.start
    let inner (c : Raster.Cubic) : List (Point × Bool) :=
      let n := parts matrix c
      (List.range (n - 1)).map fun (i : Nat) => (cubicAt c.p₀ c.p₁ c.p₂ c.p₃ (((i : Rat) + 1) / n), true)
    let new := match segment with
      | .line p => [(p, false)]
      | .quad c p => inner (.ofQuad p₀ c p) ++ [(p, false)]
      | .cubic p₁ p₂ p₃ => inner ⟨p₀, p₁, p₂, p₃⟩ ++ [(p₃, false)]
    new.foldl (fun before (p, isInCurve) => if (before.head?.map (·.1)) = some p then before else (p, isInCurve) :: before) before
  (contour.segments.foldl step [(contour.start, false)]).reverse

/-- How far two points are from each other. -/
def distance (p q : Point) : Rat := let d := minus q p; Function.root (dot d d)

/-- The turns of a dash pattern from its phase on: how long each is, and whether it is a dash. The array is gone through again and again
(0x84cee9dd, 0x64577352), and a phase below 0 has twice its length added until it is none (0x99bbd6ef). `count` is how many turns there are
to be. -/
def turns (dashes : List Rat) (phase : Rat) (count : Nat) : List (Rat × Bool) :=
  let sum := dashes.sum
  if sum ≤ 0 then []
  else
    let period := 2 * sum
    let phase := phase - period * (phase / period).floor
    -- Two rounds have as many dashes as gaps, also with an odd number of lengths.
    let round := (dashes ++ dashes).mapIdx fun i length => (length, i % 2 == 0)
    let (_, first) := round.foldl (init := (phase, ([] : List (Rat × Bool)))) fun (left, out) (length, isDash) =>
      if left ≤ 0 then (0, (length, isDash) :: out) else if length ≤ left then (left - length, out) else (0, (length - left, isDash) :: out)
    first.reverse ++ (List.replicate (count / round.length + 1) round).flatten

/-- One dash: its points, or a single point with the direction of the path there (0xf874a98b). -/
structure Dash where
  points : List (Point × Bool)
  direction : Point
  /-- It goes once around a closed subpath, so that its end is joined with its beginning. -/
  isClosed : Bool := false
deriving Inhabited

/-- Go along a line and give the dashes in it (0x0ba433a4, 0x3810753f), the last first. `open'` is the dash that is not done, its points the
last first. -/
def cut : (fuel : Nat) → (from_ : Point) → (rest : List (Point × Bool)) → List (Rat × Bool) → (open' : Option Dash) → (done : List Dash)
    → List Dash
  | fuel + 1, p, (q, isInCurve) :: rest, (left, isDash) :: turns, open', done =>
    let length := distance p q
    let direction := minus q p
    let going := if isDash then some (open'.getD { points := [(p, false)], direction }) else none
    if length ≤ left then
      cut fuel q rest ((left - length, isDash) :: turns) (going.map fun dash => { dash with points := (q, isInCurve) :: dash.points }) done
    else
      let stop : Point := let t := left / length; ⟨p.x + t * direction.x, p.y + t * direction.y⟩
      let ended := going.map fun dash => { dash with points := if left = 0 then dash.points else (stop, false) :: dash.points }
      cut fuel stop ((q, isInCurve) :: rest) turns none (ended.toList ++ done)
  | _, _, _, _, open', done => open'.toList ++ done

/-- The dashes of a line (8.4.3.6). Each subpath begins with the phase (0xc283948c). In a closed one a last dash that goes on until the end
and a first one from the beginning on are one (8.4.3.4, 0xffd9d491), also where there is only one dash, which is both. -/
def dashed (pen : Pen) (points : List (Point × Bool)) (isClosed : Bool) : List Dash :=
  let points := points ++ (if isClosed then points.take 1 else [])
  let length := ((points.zip (points.drop 1)).map fun ((p, _), q, _) => distance p q).sum
  let sum := pen.dashes.sum
  let count := if sum ≤ 0 then 0 else ((length / sum).ceil.toNat + 2) * pen.dashes.length
  let turns := turns pen.dashes pen.phase count
  let start := (points.head?.map (·.1)).getD default
  let dashes := (cut (points.length + turns.length + 1) start (points.drop 1) turns none []).map fun dash =>
    { dash with points := dash.points.reverse }
  match dashes, isClosed && (turns.head?.map (·.2)) == some true with
  | last :: rest, true =>
    match rest.getLast?, (last.points.getLast?.map (·.1)) == some start with
    | some first, true => { first with points := last.points ++ first.points.drop 1 } :: rest.dropLast
    | none, true => if last.points.length > 2 then [{ last with points := last.points.dropLast, isClosed := true }] else dashes
    | _, false => dashes
  | _, _ => dashes

/-- What a pen follows: a line, or a place with the direction of the path there, or without one. -/
inductive Trace where
  | line (line : Line)
  | place (p : Point) (direction : Option Point)

/-- What a pen follows in a contour in user space, from where `matrix` leads to the device. Each contour is for itself (8.5.3.2,
0x69c3e55e), and one of a single point has only round caps around it (0xfc8072ec, 0xe785ea12). -/
def traces (pen : Pen) (matrix : Transform) (contour : Contour) : List Trace :=
  match pointsOf matrix contour with
  | [] => []
  | [(p, _)] => if contour.closed || !contour.segments.isEmpty then [.place p none] else []
  | points =>
    -- A closed contour whose last point is the first one again has it once.
    let points := if contour.closed && points.length > 2 && (points.getLast?.map (·.1)) = some contour.start then points.dropLast
      else points
    if pen.dashes.isEmpty then [.line ⟨points, contour.closed⟩]
    else (dashed pen points contour.closed).map fun dash => match dash.points with
      | [(p, _)] => .place p (some dash.direction)
      | points => .line ⟨points, dash.isClosed⟩

/-- Whether a pen has a point where it follows this. A dash without a length has all caps (0x30ce85ed, 0xf874a98b): they lie along the
path. -/
def Trace.has (pen : Pen) (x : Point) : Trace → Bool
  | .line own => own.has pen (pen.width / 2) x
  | .place p none => pen.cap == .round && isNear (pen.width / 2) p x
  | .place p (some direction) =>
    isInCap pen.cap (pen.width / 2) p direction x || isInCap pen.cap (pen.width / 2) p ⟨-direction.x, -direction.y⟩ x

/-- A trace where a transformation leads it. -/
def Trace.mapped (t : Transform) : Trace → Trace
  | .line own => .line { own with points := own.points.map fun (p, isInCurve) => (t.apply p, isInCurve) }
  | .place p direction => .place (t.apply p) (direction.map fun way => minus (t.apply ⟨p.x + way.x, p.y + way.y⟩) (t.apply p))

/-- Whether a point is in the stroke of a contour in user space. -/
def contourHas (pen : Pen) (matrix : Transform) (contour : Contour) (x : Point) : Bool := (traces pen matrix contour).any (·.has pen x)

/-! ## The pieces of a stroke, for whoever asks where it is as a whole -/

/-- What a stroke is made of: pieces with straight sides that bend nowhere inwards, and what of a disk with half of its width as the radius lies
ahead of the middle in each of some directions, which is a half at an end and a slice at a corner. -/
inductive Piece where
  | polygon (corners : List Point)
  | disk (center : Point) (ahead : List Point)
deriving Repr, DecidableEq

/-- A direction with the length 1, or none for two points that are one. -/
def unit (v : Point) : Point := let l := distance ⟨0, 0⟩ v; if l = 0 then ⟨0, 0⟩ else ⟨v.x / l, v.y / l⟩

def going (p v : Point) (n : Rat) : Point := ⟨p.x + n * v.x, p.y + n * v.y⟩

/-- A rectangle from one point to another, so far to both sides of that direction. -/
def band (half : Rat) (p q direction : Point) : Piece :=
  let across : Point := ⟨-direction.y, direction.x⟩
  .polygon [going p across half, going q across half, going q across (-half), going p across (-half)]

/-- The cap at `p` of a line that comes there in a direction (`isInCap`). -/
def capPieces (cap : LineCap) (half : Rat) (p outwards : Point) : List Piece := match cap with
  | .butt => []
  | .round => [.disk p [outwards]]
  | .square => let d := unit outwards; [band half p (going p d half) d]

/-- The join at `p` (`isInJoin`). -/
def joinPieces (join : LineJoin) (limit half : Rat) (p comes goes : Point) : List Piece :=
  let turn := cross comes goes
  let side : Rat := if 0 < turn then 1 else -1
  let (a, b) := (unit ⟨side * comes.y, -(side * comes.x)⟩, unit ⟨side * goes.y, -(side * goes.x)⟩)
  let tip := if join = .miter && hasMiter limit comes goes then [going p ⟨a.x + b.x, a.y + b.y⟩ (half / (1 + dot a b))] else []
  if join = .round then [.disk p [comes, ⟨-goes.x, -goes.y⟩]]
  else if turn = 0 then []
  else [.polygon (p :: going p a half :: tip ++ [going p b half])]

/-- The pieces of a line (`Line.has`). -/
def Line.pieces (line : Line) (pen : Pen) : List Piece :=
  let half := pen.width / 2
  let points := line.points
  let pairs := points.zip (points.drop 1 ++ if line.isClosed then points.take 1 else [])
  let corners := pairs.zip (pairs.drop 1 ++ if line.isClosed then pairs.take 1 else [])
  let caps := if line.isClosed then [] else match pairs.head?, pairs.getLast? with
    | some ((p, _), q, _), some ((r, _), s, _) => capPieces pen.cap half p (minus p q) ++ capPieces pen.cap half s (minus s r)
    | _, _ => []
  pairs.map (fun ((p, _), q, _) => band half p q (unit (minus q p)))
    ++ corners.flatMap (fun (((p, _), q, isInCurve), _, r, _) =>
      joinPieces (if isInCurve then .round else pen.join) pen.miterLimit half q (minus q p) (minus r q))
    ++ caps

/-- The pieces of what a pen follows (`Trace.has`). -/
def Trace.pieces (pen : Pen) : Trace → List Piece
  | .line own => own.pieces pen
  | .place p none => if pen.cap == .round then [.disk p []] else []
  | .place p (some direction) =>
    capPieces pen.cap (pen.width / 2) p direction ++ capPieces pen.cap (pen.width / 2) p ⟨-direction.x, -direction.y⟩

/-- The pieces of a contour (`contourHas`). -/
def contourPieces (pen : Pen) (matrix : Transform) (contour : Contour) : List Piece := (traces pen matrix contour).flatMap (·.pieces pen)

end Stroke

/-- A pen without a width, as it is on the device: one pixel wide (8.4.3.2, 0x8b71bf48). A miter of it has no length, so its corners are bevels
(8.4.3.5, 0xf92533e8). -/
def Pen.hairline (pen : Pen) : Pen := { pen with width := 1, join := if pen.join = .miter then .bevel else pen.join }

/-- The space in which a pen is round, with where that leads on the device, for the transformation from user space: that space itself, unless lines are as
thick as some pixels (`stretch`). A width of 0 is one pixel of the device, whatever that is (8.4.3.2, 0x8b71bf48). -/
def Pen.inOwnSpace (pen : Pen) (matrix : Transform) : Pen × Transform :=
  if pen.width = 0 then (pen.hairline, {})
  else (pen, ⟨pen.stretch.1 * matrix.a, pen.stretch.2 * matrix.b, pen.stretch.1 * matrix.c, pen.stretch.2 * matrix.d, matrix.e, matrix.f⟩)

/-- What a pen follows along a path that is on the device: the pen, the transformations from its own space and back, and the traces there. Dashes are
measured in user space (8.4.3.6: 0x78fb7ef2, 0x437c6069), also those of a line without a width. -/
def Pen.traced? (pen : Pen) (matrix : Transform) (path : Raster.Path) : Option (Pen × Transform × Transform × List Stroke.Trace) :=
  let (own, space) := pen.inOwnSpace matrix
  (Matrix.inverse? space).map fun back =>
    (own, space, back, match own.dashes.isEmpty || space = matrix, Matrix.inverse? matrix with
      | false, some toUser => ((path.transform toUser).flatMap (Stroke.traces pen matrix)).map fun trace => (trace.mapped matrix).mapped back
      | _, _ => (path.transform back).flatMap (Stroke.traces own space))

/-- The pieces of the stroke of a path in the space of its pen, with that pen and the transformation from there. Their corners beside a slanted line are
near what they are. -/
def Pen.pieces? (pen : Pen) (matrix : Transform) (path : Raster.Path) : Option (Pen × Transform × List Stroke.Piece) :=
  (pen.traced? matrix path).map fun (pen, space, _, traces) => (pen, space, traces.flatMap (·.pieces pen))

/-- Whether a point of device space is in the stroke of a path that is there, for a transformation from user space. The whole path is one
object, so nothing is painted twice where it meets itself (8.5.3.2, 0xa9647d67; 8.4.3.6, 0x3fd343c0; 8.4.3.4, 0x75d35c47). A transformation
that stretches one axis more than the other does so with the width of lines (8.4.3.2, 0x5f5f2859), and a width of 0 is one pixel of the
device (0x8b71bf48). A dash has the ends and the joins of any line (8.4.3.6, 0xc937d877). -/
def Pen.strokes (pen : Pen) (matrix : Transform) (path : Raster.Path) (x : Point) : Bool :=
  match pen.traced? matrix path with
  | none => false
  | some (pen, _, back, traces) => let x := back.apply x; traces.any (·.has pen x)

end Pdf
