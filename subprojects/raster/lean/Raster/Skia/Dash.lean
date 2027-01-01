import Raster.Skia.Blit
import Raster.Skia.Stroker

/-!
# Dashes

`SkDashPath` (`src/utils/SkDashPath.cpp`) with `SkContourMeasure` (`src/core/SkContourMeasure.cpp`): the parts of a path that the
dashes of a pen leave, each of which is stroked by itself. The length of a curve is that of lines along it, as many as a scale
asks for, and a place at some length is found between the ends of the line where it is.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkContourMeasure.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/utils/SkDashPath.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/effects/SkDashPathEffect.cpp>
-/

namespace Raster.Skia

/-! ## Lengths along a path -/

/-- The end of a line along a path: how far it is from the start, which segment it belongs to, and at which place of that
segment it ends, as a part of `lastPlace` (`SkContourMeasure::Segment`). -/
structure Mark where
  distance : Float32
  segment : Nat
  place : Nat
deriving Inhabited

/-- `kMaxTValue`: the place where a segment ends. -/
def lastPlace : Nat := 0x3FFFFFFF

/-- `tValue2Scalar` -/
def placeOf (place : Nat) : Float32 := .ofNat place * (1 / .ofNat lastPlace)

/-- `SkContourMeasure`: a part of a path with the lengths along it. -/
structure Measure where
  segments : Array Segment
  marks : Array Mark
  length : Float32
  isClosed : Bool

/-- `quad_too_curvy`, `cubic_too_curvy`: whether a curve is too far from a line. -/
def isCurvy (tolerance : Float32) : Curve → Bool
  | .quad q =>
    let far (a b c : Float32) : Float32 := (b / 2 - (a + c) / 2 / 2).abs
    tolerance < greatest (far q.p₀.x q.p₁.x q.p₂.x) (far q.p₀.y q.p₁.y q.p₂.y)
  | .cubic c =>
    let far (p q : FPoint) : Float32 := let v := q - p; greatest v.x.abs v.y.abs
    let on (t : Float32) : FPoint := c.p₀.mix c.p₃ t
    tolerance < far c.p₁ (on (1 / 3)) || tolerance < far c.p₂ (on (1 * 2 / 3))
  | .conic _ => false

/-- The marks of a line to a place, if it makes the way longer. -/
def addMark (marks : Array Mark) (from_ length : Float32) (segment place : Nat) : Array Mark × Float32 :=
  let to := from_ + length
  (if from_ < to then marks.push ⟨to, segment, place⟩ else marks, to)

/-- `compute_quad_segs`, `compute_cubic_segs`: the marks of a curve, which is halved up to eight times until its parts are close
to lines. -/
def measureCurve (tolerance : Float32) (segment : Nat) :
    (left : Nat) → Curve → (first last : Nat) → Array Mark × Float32 → Array Mark × Float32
  | left, c, first, last, (marks, distance) =>
    let ends : FPoint × FPoint := match c with
      | .quad q => (q.p₀, q.p₂)
      | .cubic c => (c.p₀, c.p₃)
      | .conic c => (c.p₀, c.p₂)
    -- a function, for the marks are copied when they grow while they are needed elsewhere
    let line (_ : Unit) := addMark marks distance (ends.1 - ends.2).length segment last
    match left with
    | 0 => line ()
    | left + 1 =>
      if 1024 ≤ last - first && isCurvy tolerance c then
        let middle := (first + last) / 2
        let (a, b) : Curve × Curve := match c with
          | .quad q => let (a, b) := q.chop 0.5; (.quad a, .quad b)
          | .cubic c => let (a, b) := c.chop 0.5; (.cubic a, .cubic b)
          | .conic c => (.conic c, .conic c)
        measureCurve tolerance segment left b middle last
          (measureCurve tolerance segment left a first middle (marks, distance))
      else line ()

/-- `compute_conic_segs`: the marks of a conic, which is not cut itself: only its places are halved. -/
def measureConic (tolerance : Float32) (segment : Nat) (c : Conic) :
    (left : Nat) → (first last : Nat) → (p q : FPoint) → Array Mark × Float32 → Array Mark × Float32
  | left, first, last, p, q, (marks, distance) =>
    let middle := (first + last) / 2
    let half := c.eval (placeOf middle)
    let line (_ : Unit) := addMark marks distance (p - q).length segment last
    if !half.isFinite then (marks, distance)
    else match left with
      | 0 => line ()
      | left + 1 =>
        let v := half - (p + q) * (0.5 : Float32)
        if 1024 ≤ last - first && tolerance < greatest v.x.abs v.y.abs then
          measureConic tolerance segment c left middle last half q
            (measureConic tolerance segment c left first middle p half (marks, distance))
        else line ()

/-- `SkContourMeasureIter`: the measures of the parts of a path that have a length, with lines that are as far from the path as
half of a pixel is, when the path is drawn `scale` times as large. -/
def Path.measures (p : Path) (scale : Float32) : List Measure :=
  if p.bounds.isNone then [] else (parts [] p.verbs).reverse
where
  tolerance : Float32 := 1 / 2 * (1 / scale)
  /-- One part, from after its `move` on. A segment without length is not kept, so the next one that is begins at `kept`, where
  the one before it ended. -/
  walk (here kept : FPoint) (segments : Array Segment) (marks : Array Mark) (distance : Float32) (isClosed : Bool) :
      List Verb → FPoint × Array Segment × Array Mark × Float32 × Bool
    | [] | .move _ :: _ => (kept, segments, marks, distance, isClosed)
    | .close :: vs => walk here kept segments marks distance true vs
    | v :: vs =>
      let n := segments.size
      let start := (marks, distance)
      let (segment, (marks, after)) : Segment × Array Mark × Float32 := match v with
        | .quad p q => (.quad ⟨kept, p, q⟩, measureCurve tolerance n 8 (.quad ⟨here, p, q⟩) 0 lastPlace start)
        | .cubic p q r => (.cubic ⟨kept, p, q, r⟩, measureCurve tolerance n 8 (.cubic ⟨here, p, q, r⟩) 0 lastPlace start)
        | .conic p q w => (.conic ⟨kept, p, q, w⟩, measureConic tolerance n ⟨here, p, q, w⟩ 8 0 lastPlace here q start)
        | v => let p := v.points.headD here; (.line kept p, addMark marks distance (here - p).length n lastPlace)
      let stop := v.points.getLast?.getD here
      if distance < after then walk stop stop (segments.push segment) marks after isClosed vs
      else walk stop kept segments marks after isClosed vs
  /-- The parts that begin in some steps, behind those that are `done`, the last one first. -/
  parts (done : List Measure) : List Verb → List Measure
    | [] => done
    | .move p :: vs =>
      let (kept, segments, marks, distance, isClosed) := walk p p #[] #[] 0 false vs
      if !distance.isFinite || marks.isEmpty then parts done vs
      else if isClosed then
        let (marks, after) := addMark marks distance (kept - p).length segments.size lastPlace
        parts (⟨if distance < after then segments.push (.line kept p) else segments, marks, after, true⟩ :: done) vs
      else parts (⟨segments, marks, distance, false⟩ :: done) vs
    | _ :: vs => parts done vs

namespace Measure

/-- `distanceToSegment`: the segment and its place at some length. -/
def find (m : Measure) (distance : Float32) : Nat × Float32 :=
  -- the first mark that is not before it
  let i := search 0 (m.marks.size - 1) m.marks.size distance
  let mark (i : Nat) : Mark := m.marks[i]?.getD default
  let here := mark i
  let before := mark (i - 1)
  let (start, startPlace) : Float32 × Float32 :=
    if i == 0 then (0, 0) else (before.distance, if before.segment == here.segment then placeOf before.place else 0)
  (here.segment, startPlace + (placeOf here.place - startPlace) * (distance - start) / (here.distance - start))
where
  /-- `SkTKSearch` -/
  search (low high : Nat) : (left : Nat) → Float32 → Nat
    | 0, _ => high
    | left + 1, distance =>
      if low < high then
        let middle := (low + high) / 2
        if (m.marks[middle]?.getD default).distance < distance then search (middle + 1) high left distance
        else search low middle left distance
      else if (m.marks[high]?.getD default).distance < distance then high + 1 else high

/-- `SkContourMeasure_segTo`: a segment between two of its places, behind a path. -/
def part (b : PathBuilder) (s : Segment) (from_ to : Float32) : PathBuilder :=
  if from_ == to then if b.verbs.isEmpty then b else b.lineTo b.last
  else match s with
    | .line p q => b.lineTo (if to == 1 then q else p.mix q to)
    | .quad q =>
      let q := if from_ == 0 then q else (q.chop from_).2
      let q := if to == 1 then q else (q.chop (if from_ == 0 then to else (to - from_) / (1 - from_))).1
      b.quadTo q.p₁ q.p₂
    | .cubic c =>
      let c := if from_ == 0 then c else (c.chop from_).2
      let c := if to == 1 then c else (c.chop (if from_ == 0 then to else (to - from_) / (1 - from_))).1
      b.cubicTo c.p₁ c.p₂ c.p₃
    | .conic c =>
      let put (c : Conic) : PathBuilder := b.conicTo c.p₁ c.p₂ c.w
      if from_ == 0 then
        if to == 1 then put c else ((c.chop to).map fun (a, _) => put a).getD b
      else if to == 1 then ((c.chop from_).map fun (_, a) => put a).getD b
      else put (c.between₂ from_ to)

/-- `getSegment`: the path between two lengths, behind another one, from a new start on if `begins`. -/
def between (m : Measure) (b : PathBuilder) (start stop : Float32) (begins : Bool) : PathBuilder :=
  let start := if start < 0 then 0 else start
  let stop := if m.length < stop then m.length else stop
  if !(start ≤ stop) || m.marks.isEmpty then b
  else
    let (i, from_) := m.find start
    let (j, to) := m.find stop
    let segment (i : Nat) : Segment := m.segments[i]?.getD (.line ⟨0, 0⟩ ⟨0, 0⟩)
    if !from_.isFinite || !to.isFinite then b
    else
      let b := if !begins then b
        else b.moveTo (match segment i with
          | .line p q => p.mix q from_
          | .quad q => q.eval from_
          | .conic c => c.eval from_
          | .cubic c => c.eval from_)
      if i == j then part b (segment i) from_ to
      else
        let b := part b (segment i) from_ 1
        let b := (List.range (j - i - 1)).foldl (fun b k => part b (segment (i + 1 + k)) 0 1) b
        part b (segment j) 0 to

end Measure

/-! ## Dashes -/

/-- `SkDashImpl`: how long lines and gaps are, one after the other, and where a path begins among them. -/
structure Dashes where
  lengths : List Float32
  /-- How far a path begins behind the first line, from 0 up to all of the lengths. -/
  phase : Float32
  /-- All lengths together. -/
  total : Float32
  /-- The line or gap that a path begins in, and what is left of it. -/
  first : Nat
  rest : Float32
deriving Repr, Inhabited

/-- `SkDashPathEffect::Make`: dashes, if there are some and all lengths are finite and none is below 0. -/
def Dashes.of (lengths : List Float32) (phase : Float32) : Option Dashes :=
  let total := lengths.foldl (· + ·) 0
  if lengths.length < 2 || lengths.length % 2 != 0 || lengths.any (· < 0) || !(0 < total) || !phase.isFinite || !total.isFinite then
    none
  else
    let phase :=
      if phase < 0 then
        let p := -phase
        let p := total - if total < p then fmod p total else p
        if p == total then 0 else p
      else if total ≤ phase then fmod phase total else phase
    let rec find (phase : Float32) (i : Nat) : List Float32 → Nat × Float32
      -- sums that were rounded can leave a phase that is as long as everything
      | [] => (0, lengths.headD 0)
      | l :: ls => if l < phase || (phase == l && l != 0) then find (phase - l) (i + 1) ls else (i, l - phase)
    let (first, rest) := find phase 0 lengths
    some { lengths, phase, total, first, rest }

/-- `outset_for_stroke`: how far from a line the pen is thought to draw. -/
def Pen.margin (pen : Pen) : Float32 :=
  let radius := pen.width / 2
  (if radius == 0 then 1 else radius) * if pen.join == .miter then pen.miterLimit else 1

namespace Dashes

/-- `adjust_zero_length_line`: the end of a line without length, which gets one that is next to nothing, for the ends of the
pen. -/
def nudged (q : FPoint) : FPoint := ⟨q.x + greatest 1.001 q.x * 0.000244140625, q.y⟩

/-- `clip_line`: a horizontal or vertical line that is cut off where nobody sees it, by as many whole dashes as that allows. -/
def clip (d : Dashes) (bounds : FRect) (p q : FPoint) (before : Float32) : Option (FPoint × FPoint) :=
  let v := q - p
  if v.x != 0 && v.y != 0 then none
  else
    let isVertical := v.y != 0
    let (a, b) := if isVertical then (p.y, q.y) else (p.x, q.x)
    let (low, high) := if isVertical then (bounds.top, bounds.bottom) else (bounds.left, bounds.right)
    let isBackward := b < a
    let (a, b) := if isBackward then (b, a) else (a, b)
    if b < low || high < a then none
    else
      let a := if a < low then low - fmod (low - a) d.total - (if isBackward then 0 else before) else a
      let b := if high < b then high + fmod (b - high) d.total + (if isBackward then before else 0) else b
      let (a, b) := if isBackward then (b, a) else (a, b)
      let (p, q) : FPoint × FPoint := if isVertical then (⟨p.x, a⟩, ⟨q.x, b⟩) else (⟨a, p.y⟩, ⟨b, q.y⟩)
      some (p, if a == b then nudged q else q)

/-- The two points of a path that is one line. -/
def line? (p : Path) : Option (FPoint × FPoint) :=
  match p.verbs with
  | [.move p, .line q] => some (p, q)
  | _ => none

/-- `cull_path`: a line or a rectangle without what is too far away to be seen. `seen` is where something can be, with what the
pen adds, if that is known. -/
def cull (d : Dashes) (p : Path) (seen : Option FRect) : Option PathBuilder :=
  let line (a b : FPoint) : PathBuilder := (({} : PathBuilder).moveTo a).lineTo b
  match line? p, seen with
  | some (a, b), some seen => (d.clip seen a b 0).map fun (a, b) => line a b
  | some (a, b), none => if a == b then some (line a (nudged b)) else none
  | none, none => none
  | none, some seen =>
    if p.rect?.isNone then none
    else
      let sides := (p.legs.drop 1).takeWhile fun | .along _ => true | _ => false
      let (b, _) := sides.foldl (init := (({} : PathBuilder), (0 : Float))) fun (b, sum) side => match side with
        | .along (.line p q) =>
          let v := q - p
          let before := narrow (fmodWide sum (widen d.total))
          let b := match d.clip seen p q before with
            | some (p, q) => (if b.verbs.isEmpty || b.last != p then b.moveTo p else b).lineTo q
            | none => b
          (b, sum + widen (v.x + v.y).abs)
        | _ => (b, sum)
      if b.verbs.isEmpty then none else some b

/-- Where a dash is in the lengths: whether the `i`th one is a line. -/
def isLine (i : Nat) : Bool := i % 2 == 0

/-- What `InternalFilter` adds to a rectangle that begins and ends in a dash: a corner that is next to nothing, for the join
there. -/
def corner (d : Dashes) (p : Path) (scale : Float32) (b : PathBuilder) : PathBuilder :=
  if p.rect?.isNone || p.verbs.getLast? != some .close || !isLine d.first then b
  else
    let length := ((p.measures scale).head?.map (·.length)).getD 0
    let rec find (rest : Float32) (i : Nat) : List Float32 → Nat × Float32
      | [] => (i, 0)
      | l :: ls => if l < rest then find (rest - l) (i + 1) ls else (i, rest)
    let (i, rest) := find (fmod (length + d.phase) d.total) 0 d.lengths
    if isLine i != decide (0 < rest) then b
    else match p.points with
      | [] => b
      | start :: points =>
        let other (points : List FPoint) : FPoint := (points.find? (· != start)).getD start
        let away (q : FPoint) : FPoint := start - (start - q) * (0.000244140625 : Float32)
        ((b.moveTo (away (other points.reverse))).lineTo start).lineTo (away (other points))

/-- `SpecialLineRec`: the rectangles that the dashes of a line are, with ends that are cut off. -/
structure Straight where
  start : FPoint
  along : FPoint
  /-- To the side, as far as half of the pen's width. -/
  aside : FPoint
  length : Float32

/-- `SpecialLineRec::init` -/
def straight? (d : Dashes) (p : Path) (pen : Pen) : Option Straight :=
  if pen.width == 0 || pen.cap != .butt then none
  else (line? p).bind fun (a, b) =>
    let v := b - a
    let length := v.length
    let v := v * (1 / length)
    let count := length * .ofNat (d.lengths.length / 2) / d.total
    if (b - a).isZero || !v.isFinite || count.isNaN then none
    else some ⟨a, v, (⟨v.y, -v.x⟩ : FPoint) * (pen.width / 2), length⟩

/-- `SpecialLineRec::addSegment` -/
def Straight.add (s : Straight) (b : PathBuilder) (from_ to : Float32) : PathBuilder :=
  let to := if s.length < to then s.length else to
  let (p, q) := (s.start + s.along * from_, s.start + s.along * to)
  (((b.moveTo (p + s.aside)).lineTo (q + s.aside)).lineTo (q - s.aside)).lineTo (p - s.aside)

/-- The most dashes that a path is given. One that would have more is not dashed at all. -/
def most : Float32 := 1000000

/-- What the dashes leave of a path. -/
structure Dashed where
  path : Path
  /-- Whether that is to be filled and not to be stroked any more. -/
  isFilled : Bool := false
  /-- Whether there are no dashes, for the pen fills or there would be too many, so that all of the path is drawn. -/
  isWhole : Bool := false

/-- The dashes of one part of a path, behind other ones, and whether the last one was a line: from `distance` on, where `step` is
left of the `i`th length. `skips` says that this one is left out. -/
def walk (d : Dashes) (straight : Option Straight) (m : Measure) : (left : Nat) → PathBuilder → (skips added : Bool) → (i : Nat) →
    (distance step : Float) → Option (PathBuilder × Bool)
  | left, b, skips, added, i, distance, step =>
    if !(distance < widen m.length) then some (b, added)
    else match left with
      | 0 => none
      | left + 1 =>
        let draws := isLine i && !skips
        let (from_, to) := (narrow distance, narrow (distance + step))
        let b := if !draws then b else match straight with
          | some s => s.add b from_ to
          | none => m.between b from_ to true
        let i := if i + 1 == d.lengths.length then 0 else i + 1
        walk d straight m left b false draws i (distance + step) (widen (d.lengths[i]?.getD 0))

/-- `SkDashPath::InternalFilter`: the dashes of a path, as a path of its own. `seen` is where something can be seen, in the path's
coordinates. -/
def apply (d : Dashes) (p : Path) (pen : Pen) (scale : Float32) (seen : Option FRect) : Except Gap Dashed :=
  if p.verbs.isEmpty then .ok { path := p }
  else if pen.isFilled then .ok { path := p, isWhole := true }
  else
    let source := (d.cull p (seen.map fun r => r.outset pen.margin pen.margin)).map fun b => (d.corner p scale b).path
    let source := source.getD p
    let straight := d.straight? source pen
    let n := d.lengths.length
    let measures := source.measures scale
    -- how many dashes there are up to the end of each part
    let (_, isWhole) := measures.foldl (init := ((0 : Float32), false)) fun (count, isWhole) m =>
      let count := count + m.length * .ofNat (n / 2) / d.total
      (count, isWhole || most < count)
    -- the pen of a line has been changed to one that fills before its dashes are counted, and a line has no inside
    if isWhole then .ok { path := p, isWhole, isFilled := straight.isSome }
    else
      let add (b : PathBuilder) (m : Measure) : Except Gap PathBuilder :=
        let steps := n * ((ceil2int (m.length / d.total)).toInt.toNat + 3)
        match d.walk straight m steps b m.isClosed false d.first 0 (widen d.rest) with
        | none => .error .tooManySteps
        | some (b, added) =>
          -- a dash at the start of a closed path was left out, for it goes on from the one at the end
          .ok (if m.isClosed && isLine d.first && 0 ≤ d.rest then m.between b 0 d.rest !added else b)
      (measures.foldlM add {}).map fun b => { path := b.path, isFilled := straight.isSome }

/-- `SkDashImpl::onAsPoints`: the dashes of a line that is horizontal or vertical, stays so, and has lines and gaps of one whole
length: they are rectangles. The first list has the ones that are cut off at an end of the line, which are drawn as paths. -/
def boxes? (d : Dashes) (p q : FPoint) (pen : Pen) (clip : IRect) (m : Matrix) : Option (List FRect × List FRect) :=
  let isWhole (x : Float32) : Bool := x.isFinite && Float32.ofInt (floor x) == x
  match d.lengths, m.inverse with
  | [a, b], some back =>
    let v := q - p
    if pen.width ≤ 0 || !isNearZero (a - b) || !isWhole a || !isWhole b || pen.cap != .butt || !m.keepsRectangles ||
      (v.x != 0) == (v.y != 0) then none
    else
      -- `cull_line`: without what nobody sees. The clip is in pixels, and the pen is not.
      let seen := back.mapRect (clip.toFloat.outset pen.margin pen.margin)
      let isFlat := v.x != 0
      let (low, high) := if isFlat then (seen.left, seen.right) else (seen.top, seen.bottom)
      let (start, stop) := if isFlat then (p.x, q.x) else (p.y, q.y)
      let isBackward := stop < start
      let (start, stop) := if isBackward then (stop, start) else (start, stop)
      if stop ≤ low || high ≤ start then none
      else
        let start := if start < low then low - fmod (low - start) d.total else start
        let stop := if high < stop then high + fmod (stop - high) d.total else stop
        let (start, stop) := if isBackward then (stop, start) else (start, stop)
        let (p, q) : FPoint × FPoint := if isFlat then (⟨start, p.y⟩, ⟨stop, q.y⟩) else (⟨p.x, start⟩, ⟨q.x, stop⟩)
        let v := q - p
        let length := v.length
        let along : FPoint := v * (1 / length)
        let isSide (x : Float32) : Bool := isNearZero (1 - x) || isNearZero (-1 - x)
        if v.isZero || !(isSide along.x || isSide along.y) then none
        else
          let half (long : Float32) : FPoint := if isSide along.x then ⟨long / 2, pen.width / 2⟩ else ⟨pen.width / 2, long / 2⟩
          let box (c half : FPoint) : FRect := ⟨c.x - half.x, c.y - half.y, c.x + half.x, c.y + half.y⟩
          let first := least length d.rest
          let isFirst := d.first == 0
          -- what comes after the dash or gap at the start, with the gap behind a dash
          let after :=
            if isFirst then let rest := (if 0 < first then length - first else length) - b; if rest < 0 then 0 else rest
            else if 0 < first then length - first else length
          let count := after / d.total
          if !count.isFinite || most < count then none
          else
            let whole := (floor2int count).toInt.toNat
            let after := after - .ofNat whole * d.total
            let isCut := 0 < after && after < a
            let whole := if 0 < after && !isCut then whole + 1 else whole
            let start : Float32 := if isFirst then (if 0 < first then 0 + first else 0) + b else if 0 < first then 0 + first else 0
            let (centers, stop) :=
              if whole == 0 then ([], start)
              else
                let (centers, x) := (List.range whole).foldl (init := (([] : List FPoint), start + a / 2)) fun (centers, x) _ =>
                  ((p + along * x) :: centers, x + d.total)
                (centers.reverse, x - a / 2)
            let atStart := p + along * (first / 2)
            let hasStart := isFirst && 0 < first
            let rest := length - stop
            let cut := (if hasStart && first < a then [box atStart (half first)] else []) ++
              (if isCut then [box (p + along * (stop + rest / 2)) (half rest)] else [])
            let centers := (if hasStart && a ≤ first then [atStart] else []) ++ centers
            let size := half a
            some (cut,
              if size.x == size.y then
                -- these are drawn as points
                if centers.all FPoint.isFinite then
                  centers.map fun c =>
                    let (x, y) := (c.x - pen.width / 2, c.y - pen.width / 2)
                    ⟨x, y, x + pen.width, y + pen.width⟩
                else []
              else centers.map (box · size))
  | _, _ => none

end Dashes

end Raster.Skia
