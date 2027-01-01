import Raster.Skia.Scan
import Raster.Skia.Side

/-!
# Hairlines

A stroke that is not wider than a pixel is not a shape for Skia. It becomes a line of one pixel's width, whose color is thinned
out when it should be less, and is drawn by a walk along it (`src/core/SkScan_Antihair.cpp`, `src/core/SkScan_Hairline.cpp`).
Curves are cut into lines first.

Without antialiasing one pixel in each column of a flat line is drawn, or one in each row of a steep one. With it two are, which
share the coverage.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_Antihair.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_Hairline.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkLineClipper.cpp>
-/

namespace Raster.Skia

/-! ## One line, with antialiasing -/

/-- `SkFDot6Floor` -/
def floorDot6 (x : Dot6) : Int32 := x >>> 6

/-- `SkFDot6Ceil` -/
def ceilDot6 (x : Dot6) : Int32 := (x + 63) >>> 6

/-- `SkScalarToFDot6` -/
def dot6 (x : Float32) : Dot6 := truncate (x * 64)

/-- `call_hline_blitter`: a row with one coverage, a hundred pixels at a time. -/
def evenRow (x y : Int32) (count : Nat) (alpha : UInt8) : List Blit :=
  (List.range ((count + 99) / 100)).map fun (i : Nat) =>
    .runs (x.toInt + 100 * i) y.toInt ⟨.replicate (min 100 (count - 100 * i)) alpha⟩

/-- A line along the longer of its two directions, from pixel to pixel (`do_anti_hairline`). `place` is where it is in the other
direction at the middle of the pixel `start`, and moves by `slope` with each pixel. -/
structure Thin where
  isFlat : Bool
  start : Int32
  stop : Int32
  place : Fixed
  slope : Fixed
  /-- How much of the first and the last pixel it covers, in sixty-fourths. The last one has none when it is the first one. -/
  first : Dot6
  last : Dot6

namespace Thin

/-- `scale_alpha_by_coverage` -/
def part (alpha : UInt8) (coverage : Dot6) : UInt8 := (alpha.toNat * coverage.toInt.toNat / 64).toUInt8

/-- The two pixels that the line goes between at `i`, and the coverage of the second one. The first one has the rest. -/
def pair (place : Fixed) : Int32 × UInt8 :=
  let place := place + 32768
  (floorInt place, (place >>> 8).toUInt32.toUInt8)

/-- `HLine_SkAntiHairBlitter` and `VLine_SkAntiHairBlitter`: `count` pixels of a line that is horizontal or vertical. -/
def straight (t : Thin) (i : Int32) (count : Nat) (coverage : Dot6) : List Blit :=
  let (j, a) := pair t.place
  let along (j : Int32) (alpha : UInt8) : List Blit :=
    if alpha == 0 then []
    else if t.isFlat then evenRow i j count alpha
    else [.column j.toInt i.toInt count alpha]
  along j (part a coverage) ++ along (j - 1) (part (255 - a) coverage)

/-- `Horish_SkAntiHairBlitter` and `Vertish_SkAntiHairBlitter`: one place of any other line. -/
def slanted (t : Thin) (i : Int32) (place : Fixed) (coverage : Dot6) : Blit :=
  let (j, a) := pair place
  let (a, b) := (part (255 - a) coverage, part a coverage)
  if t.isFlat then .below i.toInt (j.toInt - 1) a b else .two (j.toInt - 1) i.toInt a b

/-- The pieces of a line. -/
def draw (t : Thin) : List Blit :=
  let hasLast := 0 < t.last
  let count := (t.stop - t.start - 1 - if hasLast then 1 else 0).toInt.toNat
  if t.slope == 0 then
    t.straight t.start 1 t.first ++ (if count == 0 then [] else t.straight (t.start + 1) count 64) ++
      (if hasLast then t.straight (t.stop - 1) 1 t.last else [])
  else
    let (blits, place) := (List.range count).foldl (init := ([t.slanted t.start t.place t.first], t.place + t.slope))
      fun (blits, place) (k : Nat) => (t.slanted (t.start + 1 + k.toInt32) place 64 :: blits, place + t.slope)
    (if hasLast then t.slanted (t.stop - 1) place t.last :: blits else blits).reverse

/-- What is left of a line in a rectangle, seen along the line, and whether the rectangle has to cut its pieces, too. -/
def clip (t : Thin) (low high left right : Int32) (stopDot6 : Dot6) : Option (Thin × Bool) :=
  if high ≤ t.start || t.stop ≤ low then none
  else
    let t := if low ≤ t.start then t
      else
        let isLast := t.stop - low == 1
        { t with
          place := t.place + t.slope * (low - t.start), start := low
          first := if isLast then ((stopDot6 - 1) &&& 63) + 1 else 64, last := if isLast then 0 else t.last }
    let t := if t.stop ≤ high then t else { t with stop := high, last := 0 }
    if t.start == t.stop then none
    else
      let far := t.place + (t.stop - t.start - 1) * t.slope
      let (least, most) := if 0 ≤ t.slope then (t.place, far) else (far, t.place)
      let (before, after) := (floorInt (least - 32768) - 1, ceilInt (most + 32768) + 1)
      if right ≤ before || after ≤ left then none else some (t, !(left ≤ before && after ≤ right))

end Thin

/-- `do_anti_hairline`: a line of one pixel's width. A long one is drawn in halves, which nine halvings make short enough. -/
def thinLine (clip : Option IRect) : (left : Nat) → (x₀ y₀ x₁ y₁ : Dot6) → List Blit
  | left, x₀, y₀, x₁, y₁ =>
    if [x₀, y₀, x₁, y₁].any (· == minInt) then []
    else if 32704 < abs (x₁ - x₀) || 32704 < abs (y₁ - y₀) then
      match left with
      | 0 => []
      | left + 1 =>
        let (x, y) := ((x₀ >>> 1) + (x₁ >>> 1), (y₀ >>> 1) + (y₁ >>> 1))
        thinLine clip left x₀ y₀ x y ++ thinLine clip left x y x₁ y₁
    else
      let isFlat := abs (y₁ - y₀) < abs (x₁ - x₀)
      -- along the line and across it, forward
      let ((a, p), (b, q)) := if isFlat then ((x₀, y₀), (x₁, y₁)) else ((y₀, x₀), (y₁, x₁))
      let ((a, p), (b, q)) := if b < a then ((b, q), (a, p)) else ((a, p), (b, q))
      if a == b then []
      else
        let slope : Fixed := if p == q then 0 else ((q - p) <<< 16) / (b - a)
        let place := if p == q then ofDot6 p else ofDot6 p + ((slope * (32 - (a &&& 63)) + 32) >>> 6)
        let (start, stop) := (floorDot6 a, ceilDot6 b)
        let isOne := stop - start == 1
        let t : Thin := {
          isFlat, start, stop, place, slope
          first := if isOne then b - a else 64 - (a &&& 63), last := if isOne then 0 else b &&& 63 }
        match clip with
        | none => t.draw
        | some c =>
          let (l, t', r, b') := (c.left.toInt32, c.top.toInt32, c.right.toInt32, c.bottom.toInt32)
          let clipped := if isFlat then t.clip l r t' b' b else t.clip t' b' l r b
          match clipped with
          | none => []
          | some (t, isCut) => if isCut then t.draw.flatMap (Blit.clip c) else t.draw

/-! ## Cutting lines off -/

/-- `SkLineClipper::IntersectLine`: the part of a line in a rectangle, whose edges belong to it for a line that runs along them. -/
def lineInside (clip : FRect) (p q : FPoint) : Option (FPoint × FPoint) :=
  let r := FRect.of p q
  if clip.left ≤ r.left && clip.top ≤ r.top && r.right ≤ clip.right && r.bottom ≤ clip.bottom then some (p, q)
  else
    let isBefore (a b size : Float32) : Bool := a ≤ b && (a < b || 0 < size)
    let (width, height) := (r.right - r.left, r.bottom - r.top)
    if isBefore r.right clip.left width || isBefore clip.right r.left width || isBefore r.bottom clip.top height ||
      isBefore clip.bottom r.top height then none
    else
      let isDown := p.y < q.y
      let above (r : FPoint) : FPoint := if r.y < clip.top then ⟨placeAt p q clip.top, clip.top⟩ else r
      let below (r : FPoint) : FPoint := if clip.bottom < r.y then ⟨placeAt p q clip.bottom, clip.bottom⟩ else r
      let (a, b) := if isDown then (above p, below q) else (below p, above q)
      let isRight := a.x < b.x
      let (first, last) := if isRight then (a, b) else (b, a)
      if (last.x ≤ clip.left || clip.right ≤ first.x) && (a.x != b.x || a.x < clip.left || clip.right < a.x) then none
      else
        let pair (first last : FPoint) : FPoint × FPoint := if isRight then (first, last) else (last, first)
        let height (first last : FPoint) (x : Float32) : Float32 := let (a, b) := pair first last; heightAt a b x
        let first := if first.x < clip.left then ⟨clip.left, height first last clip.left⟩ else first
        let last := if clip.right < last.x then ⟨clip.right, height first last clip.right⟩ else last
        some (pair first last)

/-- The coordinates that have a place in 16 bits before the point. -/
def farthest : FRect := ⟨-32767, -32767, 32767, 32767⟩

/-- Whether two rectangles share a pixel (`SkIRect::Intersects`). -/
def IRect.meets (r s : IRect) : Bool := !(r.inter s).isEmpty

/-- `SkScan::AntiHairLineRgn`: lines from point to point. Without a clip they are inside of the device. -/
def thinLines (clip : Option IRect) (points : List FPoint) : List Blit :=
  (points.zip points.tail).flatMap fun (p, q) =>
    let cut := (lineInside farthest p q).bind fun (p, q) => match clip with
      | none => some (p, q)
      | some c => lineInside (c.toFloat.outset 1 1) p q
    match cut with
    | none => []
    | some (p, q) =>
      let (x₀, y₀, x₁, y₁) := (dot6 p.x, dot6 p.y, dot6 q.x, dot6 q.y)
      let least (a b : Dot6) : Dot6 := if b < a then b else a
      let most (a b : Dot6) : Dot6 := if a < b then b else a
      let around : IRect := ⟨(floorDot6 (least x₀ x₁)).toInt - 1, (floorDot6 (least y₀ y₁)).toInt - 1,
        (ceilDot6 (most x₀ x₁)).toInt + 1, (ceilDot6 (most y₀ y₁)).toInt + 1⟩
      match clip with
      | none => thinLine none 9 x₀ y₀ x₁ y₁
      | some c =>
        if !c.meets around then []
        else thinLine (if c.contains around then none else some (c.inter around)) 9 x₀ y₀ x₁ y₁

/-! ## Without antialiasing -/

/-- `SkScan::HairLineRgn`: lines from point to point, one pixel in each column or each row. -/
def pixelLines (clip : Option IRect) (points : List FPoint) : List Blit :=
  (points.zip points.tail).flatMap fun (p, q) =>
    let cut := (lineInside farthest p q).bind fun (p, q) => match clip with
      | none => some (p, q)
      | some c => lineInside c.toFloat p q
    match cut with
    | none => []
    | some (p, q) =>
      let (x₀, y₀, x₁, y₁) := (dot6 p.x, dot6 p.y, dot6 q.x, dot6 q.y)
      let isFlat := abs (y₁ - y₀) < abs (x₁ - x₀)
      let ((a, p), (b, q)) := if isFlat then ((x₀, y₀), (x₁, y₁)) else ((y₀, x₀), (y₁, x₁))
      let ((a, p), (b, q)) := if b < a then ((b, q), (a, p)) else ((a, p), (b, q))
      let (start, stop) := (roundDot6 a, roundDot6 b)
      -- the pixels to the right and below may be hit, too
      let around : IRect := ⟨min x₀.toInt x₁.toInt, min y₀.toInt y₁.toInt, max x₀.toInt x₁.toInt + 64, max y₀.toInt y₁.toInt + 64⟩
      let whole (c : IRect) : IRect := ⟨c.left * 64, c.top * 64, c.right * 64, c.bottom * 64⟩
      if start == stop || clip.any (fun c => !(whole c).meets around) then []
      else
        let slope := div (q - p) (b - a)
        let place := ofDot6 p + ((slope * ((32 - a) &&& 63)) >>> 6)
        let blits := (List.range (stop - start).toInt.toNat).map fun (k : Nat) =>
          let (i, j) := ((start + k.toInt32).toInt, (floorInt (place + k.toInt32 * slope)).toInt)
          if isFlat then Blit.row i j 1 else .row j i 1
        match clip with
        | some c => if (whole c).contains around then blits else blits.flatMap (Blit.clip c)
        | none => blits

/-! ## Curves as lines -/

/-- Points at equal steps along a curve, between its ends: there are none if one is not finite. -/
def pointsAlong (eval : Float32 → FPoint) (first last : FPoint) (count : Nat) : List FPoint :=
  let step := 1 / Float32.ofNat count
  let (points, _) := (List.range (count - 1)).foldl (init := ([], (0 : Float32))) fun (points, t) _ =>
    (eval (t + step) :: points, t + step)
  if points.all FPoint.isFinite then first :: (points.reverse ++ [last]) else []

/-- `compute_quad_level`: into how many lines a quadratic curve is cut, by how far its control point is from the middle of its
ends. -/
def Quad.lines (q : Quad) : Nat :=
  let far (a b c : Float32) : Nat := (ceil2int ((a + c) / 2 - b).abs).toInt.toNat
  let (x, y) := (far q.p₀.x q.p₁.x q.p₂.x, far q.p₀.y q.p₁.y q.p₂.y)
  let d := if y < x then x + y / 2 else y + x / 2
  let zeros := 32 - (if d == 0 then 0 else d.log2 + 1)
  2 ^ min 5 ((33 - zeros) / 2)

/-- `compute_cubic_segs`: into how many lines a cubic curve is cut, by how far its control points are from where they would be on
a line. -/
def Cubic.lines (c : Cubic) : Nat :=
  let (one, two) : Float32 × Float32 := (1 / 3, 2 / 3)
  let far (a b : FPoint) : Float32 := let v := a - b; greatest v.x.abs v.y.abs
  let far := greatest (far c.p₁ (c.p₃ * one + c.p₀ * two)) (far c.p₂ (c.p₀ * one + c.p₃ * two))
  let rec count : (left : Nat) → (limit : Float32) → Nat
    | 0, _ => 0
    | left + 1, limit => if far < limit then 0 else count left (limit * 4) + 1
  2 ^ count 9 (1 / 8)

/-- `quick_cubic_niceness_check`: whether both control points are beside the line between the ends. -/
def Cubic.isTame (c : Cubic) : Bool :=
  let isAcute (p pivot q : FPoint) : Bool := 0 ≤ (p - pivot).dot (q - pivot)
  isAcute c.p₁ c.p₀ c.p₃ && isAcute c.p₂ c.p₀ c.p₃ && isAcute c.p₁ c.p₃ c.p₀ && isAcute c.p₂ c.p₃ c.p₀

/-- How the hairlines of a path are drawn. -/
structure Hair where
  isAntialiased : Bool
  cap : Cap
  acos : Float32 → Float32
  /-- What cuts them off, if something does. -/
  clip : Option IRect

namespace Hair

def lines (h : Hair) (clip : Option IRect) (points : List FPoint) : List Blit :=
  if h.isAntialiased then thinLines clip points else pixelLines clip points

/-- `hairquad`, `haircubic`: whether a curve with these points is outside of the clip, and else what of the clip matters. -/
def clipFor (h : Hair) (points : List FPoint) : Option (Option IRect) :=
  match h.clip, points with
  | some c, p :: ps =>
    let b := ps.foldl (init := FRect.mk p.x p.y p.x p.y) fun b p =>
      ⟨least b.left p.x, least b.top p.y, greatest b.right p.x, greatest b.bottom p.y⟩
    let (big, small) := (c.toFloat.outset 1 1, c.toFloat.outset (-1) (-1))
    let small := if small.right < small.left || small.bottom < small.top then ⟨0, 0, 0, 0⟩ else small
    if !(big.left < b.right && b.left < big.right && big.top < b.bottom && b.top < big.bottom) then none
    else if b.right ≤ small.right && small.left ≤ b.left && b.bottom ≤ small.bottom && small.top ≤ b.top then some none
    else some h.clip
  | clip, _ => some clip

def quad (h : Hair) (q : Quad) : List Blit :=
  match h.clipFor [q.p₀, q.p₁, q.p₂] with
  | none => []
  | some clip => h.lines clip (pointsAlong q.eval q.p₀ q.p₂ q.lines)

def cubic (h : Hair) (c : Cubic) : List Blit :=
  match h.clipFor [c.p₀, c.p₁, c.p₂, c.p₃] with
  | none => []
  | some clip =>
    let parts := if c.isTame then [c] else c.between ((c.sharpest h.acos).filter fun t => 0 < t && t < 1)
    parts.flatMap fun c => h.lines clip (pointsAlong c.eval c.p₀ c.p₃ c.lines)

/-- `extend_pts` for the first point: a round or square end moves it, and those at the same place, away from the next one. When all
are at one place, only the first one moves, to the side that `sign` says. -/
def longer (h : Hair) (points : List FPoint) (sign : Float32) : List FPoint :=
  let out : Float32 := match h.cap with
    | .square => 0.5
    | _ => 3.14159265 / 8
  match points with
  | [] => []
  | p :: _ =>
    let others := points.tail.dropWhile fun q => (p - q).isZero
    match others with
    | q :: _ =>
      let v := (p - q).withLength 1
      (points.take (points.length - others.length)).map (· + v * out) ++ others
    | [] => ⟨p.x + sign * out, p.y⟩ :: points.tail

/-- The points of a segment with both of its ends as long as the pen makes them. -/
def extend (h : Hair) (points : List FPoint) (isFirst isLast : Bool) : List FPoint :=
  let points := if isFirst then h.longer points 1 else points
  if isLast then (h.longer points.reverse (-1)).reverse else points

/-- `hair_path`: the hairlines of a path, behind what is `done`. `isStart` says that the last step was a `move`, and `isClosed` that
this part of the path will be closed. -/
def path (h : Hair) (done : Array Blit) (first last : FPoint) (isStart isClosed : Bool) : List Verb → Array Blit
  | [] => done
  | v :: vs =>
    let hasCaps := h.cap != .butt
    let endsHere := match vs with
      | [] | .move _ :: _ | .close :: _ => true
      | _ => false
    -- the points of the step with the one that it starts at, which can be moved outward
    let points := last :: v.points
    let isPoint := points.all (· == last)
    let points := if hasCaps && (!isClosed || isPoint) then h.extend points isStart endsHere else points
    let next (blits : List Blit) : Array Blit :=
      let first := if hasCaps && isStart then points.headD first else first
      path h (done ++ blits) first (points.getLast?.getD last) false isClosed vs
    match v, points with
    | .move p, _ =>
      let closes := (vs.dropWhile fun | .move _ | .close => false | _ => true).head? == some .close
      path h done p p true (hasCaps && closes) vs
    | .line _, _ => next (h.lines h.clip points)
    | .quad _ _, [p, q, r] => next (h.quad ⟨p, q, r⟩)
    | .conic _ _ w, [p, q, r] => next ((⟨p, q, r, w⟩ : Conic).quads.flatMap h.quad)
    | .cubic _ _ _, [p, q, r, s] => next (h.cubic ⟨p, q, r, s⟩)
    | .close, _ =>
      let points := if hasCaps && isStart then h.extend [last, first] true endsHere else [last, first]
      path h (done ++ h.lines h.clip points) first first false isClosed vs
    | _, _ => done

end Hair

/-- `SkScan::AntiHairPath`, `SkScan::HairPath` and those for round and square ends: a path drawn with a pen of one pixel's width
in a rectangle of pixels. -/
def Path.hairlines (p : Path) (clip : IRect) (isAntialiased : Bool) (cap : Cap) (acos : Float32 → Float32) : Array Blit :=
  match p.bounds with
  | none => #[]
  | some b =>
    let out := if cap == .butt then 1 else 2
    let b := b.roundOut
    let b : IRect := ⟨b.left - out, b.top - out, b.right + out, b.bottom + out⟩
    if !clip.meets b then #[]
    else
      let h : Hair := { isAntialiased, cap, acos, clip := if clip.contains b then none else some clip }
      h.path #[] ⟨0, 0⟩ ⟨0, 0⟩ false false p.verbs

end Raster.Skia
