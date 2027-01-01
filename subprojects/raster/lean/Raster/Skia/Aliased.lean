import Raster.Skia.Blit
import Raster.Skia.Builder

/-!
# Filling a path without antialiasing

`SkScan::FillPath` (`src/core/SkScan_Path.cpp`) with its edges (`src/core/SkEdge.{h,cpp}`): a pixel is drawn when its middle is
inside of the path. An edge has one place in each row, at the row's middle, and goes from one to the next by adding its slope.

Skia fills this way when it is asked to, for `shape-rendering: crispEdges` or for a mask of one bit, and by itself where a path
reaches beyond 8191 pixels.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkEdge.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkEdge.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkEdgeBuilder.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_Path.cpp>
-/

namespace Raster.Skia

namespace Aliased

/-- What a curve has left to make, by forward differences: `SkQuadraticEdge` and `SkCubicEdge` in one. -/
structure Curve where
  /-- How many of its sides are to come. -/
  left : Nat
  /-- What the second difference is shifted by before it changes the first one. -/
  shift : Int32
  /-- What the first difference is shifted by before it changes the place. -/
  toFixed : Int32
  x : Fixed
  y : Fixed
  dx : Fixed
  dy : Fixed
  ddx : Fixed
  ddy : Fixed
  dddx : Fixed := 0
  dddy : Fixed := 0
  lastX : Fixed
  lastY : Fixed
  /-- A cubic curve that goes up by rounding stays where it is. -/
  isCubic : Bool := false
deriving Inhabited, Repr

/-- One side of a shape (`SkEdge`). -/
structure Edge where
  /-- Where it is in the middle of a row, the first one to begin with. -/
  x : Fixed := 0
  /-- How far it goes to the right in one row. -/
  dx : Fixed := 0
  /-- The first and the last row that it goes through. -/
  first : Int32 := 0
  last : Int32 := 0
  /-- 1 if the path goes down here, −1 if it goes up. -/
  winding : Int32
  /-- What is left of a curve; nothing for a line. -/
  curve : Option Curve := none
deriving Inhabited, Repr

/-- The end of `setLine`, and `updateLine`: the edge along a line that goes down, or nothing if it goes through the middle of no
row. -/
def Edge.along (e : Edge) (x₀ y₀ x₁ y₁ : Dot6) : Option Edge :=
  let (top, bottom) := (roundDot6 y₀, roundDot6 y₁)
  if top == bottom then none
  else
    let slope := divDot6 (x₁ - x₀) (y₁ - y₀)
    some { e with x := ofDot6 (x₀ + mul slope ((top <<< 6) + 32 - y₀)), dx := slope, first := top, last := bottom - 1 }

/-- `nextSegment`: the edge along the next side of its curve that goes through the middle of a row. -/
def Edge.next (e : Edge) : (left : Nat) → Curve → Option Edge
  | 0, _ => none
  | left + 1, c =>
    let (x, y, next) :=
      if left == 0 then (c.lastX, c.lastY, c)
      else (c.x + (c.dx >>> c.toFixed), c.y + (c.dy >>> c.toFixed),
        { c with
          dx := c.dx + (c.ddx >>> c.shift), ddx := c.ddx + c.dddx
          dy := c.dy + (c.ddy >>> c.shift), ddy := c.ddy + c.dddy })
    let y := if c.isCubic && y < c.y then c.y else y
    let next := { next with x, y, left }
    match e.along (toDot6 c.x) (toDot6 c.y) (toDot6 x) (toDot6 y) with
    | some e => some { e with curve := some next }
    | none => e.next left next

/-- The edge after its last row: along the next side of its curve, if there is one. -/
def Edge.goOn (e : Edge) : Option Edge :=
  e.curve.bind fun c => e.next c.left c

/-- A coordinate with 6 bits after the point. -/
def place (v : Float32) : Dot6 := truncate (v * 64)

/-- `setLine`. -/
def Edge.ofLine (p q : FPoint) : Option Edge :=
  let (x₀, y₀, x₁, y₁) := (place p.x, place p.y, place q.x, place q.y)
  if y₁ < y₀ then { winding := -1 : Edge }.along x₁ y₁ x₀ y₀ else { winding := 1 : Edge }.along x₀ y₀ x₁ y₁

/-- `setQuadratic`. -/
def Edge.ofQuad (q : Quad) : Option Edge :=
  let (x₀, y₀, x₁, y₁, x₂, y₂) := (place q.p₀.x, place q.p₀.y, place q.p₁.x, place q.p₁.y, place q.p₂.x, place q.p₂.y)
  let (x₀, y₀, x₂, y₂, (winding : Int32)) := if y₂ < y₀ then (x₂, y₂, x₀, y₀, -1) else (x₀, y₀, x₂, y₂, 1)
  if roundDot6 y₀ == roundDot6 y₂ then none
  else
    let shift := Skia.Edge.halvings ((2 * x₁ - x₀ - x₂) >>> 2) ((2 * y₁ - y₀ - y₂) >>> 2) 0
    let shift := if shift == 0 then 1 else if Skia.Edge.mostHalvings < shift then Skia.Edge.mostHalvings else shift
    -- half of the second and of the first coefficient, so that they fit
    let (ax, bx) := ((x₀ - x₁ - x₁ + x₂) <<< 9, ofDot6 (x₁ - x₀))
    let (ay, b_y) := ((y₀ - y₁ - y₁ + y₂) <<< 9, ofDot6 (y₁ - y₀))
    let left := 1 <<< shift.toInt.toNat
    { winding : Edge }.next left {
      left, shift := 0, toFixed := shift - 1
      x := ofDot6 x₀, y := ofDot6 y₀
      dx := bx + (ax >>> shift), dy := b_y + (ay >>> shift), ddx := ax >>> (shift - 1), ddy := ay >>> (shift - 1)
      lastX := ofDot6 x₂, lastY := ofDot6 y₂ }

/-- `setCubic`. -/
def Edge.ofCubic (c : Cubic) : Option Edge :=
  let (x₀, y₀, x₁, y₁) := (place c.p₀.x, place c.p₀.y, place c.p₁.x, place c.p₁.y)
  let (x₂, y₂, x₃, y₃) := (place c.p₂.x, place c.p₂.y, place c.p₃.x, place c.p₃.y)
  let (x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃, (winding : Int32)) :=
    if y₃ < y₀ then (x₃, y₃, x₂, y₂, x₁, y₁, x₀, y₀, -1) else (x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃, 1)
  if roundDot6 y₀ == roundDot6 y₃ then none
  else
    let shift := Skia.Edge.halvings (Skia.Edge.fromChord x₀ x₁ x₂ x₃) (Skia.Edge.fromChord y₀ y₁ y₂ y₃) 2 + 1
    let shift := if Skia.Edge.mostHalvings < shift then Skia.Edge.mostHalvings else shift
    let (up, down) := if shift + 6 - 10 < 0 then (10 - shift, 0) else ((6 : Int32), shift + 6 - 10)
    let (dx, ddx, dddx) := Skia.Edge.cubicDifferences x₀ x₁ x₂ x₃ shift up
    let (dy, ddy, dddy) := Skia.Edge.cubicDifferences y₀ y₁ y₂ y₃ shift up
    let left := 1 <<< shift.toInt.toNat
    { winding : Edge }.next left {
      left, shift, toFixed := down
      x := ofDot6 x₀, y := ofDot6 y₀, dx, dy, ddx, ddy, dddx, dddy
      lastX := ofDot6 x₃, lastY := ofDot6 y₃, isCubic := true }

/-- `SkBasicEdgeBuilder::combineVertical`. -/
def combineVertical (cull : Bool) (last edge : Edge) : Option (Option Edge) :=
  if edge.dx != 0 || last.curve.isSome || last.dx != 0 || edge.x != last.x then none
  else if edge.winding == last.winding then
    if edge.last + 1 == last.first then some (some { last with first := edge.first })
    else if edge.first == last.last + 1 then some (some { last with last := edge.last })
    else none
  else if !cull then none
  else if edge.first == last.first then
    if edge.last == last.last then some none
    else if edge.last < last.last then some (some { last with first := edge.last + 1 })
    else some (some { last with first := last.last + 1, last := edge.last, winding := edge.winding })
  else if edge.last == last.last then
    if last.first < edge.first then some (some { last with last := edge.first - 1 })
    else some (some { last with first := edge.first, last := last.first - 1, winding := edge.winding })
  else none

/-- Edges for pixels that are in or out. -/
def Edge.maker : Maker Edge :=
  { ofLine := Edge.ofLine, ofQuad := Edge.ofQuad, ofCubic := Edge.ofCubic, combine := combineVertical }

/-- `compare_edges`: whether an edge comes before another one. -/
def Edge.isBefore (a b : Edge) : Bool :=
  if a.first != b.first then a.first < b.first else a.x < b.x

/-! ## Any shape -/

/-- Puts an edge where it belongs among those that are passed, the last one first. -/
def insert (e : Edge) (passed : List Edge) : List Edge :=
  go [] passed
where
  /-- `later` are those to its right that were found so far, the first one first. -/
  go (later : List Edge) : List Edge → List Edge
    | [] => later.reverseAux [e]
    | d :: passed => if e.x < d.x then go (d :: later) passed else later.reverseAux (e :: d :: passed)

/-- One row of `walk_edges`: passes the edges that go through the row `y`, from left to right. Gives them as they are in the next
row, and the pieces that are inside, the last one of both first, and what is left of the edges. `start` is where the piece begins
that is being passed. -/
def pass (rule : FillRule) (y : Int32) : (edges : List Edge) → (passed : List Edge) → (pieces : List (Int32 × Int32)) →
    (winding : Int) → (start : Int32) → List Edge × List (Int32 × Int32) × List Edge
  | [], passed, pieces, winding, start => (passed, if rule.fills winding then (start, maxInt) :: pieces else pieces, [])
  | e :: edges, passed, pieces, winding, start =>
    if y < e.first then (passed, if rule.fills winding then (start, maxInt) :: pieces else pieces, e :: edges)
    else
      let x := roundInt e.x
      let start := if rule.fills winding then start else x
      let winding := winding + e.winding.toInt
      let passed := match if e.last == y then e.goOn else some { e with x := e.x + e.dx } with
        | some e => insert e passed
        | none => passed
      pass rule y edges passed (if rule.fills winding then pieces else (start, x) :: pieces) winding start

/-- `insert_new_edges`: puts the edges that begin in the row `y` between those that go on there. `passed` are the edges to the
left, the last one first, and `later` those to the right that go on. -/
def begin_ (y : Int32) : (edges : List Edge) → (passed later : List Edge) → List Edge
  | [], passed, later => passed.reverse ++ later
  | e :: edges, passed, later =>
    if e.first != y then passed.reverse ++ later ++ e :: edges
    else
      let left := later.takeWhile (·.x < e.x)
      begin_ y edges (e :: (left.reverse ++ passed)) (later.dropWhile (·.x < e.x))

/-- `walk_edges`: what is inside, in so many rows from `y` down. What has no right side ends at `right`. -/
def walk (rule : FillRule) (right : Int) : (rows : Nat) → (done : Array Blit) → (y : Int32) → (edges : List Edge) → Array Blit
  | 0, done, _, _ => done
  | rows + 1, done, y, edges =>
    let (passed, pieces, edges) := pass rule y edges [] [] 0 0
    let done := pieces.reverse.foldl (init := done) fun done (start, stop) =>
      let stop := if stop == maxInt then right else stop.toInt
      if start.toInt < stop then done.push (.row start.toInt y.toInt (stop - start.toInt).toNat) else done
    let isAfter (x : Fixed) : Bool := edges.head?.any fun e => e.first == y + 1 && e.x < x
    let edges := begin_ (y + 1) edges (passed.dropWhile (isAfter ·.x)) (passed.takeWhile (isAfter ·.x)).reverse
    walk rule right rows done (y + 1) edges

/-! ## Convex shapes -/

/-- `update_edge`, and what `walk_simple_edges` does when an edge ends: the edge in the row after `last`, and what is left of the
edges. Nothing when the shape ends. -/
def follow (last stop : Int32) (e : Edge) (edges : List Edge) : Option (Edge × List Edge) :=
  if last != e.last then some (e, edges)
  else match e.goOn, edges with
    | some e, _ => some (e, edges)
    | none, [] => none
    | none, e :: edges => if stop ≤ e.first || e.first != last + 1 then none else some (e, edges)

/-- `walk_simple_edges`: what is between two edges from the row `y` down to `stop`, and then between those to come. Every step
takes a row or more, so there are as many steps as rows. -/
def walkConvex (stop : Int32) : (steps : Nat) → (done : Array Blit) → (y : Int32) → (l r : Edge) → (edges : List Edge) → Array Blit
  | 0, done, _, _, _, _ => done
  | steps + 1, done, y, l, r, edges =>
    let last := min (min l.last r.last) (stop - 1)
    if stop ≤ y || last < y then done
    else
      let count := (last - y).toInt.toNat + 1
      let add (done : Array Blit) (y : Int32) (a b : Int32) (rows : Nat) : Array Blit :=
        let (a, b) := if b < a then (b, a) else (a, b)
        if a < b then
          done.push (if rows == 1 then .row a.toInt y.toInt (b - a).toInt.toNat else .rect a.toInt y.toInt (b - a).toInt.toNat rows)
        else done
      let (done, l, r) :=
        if l.dx == 0 && r.dx == 0 then (add done y (roundInt l.x) (roundInt r.x) count, l, r)
        else (List.range count).foldl (init := (done, l, r)) fun (done, l, r) i =>
          (add done (y + i.toInt32) (roundInt l.x) (roundInt r.x) 1, { l with x := l.x + l.dx }, { r with x := r.x + r.dx })
      match follow last stop l edges with
      | none => done
      | some (l, edges) => match follow last stop r edges with
        | none => done
        | some (r, edges) => walkConvex stop steps done (last + 1) l r edges

end Aliased

/-- `conservative_round_to_int`: a rectangle of pixels that has all those whose middle is inside of a path with these bounds, with
room for what is lost by rounding. -/
def FRect.roundWide (r : FRect) : IRect :=
  -- half a pixel and 3/128 more
  let up (x : Float32) : Int := (floor (x * 128) + 67) / 128
  ⟨-up (-r.left), -up (-r.top), up r.right, up r.bottom⟩

/-- `SkScan::FillPath` in a rectangle of pixels. -/
def Path.fillAliased (p : Path) (clip : IRect) : Array Blit :=
  let limit : Int := 16383
  let clip := clip.inter ⟨-limit, -limit, limit, limit⟩
  let bounds := p.bounds.getD ⟨0, 0, 0, 0⟩
  let large : FRect := ⟨-536870912, -536870912, 536870912, 536870912⟩
  let isHuge := !(large.left ≤ bounds.left && large.top ≤ bounds.top && bounds.right ≤ large.right && bounds.bottom ≤ large.bottom)
  match bounds.inter large with
  | none => #[]
  | some bounds =>
    let rows := bounds.roundWide
    if clip.isEmpty || rows.isEmpty || (clip.inter rows).isEmpty then #[]
    else
      let isInside := !isHuge && clip.contains rows
      let (start, stop) := if isInside then (rows.top, rows.bottom) else (max rows.top clip.top, min rows.bottom clip.bottom)
      let count := (stop - start).toNat
      let edges := Sorting.quick Aliased.Edge.isBefore (p.edges Aliased.Edge.maker (if isInside then none else some clip.toFloat))
      let blits := match p.isConvex, edges.toList with
        | true, l :: r :: edges =>
          let first := max l.first r.first
          if first < start.toInt32 then #[] else Aliased.walkConvex stop.toInt32 count #[] first l r edges
        | _, edges => if edges.isEmpty then #[] else Aliased.walk p.rule clip.right count #[] start.toInt32 edges
      if isHuge || rows.left < clip.left || clip.right < rows.right then clipAll clip blits else blits

end Raster.Skia
