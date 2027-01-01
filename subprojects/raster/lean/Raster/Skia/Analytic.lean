import Raster.Skia.Blit
import Raster.Skia.Builder

/-!
# Walking down the edges of a shape

Skia goes down a shape from height to height (`src/core/SkScan_AAAPath.cpp`): from each one at which a row of pixels, or an
edge, begins or ends to the next, and draws what is between the edges there. Between two such heights the shape is a row of
trapezoids, whose coverage follows from their sides. A convex shape has one edge at the left and one at the right, and a
simpler way.

All heights are quarters of a pixel, so a row of pixels takes four steps at most. A walk says so when it takes more, and draws
nothing then; none ever did.

Converted from Skia at milestone 159, from this file:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_AAAPath.cpp>
-/

namespace Raster.Skia

namespace Edge

/-- How many sides of the edge's curve are to come. -/
def left (e : Edge) : Nat :=
  match e.kind with
  | .line => 0
  | .quadratic q => q.left
  | .cubic c => c.left

/-- Goes along the edge's curve to the side that ends below `y`, or to the last one. With `continuous`, each side begins where
the edge is and not where the curve is. `left` is how many sides are to come. -/
def goOn (y : Fixed) (continuous : Bool) : (left : Nat) → Edge → Edge
  | 0, e => e
  | left + 1, e =>
    if y < e.lowerY then e
    else
      let (e, more) := (if continuous then e.keepContinuous else e).update
      if more then goOn y continuous left e else e

end Edge

/-! ## Convex shapes -/

/-- `is_smooth_enough` for one side: whether the direction changes little from this edge to the next one, or to the next side of
its curve. -/
def Edge.isSmooth (e next : Edge) : Bool :=
  match e.kind with
  | .cubic c =>
    if c.left == 0 then toLine
    else
      (abs c.ddx) >>> c.shift ≤ (abs c.dx) >>> 1 && (abs c.ddy) >>> c.shift ≤ (abs c.dy) >>> 1 &&
        one ≤ (c.dy - (c.ddy >>> c.shift)) >>> c.toFixed
  | .quadratic q =>
    if q.left == 0 then toLine
    else abs q.ddx ≤ (abs q.dx) >>> 1 && abs q.ddy ≤ (abs q.dy) >>> 1 && one ≤ (q.dy - q.ddy) >>> q.shift
  | .line => toLine
where
  toLine : Bool := abs (satSub next.dx e.dx) ≤ one && one ≤ next.lowerY - next.upperY

namespace Convex

/-- `is_smooth_enough` for both sides, where `edges` are to come: whether the walk may go on to the next row of pixels, although
an edge ends before it. -/
def isSmooth (l r : Edge) (edges : List Edge) (stop : Int32) : Bool :=
  let begins (e : Edge) : Bool := e.upperY < ofInt stop
  match edges with
  | [] => false
  | c :: edges =>
    if !begins c then false
    else if l.lowerY + one < r.lowerY then l.isSmooth c
    else if r.lowerY + one < l.lowerY then r.isSmooth c
    else match edges with
      | [] => false
      | d :: _ => begins d && if d.upperX < c.upperX then l.isSmooth d && r.isSmooth c else l.isSmooth c && r.isSmooth d

/-- The edge that goes below `y` on one side: this one, or one of those to come, which are gone then. Nothing if the next one
begins below the area. -/
def follow (y : Fixed) (stop : Int32) (e : Edge) : (edges : List Edge) → Option (Edge × List Edge)
  | [] =>
    let e := e.goOn y false e.left
    if y < e.lowerY then some (e, []) else none
  | next :: edges =>
    let e := e.goOn y false e.left
    if y < e.lowerY then some (e, next :: edges)
    else if stop ≤ floorInt next.upperY then none
    else follow y stop next edges

/-- What is between two vertical edges, from `y` to `to`. -/
def rectangle (p : Painter) (y to left right : Fixed) : Painter :=
  let fullLeft := ceilInt left
  let fullRight := floorInt right
  let fullTop := ceilInt y
  let fullBottom := floorInt to
  let partLeft := ofInt fullLeft - left
  let partRight := right - ofInt fullRight
  let partTop := ofInt fullTop - y
  let partBottom := to - ofInt fullBottom
  -- the whole may be inside of one row
  let (partTop, partBottom) := if fullBottom < fullTop then (partTop - (one - partBottom), 0) else (partTop, partBottom)
  let x := fullLeft.toInt
  let rows := (fullBottom - fullTop).toInt.toNat
  if fullLeft ≤ fullRight then
    let width := (fullRight - fullLeft).toInt.toNat
    let row (p : Painter) (y : Int) (part : Fixed) : Painter :=
      let p := if 0 < partLeft then p.add (x - 1) y (fun _ => partAlpha (mul part partLeft)) 1 else p
      let p := p.add x y (fun _ => partAlpha part) width
      if 0 < partRight then p.add fullRight.toInt y (fun _ => partAlpha (mul part partRight)) 1 else p
    let p := if 0 < partTop then (row p (fullTop.toInt - 1) partTop).leaveRow y (y + partTop) else p
    let p := if fullTop < fullBottom && (fullLeft < fullRight || 0 < partAlpha partLeft || 0 < partAlpha partRight) then
        p.antiRect (x - 1) fullTop.toInt width rows (partAlpha partLeft) (partAlpha partRight)
      else p
    if 0 < partBottom then row p fullBottom.toInt partBottom else p
  else
    -- both are in one column of pixels
    let width := right - left
    if 0 < width then
      let p := if 0 < partTop then
          (p.add (x - 1) (fullTop.toInt - 1) (fun _ => partAlpha (mul partTop width)) 1).leaveRow y (y + partTop)
        else p
      let p := if fullTop < fullBottom then p.column (x - 1) fullTop.toInt rows (partAlpha width) else p
      if 0 < partBottom then p.add (x - 1) fullBottom.toInt (fun _ => partAlpha (mul partBottom width)) 1 else p
    else p

/-- Half of a sixteenth, which rounds to the nearest sixteenth when it is added first. -/
def snapHalf : Fixed := 2048

/-- The sixteenths of a number. -/
def snap (x : Fixed) : Fixed := x &&& -4096

/-- What is between two edges, from `y` to `to`, a row of pixels at a time, with sides that go through sixteenths of a pixel.
Gives where the sides are then. `x` and `x'` are where they are at `y`, with half of a sixteenth added, and `low` and `high`
where they can be. `rows` is how many rows are touched. -/
def slopes (l r : Edge) (low high to : Fixed) :
    (rows : Nat) → (p : Painter) → (y x x' : Fixed) → Painter × Fixed × Fixed
  | 0, p, _, x, x' => (p, x, x')
  | rows + 1, p, y, x, x' =>
    let next := if rows == 0 then to else ceilFixed (y + 1)
    let step := next - y
    let below (x dx : Fixed) : Fixed := clampTo (satAdd x (mul dx step)) low high
    let (z, z') := (below x l.dx, below x' r.dx)
    let p := p.trapezoid (floorInt y).toInt (snap x) (snap x') (snap z) (snap z') l.dy r.dy (partAlpha step) true
    slopes l r low high to rows (p.leaveRow y next) next z z'

/-- `aaa_walk_convex_edges`: draws a convex shape from `y` down to the row `stop`, between the edges `l` and `r`, which are the
first ones, and then between those to come. `low` and `high` are the left and right end of the area. Nothing if that takes
more than `steps`. -/
def walk (low high : Fixed) (stop : Int32) :
    (steps : Nat) → (p : Painter) → (y : Fixed) → (l r : Edge) → (edges : List Edge) → Option Painter
  | 0, _, _, _, _, _ => none
  | steps + 1, p, y, l, r, edges =>
    if l.lowerY ≤ y || r.lowerY ≤ y then
      match follow y stop l edges with
      | none => some p
      | some (l, edges) => match follow y stop r edges with
        | none => some p
        | some (r, edges) =>
          let next := max y (max l.upperY r.upperY)
          walk low high stop steps (p.leaveRow y next) next l r edges
    else if stop ≤ floorInt y then some p
    else
      let (l, r) := (l.goTo y, r.goTo y)
      let (l, r) := if r.x < l.x || (l.x == r.x && r.dx < l.dx) then (r, l) else (l, r)
      let to := min l.lowerY r.lowerY
      let to := min (if isSmooth l r edges stop then ceilFixed to else to) (ofInt stop)
      let (x, x') := (clampTo l.x low high, clampTo r.x low high)
      let (p, x, x') :=
        if l.dx == 0 && r.dx == 0 then (rectangle p y to x x', x, x')
        else
          let (p, x, x') := slopes l r (low + snapHalf) (high + snapHalf) to (ceilInt to - floorInt y).toInt.toNat p y
            (x + snapHalf) (x' + snapHalf)
          (p, x - snapHalf, x' - snapHalf)
      walk low high stop steps p to { l with x, y := to } { r with x := x', y := to } edges

end Convex

/-! ## Any shape

The edges are in a list: those that are at the height of the walk, from left to right, and then those that begin further below.
A walk passes the first ones in every step and puts them in order again. -/

namespace General

/-- What does not change while a walk goes down. -/
structure Area where
  rule : FillRule
  /-- The left and the right end. -/
  low : Fixed
  high : Fixed
  /-- The row to stop at. -/
  stop : Int32
  /-- Every piece goes through the rows that are added up, because the device needs them in order (`forceRLE`). -/
  inRows : Bool := false
  /-- There are so many points that edges are not checked for where they cross. -/
  ignoreCrossings : Bool := false

/-- `update_next_next_y`: the next height at which something happens, when something does at `y`. -/
def note (event y now : Fixed) : Fixed := if now < y && y < event then y else event

/-- `check_intersection`: the same, when the edge `d` is before `e`. When they cross within a row, the next step is a quarter. -/
def noteCrossing (event : Fixed) (d e : Option Edge) (now : Fixed) : Fixed :=
  match d, e with
  | some d, some e => if e.x + e.dx < d.x + d.dx then now + 16384 else event
  | _, _ => event

/-- `edges_too_close`: whether two edges may touch one pixel in this step. -/
def tooClose (x : Fixed) (e : Edge) (to : Fixed) : Bool := e.upperY < to && e.x - abs e.dx ≤ x + one

/-- Puts an edge where it belongs among those that are passed, the last one first. Says how many are to its right. -/
def insert (e : Edge) (passed : List Edge) : List Edge × Nat :=
  go [] 0 passed
where
  /-- `later` are those to its right that were found so far, the first one first. -/
  go (later : List Edge) (right : Nat) : List Edge → List Edge × Nat
    | [] => (later.reverseAux [e], right)
    | d :: passed => if e.x < d.x then go (d :: later) (right + 1) passed else (later.reverseAux (e :: d :: passed), right)

/-- Where a step is, from the left to the right. -/
structure Step where
  painter : Painter
  /-- The edges that are passed, at the end of the step, the last one first. -/
  passed : List Edge := []
  /-- The next height at which something happens. -/
  event : Fixed := maxInt
  winding : Int := 0
  /-- The first pixel after what was drawn last. -/
  drawn : Int32
  /-- The edge at the left of what is being passed, at the end of the step, if it is inside. -/
  side : Option Edge := none
  /-- Where that edge was at the beginning of the step. -/
  start : Fixed
  /-- How many passed edges are to the right of it; or, when it ended, where the edge before it was: `leftE->fPrev->fX`, which
  Skia still reads after it has taken `leftE` out of its list. -/
  place : Nat ⊕ Fixed := .inl 0
deriving Inhabited

/-- Passes the edges at `y`, takes them down to `to`, which is a row, a half or a quarter further (`shift`), and draws what is
between them. Gives what is left of the edges, which begins further below. -/
def pass (a : Area) (y to : Fixed) (shift : Int32) : (edges : List Edge) → Step → Step × List Edge
  | [], s => (s, [])
  | e :: edges, s =>
    if y < e.upperY then (s, e :: edges)
    else
      let full := partAlpha (to - y)
      let winding := s.winding + e.winding.toInt
      let inside := a.rule.fills winding
      let below := e.goDown to shift
      let next := below.goOn to true below.left
      let s := match s.side with
        | some l =>
          if inside then s
          else
            let right := min a.high e.x
            let touches := s.drawn > floorInt s.start || s.drawn > floorInt l.x || match edges with
              | [] => false
              | f :: _ => tooClose below.x f to
            let painter := s.painter.trapezoid (floorInt y).toInt s.start right (max a.low l.x) (min a.high below.x)
              l.dy below.dy full (!(a.inRows || (full == 255 && touches)))
            { s with painter, drawn := ceilInt (max right below.x), side := none }
        | none => s
      let begins := inside && s.side.isNone
      -- the slope is that of the side which the step begins with
      let s := if begins then { s with side := some { next with dy := e.dy }, start := max e.x a.low } else s
      let s :=
        if next.lowerY ≤ to then
          { s with winding, place := if begins then .inr ((s.passed.head?.map (·.x)).getD a.low) else s.place }
        else
          let (passed, right) := insert next s.passed
          let event := note s.event next.lowerY to
          let event := if a.ignoreCrossings then event else noteCrossing event passed[right + 1]? (some next) to
          let place := if begins then .inl right else match s.place with
            | .inl n => if right ≤ n then .inl (n + 1) else .inl n
            | .inr x => .inr x
          { s with winding, passed, event, place }
      pass a y to shift edges s

/-- `insert_new_edges`: puts the edges that begin at the height `y` between those that go on there, and says when something
happens next. `passed` are the edges to the left, the last one first, and `later` those to the right that go on. `isMoved`
says that some of them had to be passed back, so that an edge can also cross the one after it. -/
def begin_ (y : Fixed) (isMoved : Bool) : (edges : List Edge) → (passed later : List Edge) → (event : Fixed) → List Edge × Fixed
  | [], passed, later, event => (passed.reverse ++ later, event)
  | e :: edges, passed, later, event =>
    if y < e.upperY then (passed.reverse ++ later ++ e :: edges, note event e.upperY y)
    else
      let left := later.takeWhile (·.x < e.x)
      let later := later.dropWhile (·.x < e.x)
      let passed := left.reverse ++ passed
      let event := noteCrossing event passed.head? (some e) y
      let event := if isMoved then noteCrossing event (some e) (later.head?.or edges.head?) y else event
      begin_ y isMoved edges (e :: passed) later (note event e.lowerY y)

/-- `aaa_walk_edges`: draws a shape from the height `y` down. `event` is the next height at which something happens. Nothing if
that takes more than `steps`. -/
def walk (a : Area) : (steps : Nat) → (p : Painter) → (y event : Fixed) → (edges : List Edge) → Option Painter
  | 0, _, _, _, _ => none
  | steps + 1, p, y, event, edges =>
    let to := min event (ceilFixed (y + 1))
    -- a whole row, a half or a quarter
    let (to, shift) := if (to - y) &&& 16384 != 0 then (y + 16384, 2) else if (to - y) &&& 32768 != 0 then (to, 1)
      else (to, (0 : Int32))
    let (s, edges) := pass a y to shift edges { painter := p, drawn := floorInt a.low, start := a.low }
    let p := match s.side with
      | none => s.painter
      | some l =>
        -- the right side was left out, because it is to the right of the area
        let full := partAlpha (to - y)
        let before := match s.place with
          | .inl n => (s.passed[n + 1]?.map (·.x)).getD a.low
          | .inr x => x
        s.painter.trapezoid (floorInt y).toInt s.start a.high (max a.low l.x) a.high l.dy 0 full
          (!(a.inRows || (full == 255 && tooClose before l to)))
    let p := if a.inRows then p.leaveRow y to else p
    if ofInt a.stop ≤ to then some p
    else
      -- where the first edge that may begin here belongs
      let isAfter (x : Fixed) : Bool := edges.head?.any (·.x < x)
      let later := (s.passed.takeWhile (isAfter ·.x)).reverse
      let isMoved := isAfter ((s.passed.head?.map (·.x)).getD a.low)
      let (edges, event) := begin_ to isMoved edges (s.passed.dropWhile (isAfter ·.x)) later s.event
      walk a steps p to event edges

end General

end Raster.Skia
