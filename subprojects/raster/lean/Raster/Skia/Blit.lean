import Raster.Skia.Path

/-!
# What the scan converter gives to the device

Skia's scan converter does not make a picture of coverage. It asks the device to draw one piece after the other: a row, a
column, a rectangle, a row with a coverage for each pixel (`SkBlitter`). Pieces can touch one pixel twice, each with its part
of the coverage, and every kind of piece has its own arithmetic. So what comes out is a list of `Blit`s, and the pixels are
what a device makes of it.

Before that, coverage from parts of a row is added up (`src/core/SkScan_AAAPath.cpp`): for small shapes in a mask of the whole
shape, for others row by row. This file has both, and the coverage of one row of a trapezoid.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_AAAPath.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkBlitter.cpp>
-/

namespace Raster.Skia

/-- A rectangle of pixels, from `left` and `top` up to but without `right` and `bottom` (`SkIRect`). -/
structure IRect where
  left : Int
  top : Int
  right : Int
  bottom : Int
deriving DecidableEq, Repr, Inhabited

namespace IRect

def width (r : IRect) : Int := r.right - r.left
def height (r : IRect) : Int := r.bottom - r.top
def isEmpty (r : IRect) : Bool := r.right ≤ r.left || r.bottom ≤ r.top

/-- The pixels that two rectangles share. -/
def inter (r s : IRect) : IRect := ⟨max r.left s.left, max r.top s.top, min r.right s.right, min r.bottom s.bottom⟩

/-- Whether a rectangle has all pixels of another one, and both have some. -/
def contains (r s : IRect) : Bool :=
  !r.isEmpty && !s.isEmpty && r.left ≤ s.left && r.top ≤ s.top && s.right ≤ r.right && s.bottom ≤ r.bottom

/-- The rectangle somewhere else. -/
def translate (r : IRect) (dx dy : Int) : IRect := ⟨r.left + dx, r.top + dy, r.right + dx, r.bottom + dy⟩

/-- The rectangle in floating point. -/
def toFloat (r : IRect) : FRect := ⟨.ofInt r.left, .ofInt r.top, .ofInt r.right, .ofInt r.bottom⟩

end IRect

/-- `SkRect::roundOut`: the pixels that a rectangle touches. -/
def FRect.roundOut (r : FRect) : IRect :=
  ⟨(floor2int r.left).toInt, (floor2int r.top).toInt, (ceil2int r.right).toInt, (ceil2int r.bottom).toInt⟩

/-- What a device is asked to draw. Coverage goes from 0 to 255. -/
inductive Blit where
  /-- `blitH`: `width` pixels that are covered. -/
  | row (x y : Int) (width : Nat)
  /-- `blitAntiH`: a row of pixels, each with its coverage. -/
  | runs (x y : Int) (alphas : ByteArray)
  /-- `blitAntiH2`: two pixels, one after the other. -/
  | two (x y : Int) (left right : UInt8)
  /-- `blitAntiV2`: two pixels, one below the other. -/
  | below (x y : Int) (upper lower : UInt8)
  /-- `blitV`: pixels below each other, with one coverage. -/
  | column (x y : Int) (height : Nat) (alpha : UInt8)
  /-- `blitRect`: a rectangle of pixels that are covered. -/
  | rect (x y : Int) (width height : Nat)
  /-- `blitAntiRect`: a rectangle of `width` covered pixels between a column of its own at the left and one at the right. -/
  | antiRect (x y : Int) (width height : Nat) (left right : UInt8)
  /-- `blitMask`: a rectangle with a coverage for each pixel, row by row, of which the device gets what is in `clip`. -/
  | mask (bounds clip : IRect) (alphas : ByteArray)
deriving DecidableEq

/-- `div255`, `SkMulDiv255Round`: the nearest integer to a number divided by 255, where the number is a product of two bytes. -/
def div255 (n : Nat) : Nat := (n + 128) * 257 / 65536

/-! ## Adding coverage up -/

/-- `add_alpha`: a sum, where 256 counts as 255. -/
def addAlpha (a b : UInt8) : UInt8 :=
  let sum := a.toNat + b.toNat
  (sum - sum / 256).toUInt8

/-- `safely_add_alpha`: a sum, at most 255. -/
def addSafely (a b : UInt8) : UInt8 := (min 255 (a.toNat + b.toNat)).toUInt8

/-- How coverage is added up. -/
inductive Adding where
  /-- `MaskAdditiveBlitter`: for the whole shape. -/
  | mask
  /-- `RunBasedAdditiveBlitter`: row by row. -/
  | rows
  /-- `SafeRLEAdditiveBlitter`: row by row, for shapes whose parts may overlap. -/
  | rowsSafely
deriving DecidableEq, Repr, Inhabited

/-- What was drawn, and coverage that is not drawn yet. -/
structure Painter where
  adding : Adding
  /-- The pixels that the shape can cover. -/
  bounds : IRect
  clip : IRect
  /-- For a mask the coverage of all pixels of the bounds, with one more place before the first and after the last, for the
  arithmetic can go wrong by one pixel; for rows that of the row `y`. -/
  alphas : ByteArray
  y : Int
  blits : Array Blit := #[]
deriving Inhabited

namespace Painter

/-- Nothing drawn yet. `bounds` is where the path is. -/
def new (adding : Adding) (bounds clip : IRect) : Painter :=
  match adding with
  | .mask =>
    { adding, bounds, clip, y := bounds.top - 1, alphas := ⟨.replicate ((bounds.width * bounds.height).toNat + 2) 0⟩ }
  | _ =>
    let bounds := if (bounds.inter clip).isEmpty then ⟨0, 0, 0, 0⟩ else bounds.inter clip
    { adding, bounds, clip, y := bounds.top - 1, alphas := ⟨.replicate bounds.width.toNat 0⟩ }

def isMask (p : Painter) : Bool := p.adding == .mask

/-- Asks the device to draw. -/
def draw (p : Painter) (b : Blit) : Painter := { p with blits := p.blits.push b }

/-- `flush`: draws the row whose coverage was added up. Coverage near 0 and 255 counts as that. -/
def flush (p : Painter) : Painter :=
  if p.isMask || p.y < p.bounds.top then p
  else if p.alphas.data.all (· == 0) then { p with y := p.bounds.top - 1 }
  else
    let snap (a : UInt8) : UInt8 := if 247 < a then 255 else if a < 8 then 0 else a
    { p with
      blits := p.blits.push (.runs p.bounds.left p.y ⟨p.alphas.data.map snap⟩)
      alphas := ⟨.replicate p.alphas.size 0⟩, y := p.bounds.top - 1 }

/-- `flush_if_y_changed`. -/
def leaveRow (p : Painter) (y next : Fixed) : Painter :=
  if floorInt y != floorInt next then p.flush else p

/-- Changes `count` places from `i` on, where they are there. -/
def change (alphas : ByteArray) (i : Int) (f : Nat → UInt8 → UInt8) (count : Nat) : ByteArray :=
  (List.range count).foldl (init := alphas) fun alphas (k : Nat) =>
    let i := (i + k).toNat
    if h : 0 ≤ i + k ∧ i < alphas.size then alphas.set i (f k alphas[i]) else alphas

/-- The place of a pixel in a mask. -/
def place (p : Painter) (x y : Int) : Int := 1 + (y - p.bounds.top) * p.bounds.width + (x - p.bounds.left)

/-- Adds coverage to the pixels from (x, y) on: `blitAntiH` of the blitters that add. -/
def add (p : Painter) (x y : Int) (alpha : Nat → UInt8) (count : Nat) : Painter :=
  match p.adding with
  | .mask => { p with alphas := change p.alphas (p.place x y) (fun k a => addAlpha a (alpha k)) count }
  | adding =>
    let p := if y != p.y then { p.flush with y } else p
    let sum := if adding == .rows then addAlpha else addSafely
    let x := x - p.bounds.left
    -- what is outside of the bounds is left out
    let skipped := (-x).toNat
    { p with alphas := change p.alphas (max x 0) (fun k a => sum a (alpha (k + skipped))) (count - skipped) }

/-- `blitV`, of the device or the mask. -/
def column (p : Painter) (x y : Int) (height : Nat) (alpha : UInt8) : Painter :=
  if p.isMask then
    if alpha == 0 then p
    else
      { p with alphas := (List.range height).foldl (init := p.alphas) fun alphas (k : Nat) =>
          change alphas (p.place x (y + k)) (fun _ _ => alpha) 1 }
  else p.draw (.column x y height alpha)

/-- `blitAntiRect`, of the device or the mask. -/
def antiRect (p : Painter) (x y : Int) (width height : Nat) (left right : UInt8) : Painter :=
  if p.isMask then
    let p := (p.column x y height left).column (x + 1 + width) y height right
    { p with alphas := (List.range height).foldl (init := p.alphas) fun alphas (k : Nat) =>
        change alphas (p.place (x + 1) (y + k)) (fun _ _ => 255) width }
  else p.draw (.antiRect x y width height left right)

/-- The end: draws what was added up. -/
def finish (p : Painter) : Array Blit :=
  if p.isMask then
    p.blits.push (.mask p.bounds (p.bounds.inter p.clip) (p.alphas.extract 1 (p.alphas.size - 1)))
  else p.flush.blits

end Painter

/-! ## The coverage of a trapezoid's row -/

/-- `trapezoid_to_alpha`: the coverage of a trapezoid that is one row high, from the lengths of its two sides. -/
def trapezoidAlpha (a b : Fixed) : UInt8 := (((a + b) / 2) >>> 8).toUInt32.toUInt8

/-- `partial_triangle_to_alpha`: the coverage of a triangle with a right angle, `a` wide and `a * b` high. -/
def triangleAlpha (a b : Fixed) : UInt8 := (((a >>> 11) * (a >>> 11) * (b >>> 11)) >>> 8).toUInt32.toUInt8

/-- `get_partial_alpha` for a part of a row, and `fixed_to_alpha`: the coverage of a pixel that is covered to this part. -/
def partAlpha (height : Fixed) : UInt8 := (roundInt (255 * height)).toUInt32.toUInt8

/-- `get_partial_alpha` for a coverage: this part of it. -/
def scaleAlpha (alpha full : UInt8) : UInt8 := (alpha.toNat * full.toNat / 256).toUInt8

/-- A difference, or 0. -/
def lessAlpha (a b : UInt8) : UInt8 := if b < a then a - b else 0

/-- The last 8 bits. -/
def lowByte (x : Int32) : UInt8 := x.toUInt32.toUInt8

/-- `compute_alpha_above_line`: the coverage above a line that goes down from `l` to `r` in a row of pixels, `slope` high in
each of them. -/
def aboveLine (l r slope : Fixed) (full : UInt8) : Array UInt8 :=
  let n := ceilInt r
  if n ≤ 0 then #[]
  else if n == 1 then #[scaleAlpha (lowByte (((n <<< 17) - l - r) >>> 9)) full]
  else
    let first := one - l
    let last := r - ((n - 1) <<< 16)
    let height := mul first slope
    let middle := (List.range (n.toInt.toNat - 2)).foldl (init := (#[], satAdd height (slope >>> 1)))
      fun (alphas, a) _ => (alphas.push (lowByte (a >>> 8)), satAdd a slope)
    #[lowByte (mul first height >>> 9)] ++ middle.1 ++ #[full - triangleAlpha last slope]

/-- `compute_alpha_below_line`: the coverage below a line that goes up from `r` to `l`. -/
def belowLine (l r slope : Fixed) (full : UInt8) : Array UInt8 :=
  let n := ceilInt r
  if n ≤ 0 then #[]
  else if n == 1 then #[scaleAlpha (trapezoidAlpha l r) full]
  else
    let first := one - l
    let last := r - ((n - 1) <<< 16)
    let height := mul last slope
    let middle := (List.range (n.toInt.toNat - 2)).foldl (init := (#[], satAdd height (slope >>> 1)))
      fun (alphas, a) _ => (alphas.push (lowByte (a >>> 8)), satAdd a slope)
    #[full - triangleAlpha first slope] ++ middle.1.reverse ++ #[lowByte (mul last height >>> 9)]

/-- The coverage of a trapezoid that is one row high, for each pixel from the one of `ul` on: the part of `blit_aaa_trapezoid_row`
that draws nothing. The left side goes from `ul` above to `ll` below or the other way round, the right side from `ur` to `lr`,
and `leftSlope` and `rightSlope` say how high they go in one pixel. What is outside is taken off from both sides. -/
def trapezoidRow (ul ur ll lr leftSlope rightSlope : Fixed) (full : UInt8) : Array UInt8 :=
  let left := floorInt ul
  let count := (ceilInt lr - left).toInt.toNat
  let takeOff (alphas : Array UInt8) (i : Nat) (parts : Array UInt8) : Array UInt8 :=
    parts.foldl (init := (alphas, i)) (fun (alphas, i) a => (alphas.modify i (lessAlpha · a), i + 1)) |>.1
  let alphas := Array.replicate count full
  let alphas := takeOff alphas 0 <|
    if left + 2 == ceilInt ll then
      let first := ofInt left + one - ul
      let second := ll - ul - first
      #[full - triangleAlpha first leftSlope, triangleAlpha second leftSlope]
    else belowLine (ul - ofInt left) (ll - ofInt left) leftSlope full
  let right := floorInt ur
  if right + 2 == ceilInt lr then
    let first := ofInt right + one - ur
    let second := lr - ur - first
    takeOff alphas (count - 2) #[triangleAlpha first rightSlope, full - triangleAlpha second rightSlope]
  else takeOff alphas (right - left).toInt.toNat (aboveLine (ur - ofInt right) (lr - ofInt right) rightSlope full)

namespace Painter

/-- Draws one pixel (`blit_single_alpha`). `full` is what a covered pixel of this part of the row has, and `alone` says that
nothing else touches the pixel, so that it can go to the device at once. -/
def pixel (p : Painter) (x y : Int) (alpha full : UInt8) (alone : Bool) : Painter :=
  if p.isMask then
    let f := if full == 255 && alone then fun _ _ => alpha else fun _ a => addSafely a (scaleAlpha alpha full)
    { p with alphas := change p.alphas (p.place x y) f 1 }
  else if full == 255 && alone then p.column x y 1 alpha
  else p.add x y (fun _ => scaleAlpha alpha full) 1

/-- Adds to the pixels of a mask, at most up to 255. -/
def addToMask (p : Painter) (x y : Int) (alpha : Nat → UInt8) (count : Nat) : Painter :=
  { p with alphas := change p.alphas (p.place x y) (fun k a => addSafely a (alpha k)) count }

/-- `blit_two_alphas`. -/
def pair (p : Painter) (x y : Int) (a b full : UInt8) (alone : Bool) : Painter :=
  if p.isMask then p.addToMask x y (fun k => if k == 0 then a else b) 2
  else if full == 255 && alone then p.draw (.two x y a b)
  else (p.add x y (fun _ => a) 1).add (x + 1) y (fun _ => b) 1

/-- `blit_full_alpha`. -/
def span (p : Painter) (x y : Int) (count : Nat) (full : UInt8) (alone : Bool) : Painter :=
  if p.isMask then p.addToMask x y (fun _ => full) count
  else if full == 255 && alone then p.draw (.row x y count)
  else p.add x y (fun _ => full) count

/-- `blit_aaa_trapezoid_row`. -/
def slants (p : Painter) (y : Int) (ul ur ll lr leftSlope rightSlope : Fixed) (full : UInt8) (alone : Bool) : Painter :=
  let x := (floorInt ul).toInt
  if ceilInt lr - floorInt ul == 1 then p.pixel x y (trapezoidAlpha (ur - ul) (lr - ll)) full alone
  else
    let alphas := trapezoidRow ul ur ll lr leftSlope rightSlope full
    if p.isMask then p.addToMask x y (alphas.getD · 0) alphas.size
    else if full == 255 && alone then p.draw (.runs x y ⟨alphas⟩)
    else p.add x y (alphas.getD · 0) alphas.size

/-- `blit_trapezoid_row`: draws a part of the row `y`, between a left side that goes from `ul` to `ll` and a right side that
goes from `ur` to `lr`. -/
def trapezoid (p : Painter) (y : Int) (ul ur ll lr leftSlope rightSlope : Fixed) (full : UInt8) (alone : Bool) : Painter :=
  if ur < ul then p
  else
    -- sides that cross do so because of the arithmetic, and meet about here
    let (ll, lr) := if lr < ll then
        let middle := (max (min ul ll) (min ur lr) + min (max ul ll) (max ur lr)) / 2
        (middle, middle)
      else (ll, lr)
    if ul == ur && ll == lr then p
    else
      let (ul, ll) := if ll < ul then (ll, ul) else (ul, ll)
      let (ur, lr) := if lr < ur then (lr, ur) else (ur, lr)
      -- between these two everything is covered
      let from_ := ceilFixed ll
      let to := floorFixed ur
      if to < from_ then p.slants y ul ur ll lr leftSlope rightSlope full alone
      else
        let p :=
          if ul < from_ then
            let count := ceilInt (from_ - ul)
            let x := (floorInt ul).toInt
            if count == 1 then p.pixel x y (trapezoidAlpha (from_ - ul) (from_ - ll)) full alone
            else if count == 2 then
              let first := from_ - one - ul
              let second := ll - ul - first
              p.pair x y (triangleAlpha first leftSlope) (full - triangleAlpha second leftSlope) full alone
            else p.slants y ul from_ ll from_ leftSlope maxInt full alone
          else p
        let p := if from_ < to then p.span (floorInt from_).toInt y (floorInt (to - from_)).toInt.toNat full alone else p
        if to < lr then
          let count := ceilInt (lr - to)
          let x := (floorInt to).toInt
          if count == 1 then p.pixel x y (trapezoidAlpha (ur - to) (lr - to)) full alone
          else if count == 2 then
            let first := to + one - ur
            let second := lr - ur - first
            p.pair x y (full - triangleAlpha first rightSlope) (triangleAlpha second rightSlope) full alone
          else p.slants y to ur to lr maxInt rightSlope full alone
        else p

end Painter

/-! ## Clipping what is drawn -/

/-- `SkRectClipBlitter::blitAntiH`. -/
def clipRuns (c : IRect) (x y : Int) (alphas : ByteArray) : List Blit :=
  let (l, r) := (max x c.left, min (x + alphas.size) c.right)
  if y < c.top || c.bottom ≤ y || r ≤ l then [] else [.runs l y (alphas.extract (l - x).toNat (r - x).toNat)]

/-- `SkRectClipBlitter`: the part of a piece that is inside of a rectangle, as the pieces that Skia makes of it. -/
def Blit.clip (c : IRect) : Blit → List Blit
  | .row x y width =>
    let (l, r) := (max x c.left, min (x + width) c.right)
    if y < c.top || c.bottom ≤ y || r ≤ l then [] else [.row l y (r - l).toNat]
  | .runs x y alphas => clipRuns c x y alphas
  | .two x y a b => clipRuns c x y ⟨#[a, b]⟩
  | .below x y a b => clipRuns c x y ⟨#[a]⟩ ++ clipRuns c x (y + 1) ⟨#[b]⟩
  | .column x y height alpha =>
    let (t, b) := (max y c.top, min (y + height) c.bottom)
    if x < c.left || c.right ≤ x || b ≤ t then [] else [.column x t (b - t).toNat alpha]
  | .rect x y width height =>
    let r := (IRect.mk x y (x + width) (y + height)).inter c
    if r.isEmpty then [] else [.rect r.left r.top r.width.toNat r.height.toNat]
  | .antiRect x y width height a b =>
    let r := (IRect.mk x y (x + width + 2) (y + height)).inter c
    if r.isEmpty then []
    else
      let a := if r.left == x then a else 255
      let b := if r.right == x + width + 2 then b else 255
      if a == 255 && b == 255 then [.rect r.left r.top r.width.toNat r.height.toNat]
      else if r.width == 1 then [.column r.left r.top r.height.toNat (if r.left == x then a else b)]
      else [.antiRect r.left r.top (r.width - 2).toNat r.height.toNat a b]
  | .mask bounds clip alphas => let r := clip.inter c; if r.isEmpty then [] else [.mask bounds r alphas]

/-- What is left of all pieces. -/
def clipAll (c : IRect) (blits : Array Blit) : Array Blit := blits.foldl (fun done b => (b.clip c).foldl .push done) #[]

end Raster.Skia
