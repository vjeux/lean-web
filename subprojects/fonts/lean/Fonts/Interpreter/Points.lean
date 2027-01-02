import Fonts.Interpreter.State

/-!
# Points that instructions measure and move

Distances are measured along the projection vector and points move along the freedom vector (`tt_instructing_glyphs#determining-distances/4,31,38`,
`tt_instructing_glyphs#controlling-movement`), whatever an instruction does with them otherwise.
-/

namespace Fonts.TrueType

/-- What a program does that no interpreter can go on with. -/
def stop {α : Type} (what : String) : Run α := throw (.broken what)

def ofRead {α : Type} : Read α → Run α
  | .ok a => pure a
  | .error fault => throw fault

/-- Work that is done, for every instruction and every point. -/
def pay (cost : Nat) : Run Unit := do
  let m ← get
  if cost > m.work then throw (.limit "work of the instructions of a glyph")
  modify fun m => { m with work := m.work - cost }

/-! ## The stack -/

/-- Whether an engine runs the program. The stack is the same for it, but for its end: it has place for so many numbers, and one that takes more than there are gets 0. -/
def isEngine : Run Bool := return (← read).numbers ≠ .exact

/-- [`tt_instructions#anatomy-of-a-truetype-instruction/30,32`, `tt_instructions#arithmetic-and-math-instructions/3`, `tt_instructions#the-stack/1,8`, `ttch01#the-storage-area/8`,
`ttch01#the-truetype-interpreter/23,29`] -/
def push (x : Int) : Run Unit := do
  if (← isEngine) && (← get).height ≥ (← read).allowed.stack then stop "more on the stack than there is place for"
  let x := wrap x (← read).bits
  modify fun m => { m with stack := x :: m.stack, height := m.height + 1 }

/-- [`tt_instructions#anatomy-of-a-truetype-instruction/29`, `ttch01#the-truetype-interpreter/20,26-28`] -/
def pop : Run Int := do
  match (← get).stack with
  | [] => if ← isEngine then return 0 else stop "an instruction needs more than the stack has"
  | x :: rest =>
    modify fun m => { m with stack := rest, height := m.height - 1 }
    return x

/-- A number that is not below 0. For an engine one below it is a large one, which nothing has. -/
def popNat : Run Nat := do
  let x ← pop
  if x ≥ 0 then return x.toNat
  if ← isEngine then return (UInt64.ofInt x).toNat else stop "a number below 0 for a point, an entry or a count"

/-! ## The grid -/

def graphics : Run Graphics := return (← get).graphics
/-- [`ttch01#the-truetype-interpreter/32`] -/
def setGraphics (f : Graphics → Graphics) : Run Unit := modify fun m => { m with graphics := f m.graphics }

/-- Whether old fonts get what they were made for: ClearType is on, and the font has not said that it knows it (`cleartype#backwards-compatible-cleartype`,
`cleartype#instctrl`).
[`cleartype#backwards-compatible-cleartype/5`, `cleartype#instctrl/10`, `tt_instructions#instruction-execution-control/20,24,25`] -/
def isOldClearType : Run Bool := return (← read).rendering.isClearType && !(← graphics).isNativeClearType

/-- Whether a vector is not straight across the finer grid of ClearType.
[`cleartype#cleartype-asymmetric-super-sampling/11,12`] -/
def isAlongClearType (v : Vector) : Run Bool := do
  let r := (← read).rendering
  return r.isClearType && (if r.isVertical then v.2 ≠ 0 else v.1 ≠ 0)

/-- How many lines of the grid there are in a pixel in the direction of the projection vector: 16 with ClearType, and 1 otherwise
(`cleartype#cleartype-asymmetric-super-sampling`). For an old font there is one in the control value program (`cleartype#round-in-preprogram`).
[`cleartype#cleartype-asymmetric-super-sampling/2-4,9`, `cleartype#round-in-preprogram/2`] -/
def gridLines : Run Nat := do
  if !(← isAlongClearType (← graphics).projection) then return 1
  if (← isOldClearType) && (← read).program = .controlValue then return 1
  return 16

/-- The cut-in for control values and the smallest distance: along the finer grid a sixteenth of the first and half of the second. While the function of diagonal
strokes runs for an old font the cut-in is another one (`cleartype#diagonal-stroke-function`), for which the page has no number (`docs/open-points.md`).
[`cleartype#cleartype-asymmetric-super-sampling/5`, `cleartype#diagonal-stroke-function/2`] -/
def controlValueCutIn : Run Int := do
  if (← get).calls.any (·.known? = some .diagonal) then return 0
  let own := (← graphics).controlValueCutIn
  return if ← isAlongClearType (← graphics).projection then nearest own 16 else own
/-- [`cleartype#cleartype-asymmetric-super-sampling/6`] -/
def minimumDistance : Run Int := do
  let own := (← graphics).minimumDistance
  return if ← isAlongClearType (← graphics).projection then nearest own 2 else own

/-- What the device changes a distance by: black ones get shorter and white ones longer, and grey ones stay
(`tt_instructing_glyphs#determining-distances`). The fourth type, which no font is to use, is grey here (`tt_instructing_glyphs#determining-distances/26`).
[`tt_instructing_glyphs#determining-distances/10,12,16-25`, `tt_instructions#move-direct-relative-point/21-23`, `tt_instructions#move-indirect-relative-point/20,21`,
`tt_instructions#no-rounding-of-value/4,5`, `tt_instructions#round-value/4,5`] -/
def compensation (type_ : Nat) : Run Int := do
  let own := (← read).compensation
  return if type_ = 1 then -own else if type_ = 2 then own else 0

/-- A value with the compensation, and rounded by the state (`tt_instructions#super-round`, `tt_instructions#round-off`). Rounding down goes to whole
pixels for an old font whose vector is that of a line (`cleartype#rdtg`).
[`cleartype#rdtg/2,10`, `tt_instructing_glyphs#controlling-rounding/1-3,8,9`, `tt_instructing_glyphs#moving-points/23`, `tt_instructions#move-direct-relative-point/16-18`] -/
def round (value : Int) (type_ : Nat := 0) (isRounded : Bool := true) : Run Int := do
  let added ← compensation type_
  match (← graphics).rounding?, isRounded with
  | some r, true =>
    let isWhole := r = .downToGrid && (← isOldClearType) && (← get).isLineProjection
    return r.apply added value (← if isWhole then pure 1 else gridLines)
  | _, _ => return if value ≥ 0 then max 0 (value + added) else min 0 (value - added)

/-! ## Scale -/

/-- Pixels for an em along a vector (`tt_instructions#measure-pixels-per-em`).
[`tt_instructions#measure-pixels-per-em/3,4`] -/
def ppemAlong (v : Vector) : Run Rat := do
  let env ← read
  if env.ppemX = env.ppemY ∨ v.2 = 0 then return env.ppemX
  if v.1 = 0 then return env.ppemY
  let square := (v.1 * env.ppemX) ^ 2 + (v.2 * env.ppemY) ^ 2
  return mkRat (Nat.sqrt (square * 0x10000).floor.toNat) (0x4000 * 0x100)

/-- Units of the font in 1/64 of a pixel along the projection vector (`ttch01#converting-funits-to-pixels`). -/
def scaled (units : Int) : Run Int := do
  return nearestOf (units * (← ppemAlong (← graphics).projection) * 64 / (← read).unitsPerEm)

/-- Control values are kept for the larger of the two scales, and read and written for that of the direction. -/
def stretch : Run Rat := do
  let env ← read
  let most := max env.ppemX env.ppemY
  if most = 0 then return 1
  return (← ppemAlong (← graphics).projection) / most

def controlValue (n : Nat) : Run Int := do
  let some x := (← get).controlValues[n]? | stop "a control value that is not there"
  return nearestOf (x * (← stretch))

def setControlValue (n : Nat) (x : Int) : Run Unit := do
  if n ≥ (← get).controlValues.size then stop "a control value that is not there"
  let own := nearestOf (x / (← stretch))
  modify fun m => { m with controlValues := m.controlValues.set! n own }

/-! ## Points -/

/-- [`tt_instructing_glyphs#zones/2,3`] -/
def zone (k : Nat) : Run Zone := do
  match k with
  | 0 => return (← get).twilight
  | 1 => return (← get).glyph
  | _ => stop "a zone that is not there"

def setZone (k : Nat) (z : Zone) : Run Unit := modify fun m => if k = 0 then { m with twilight := z } else { m with glyph := z }

/-- A point of a zone before and after it was moved. -/
def original (k p : Nat) : Run Vector := do
  let some v := (← zone k).original[p]? | stop "a point that is not there"
  return v
def current (k p : Nat) : Run Vector := do
  let some v := (← zone k).current[p]? | stop "a point that is not there"
  return v

def minus (a b : Vector) : Vector := (a.1 - b.1, a.2 - b.2)

/-- The place of a point on the projection vector: in the grid-fitted outline, or in the original one, where the vector of a line of that outline
counts if there is one (`tt_instructions#set-dual-projection_vector-to-line`).
[`tt_instructing_glyphs#determining-distances/5,6,27`] -/
def projected (v : Vector) : Run Int := return along (← graphics).projection v
/-- [`tt_instructions#set-dual-projection_vector-to-line/6,7`] -/
def projectedOriginal (v : Vector) : Run Int := do
  let g ← graphics
  return along (g.dual?.getD g.projection) v

/-- A point put somewhere, touched in the directions of the freedom vector (`tt_instructing_glyphs#interpolating-points`). In text that stands between pixels
nothing moves the point of the advance, the second of the four behind the outline: "any hints on the right side-bearing point are ignored"
(`tt_instructions#get-information`).
[`tt_instructing_glyphs#interpolating-points/4,5`, `tt_instructions#get-information/47`, `tt_instructions#untouch-point/3`, `ttch01#what-are-instructions/6,7`] -/
def put (k p : Nat) (v : Vector) : Run Unit := do
  let z ← zone k
  if p ≥ z.current.size then stop "a point that is not there"
  if k = 1 && p + 3 = z.current.size && (← read).rendering.isSubpixelText then return
  let f := (← graphics).freedom
  setZone k { z with current := z.current.set! p (wrap v.1, wrap v.2), touched := z.touched.modify p fun (x, y) => (x || f.1 ≠ 0, y || f.2 ≠ 0) }

/-- A place moved along the freedom vector so that it goes on by a distance on the projection vector (`tt_instructing_glyphs#determining-distances`). When both
vectors are at a right angle nothing can do that, which the page calls not valid (`tt_instructing_glyphs#moving-points`); it moves by the distance itself then.
[`tt_instructing_glyphs#controlling-movement/1-4`, `tt_instructing_glyphs#moving-points/1,9,10`] -/
def movedBy (own : Vector) (distance : Int) : Run Vector := do
  let g ← graphics
  let (f, v) := (g.freedom, g.projection)
  let dot := f.1 * v.1 + f.2 * v.2
  let part (x : Int) : Int := if dot = 0 then nearest (distance * x) 0x4000 else nearestOf ((distance * x * 0x4000 : Int) / (dot : Rat))
  return (own.1 + part f.1, own.2 + part f.2)

/-- A point moved by a distance on the projection vector.
[`tt_instructing_glyphs#determining-distances/28`, `tt_instructing_glyphs#zones/8`] -/
def move (k p : Nat) (distance : Int) : Run Unit := do
  pay 1
  put k p (← movedBy (← current k p) distance)

/-- Every point of an instruction that is repeated: as many as the loop says, which is 1 again afterwards (`tt_instructions#set-loop-variable`).
[`tt_instructions#set-loop-variable/4-6`] -/
def forLoop (f : Nat → Run Unit) : Run Unit := do
  let n := (← graphics).loop
  setGraphics ({ · with loop := 1 })
  for _ in [0:n] do
    pay 1
    f (← popNat)

/-! ## Untouched points (`tt_instructions#interpolate-untouched-points-through-the-outline`) -/

/-- Where a point goes between two that are touched, each with its place before and after: in the same proportion between them, and with the
nearer one if it was not between them.
[`tt_instructions#interpolate-untouched-points-through-the-outline/3,10`] -/
def between (one other : Int × Int) (x : Int) : Int :=
  let (low, high) := if one.1 ≤ other.1 then (one, other) else (other, one)
  if x ≤ low.1 then x + (low.2 - low.1)
  else if x ≥ high.1 then x + (high.2 - high.1)
  else low.2 + nearest ((x - low.1) * (high.2 - low.2)) (high.1 - low.1).toNat

/-- The places of all points in one direction, where `placed` has one between two others. A contour without a touched point stays, and the last point before the first is the one before it.
[`tt_instructing_glyphs#interpolating-points/3`, `tt_instructions#interpolate-untouched-points-through-the-outline/2`] -/
def interpolate (ends : Array Nat) (after : Array Int) (touched : Array Bool) (placed : (one other p : Nat) → Int) : Array Int := Id.run do
  let mut result := after
  let mut first := 0
  for last in ends do
    let own := (List.range' first (last + 1 - first)).filter (touched[·]!)
    if let (some lowest, some highest) := (own.head?, own.getLast?) then
      let mut passed := highest
      let mut left := own
      for p in [first : last + 1] do
        if left.head? = some p then
          passed := p
          left := left.tail
        else
          let next := left.head?.getD lowest
          result := result.set! p (placed passed next p)
    first := last + 1
  return result

end Fonts.TrueType
