import Fonts.Interpreter.Engine.Numbers
import Fonts.Interpreter.Points

/-!
# How engines measure and move points

The same as `Interpreter.Points` with the numbers of engines, and with what they do for old fonts: a font that does not say that it knows ClearType was made for pixels in black and white, and engines keep it
from moving anything across then, and from moving anything up once both interpolations have run (`frozen`).
-/

namespace Fonts.TrueType.Engine

def numbers : Run Fonts.Rounding := return (← read).numbers
def isFreeType : Run Bool := return (← read).numbers = .freeType

/-- What FreeType goes on behind, and skrifa does not: something is not there that the program names. -/
def lacks : Run Unit := do
  if !(← isFreeType) then stop "something that is not there"

/-- The number of a point. In FreeType it has 16 bits, and 32 for a few instructions. -/
def popPoint (bits : Nat := 16) : Run Nat := do
  let x ← pop
  return (x % 2 ^ (if ← isFreeType then bits else 64)).toNat

/-- The points of an instruction that is repeated: as many as the loop says, which is 1 behind it. FreeType takes none when the stack has fewer. -/
def popPoints (bits : Nat := 16) : Run (Array Nat) := do
  let count := (← graphics).loop
  setGraphics ({ · with loop := 1 })
  if (← isFreeType) && (← get).height < count then return #[]
  let mut all := #[]
  for _ in [0:count] do all := all.push (← popPoint bits)
  return all

/-! ## Old fonts -/

/-- Whether nothing goes across, and whether nothing goes up either. -/
def frozen : Run (Bool × Bool) := do
  let m ← get
  return (m.kept.isBackward, m.kept.isBackward && m.interpolated = (true, true))

/-- Whether exceptions and `SHPIX` move a point of an old font: before both interpolations, one that was touched up or down, and any of a glyph that is made of others for a freedom vector that goes up. -/
def isDeltaKept (k p : Nat) : Run Bool := do
  if (← frozen).2 then return false
  return (← read).program = .glyph true && (← graphics).freedom.2 ≠ 0 || (← zone k).touched[p]?.any (·.2)

/-- Whether FreeType measures straight across in a font that knows ClearType. It does not round there, and has a sixteenth of the cut-in and half of the smallest distance. -/
def isNativeAcross : Run Bool := do
  let (env, g) := (← read, ← graphics)
  let isGlyph := env.program matches .glyph _
  return env.numbers = .freeType && isGlyph && env.rendering.isClearType && !(← get).kept.isBackward && g.projection.2 = 0 && g.freedom.2 = 0

/-! ## Distances -/

/-- A value rounded by the state, and one that is a distance to move by, which FreeType can have as it is (`isNativeAcross`). -/
def round (value : Int) : Run Int := do
  let (g, r) := (← graphics, ← numbers)
  return (g.rounding?.map (rounded r · value)).getD value
def roundDistance (value : Int) (isRounded : Bool := true) : Run Int := do
  if isRounded && !(← isNativeAcross) then round value else return value

def controlValueCutIn : Run Int := do
  let own := (← graphics).controlValueCutIn
  return if ← isNativeAcross then own / 16 else own

/-- Not less than the smallest distance, in the direction of the original one. -/
def atLeast (original distance : Int) : Run Int := do
  let own := (← graphics).minimumDistance
  let least := if ← isNativeAcross then own / 2 else own
  return if original ≥ 0 then max least distance else min (-least) distance

/-- Units of the font in 1/64 of a pixel: with the larger of the two scales, whatever the vector is. -/
def scaled (units : Int) : Run Int := return times (← numbers) units (largest (← read))

/-- The value for one width, if a distance is near to it, which has its place then. It has a sign, and a distance on the other side of 0 is not near to it. -/
def singleWidth? (distance : Int) : Run (Option Int) := do
  let g ← graphics
  let own ← scaled g.singleWidthValue
  return if (distance - own).natAbs < g.singleWidthCutIn then some (if distance < 0 then -own else own) else none

/-- Pixels for an em along the projection vector. -/
def measuredPpem : Run Int := do
  let (env, g) := (← read, ← graphics)
  return if isSquare env then mostPixels env else times env.numbers (mostPixels env) (part env g.projection)

/-- A control value along the projection vector, and a value along it as it is kept, for the larger of the two scales. -/
def controlValue? (n : Nat) : Run (Option Int) := do
  let (env, m) := (← read, ← get)
  return m.controlValues[n]?.map fun own => if isSquare env then own else times env.numbers own (part env m.graphics.projection)
def keptValue (x : Int) : Run Int := do
  let (env, g) := (← read, ← graphics)
  return if isSquare env then x else over env.numbers x (part env g.projection)
def changeControlValue (n : Nat) (f : Int → Int) : Run Unit := do
  let r ← numbers
  modify fun m => { m with controlValues := m.controlValues.modify n (cut r ∘ f) }

/-! ## Points -/

def hasPoint (k p : Nat) : Run Bool := return p < (← zone k).current.size

/-- The place of a point on the projection vector, and in the original outline on the vector of a line there, if there is one. -/
def projected (v : Vector) : Run Int := return along (← numbers) (← graphics).projection v
def projectedOriginal (v : Vector) : Run Int := do
  let g ← graphics
  return along (← numbers) (g.dual?.getD g.projection) v

/-- How far a point is from another one. -/
def distance (k p k₀ p₀ : Nat) : Run Int := do projected (minus (← numbers) (← current k p) (← current k₀ p₀))

/-- The same in the original outline. Two points of a glyph are measured in units of the font, and what comes of it is scaled, or both parts of it if the scales are two; the units of a glyph that is made of others
are those of the grid, with a scale of 1. With `isShare`, for a distance that is only compared with another one, one scale is left away. -/
def originalDistance (k p k₀ p₀ : Nat) (isShare : Bool := false) : Run Int := do
  let env ← read
  let r := env.numbers
  if k = 0 ∨ k₀ = 0 then return ← projectedOriginal (minus r (← original k p) (← original k₀ p₀))
  let units := (← zone 1).units
  let way := minus r (units[p]?.getD (0, 0)) (units[p₀]?.getD (0, 0))
  let (x, y) := if env.program = .glyph true then (0x10000, 0x10000) else scales env
  if x ≠ y then return ← projectedOriginal (times r way.1 x, times r way.2 y)
  let own ← projectedOriginal way
  return if isShare then own else times r own x

def put (k p : Nat) (v : Vector) (touches : Bool × Bool) : Run Unit := do
  let (r, z) := (← numbers, ← zone k)
  let (x, y) := z.touched[p]?.getD (false, false)
  setZone k { z with current := z.current.set! p (cut r v.1, cut r v.2), touched := z.touched.set! p (x || touches.1, y || touches.2) }

/-- A point of the twilight zone put where it begins, in both outlines. -/
def begin_ (p : Nat) (v : Vector) : Run Unit := do
  let r ← numbers
  let v := (cut r v.1, cut r v.2)
  modify fun m => { m with twilight := { m.twilight with original := m.twilight.original.set! p v, current := m.twilight.current.set! p v } }

/-- A place moved by a distance on the projection vector. -/
def movedBy (own : Vector) (distance : Int) : Run Vector := do
  let (r, g) := (← numbers, ← graphics)
  match axis? r g.freedom g.projection with
  | some true => return (own.1 + distance, own.2)
  | some false => return (own.1, own.2 + distance)
  | none =>
    let (x, y) := way r g.freedom g.projection distance
    return (own.1 + x, own.2 + y)

/-- A point moved by a distance on the projection vector. What is frozen goes all the same where the distance is measured straight across and the point does not go that way alone. In FreeType a direction in which
nothing would go is not touched. -/
def move (k p : Nat) (distance : Int) : Run Unit := do
  let (r, g, own) := (← numbers, ← graphics, ← current k p)
  let (x, y) ← movedBy own distance
  let (isAcross, isUp) ← frozen
  let axis? := axis? r g.freedom g.projection
  let isFree := axis?.isNone && g.projection.2 = 0
  let touches := match axis?, r with
    | some isX, _ => (isX, !isX)
    | none, .freeType => let (x, y) := way r g.freedom g.projection 0x10000; (x ≠ 0, y ≠ 0)
    | none, _ => (g.freedom.1 ≠ 0, g.freedom.2 ≠ 0)
  put k p (if isAcross && !isFree then own.1 else x, if isUp && !isFree then own.2 else y) touches

/-- A point moved by so much across and up, in the directions that the freedom vector has. -/
def shift (k p : Nat) (by_ : Vector) (isTouched : Bool := true) : Run Unit := do
  let (f, own) := ((← graphics).freedom, ← current k p)
  let (isAcross, isUp) ← frozen
  let (isX, isY) : Bool × Bool := (f.1 ≠ 0, f.2 ≠ 0)
  put k p (if isX && !isAcross then own.1 + by_.1 else own.1, if isY && !isUp then own.2 + by_.2 else own.2) (isTouched && isX, isTouched && isY)

/-- The point whose move others repeat, if it is there, and how far they go: `rp1` in the zone of `zp0` with the flag, and `rp2` in that of `zp1` without it. -/
def shiftOf? (flag : Nat) : Run (Option (Nat × Nat × Vector)) := do
  let (r, g) := (← numbers, ← graphics)
  let (k, p) := if flag = 1 then (g.zp0, g.rp1) else (g.zp1, g.rp2)
  if !(← hasPoint k p) then return none
  return some (k, p, way r g.freedom g.projection (← projected (minus r (← current k p) (← original k p))))

/-- What the byte of an exception says for the size, as for the pages. -/
def exception? (range : Nat) (argument : Int) : Run (Option Int) := do
  let (g, n) := (← graphics, (argument % 0x100).toNat)
  if (← measuredPpem) ≠ g.deltaBase + 16 * range + n / 0x10 then return none
  let steps : Int := (n % 0x10 : Nat) - 8
  return some ((if steps ≥ 0 then steps + 1 else steps) * 2 ^ (6 - g.deltaShift))

/-- The pairs of an instruction for exceptions: each a point or an entry, and under it the byte. There are at most as many as the stack has, and for a number below 0 that is how many there are in FreeType, and none
in skrifa. -/
def forExceptions (range : Nat) (isOfPoints : Bool) (f : Nat → Int → Run Unit) : Run Unit := do
  let (n, isFreeType) := (← pop, ← isFreeType)
  let most := (← get).height / 2
  let count := if n ≥ 0 then min n.toNat most else if isFreeType then most else 0
  for _ in [0:count] do
    let place ← if isOfPoints then popPoint else popNat
    let argument ← pop
    if let some distance := ← exception? range argument then f place distance

end Fonts.TrueType.Engine
