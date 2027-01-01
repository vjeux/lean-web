import Fonts.Cordic
import Fonts.Interpreter.State

/-!
# The numbers of engines

The pages say what an instruction does with its numbers, and not how many bits a rasterizer keeps between two of them. FreeType and skrifa keep few: a scale and the way that a point goes have 16 bits behind
the point, vectors are made as long as 1 without a root, and what is measured in the original outline is measured in whole units of the font and scaled behind that. A number has 64 bits in FreeType and 32 in
skrifa, and only these are left of a larger one. `r` says whose numbers they are.
-/

namespace Fonts.TrueType.Engine

/-- What an engine has room for. -/
def cut (r : Fonts.Rounding) (x : Int) : Int := wrap x (if r = .freeType then 64 else 32)

/-- A product with a number that has `1 / one` as its steps, rounded. The product itself has 64 bits. -/
def times (r : Fonts.Rounding) (x factor : Int) (one : Nat := 0x10000) : Int := cut r (nearest (wrap (x * factor) 64) one)

/-- `x * a / b`, rounded or, without `isRounded`, cut, and the largest number of 32 bits for a division by 0. The product has 64 bits without a sign. -/
def share (r : Fonts.Rounding) (x a b : Int) (isRounded : Bool := true) : Int :=
  let half := if isRounded then b.natAbs / 2 else 0
  let n : Int := if b = 0 then 0x7FFFFFFF else ((x.natAbs * a.natAbs + half) % 2 ^ 64 / b.natAbs : Nat)
  cut r (if (x < 0) ^^ (a < 0) ^^ (b < 0) then -n else n)

/-- A quotient with 16 bits behind the point. -/
def over (r : Fonts.Rounding) (a b : Int) : Int := share r a 0x10000 b

/-- How many 64ths of a pixel a unit of the font has, with 16 bits behind the point. -/
def scale (ppem : Rat) (unitsPerEm : Nat) : Int := nearestOf (ppem * 64 * 0x10000 / unitsPerEm)

/-- Whole pixels for an em. -/
def pixels (ppem : Rat) : Int := (ppem + 1 / 2).floor

/-- The scales for x and y, and the one for which control values are kept: that of the direction with more whole pixels. -/
def scales (env : Env) : Vector := (scale env.ppemX env.unitsPerEm, scale env.ppemY env.unitsPerEm)
def largest (env : Env) : Int := if pixels env.ppemX ≥ pixels env.ppemY then (scales env).1 else (scales env).2

/-- Whether an em has as many whole pixels across as up, and how many it has in the direction that has more. -/
def isSquare (env : Env) : Bool := pixels env.ppemX = pixels env.ppemY
def mostPixels (env : Env) : Int := max (pixels env.ppemX) (pixels env.ppemY)

/-- How much less an em has along a vector than in the direction where it has most pixels, with 16 bits behind the point. -/
def part (env : Env) (v : Vector) : Int :=
  let r := env.numbers
  let (x, y) := (over r (pixels env.ppemX) (mostPixels env), over r (pixels env.ppemY) (mostPixels env))
  if v.2 = 0 then x else if v.1 = 0 then y else cordicLength (times r x v.1 0x4000) (times r y v.2 0x4000)

/-! ## Vectors -/

/-- Newton's method for a vector of the length 1, in 1/65536, from one of 2/3 to 4/3: `b` is what 1 divided by the length has above 1 so far. Products and sums have 32 bits, which the sum of the two squares is
beyond: what is left there says how far that is from 1. -/
def toLength : (fuel : Nat) → (x y b : Int) → Vector
  | 0, x, y, _ => (x, y)
  | fuel + 1, x, y, b =>
    let (u, v) := (x + x * b / 0x10000, y + y * b / 0x10000)
    let more := ((-wrap (u * u + v * v)).tdiv 0x200 * ((0x10000 + b) / 0x100)).tdiv 0x10000
    if more > 0 then toLength fuel x y (b + more) else (u, v)

/-- A vector of the length 1 in a direction, in 1/16384, which can be a step beside the nearest one that `TrueType.unit` has. Only 32 bits of each coordinate count. -/
def unit (v : Vector) : Vector :=
  let v := (wrap v.1, wrap v.2)
  let (x, y) := (v.1.natAbs, v.2.natAbs)
  if x = 0 ∨ y = 0 then (v.1.sign * 0x4000, v.2.sign * 0x4000)
  else
    let about (x y : Nat) : Nat := max x y + min x y / 2
    let up := 31 - Nat.log2 (about x y)
    let less := if about x y ≥ 0xAAAAAAAA / 2 ^ up then 16 else 15
    let moved (n : Nat) : Nat := n * 2 ^ (up - less) / 2 ^ (less - up)
    let length := if up > less then about (moved x) (moved y) else moved (about x y)
    let (u, w) := toLength 100 (moved x) (moved y) (0x10000 - length)
    (v.1.sign * (u / 4), v.2.sign * (w / 4))

def minus (r : Fonts.Rounding) (a b : Vector) : Vector := (cut r (a.1 - b.1), cut r (a.2 - b.2))

/-- How far a point is along a vector. One that is an axis has nothing of the other coordinate. -/
def along (r : Fonts.Rounding) (v p : Vector) : Int :=
  if v.1 = 0x4000 then p.1 else if v.2 = 0x4000 then p.2 else cut r (nearest (wrap (v.1 * p.1 + v.2 * p.2) 64) 0x4000)

/-- The vector of a line from one point to another, or at a right angle to it, and whether there is a line. Two points at one place have the direction of x, whatever the instruction asks for. -/
def lineOf (r : Fonts.Rounding) (p q : Vector) (isPerpendicular : Bool) : Vector × Bool :=
  let v := minus r q p
  if v = (0, 0) then ((0x4000, 0), false) else (unit (if isPerpendicular then (cut r (-v.2), v.1) else v), true)

/-- How far a point goes along x and y for a distance on the projection vector. Where the vectors are nearly at a right angle it does not go anywhere in FreeType, and along the freedom vector by the distance in
skrifa. -/
def way (r : Fonts.Rounding) (freedom projection : Vector) (distance : Int) : Vector :=
  match r with
  | .skrifa =>
    let dot := if freedom.1 = 0x4000 then projection.1 else if freedom.2 = 0x4000 then projection.2 else (freedom.1 * projection.1 + freedom.2 * projection.2) / 0x4000
    let dot := if dot.natAbs < 0x400 then 0x4000 else dot
    (share r distance freedom.1 dot, share r distance freedom.2 dot)
  | _ =>
    let dot := (freedom.1 * projection.1 + freedom.2 * projection.2 + 0x2000) / 0x4000
    let part (f : Int) : Int := if dot ≥ 0x3FFE then f * 4 else if dot.natAbs < 0x1555 then 0 else (f * 0x10000).tdiv dot
    (times r distance (part freedom.1), times r distance (part freedom.2))

/-- Along which axis alone a point goes, when both vectors are that one: x is `true`. -/
def axis? (r : Fonts.Rounding) (freedom projection : Vector) : Option Bool :=
  let isSame := match r with
    | .skrifa => (if freedom.1 = 0x4000 then projection.1 else projection.2) = 0x4000
    | _ => (freedom.1 * projection.1 + freedom.2 * projection.2 + 0x2000) / 0x4000 ≥ 0x3FFE
  if !isSame then none else if freedom.1 = 0x4000 then some true else if freedom.2 = 0x4000 then some false else none

/-! ## Places -/

/-- A place in units of the font in 1/64 of a pixel. In an instance it has 64ths of a unit before, and 64ths of a 64th behind that. -/
def place (r : Fonts.Rounding) (isVaried : Bool) (scale : Int) (x : Rat) : Int :=
  if isVaried then (times r (x * 64 + 1 / 2).floor scale + 32) / 64 else times r x.floor scale

/-- A control value in units of the font in 1/64 of a pixel: FreeType cuts one that `cvar` has moved to a whole number, and skrifa has 64ths of a unit. -/
def controlValueAt (r : Fonts.Rounding) (scale : Int) (x : Rat) : Int :=
  let fine := (x * 64 + 1 / 2).floor
  match r with
  | .skrifa => times r fine (scale / 64)
  | _ => times r (fine.tdiv 64) scale

/-- Where an untouched point goes between two that are touched, each with its place in units of the font, and before and after the program: the units say which one is lower, and how far it is between them. -/
def between (r : Fonts.Rounding) (one other : Int × Int × Int) (units before : Int) : Int :=
  let ((u₁, b₁, a₁), (u₂, b₂, a₂)) := if one.1 > other.1 then (other, one) else (one, other)
  cut r (if before ≤ b₁ then before + (a₁ - b₁)
    else if before ≥ b₂ then before + (a₂ - b₂)
    else if a₁ = a₂ ∨ u₁ = u₂ then a₁
    else a₁ + times r (units - u₁) (over r (cut r (a₂ - a₁)) (u₂ - u₁)))

/-- What the byte of `SROUND` and `S45ROUND` says: engines count in 1/16384 of a pixel and cut each number to a 64th behind that, and the reserved period is that of the grid. -/
def roundState (grid : Int) (n : Nat) : RoundState :=
  let period : Int := match n / 0x40 % 4 with
    | 0 => grid / 2
    | 2 => grid * 2
    | _ => grid
  let phase : Int := (n / 0x10 % 4 : Nat) * period / 4
  let threshold : Int := match n % 0x10 with
    | 0 => period - 1
    | k => (((k : Int) - 4) * period).tdiv 8
  { period := (period / 0x100 : Int), phase := (phase / 0x100 : Int), threshold := (threshold / 0x100 : Int) }

/-- A value rounded by a state: down to a multiple of the period, or toward 0 for a grid at 45°, whose periods are no powers of 2. One that would go to the other side of 0 has the phase, and 0 in skrifa with
`RTHG`, where that is so only for a number that is too large. -/
def rounded (r : Fonts.Rounding) (s : RoundState) (value : Int) : Int :=
  let (period, phase, threshold) := (s.period.num, s.phase.num, s.threshold.num)
  let own := cut r ((value.natAbs : Int) + threshold - phase)
  let steps := if period = 32 ∨ period = 64 ∨ period = 128 then own / period else own.tdiv period
  let up := cut r (steps * period + phase)
  let least := if r = .skrifa ∧ s = .toHalfGrid then 0 else phase
  if value ≥ 0 then (if up < 0 then least else up) else let down := cut r (-up); if down > 0 then -least else down

/-- Where two lines meet, each from a point to another one. Lines that are less than 3° from each other have the middle of the four points. -/
def meeting (r : Fonts.Rounding) (a₀ a₁ b₀ b₁ : Vector) : Vector :=
  let (a, b, d) := (minus r a₁ a₀, minus r b₁ b₀, minus r b₀ a₀)
  let sum (x y : Int) : Int := cut r (x + y)
  let cross := sum (share r a.1 (-b.2) 64) (share r a.2 b.1 64)
  let dot := sum (share r a.1 b.1 64) (share r a.2 b.2 64)
  if cut r (19 * cross.natAbs) > dot.natAbs then
    let value := sum (share r d.1 (-b.2) 64) (share r d.2 b.1 64)
    (sum a₀.1 (share r value a.1 cross), sum a₀.2 (share r value a.2 cross))
  else ((cut r (a₀.1 + a₁.1 + b₀.1 + b₁.1)).tdiv 4, (cut r (a₀.2 + a₁.2 + b₀.2 + b₁.2)).tdiv 4)

/-! ## Limits -/

/-- How often a program can call functions with `LOOPCALL`, and how often it can go back: for so many points, 0 for one without a glyph, and so many control values. FreeType also has 100 for each glyph of the
font at most. -/
def mostLoops (r : Fonts.Rounding) (points values glyphs : Nat) : Nat :=
  let most := if points = 0 then 300 + 22 * values else max 50 (10 * points) + max 50 (values / 10)
  if r = .freeType then min most (100 * glyphs) else most

/-- How many numbers an instruction takes from the stack, without those that the loop or the number of exceptions tells. FreeType has 0 for all of them when there are fewer. -/
def takes : Instruction → Nat
  | .ISECT => 5
  | .ROLL => 3
  | .SPVTL | .SFVTL | .SDPVTL | .SPVFS | .SFVFS | .SWAP | .ALIGNPTS | .LOOPCALL | .MSIRP | .MIAP | .MIRP | .WS | .WCVTP | .WCVTF | .SCFS | .MD | .LT | .LTEQ | .GT | .GTEQ | .EQ | .NEQ | .AND | .OR
  | .ADD | .SUB | .DIV | .MUL | .MAX | .MIN | .JROT | .JROF | .FLIPRGON | .FLIPRGOFF | .INSTCTRL => 2
  | .SVTCA | .SPVTCA | .SFVTCA | .SFVTPV | .GPV | .GFV | .RTG | .RTHG | .RTDG | .RUTG | .RDTG | .ROFF | .FLIPON | .FLIPOFF | .ELSE | .EIF | .ENDF | .IUP | .SHP | .IP | .ALIGNRP | .FLIPPT | .CLEAR | .DEPTH
  | .MPPEM | .MPS | .NPUSHB | .NPUSHW | .PUSHB | .PUSHW | .GETVARIATION => 0
  | _ => 1

end Fonts.TrueType.Engine
