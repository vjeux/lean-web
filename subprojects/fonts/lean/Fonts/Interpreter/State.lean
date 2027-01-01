import Fonts.Gen.Instructions
import Fonts.Bytes
import Fonts.Outline

/-!
# What the interpreter of TrueType works on

The stack, the storage area, the control values, the two zones of points and the graphics state (`ttch01#the-truetype-interpreter`,
`tt_graphics_state#`), and what a program can ask about the world. Coordinates and distances are in 1/64 of a pixel, and components of vectors in
1/16384 (`tt_instructions#the-stack`, `ttch01#device-space`).
-/

namespace Fonts.TrueType

/-! ## Numbers -/

/-- The integer nearest to a fraction with a denominator above 0; one in the middle goes away from 0. -/
def nearest (n : Int) (d : Nat) : Int := if n ≥ 0 then (2 * n + d) / (2 * d) else -((-2 * n + d) / (2 * d))

/-- The same for a number that is a fraction itself. -/
def nearestOf (x : Rat) : Int := nearest x.num x.den

/-- What 32 bits hold of a number, with its sign (`tt_instructions#the-stack:1`), or as many as an engine has. -/
def wrap (x : Int) (bits : Nat := 32) : Int :=
  if -0x80000000 ≤ x ∧ x ≤ 0x7FFFFFFF ∨ bits = 64 ∧ -0x4000000000000000 ≤ x ∧ x ≤ 0x4000000000000000 then x else (x + 2 ^ (bits - 1)) % 2 ^ bits - 2 ^ (bits - 1)

/-- A vector or a point. -/
abbrev Vector := Int × Int

/-- A vector of length 1 with the direction of another one: the nearest numbers that there are. One without a length has the direction of x. -/
def unit (v : Vector) : Vector :=
  let square := (v.1 * v.1 + v.2 * v.2).toNat
  if square = 0 then (0x4000, 0)
  else
    let part (x : Int) : Int := let n := x.natAbs * 0x4000; let k : Nat := (Nat.sqrt (4 * n * n / square) + 1) / 2; if x < 0 then -k else k
    (part v.1, part v.2)

/-- How far a point is along a vector (`tt_instructing_glyphs#determining-distances:3`). -/
def along (v p : Vector) : Int := nearest (v.1 * p.1 + v.2 * p.2) 0x4000

/-! ## Zones (`tt_instructing_glyphs#zones`) -/

/-- Points before and after they are moved, in which directions each was touched, which are on the curve, and the last points of the contours. -/
structure Zone where
  original : Array Vector := #[]
  current : Array Vector := #[]
  touched : Array (Bool × Bool) := #[]
  isOn : Array Bool := #[]
  ends : Array Nat := #[]
  /-- The original places in whole units of the font, in which engines measure (`Interpreter.Engine.Points`). For a glyph that is made of others, whose parts are fitted already, they are the same as
  `original`. -/
  units : Array Vector := #[]
deriving Repr, Inhabited, DecidableEq

/-- Zone 0 with so many points, all of them at the origin. -/
def Zone.twilight (n : Nat) : Zone :=
  { original := .replicate n (0, 0), current := .replicate n (0, 0), touched := .replicate n (false, false), isOn := .replicate n true }

/-! ## The graphics state -/

/-- How values are rounded: to a phase after a multiple of the period, where the threshold says from where on a value goes to the next one
(`tt_instructions#super-round`). All are in 1/64 of a pixel. -/
structure RoundState where
  period : Rat
  phase : Rat
  threshold : Rat
deriving Repr, DecidableEq, Inhabited

namespace RoundState

/-- The states with a name (`tt_instructions#round-to-half-grid`, `tt_instructions#round-to-grid`, `tt_instructions#round-to-double-grid`,
`tt_instructions#round-down-to-grid`, `tt_instructions#round-up-to-grid`). -/
def toHalfGrid : RoundState := ⟨64, 32, 32⟩
def toGrid : RoundState := ⟨64, 0, 32⟩
def toDoubleGrid : RoundState := ⟨32, 0, 16⟩
def downToGrid : RoundState := ⟨64, 0, 0⟩
def upToGrid : RoundState := ⟨64, 0, 63⟩

/-- What the byte of `SROUND` and `S45ROUND` says (`tt_instructions/period`, `tt_instructions/phase`, `tt_instructions/threshold`): two bits for the period,
two for the phase and four for the threshold. The period 3 is reserved, and is none. -/
def ofByte? (grid : Rat) (n : Nat) : Option RoundState := do
  let period ← match n / 0x40 % 4 with
    | 0 => some (grid / 2)
    | 1 => some grid
    | 2 => some (grid * 2)
    | _ => none
  let phase := match n / 0x10 % 4 with
    | 0 => 0
    | 1 => period / 4
    | 2 => period / 2
    | _ => grid * 3 / 4
  let threshold := match n % 0x10 with
    | 0 => period - 1
    | k => ((k : Int) - 4 : Int) / 8 * period
  return { period, phase, threshold }

/-- A value rounded after it was changed by `compensation` for the device (`tt_instructions#super-round`): the steps of the page in their order. A value
below 0 is rounded like the one above 0 at the same distance, and no value goes to the other side of 0: one that would gets the round value that is nearest
to 0, which a phase above the period is not. The last two steps say that, and the example on the page has it otherwise
(`docs/spec-issues/opentype-rounding.md`). `fine` divides the grid. -/
def apply (r : RoundState) (compensation : Int) (value : Int) (fine : Nat := 1) : Int :=
  let own : Rat := value.natAbs + compensation
  let (period, phase, threshold) := (r.period / fine, r.phase / fine, r.threshold / fine)
  let steps := ((own - phase + threshold) / period).floor
  let rounded := steps * period + phase
  let up := nearestOf (if rounded < 0 then phase - (phase / period).floor * period else rounded)
  if value ≥ 0 then up else -up

end RoundState

/-- The variables of the graphics state with their default values (`tt_graphics_state#`). -/
structure Graphics where
  autoFlip : Bool := true
  /-- 17/16 of a pixel. -/
  controlValueCutIn : Int := 68
  deltaBase : Int := 9
  deltaShift : Nat := 3
  /-- The vector for distances in the original outline, if a line of it has set one. -/
  dual? : Option Vector := none
  freedom : Vector := (0x4000, 0)
  projection : Vector := (0x4000, 0)
  zp0 : Nat := 1
  zp1 : Nat := 1
  zp2 : Nat := 1
  /-- What `INSTCTRL` says: whether programs of glyphs do not run, whether they begin with the values of this table whatever the control value
  program did, and whether the interpreter does nothing for old fonts with ClearType (`tt_instructions#instruction-execution-control`). -/
  inhibitsGlyphs : Bool := false
  ignoresControlValueProgram : Bool := false
  isNativeClearType : Bool := false
  loop : Nat := 1
  minimumDistance : Int := 64
  /-- How values are rounded; none is off. -/
  rounding? : Option RoundState := some .toGrid
  rp0 : Nat := 0
  rp1 : Nat := 0
  rp2 : Nat := 0
  /-- The words of `SCANCTRL` and `SCANTYPE`. -/
  scanControl : Nat := 0
  scanType : Nat := 0
  singleWidthCutIn : Int := 0
  singleWidthValue : Int := 0
deriving Repr, Inhabited, DecidableEq

/-- What every program begins with again, whatever the one for control values did with it: the vectors, the zones, the reference points and the
loop belong to one program. -/
def Graphics.forGlyph (g : Graphics) : Graphics :=
  let own : Graphics := if g.ignoresControlValueProgram then
    { inhibitsGlyphs := g.inhibitsGlyphs, ignoresControlValueProgram := true } else g
  { own with dual? := none, freedom := (0x4000, 0), projection := (0x4000, 0), zp0 := 1, zp1 := 1, zp2 := 1, loop := 1, rp0 := 0, rp1 := 0, rp2 := 0 }

/-! ## Programs -/

/-- A place in a program. -/
structure Cursor where
  code : Bytes := default
  offset : Nat := 0
deriving Inhabited

/-- The instruction with a code, and how far it is behind the first code of its name: its flags as a number
(`tt_instructions#anatomy-of-a-truetype-instruction`). -/
def Instruction.of? (opcode : Nat) : Option (Instruction × Nat) :=
  (Instruction.codes.find? fun (low, high, _) => low ≤ opcode && opcode ≤ high).map fun (low, _, i) => (i, opcode - low)

/-- Functions that tools wrote into many fonts (`Interpreter.Legacy`): `DStroke` and `IStroke`, spacing, the diagonal stroke, and `VacuFormRound`. -/
inductive Known where
  | stroke | spacing | diagonal | vacuform
deriving Repr, DecidableEq, Inhabited

/-- What a font defines, a function or an instruction: where it begins, and where its `ENDF` stands. -/
structure Definition where
  body : Cursor
  last : Nat := 0
deriving Inhabited

/-- A function that runs: where the program goes on after it, its number, what it is, and how often it still runs. -/
structure Call where
  back : Cursor
  number? : Option Nat
  own : Definition
  times : Nat
  /-- What it is, for an old font with ClearType. -/
  known? : Option Known := none
deriving Inhabited

/-- The three kinds of programs (`ttch01#using-instructions`), and whether a glyph is made of others. -/
inductive Program where
  | font
  | controlValue
  | glyph (isComposite : Bool)
deriving Repr, DecidableEq, Inhabited

/-! ## The world -/

/-- What `GETINFO` can say of how a glyph is drawn (`tt_instructions#get-information`). -/
structure Rendering where
  /-- The number of the scaler: 42 is the last one that the page has. -/
  version : Nat := 42
  isGrayscale : Bool := false
  isClearType : Bool := false
  hasCompatibleWidths : Bool := false
  isSymmetricallySmoothed : Bool := false
  isBgr : Bool := false
  isSubpixelPositioned : Bool := false
  isSymmetric : Bool := false
  isGrayClearType : Bool := false
  /-- Whether the finer grid of ClearType is along y, for stripes that lie. -/
  isVertical : Bool := false
  /-- Whether nothing goes across whatever a font says, so that advances stay in proportion to the size: a choice that skrifa gives, and no page. -/
  isLinear : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Whether a scaler knows a question of `GETINFO` that came with a version, by the last column of the table there. -/
def Rendering.knows (r : Rendering) (first : Nat) : Bool := first ≤ r.version && r.version ≤ 64

/-- Whether glyphs stand between pixels, too (`tt_instructions#get-information`, bit 10): then the point of the advance stays where it is. -/
def Rendering.isSubpixelText (r : Rendering) : Bool := r.isSubpixelPositioned && r.knows 39

/-- What programs run in. -/
structure Env where
  program : Program := .font
  /-- Pixels for an em in both directions, and the size in points. All are 0 for the font program, which knows no size. -/
  ppemX : Rat := 12
  ppemY : Rat := 12
  pointSize : Rat := 12
  unitsPerEm : Nat := 1000
  isRotated : Bool := false
  rendering : Rendering := {}
  /-- How much the device makes black distances shorter and white ones longer, in 1/64 of a pixel (`tt_instructing_glyphs#determining-distances`). -/
  compensation : Int := 0
  /-- The place of the instance on each axis, in 1/16384. -/
  axes : Array Int := #[]
  /-- How many functions there can be. -/
  numFunctions : Nat := 0
  /-- Whose programs these are: those of the pages, or those of an engine (`Interpreter.Engine.Run`). -/
  numbers : Fonts.Rounding := .exact
  /-- What an engine allows a program, where the pages say nothing: how many numbers there are on the stack, how many instructions a font defines, how often `LOOPCALL` calls a function, and how often a program
  goes back. -/
  mostStack : Nat := 0
  numInstructions : Nat := 0
  mostLoops : Nat := 0
deriving Inhabited

/-- How many bits a number has: 64 in FreeType. -/
def Env.bits (env : Env) : Nat := if env.numbers = .freeType then 64 else 32

/-- What an instruction of an engine has otherwise than that of the pages: the part of the machine, the largest distance, and how often that was so (`Interpreter.Engine.Beside`). -/
structure Note where
  instruction : String
  part : String
  most : Nat
  count : Nat
deriving Repr, Inhabited

/-- What programs change. -/
structure Machine where
  /-- The top is the first, and `height` is how many there are. -/
  stack : List Int := []
  height : Nat := 0
  storage : Array (Option Int) := #[]
  controlValues : Array Int := #[]
  functions : List (Nat × Definition) := []
  /-- Instructions that a font defines. -/
  definitions : List (Nat × Definition) := []
  twilight : Zone := {}
  glyph : Zone := {}
  graphics : Graphics := {}
  cursor : Cursor := {}
  calls : List Call := []
  /-- In which directions `IUP` has run, and whether the last vector came from a line of the grid-fitted outline: old fonts are read with that
  (`cleartype#deltap-and-shpix`, `cleartype#rdtg`). -/
  interpolated : Bool × Bool := (false, false)
  isLineProjection : Bool := false
  /-- How much work is left: instructions, points and stack elements. An engine counts the instructions of one program alone. -/
  work : Nat := 1000000
  /-- What an engine keeps besides: whether it holds on to what old fonts were made for, so that nothing goes across (`Interpreter.Engine.Points`), how often `LOOPCALL` has called a function in this program, how
  often it went back, and how many instructions it went over. -/
  isBackward : Bool := false
  loops : Nat := 0
  returns : Nat := 0
  skips : Nat := 0
  /-- In FreeType, for each place in the list of all points of a glyph, whether the last point there was touched, and how many points of the twilight zone are to be seen (`Interpreter.Engine.Fit`). -/
  marks : Array (Bool × Bool) := #[]
  mostTwilight : Nat := 0
  /-- What was noted when each instruction was held against that of the pages, and how many that were. -/
  notes : Array Note := #[]
  steps : Nat := 0
deriving Inhabited

/-- What an instruction does. -/
abbrev Run := ReaderT Env (EStateM Fault Machine)

end Fonts.TrueType
