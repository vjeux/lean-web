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

/-- A vector or a point. -/
abbrev Vector := Int × Int

/-- A vector of length 1 with the direction of another one: the nearest numbers that there are. One without a length has the direction of x. -/
def unit (v : Vector) : Vector :=
  let square := (v.1 * v.1 + v.2 * v.2).toNat
  if square = 0 then (0x4000, 0)
  else
    let part (x : Int) : Int := let n := x.natAbs * 0x4000; x.sign * ((Nat.sqrt (4 * n * n / square) + 1) / 2 : Nat)
    (part v.1, part v.2)

/-- How far a point is along a vector (`tt_instructing_glyphs#determining-distances/31`).
[`tt_instructing_glyphs#determining-distances/7,36,37,39,42-44,46,47`] -/
def along (v p : Vector) : Int := nearest (v.1 * p.1 + v.2 * p.2) 0x4000

/-! ## Zones (`tt_instructing_glyphs#zones`) -/

/-- Points before and after they are moved, in which directions each was touched, which are on the curve, and the last points of the contours.
[`tt_instructing_glyphs#points/1,2`, `tt_instructing_glyphs#zones/1`, `tt_instructions#the-stack/11,12`] -/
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

/-- Zone 0 with so many points, all of them at the origin.
[`tt_instructing_glyphs#zones/7`] -/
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
`tt_instructions#round-down-to-grid`, `tt_instructions#round-up-to-grid`).
[`tt_instructing_glyphs#controlling-rounding/4`, `tt_instructions#round-to-half-grid/3`] -/
def toHalfGrid : RoundState := ⟨64, 32, 32⟩
/-- [`tt_instructions#round-to-grid/3`] -/
def toGrid : RoundState := ⟨64, 0, 32⟩
/-- [`tt_instructions#round-to-double-grid/3`] -/
def toDoubleGrid : RoundState := ⟨32, 0, 16⟩
/-- [`tt_instructions#round-down-to-grid/3`] -/
def downToGrid : RoundState := ⟨64, 0, 0⟩
/-- [`tt_instructions#round-up-to-grid/3`] -/
def upToGrid : RoundState := ⟨64, 0, 63⟩

/-- What the byte of `SROUND` and `S45ROUND` says (`tt_instructions/period`, `tt_instructions/phase`, `tt_instructions/threshold`): two bits for the period,
two for the phase and four for the threshold. The period 3 is reserved, and is none.
[`tt_instructing_glyphs#controlling-rounding/6`, `tt_instructions#super-round/6,13`, `tt_instructions#threshold/13-16`] -/
def ofByte? (grid : Rat) (n : Nat) : Option RoundState := do
  let period ← match n / 0x40 with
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
(`docs/spec-issues/opentype-rounding.md`). `fine` divides the grid. Round values are `phase` and all that are some periods from it, so the larger one of two is right.
[`tt_instructions#super-round/4,8`, `tt_instructions#threshold/2,3,5-12`] -/
def apply (r : RoundState) (compensation : Int) (value : Int) (fine : Nat := 1) : Int :=
  let own : Rat := value.natAbs + compensation
  let (period, phase, threshold) := (r.period / fine, r.phase / fine, r.threshold / fine)
  let steps := ((own - phase + threshold) / period).floor
  let least := phase - (phase / period).floor * period
  let up := nearestOf (max least (steps * period + phase))
  if value ≥ 0 then up else -up

end RoundState

/-- The variables of the graphics state with their default values (`tt_graphics_state#`).
[`tt_graphics_state#/2,10`, `tt_instructing_glyphs#reference-points/3,7`, `tt_instructing_glyphs#the-single_width_cut_in/5,6`, `tt_instructing_glyphs#zone-pointers/1,2`,
`tt_instructions#managing-exceptions/8`, `tt_instructions#set-the-auto_flip-boolean-to-off/3`, `tt_instructions#set-the-auto_flip-boolean-to-on/3`, `ttch01#the-graphics-state/1-3,6`,
`ttch01#the-truetype-interpreter/7,31`] -/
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
loop belong to one program.
[`cleartype#instctrl/7`, `tt_graphics_state#/3,6,7`, `tt_instructions#instruction-execution-control/16,18,19,28`, `ttch01#preventing-dropouts/19-21`, `ttch01#the-graphics-state/8-10`] -/
def Graphics.forGlyph (g : Graphics) : Graphics :=
  let own : Graphics := if g.ignoresControlValueProgram then
    { inhibitsGlyphs := g.inhibitsGlyphs, ignoresControlValueProgram := true } else g
  { own with dual? := none, freedom := (0x4000, 0), projection := (0x4000, 0), zp0 := 1, zp1 := 1, zp2 := 1, loop := 1, rp0 := 0, rp1 := 0, rp2 := 0 }

/-! ## Programs -/

/-- A place in a program.
[`tt_instructions#anatomy-of-a-truetype-instruction/18`] -/
structure Cursor where
  code : Bytes := default
  offset : Nat := 0
deriving Inhabited

/-- The instruction with a code, and how far it is behind the first code of its name: its flags as a number
(`tt_instructions#anatomy-of-a-truetype-instruction`).
[`tt_instructions#anatomy-of-a-truetype-instruction/1,7-11,44-46`] -/
def Instruction.of? (opcode : Nat) : Option (Instruction × Nat) :=
  (Instruction.codes.find? fun (low, high, _) => low ≤ opcode && opcode ≤ high).map fun (low, _, i) => (i, opcode - low)

/-- Functions that tools wrote into many fonts (`Interpreter.Legacy`): `DStroke` and `IStroke`, spacing, the diagonal stroke, and `VacuFormRound`. -/
inductive Known where
  | stroke | spacing | diagonal | vacuform
deriving Repr, DecidableEq, Inhabited

/-- What a font defines, a function or an instruction: where it begins, and where its `ENDF` stands. -/
structure Definition where
  body : Cursor
  last : Nat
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

/-- The three kinds of programs (`ttch01#using-instructions`), and whether a glyph is made of others.
[`ttch01#using-instructions/1,2,4`] -/
inductive Program where
  | font
  | controlValue
  | glyph (isComposite : Bool)
deriving Repr, DecidableEq, Inhabited

/-! ## The world -/

/-- What `GETINFO` can say of how a glyph is drawn (`tt_instructions#get-information`).
[`tt_instructions#get-information/62`] -/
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

/-- What an engine allows a program, where the pages say nothing: how many numbers there are on the stack, how many instructions a font defines, and how often `LOOPCALL` calls a function and a program goes back. -/
structure Allowed where
  stack : Nat
  instructions : Nat
  loops : Nat
deriving Inhabited

/-- What programs run in.
[`otvaroverview#coordinate-scales-and-normalization/64`, `otvaroverview#dynamic-generation-of-static-instance-fonts/16`] -/
structure Env where
  program : Program
  /-- Pixels for an em in both directions, and the size in points. All are 0 for the font program, which knows no size. -/
  ppemX : Rat
  ppemY : Rat
  pointSize : Rat
  unitsPerEm : Nat
  isRotated : Bool := false
  rendering : Rendering := {}
  /-- How much the device makes black distances shorter and white ones longer, in 1/64 of a pixel (`tt_instructing_glyphs#determining-distances`). -/
  compensation : Int := 0
  /-- The place of the instance on each axis, in 1/16384. -/
  axes : Array Int := #[]
  /-- How many functions there can be. -/
  numFunctions : Nat
  /-- Whose programs these are: those of the pages, or those of an engine (`Interpreter.Engine.Run`). -/
  numbers : Fonts.Rounding := .exact
  allowed : Allowed := default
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

/-- What an engine keeps besides what the pages have. -/
structure Kept where
  /-- Whether it holds on to what old fonts were made for, so that nothing goes across (`Interpreter.Engine.Points`). -/
  isBackward : Bool
  /-- How often `LOOPCALL` has called a function in this program, how often it went back, and how many instructions it went over. -/
  loops : Nat
  returns : Nat
  skips : Nat
  /-- In FreeType, for each place in the list of all points of a glyph, whether the last point there was touched, and how many points of the twilight zone are to be seen (`Interpreter.Engine.Fit`). -/
  marks : Array (Bool × Bool)
  mostTwilight : Nat
  /-- What was noted when each instruction was held against that of the pages, and how many that were. -/
  notes : Array Note
  steps : Nat
deriving Inhabited

/-- What programs change.
[`tt_instructions#managing-the-storage-area/1`, `ttch01#the-font-program/3`, `ttch01#the-storage-area/1`] -/
structure Machine where
  /-- The top is the first, and `height` is how many there are. -/
  stack : List Int
  height : Nat
  storage : Array (Option Int)
  controlValues : Array Int
  functions : List (Nat × Definition)
  /-- Instructions that a font defines. -/
  definitions : List (Nat × Definition)
  twilight : Zone
  glyph : Zone
  graphics : Graphics
  cursor : Cursor
  calls : List Call
  /-- In which directions `IUP` has run, and whether the last vector came from a line of the grid-fitted outline: old fonts are read with that
  (`cleartype#deltap-and-shpix`, `cleartype#rdtg`). -/
  interpolated : Bool × Bool
  isLineProjection : Bool
  /-- How much work is left: instructions, points and stack elements. An engine counts the instructions of one program alone. -/
  work : Nat
  kept : Kept
deriving Inhabited

/-- A machine before the first program of a font: with nothing but so much storage, these control values, and so many points in the twilight zone. -/
def Machine.new (storage : Nat) (controlValues : Array Int) (twilight work : Nat) : Machine :=
  { (default : Machine) with storage := .replicate storage none, controlValues, twilight := .twilight twilight, graphics := {}, work }

/-- What an instruction does. -/
abbrev Run := ReaderT Env (EStateM Fault Machine)

end Fonts.TrueType
