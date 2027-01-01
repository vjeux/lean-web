import Fonts.Interpreter.Legacy

/-!
# The instructions of TrueType

One case for each instruction of the page `tt_instructions`, in its order; `Instruction` has their names and codes from the page itself, so none is
missing. An instruction takes its arguments from the stack, the last one first, and does what its section says.
-/

namespace Fonts.TrueType

/-! ## The stream (`tt_instructions#the-instruction-stream`) -/

def nextByte : Run Nat := do
  let c := (← get).cursor
  let b ← ofRead (c.code.u8 c.offset)
  modify fun m => { m with cursor := { c with offset := c.offset + 1 } }
  return b

/-- Two bytes as a number with a sign, the high one first. -/
def nextWord : Run Int := do
  let c := (← get).cursor
  let w ← ofRead (c.code.i16 c.offset)
  modify fun m => { m with cursor := { c with offset := c.offset + 2 } }
  return w

/-- `n` numbers from the stream onto the stack, the last one on top (`tt_instructions#push-n-bytes`, `tt_instructions#push-n-words`). -/
def pushFromStream (n : Nat) (isWords : Bool) : Run Unit := do
  pay n
  for _ in [0:n] do
    if isWords then push (← nextWord) else push (← nextByte)

/-- Behind the numbers that belong to an instruction in the stream. -/
def skipData (opcode : Nat) : Run Unit := do
  match Instruction.of? opcode with
  | some (.NPUSHB, _) => let n ← nextByte; jump n
  | some (.NPUSHW, _) => let n ← nextByte; jump (2 * n)
  | some (.PUSHB, k) => jump (k + 1)
  | some (.PUSHW, k) => jump (2 * (k + 1))
  | _ => pure ()
where jump (n : Nat) : Run Unit := modify fun m => { m with cursor := { m.cursor with offset := m.cursor.offset + n } }

/-- Behind the next instruction that ends a part, over whole tests inside of it. The fuel is the length of the program: each step takes a byte. -/
def skipTo (ends : List Instruction) : (fuel depth : Nat) → Run Unit
  | 0, _ => stop "a part of a program without its end"
  | fuel + 1, depth => do
    pay 1
    modify fun m => { m with skips := m.skips + 1 }
    let opcode ← nextByte
    skipData opcode
    match Instruction.of? opcode with
    | some (.IF, _) => skipTo ends fuel (depth + 1)
    | some (.EIF, _) => if depth = 0 then (if ends.contains .EIF then pure () else skipTo ends fuel 0) else skipTo ends fuel (depth - 1)
    | some (i, _) => if depth = 0 && ends.contains i then pure () else skipTo ends fuel depth
    | none => skipTo ends fuel depth

/-- Behind the next `ENDF` (`tt_instructions#end-function-definition`): it ends a definition wherever it stands, also inside of a test that is still open there. -/
def skipDefinition : (fuel : Nat) → Run Unit
  | 0 => stop "a definition without its end"
  | fuel + 1 => do
    pay 1
    let opcode ← nextByte
    skipData opcode
    if (Instruction.of? opcode).any (·.1 = .ENDF) then pure () else skipDefinition fuel

/-- From one definition to its end (`tt_instructions#function-definition`, `tt_instructions#instruction-definition`): it begins here, and the program goes on
behind `ENDF`. Its length has no limit here (`tt_instructions#function-definition:1`, `tt_instructions#instruction-definition:2`). -/
def define : Run Definition := do
  let start := (← get).cursor
  skipDefinition start.code.size
  return { body := start, last := (← get).cursor.offset - 1 }

/-- Whether a definition can stand here: only in the font program and in the one for control values. -/
def mustDefine : Run Unit := do
  if let .glyph _ := (← read).program then stop "a definition in the program of a glyph"

def call (number? : Option Nat) (own : Definition) (times : Nat) : Run Unit := do
  if times = 0 then return
  if (← get).calls.length ≥ 100 then throw (.limit "functions inside of each other")
  -- functions that ClearType knows get what they need in old fonts
  let m ← get
  let known? := (if ← isOldClearType then number?.bind (known? · own.body) else none).filter fun k => k ≠ .vacuform || m.interpolated = (true, true)
  modify fun m =>
    let m := (known?.map (·.prepare m)).getD m
    { m with cursor := own.body, calls := { back := m.cursor, number?, own, times, known? } :: m.calls }

def function (f : Nat) : Run Definition := do
  let some (_, own) := (← get).functions.find? (·.1 = f) | stop "a function that is not there"
  return own

/-- A jump from the instruction itself (`tt_instructions#jump`). -/
def jumpBy (offset : Int) : Run Unit := do
  let c := (← get).cursor
  let target := (c.offset : Int) - 1 + offset
  if target < 0 then stop "a jump out of the program"
  modify fun m => { m with cursor := { c with offset := target.toNat } }

/-! ## Vectors -/

def setVectors (projection? freedom? : Option Vector) : Run Unit := do
  modify fun m => { m with isLineProjection := if projection?.isSome then false else m.isLineProjection }
  setGraphics fun g => { g with projection := projection?.getD g.projection, freedom := freedom?.getD g.freedom, dual? := if projection?.isSome then none else g.dual? }

/-- The vector from one point to another, or at a right angle to it, turned against the clock. Points at one place give the direction of x. -/
def lineOf (p q : Vector) (isPerpendicular : Bool) : Vector :=
  let v := minus q p
  if v = (0, 0) then (0x4000, 0) else unit (if isPerpendicular then (-v.2, v.1) else v)

/-- The vector of a line from two points on the stack: the first in the zone of `zp2`, the second in that of `zp1`. -/
def popLine (isPerpendicular : Bool) (at_ : Nat → Nat → Run Vector) (p₁ p₂ : Nat) : Run Vector := do
  let g ← graphics
  return lineOf (← at_ g.zp2 p₁) (← at_ g.zp1 p₂) isPerpendicular

/-- A vector from the stack: only the low 16 bits count, with their sign (`tt_instructions#the-stack`). Its length is made 1
(`tt_instructions#set-projection_vector-from-stack:1,3`, `tt_instructions#set-freedom_vector-from-stack:1,3`). -/
def popVector : Run Vector := do
  let y ← pop
  let x ← pop
  let low (v : Int) : Int := (v + 0x8000) % 0x10000 - 0x8000
  return unit (low x, low y)

/-! ## Moves -/

/-- The point whose move others repeat, and how far it went along the projection vector (`tt_instructions#shift-point-by-the-last-point`): `rp1` in the zone of
`zp0` with the flag, and `rp2` in that of `zp1` without it. -/
def shiftOf (a : Nat) : Run (Nat × Nat × Int) := do
  let g ← graphics
  let (z, p) := if a = 1 then (g.zp0, g.rp1) else (g.zp1, g.rp2)
  return (z, p, along g.projection (minus (← current z p) (← original z p)))

/-- The value for one width, if a distance is near to it, which has its place then (`tt_instructing_glyphs#the-single_width_cut_in`), with the sign of the
distance. -/
def singleWidth? (distance : Int) : Run (Option Int) := do
  let g ← graphics
  let own ← scaled g.singleWidthValue
  if ((distance.natAbs : Int) - own.natAbs).natAbs < g.singleWidthCutIn then return some (if distance < 0 then -(own.natAbs : Int) else own.natAbs)
  return none

/-- Not less than the smallest distance, in the direction of the original one (`tt_instructing_glyphs#maintaining-minimum_distance`). -/
def atLeast (original distance : Int) : Run Int := do
  let least ← minimumDistance
  return if original ≥ 0 then max least distance else min (-least) distance

/-- The place of a point from the reference point of the original outline, and where it is now. -/
def distances (p : Nat) : Run (Int × Int) := do
  let g ← graphics
  let before := minus (← original g.zp1 p) (← original g.zp0 g.rp0)
  let after := minus (← current g.zp1 p) (← current g.zp0 g.rp0)
  return (← projectedOriginal before, ← projected after)

/-- What the relative moves set at their end. -/
def setReferences (p : Nat) (isNew : Bool) : Run Unit := setGraphics fun g => { g with rp1 := g.rp0, rp2 := p, rp0 := if isNew then p else g.rp0 }

/-- Whether a move by a small step is done for an old font with ClearType: points that were touched before, across the finer grid, before both
interpolations, and all of a glyph that is made of others (`cleartype#deltap-and-shpix`). -/
def isDeltaKept (k p : Nat) : Run Bool := do
  if !(← isOldClearType) then return true
  let g ← graphics
  if ← isAlongClearType g.freedom then return false
  if (← read).program = .glyph true then return true
  let m ← get
  if m.interpolated = (true, true) then return false
  return (match (← zone k).touched[p]? with
    | some (x, y) => (g.freedom.1 ≠ 0 && x) || (g.freedom.2 ≠ 0 && y)
    | none => false)

/-- What the byte of an exception says for the size: the number of steps, each 1/2^`deltaShift` of a pixel, or nothing for another size
(`tt_instructions#managing-exceptions`, `tt_instructing_glyphs#the-delta_base`, `tt_instructing_glyphs#the-delta_shift`). There are eight steps down and eight up,
and none is 0 (`tt_instructions#managing-exceptions:1`). -/
def exception? (range : Nat) (argument : Int) : Run (Option Int) := do
  let g ← graphics
  let n := (argument % 0x100).toNat
  let ppem := nearestOf (← ppemAlong g.projection)
  if ppem ≠ g.deltaBase + 16 * range + n / 0x10 then return none
  let steps : Int := (n % 0x10 : Nat) - 8
  let steps := if steps ≥ 0 then steps + 1 else steps
  -- eight steps of 1/2^11 of a pixel or less are none
  return some (if g.deltaShift > 10 then 0 else nearestOf ((steps * 64 : Int) / ((2 ^ g.deltaShift : Nat) : Rat)))

/-- The pairs of an instruction for exceptions: each a point or an entry, and under it the byte. -/
def forExceptions (range : Nat) (f : Nat → Int → Run Unit) : Run Unit := do
  let n ← popNat
  for _ in [0:n] do
    pay 1
    let place ← popNat
    let argument ← pop
    if let some distance := ← exception? range argument then f place distance

/-- The zones that `SZP0` and the others can name. -/
def popZone : Run Nat := do
  let n ← popNat
  if n > 1 then stop "a zone that is not there" else return n

/-- What `GETINFO` answers (`tt_instructions#get-information`): the version in the low byte, and for each bit that is asked for the one 7 places above it.
A scaler answers only the questions that its version knows, by the last column of the table there. -/
def information (selector : Nat) : Run Nat := do
  let env ← read
  let r := env.rendering
  let isNewOrOld : Bool := (5 ≤ r.version && r.version ≤ 32) || r.knows 41
  let answers : List (Nat × Bool) := [(1, env.isRotated), (2, env.ppemX ≠ env.ppemY), (3, isNewOrOld), (4, isNewOrOld), (5, r.isGrayscale && r.knows 34),
    (6, r.isClearType && r.knows 36), (7, r.hasCompatibleWidths && r.knows 37), (8, r.isSymmetricallySmoothed && r.knows 37), (9, r.isBgr && r.knows 37),
    (10, r.isSubpixelText), (11, r.isSymmetric && r.knows 40), (12, r.isGrayClearType && r.knows 40)]
  let bits := (answers.filter fun (asked, isSo) => selector.testBit asked && isSo).map fun (asked, _) => 2 ^ (asked + 7)
  return bits.foldl (· + ·) (if selector.testBit 0 then r.version else 0)

private def compare (f : Int → Int → Bool) : Run Unit := do
  let e₂ ← pop
  let e₁ ← pop
  push (if f e₁ e₂ then 1 else 0)

private def compute (f : (n₂ n₁ : Int) → Run Int) : Run Unit := do
  let n₁ ← pop
  let n₂ ← pop
  push (← f n₂ n₁)

private def compute₁ (f : Int → Int) : Run Unit := do push (f (← pop))

private def isTrue (e : Int) : Bool := e ≠ 0

/-- What an instruction does. `flags` counts the bits in the brackets behind its name. -/
def Instruction.run (i : Instruction) (flags : Nat) : Run Unit := do
  let g ← graphics
  match i with
  -- numbers from the stream (`tt_instructions#pushing-data-onto-the-interpreter-stack`)
  | .NPUSHB => pushFromStream (← nextByte) false
  | .NPUSHW => pushFromStream (← nextByte) true
  | .PUSHB => pushFromStream (flags + 1) false
  | .PUSHW => pushFromStream (flags + 1) true
  -- the storage area (`tt_instructions#managing-the-storage-area`): a place that nobody wrote has 0
  | .RS =>
    let place ← popNat
    match (← get).storage[place]? with
    | some x? => push (x?.getD 0)
    | none => stop "a place in the storage that is not there"
  | .WS =>
    let value ← pop
    let place ← popNat
    if place ≥ (← get).storage.size then stop "a place in the storage that is not there"
    modify fun m => { m with storage := m.storage.set! place (some value) }
  -- the control values (`tt_instructions#managing-the-control-value-table`)
  | .WCVTP => let value ← pop; setControlValue (← popNat) value
  | .WCVTF => let value ← pop; setControlValue (← popNat) (← scaled value)
  | .RCVT => push (← controlValue (← popNat))
  -- vectors (`tt_instructions#managing-the-graphics-state`): x with the flag, y without it
  | .SVTCA => let v := if flags = 1 then (0x4000, 0) else (0, 0x4000); setVectors (some v) (some v)
  | .SPVTCA => setVectors (some (if flags = 1 then (0x4000, 0) else (0, 0x4000))) none
  | .SFVTCA => setVectors none (some (if flags = 1 then (0x4000, 0) else (0, 0x4000)))
  | .SPVTL =>
    let p₁ ← popNat
    let p₂ ← popNat
    setVectors (some (← popLine (flags = 1) current p₁ p₂)) none
    modify fun m => { m with isLineProjection := true }
  | .SFVTL => let p₁ ← popNat; let p₂ ← popNat; setVectors none (some (← popLine (flags = 1) current p₁ p₂))
  | .SFVTPV => setVectors none (some g.projection)
  | .SDPVTL =>
    let p₁ ← popNat
    let p₂ ← popNat
    let dual ← popLine (flags = 1) original p₁ p₂
    setVectors (some (← popLine (flags = 1) current p₁ p₂)) none
    setGraphics ({ · with dual? := some dual })
  | .SPVFS => setVectors (some (← popVector)) none
  | .SFVFS => setVectors none (some (← popVector))
  | .GPV => push g.projection.1; push g.projection.2
  | .GFV => push g.freedom.1; push g.freedom.2
  -- reference points and zones (`tt_instructing_glyphs#reference-points`, `tt_instructing_glyphs#zone-pointers`)
  | .SRP0 => let p ← popNat; setGraphics ({ · with rp0 := p })
  | .SRP1 => let p ← popNat; setGraphics ({ · with rp1 := p })
  | .SRP2 => let p ← popNat; setGraphics ({ · with rp2 := p })
  | .SZP0 => let n ← popZone; setGraphics ({ · with zp0 := n })
  | .SZP1 => let n ← popZone; setGraphics ({ · with zp1 := n })
  | .SZP2 => let n ← popZone; setGraphics ({ · with zp2 := n })
  | .SZPS => let n ← popZone; setGraphics ({ · with zp0 := n, zp1 := n, zp2 := n })
  -- rounding (`tt_instructing_glyphs#controlling-rounding`)
  | .RTHG => setGraphics ({ · with rounding? := some .toHalfGrid })
  | .RTG => setGraphics ({ · with rounding? := some .toGrid })
  | .RTDG => setGraphics ({ · with rounding? := some .toDoubleGrid })
  | .RDTG => setGraphics ({ · with rounding? := some .downToGrid })
  | .RUTG => setGraphics ({ · with rounding? := some .upToGrid })
  | .ROFF => setGraphics ({ · with rounding? := none })
  | .SROUND | .S45ROUND =>
    -- the grid at an angle of 45° has √2/2 of a pixel (`tt_instructions#super-round-45-degrees`)
    let n := ((← pop) % 0x100).toNat
    let some r := RoundState.ofByte? (if i = .SROUND then 64 else mkRat 2965821 0x10000) n | stop "a period that is reserved"
    setGraphics ({ · with rounding? := some r })
  | .SLOOP => let n ← popNat; setGraphics ({ · with loop := n })
  | .SMD => let n ← pop; setGraphics ({ · with minimumDistance := n })
  | .INSTCTRL =>
    -- the first two only in the control value program, and the third also in that of a glyph (`tt_instructions#instruction-execution-control:1,2`)
    let selector ← pop
    let value ← pop
    let program := (← read).program
    if program = .controlValue then
      if selector = 1 ∧ (value = 0 ∨ value = 1) then setGraphics ({ · with inhibitsGlyphs := value = 1 })
      if selector = 2 ∧ (value = 0 ∨ value = 2) then setGraphics ({ · with ignoresControlValueProgram := value = 2 })
    if program ≠ .font ∧ selector = 3 ∧ (value = 0 ∨ value = 4) then setGraphics ({ · with isNativeClearType := value = 4 })
  | .SCANCTRL => let n ← pop; setGraphics ({ · with scanControl := (n % 0x10000).toNat })
  | .SCANTYPE => let n ← pop; setGraphics ({ · with scanType := (n % 0x10000).toNat })
  | .SCVTCI => let n ← pop; setGraphics ({ · with controlValueCutIn := n })
  | .SSWCI => let n ← pop; setGraphics ({ · with singleWidthCutIn := n })
  | .SSW => let n ← pop; setGraphics ({ · with singleWidthValue := n })
  | .FLIPON => setGraphics ({ · with autoFlip := true })
  | .FLIPOFF => setGraphics ({ · with autoFlip := false })
  -- it was for an instruction that is no more
  | .SANGW => let _ ← pop
  | .SDB => let n ← pop; setGraphics ({ · with deltaBase := n })
  | .SDS => let n ← popNat; setGraphics ({ · with deltaShift := n })
  -- measuring (`tt_instructions#reading-and-writing-data`)
  | .GC => let p ← popNat; push (← if flags = 0 then do projected (← current g.zp2 p) else do projectedOriginal (← original g.zp2 p))
  | .SCFS =>
    let value ← pop
    let p ← popNat
    move g.zp2 p (value - (← projected (← current g.zp2 p)))
    -- a point of the twilight zone has no other original place than where it is put
    if g.zp2 = 0 then keepOriginal p
  | .MD =>
    let p₁ ← popNat
    let p₂ ← popNat
    let d ← if flags = 0 then projected (minus (← current g.zp0 p₂) (← current g.zp1 p₁))
      else projectedOriginal (minus (← original g.zp0 p₂) (← original g.zp1 p₁))
    -- a distance of a whole pixel is not one in the function that rounds with a vacuum form (`cleartype#typeman-talk-vacuformround`)
    push (if (← get).calls.any (·.known? = some .vacuform) then d + 1 else d)
  | .MPPEM => push (nearestOf (← ppemAlong g.projection))
  | .MPS => push (nearestOf ((← read).pointSize * 64))
  -- points on the curve and beside it (`tt_instructions#managing-outlines`)
  | .FLIPPT => forLoop fun p => flip g.zp0 p none
  | .FLIPRGON | .FLIPRGOFF =>
    let high ← popNat
    let low ← popNat
    -- the first number without a point ends it
    for p in [low : high + 1] do
      pay 1
      flip g.zp0 p (some (i = .FLIPRGON))
  -- shifts by the move of a reference point
  | .SHP =>
    let (_, _, d) ← shiftOf flags
    forLoop fun p => move g.zp2 p d
  | .SHC =>
    let (z, r, d) ← shiftOf flags
    let contour ← popNat
    let ends := (← zone g.zp2).ends
    let some last := ends[contour]? | stop "a contour that is not there"
    let first := if contour = 0 then 0 else ends[contour - 1]! + 1
    for p in [first : last + 1] do if ¬(z = g.zp2 ∧ p = r) then move g.zp2 p d
  | .SHZ =>
    let (z, r, d) ← shiftOf flags
    let e ← popZone
    for p in List.range (← zone e).current.size do if ¬(z = e ∧ p = r) then move e p d
  | .SHPIX =>
    let amount ← pop
    forLoop fun p => do
      if ← isDeltaKept g.zp2 p then
        let own ← current g.zp2 p
        put g.zp2 p (own.1 + nearest (amount * g.freedom.1) 0x4000, own.2 + nearest (amount * g.freedom.2) 0x4000)
  | .MSIRP =>
    let d ← pop
    let p ← popNat
    if g.zp1 = 0 then beginAt p (← original g.zp0 g.rp0) d
    let (before, now) ← distances p
    -- with ClearType an old font gets the distance of the outline when both are not near (`cleartype#msirp-and-cvt-cut-in`)
    let d := if (← isOldClearType) && (← isAlongClearType g.projection) && before ≠ 0 && (d - before).natAbs > (← controlValueCutIn) then before else d
    move g.zp1 p (d - now)
    setReferences p (flags = 1)
  -- absolute moves (`tt_instructing_glyphs#moving-points`)
  | .MDAP =>
    let p ← popNat
    let now ← projected (← current g.zp0 p)
    let new ← if flags = 1 then round now else pure now
    move g.zp0 p (new - now)
    setGraphics ({ · with rp0 := p, rp1 := p })
  | .MIAP =>
    let value ← controlValue (← popNat)
    let p ← popNat
    if g.zp0 = 0 then beginAt p (0, 0) value
    let now ← projected (← current g.zp0 p)
    -- the page says "original position", and its cases 3 and 4 that this is where the point is before the instruction
    let value := if flags = 1 && (value - now).natAbs > (← controlValueCutIn) then now else value
    let new ← if flags = 1 then round value else pure value
    move g.zp0 p (new - now)
    setGraphics ({ · with rp0 := p, rp1 := p })
  -- relative moves (`tt_instructions#move-direct-relative-point:1`)
  | .MDRP =>
    let p ← popNat
    let (before, now) ← distances p
    let d ← round ((← singleWidth? before).getD before) (flags % 4) (flags.testBit 2)
    let d ← if flags.testBit 3 then atLeast before d else pure d
    move g.zp1 p (d - now)
    setReferences p (flags.testBit 4)
  | .MIRP =>
    let own ← controlValue (← popNat)
    let one? ← singleWidth? own
    let value := one?.getD own
    let p ← popNat
    if g.zp1 = 0 then beginAt p (← original g.zp0 g.rp0) value
    let (before, now) ← distances p
    -- the sign of the measured distance, if signs do not count (`tt_instructing_glyphs#managing-the-direction-of-distances`)
    let value := if g.autoFlip && ((before < 0 && value > 0) || (before > 0 && value < 0)) then -value else value
    -- the cut-in counts with the flag, and for an old font with ClearType always (`cleartype#unrounded-mirp-and-cvt-cut-in`)
    let isCut := flags.testBit 2 || ((← isOldClearType) && (← isAlongClearType g.projection))
    -- the value for one width is used rather than both others
    let value := if isCut && one?.isNone && (value - before).natAbs > (← controlValueCutIn) then before else value
    let d ← round value (flags % 4) (flags.testBit 2)
    let d ← if flags.testBit 3 then atLeast before d else pure d
    move g.zp1 p (d - now)
    setReferences p (flags.testBit 4)
  | .ALIGNRP => forLoop fun p => do move g.zp1 p (-(← distances p).2)
  | .ISECT =>
    let b₁ ← popNat
    let b₀ ← popNat
    let a₁ ← popNat
    let a₀ ← popNat
    let p ← popNat
    let (a₀, a₁, b₀, b₁) := (← current g.zp1 a₀, ← current g.zp1 a₁, ← current g.zp0 b₀, ← current g.zp0 b₁)
    let (a, b) := (minus a₁ a₀, minus b₁ b₀)
    let cross := a.1 * b.2 - a.2 * b.1
    let own : Vector :=
      if cross = 0 then (nearest (a₀.1 + a₁.1 + b₀.1 + b₁.1) 4, nearest (a₀.2 + a₁.2 + b₀.2 + b₁.2) 4)
      else
        let t : Rat := ((b₀.1 - a₀.1) * b.2 - (b₀.2 - a₀.2) * b.1 : Int) / (cross : Rat)
        (a₀.1 + nearestOf (t * a.1), a₀.2 + nearestOf (t * a.2))
    put g.zp2 p own false
    touchBoth g.zp2 p
  | .ALIGNPTS =>
    let p₁ ← popNat
    let p₂ ← popNat
    let half := nearest (← projected (minus (← current g.zp0 p₂) (← current g.zp1 p₁))) 2
    let whole ← projected (minus (← current g.zp0 p₂) (← current g.zp1 p₁))
    move g.zp1 p₁ half
    move g.zp0 p₂ (half - whole)
  | .IP =>
    -- the proportion of the original outline between two reference points (`tt_instructions#interpolate-point-by-the-last-relative-stretch:1`)
    let (o₁, o₂) := (← original g.zp0 g.rp1, ← original g.zp1 g.rp2)
    let (c₁, c₂) := (← current g.zp0 g.rp1, ← current g.zp1 g.rp2)
    let before ← projectedOriginal (minus o₂ o₁)
    let after ← projected (minus c₂ c₁)
    forLoop fun p => do
      let own ← projectedOriginal (minus (← original g.zp2 p) o₁)
      let now ← projected (minus (← current g.zp2 p) c₁)
      -- with both at one place it is not valid, and the point keeps its distance from the first one
      let new := if before = 0 then own else nearestOf ((own * after : Int) / (before : Rat))
      move g.zp2 p (new - now)
  | .UTP =>
    let p ← popNat
    let z ← zone g.zp0
    let some (x, y) := z.touched[p]? | stop "a point that is not there"
    setZone g.zp0 { z with touched := z.touched.set! p (x && g.freedom.1 = 0, y && g.freedom.2 = 0) }
  | .IUP =>
    if g.zp2 = 0 then stop "an interpolation of the twilight zone"
    let z ← zone 1
    pay z.current.size
    let isX := flags = 1
    let of (all : Array Vector) : Array Int := all.map fun v => if isX then v.1 else v.2
    let (before, after) := (of z.original, of z.current)
    let new := interpolate z.ends after (z.touched.map fun t => if isX then t.1 else t.2) fun one other p => between (before[one]!, after[one]!) (before[other]!, after[other]!) before[p]!
    setZone 1 { z with current := z.current.mapIdx fun k v => if isX then (new[k]!, v.2) else (v.1, new[k]!) }
    modify fun m => { m with interpolated := (m.interpolated.1 || isX, m.interpolated.2 || !isX) }
  -- exceptions
  | .DELTAP1 => movesAt 0
  | .DELTAP2 => movesAt 1
  | .DELTAP3 => movesAt 2
  | .DELTAC1 => changesAt 0
  | .DELTAC2 => changesAt 1
  | .DELTAC3 => changesAt 2
  -- the stack (`tt_instructions#managing-the-stack`)
  | .DUP => let e ← pop; push e; push e
  | .POP => let _ ← pop
  | .CLEAR => modify fun m => { m with stack := [], height := 0 }
  | .SWAP => let e₂ ← pop; let e₁ ← pop; push e₂; push e₁
  | .DEPTH => push (← get).height
  | .CINDEX | .MINDEX =>
    let k ← popNat
    pay k
    let { stack, height, .. } ← get
    if k = 0 ∨ k > height then stop "an element that the stack does not have"
    if i = .MINDEX then modify fun m => { m with stack := stack.eraseIdx (k - 1), height := height - 1 }
    push (stack[k - 1]!)
  | .ROLL => let a ← pop; let b ← pop; let c ← pop; push b; push a; push c
  -- the order (`tt_instructions#managing-the-flow-of-control`)
  | .IF => if !isTrue (← pop) then skipTo [.ELSE, .EIF] (← get).cursor.code.size 0
  | .ELSE => skipTo [.EIF] (← get).cursor.code.size 0
  | .EIF => pure ()
  | .JROT => let e ← pop; let offset ← pop; if isTrue e then jumpBy offset
  | .JMPR => jumpBy (← pop)
  | .JROF => let e ← pop; let offset ← pop; if !isTrue e then jumpBy offset
  -- comparing (`tt_instructions#logical-functions`)
  | .LT => compare (· < ·)
  | .LTEQ => compare (· ≤ ·)
  | .GT => compare (· > ·)
  | .GTEQ => compare (· ≥ ·)
  | .EQ => compare (· = ·)
  | .NEQ => compare (· ≠ ·)
  | .ODD => push ((← round (← pop)) / 64 % 2)
  | .EVEN => push (1 - (← round (← pop)) / 64 % 2)
  | .AND => compare fun a b => isTrue a && isTrue b
  | .OR => compare fun a b => isTrue a || isTrue b
  | .NOT => compute₁ fun e => if isTrue e then 0 else 1
  -- numbers in 1/64 (`tt_instructions#arithmetic-and-math-instructions`)
  | .ADD => compute fun n₂ n₁ => return n₂ + n₁
  | .SUB => compute fun n₂ n₁ => return n₂ - n₁
  | .DIV => compute fun n₂ n₁ => if n₁ = 0 then stop "a division by 0" else return (n₂ * 64).tdiv n₁
  | .MUL => compute fun n₂ n₁ => return nearest (n₂ * n₁) 64
  | .ABS => compute₁ fun n => n.natAbs
  | .NEG => compute₁ fun n => -n
  | .FLOOR => compute₁ fun n => n / 64 * 64
  | .CEILING => compute₁ fun n => -(-n / 64) * 64
  | .MAX => compute fun a b => return max a b
  | .MIN => compute fun a b => return min a b
  | .ROUND => push (← round (← pop) flags)
  | .NROUND => push (← round (← pop) flags false)
  -- functions (`tt_instructions#defining-and-using-functions-and-instructions`)
  | .FDEF =>
    mustDefine
    let f ← popNat
    if f ≥ (← read).numFunctions then stop "a function with too large a number"
    let own ← define
    modify fun m => { m with functions := (f, own) :: m.functions.filter (·.1 ≠ f) }
  | .ENDF =>
    match (← get).calls with
    | [] => stop "an end without a function"
    | c :: rest =>
      if c.times > 1 then modify fun m => { m with cursor := c.own.body, calls := { c with times := c.times - 1 } :: rest }
      else modify fun m => { m with cursor := c.back, calls := rest }
  | .CALL => let f ← popNat; call (some f) (← function f) 1
  | .LOOPCALL =>
    let f ← popNat
    let count ← pop
    call (some f) (← function f) (if count < 0 then 0 else count.toNat)
  | .IDEF =>
    mustDefine
    let opcode := ((← pop) % 0x100).toNat
    let own ← define
    -- only a code that no instruction has can get one
    if (Instruction.of? opcode).isNone || opcode = 0x91 then modify fun m => { m with definitions := (opcode, own) :: m.definitions.filter (·.1 ≠ opcode) }
  | .DEBUG => let _ ← pop
  | .GETINFO => push (← information ((← pop) % 0x100000000).toNat)
  | .GETVARIATION => for x in (← read).axes do push x
where
  setOriginal (p : Nat) (v : Vector) : Run Unit := do
    if p ≥ (← get).twilight.original.size then stop "a point that is not there"
    modify fun m => { m with twilight := { m.twilight with original := m.twilight.original.set! p (wrap v.1, wrap v.2) } }
  keepOriginal (p : Nat) : Run Unit := do setOriginal p (← current 0 p)
  /-- A point of the twilight zone has no original place of its own. It begins where the instruction says, before that is rounded or compared with anything: as far
  from another place as its number, on the projection vector (`docs/open-points.md`). -/
  beginAt (p : Nat) (start : Vector) (distance : Int) : Run Unit := do
    setOriginal p (← movedBy start distance)
    put 0 p (← original 0 p) false
  flip (k p : Nat) (to? : Option Bool) : Run Unit := do
    let z ← zone k
    let some own := z.isOn[p]? | stop "a point that is not there"
    setZone k { z with isOn := z.isOn.set! p (to?.getD !own) }
  touchBoth (k p : Nat) : Run Unit := do
    let z ← zone k
    setZone k { z with touched := z.touched.set! p (true, true) }
  movesAt (range : Nat) : Run Unit := forExceptions range fun p distance => do
    let k := (← graphics).zp0
    if ← isDeltaKept k p then move k p distance
  changesAt (range : Nat) : Run Unit := forExceptions range fun n distance => do setControlValue n ((← controlValue n) + distance)

/-- Whether there is an instruction for a code. `GETVARIATION` came with version 42, and it is none for a font without axes: one that was made of an instance of
another font says with a definition of its own which place it had (`tt_instructions#get-variation:3,4`). -/
def isKnown (opcode : Nat) : Run Bool := do
  let env ← read
  return (Instruction.of? opcode).any fun (i, _) => i ≠ .GETVARIATION || (env.rendering.version ≥ 42 && !env.axes.isEmpty)

/-- One step: the next instruction, or the last definition that a font has for its code (`tt_instructions#instruction-definition`). A code that nobody knows
stops the program. -/
def step : Run Unit := do
  pay 1
  let opcode ← nextByte
  match Instruction.of? opcode, ← isKnown opcode with
  | some (i, flags), true => i.run flags
  | _, _ => match (← get).definitions.find? (·.1 = opcode) with
    | some (_, own) => call none own 1
    | none => stop "an instruction that is not there"

/-- A program to its end (`ttch01#the-truetype-interpreter`): instruction after instruction until there is none. Each takes some of the work, so the
fuel does not run out before it. -/
def runAll : (fuel : Nat) → Run Unit
  | 0 => throw (.limit "work of the instructions of a glyph")
  | fuel + 1 => do
    let m ← get
    if m.cursor.offset ≥ m.cursor.code.size then
      if m.calls.isEmpty then return else stop "a function without its end"
    step
    runAll fuel

/-- A program with an empty stack (`ttch01#using-instructions`). -/
def runProgram (code : Bytes) : Run Unit := do
  modify fun m => { m with stack := [], height := 0, cursor := { code }, calls := [], interpolated := (false, false), isLineProjection := false }
  runAll ((← get).work + 1)

end Fonts.TrueType
