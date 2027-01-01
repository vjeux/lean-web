import Fonts.Interpreter.Engine.Points
import Fonts.Interpreter.Run

/-!
# What engines do with instructions

FreeType and skrifa run the programs of all fonts that there are, and these are not always as the pages say: they name points, entries and functions that are not there, take more from the stack than it has, and
jump out of themselves. The pages call such a program broken; the engines go on behind most of it, FreeType behind more than skrifa. And what the pages leave open, or say otherwise, both have in ways of their own
(`docs/disagreements.md`). These are the instructions in which something of that is to be seen; the others are those of the pages (`Interpreter.Run`).

A program that cannot go on ends there, and what it has moved by then stays (`Interpreter.Engine.Fit`).
-/

namespace Fonts.TrueType.Engine

/-! ## The order -/

/-- A jump from the instruction itself. None goes to where it is: that is a fault in skrifa, and in FreeType when there is nothing left on the stack. In FreeType one out of the program or of the function is a fault,
and in skrifa the program ends there. -/
def jumpBy (offset : Int) : Run Unit := do
  let (m, env, isFreeType) := (← get, ← read, ← isFreeType)
  let target := (m.cursor.offset : Int) - 1 + offset
  if offset = 0 && (!isFreeType || m.height = 0) then stop "a jump to itself"
  if isFreeType && (target < 0 || m.calls.head?.any fun c => (c.own.last : Int) < target) then stop "a jump out of the program"
  if offset < 0 then
    if m.kept.returns ≥ env.allowed.loops then throw (.limit "jumps back in a program")
    modify fun m => { m with kept.returns := m.kept.returns + 1 }
  setCursor (if target < 0 then m.cursor.code.size else target.toNat)
where setCursor (offset : Nat) : Run Unit := modify fun m => { m with cursor := { m.cursor with offset } }

/-- From one definition to its end, in which no other one begins. -/
def define : Run Definition := do
  let start := (← get).cursor
  let own ← TrueType.define
  let rec isSimple : (fuel offset : Nat) → Bool
    | 0, _ => true
    | fuel + 1, offset =>
      offset ≥ own.last || match (start.code.u8 offset).toOption with
        | some 0x2C | some 0x89 => false
        | some 0x40 => isSimple fuel (offset + 2 + (start.code.u8 (offset + 1)).toOption.getD 0)
        | some 0x41 => isSimple fuel (offset + 2 + 2 * (start.code.u8 (offset + 1)).toOption.getD 0)
        | some code => isSimple fuel (offset + 1 + if 0xB0 ≤ code ∧ code < 0xB8 then code - 0xAF else if 0xB8 ≤ code ∧ code < 0xC0 then 2 * (code - 0xB7) else 0)
        | none => true
  if !isSimple start.code.size start.offset then stop "a definition inside of another one"
  return own

def call (number? : Option Nat) (own : Definition) (times : Nat) : Run Unit := do
  if (← get).calls.length ≥ 32 then throw (.limit "functions inside of each other")
  if times ≠ 0 then modify fun m => { m with cursor := own.body, calls := { back := m.cursor, number?, own, times } :: m.calls }

/-! ## Answers -/

/-- What `GETINFO` answers: that a font has axes where the page has that a scaler knows of them, that stripes lie where the page has the smoothing, and nothing of a glyph that is turned or stretched. -/
def information (selector : Nat) : Run Nat := do
  let env ← read
  let r := env.rendering
  let answers : List (Nat × Bool) := [(3, !env.axes.isEmpty), (5, r.isGrayscale && !r.isClearType), (6, r.isClearType), (8, r.isClearType && r.isVertical), (10, r.isClearType),
    (11, r.isClearType && r.isSymmetric), (12, r.isClearType && r.isGrayClearType)]
  let bits := (answers.filter fun (asked, isSo) => selector.testBit asked && isSo).map fun (asked, _) => 2 ^ (asked + 7)
  return bits.foldl (· + ·) (if selector.testBit 0 then r.version else 0)

/-! ## Instructions -/

private def setReferences (p : Nat) : Run Unit := setGraphics ({ · with rp0 := p, rp1 := p })

/-- What an instruction does. `flags` counts the bits in the brackets behind its name. -/
def run (i : Instruction) (flags : Nat) : Run Unit := do
  let (g, env, r, isFreeType) := (← graphics, ← read, ← numbers, ← isFreeType)
  match i with
  -- what is not there is 0, and is not written
  | .RS => let k ← popNat; push (((← get).storage[k]?.getD none).getD 0)
  | .WS => let value ← pop; let k ← popNat; modify fun m => { m with storage := m.storage.modify k fun _ => some value }
  | .WCVTP => let value ← pop; let k ← popNat; let own ← keptValue value; changeControlValue k fun _ => own
  | .WCVTF => let value ← pop; let k ← popNat; let own ← scaled value; changeControlValue k fun _ => own
  | .RCVT => push ((← controlValue? (← popNat)).getD 0)
  -- vectors
  | .SPVTL | .SFVTL | .SDPVTL =>
    let p₁ ← popPoint
    let p₂ ← popPoint
    if !(← hasPoint g.zp2 p₁) || !(← hasPoint g.zp1 p₂) then return ← lacks
    let (dual, isLine) := lineOf r (← original g.zp2 p₁) (← original g.zp1 p₂) (flags = 1)
    -- for FreeType a line of one point has no right angle, also not in the other outline
    let (own, _) := lineOf r (← current g.zp2 p₁) (← current g.zp1 p₂) (flags = 1 && (i ≠ .SDPVTL || isLine || !isFreeType))
    if i = .SFVTL then setVectors none (some own) else setVectors (some own) none
    if i = .SDPVTL then setGraphics ({ · with dual? := some dual })
  | .SPVFS | .SFVFS =>
    let y ← pop
    let x ← pop
    let low (v : Int) : Int := (v + 0x8000) % 0x10000 - 0x8000
    let v := (low x, low y)
    -- one without a length leaves the vector
    if i = .SPVFS then setVectors (some (if v = (0, 0) then g.projection else unit v)) none else setVectors none (some (if v = (0, 0) then g.freedom else unit v))
  -- reference points and zones
  | .SRP0 => let p ← popPoint; setGraphics ({ · with rp0 := p })
  | .SRP1 => let p ← popPoint; setGraphics ({ · with rp1 := p })
  | .SRP2 => let p ← popPoint; setGraphics ({ · with rp2 := p })
  | .SZP0 | .SZP1 | .SZP2 | .SZPS =>
    let k := wrap (← pop)
    if k ≠ 0 ∧ k ≠ 1 then return ← lacks
    let of (own : Instruction) (before : Nat) : Nat := if i = own ∨ i = .SZPS then k.toNat else before
    setGraphics fun g => { g with zp0 := of .SZP0 g.zp0, zp1 := of .SZP1 g.zp1, zp2 := of .SZP2 g.zp2 }
  -- rounding
  | .SROUND | .S45ROUND =>
    let n := ((← pop) % 0x100).toNat
    setGraphics ({ · with rounding? := some (roundState (if i = .SROUND then 0x4000 else 0x2D41) n) })
  | .ROUND => push (← roundDistance (← pop))
  -- skrifa does nothing at all, also when the stack has no number
  | .NROUND => if isFreeType then push (← pop)
  | .ODD => push ((← round (← pop)) / 64 % 2)
  | .EVEN => push (1 - (← round (← pop)) / 64 % 2)
  -- the graphics state
  | .SLOOP =>
    let n ← pop
    if n < 0 then stop "a number below 0 for a count"
    setGraphics ({ · with loop := min n.toNat 0xFFFF })
  | .INSTCTRL =>
    let selector ← pop
    let value ← pop
    if ¬(1 ≤ selector ∧ selector ≤ 3) ∨ value ≠ 0 ∧ value ≠ 2 ^ (selector.toNat - 1) then return
    match env.program with
    | .font => pure ()
    | .controlValue =>
      setGraphics fun g => match selector with
        | 1 => { g with inhibitsGlyphs := value ≠ 0 }
        | 2 => { g with ignoresControlValueProgram := value ≠ 0 }
        | _ => { g with isNativeClearType := value ≠ 0 }
    | .glyph _ =>
      if selector ≠ 3 then return
      -- for FreeType the interpolations have not run then, and its older version knows nothing of this
      if isFreeType && env.rendering.version ≥ 40 then modify fun m => { m with kept.isBackward := value = 0, interpolated := (false, false) }
      if !isFreeType && !env.rendering.isLinear then modify fun m => { m with kept.isBackward := value = 0 }
  | .SCANCTRL =>
    -- a word whose conditions are not met leaves what was there
    let n := ((← pop) % 0x10000).toNat
    let (least, ppem) := (n % 0x100, mostPixels env)
    let isOn := if least = 0 then false else least = 0xFF || (g.scanControl ≠ 0 || n.testBit 8 && ppem ≤ least) && !(n.testBit 11 && ppem > least)
    setGraphics ({ · with scanControl := if isOn then 0x1FF else 0 })
  | .SCANTYPE =>
    let n ← pop
    if n ≥ 0 || !isFreeType then setGraphics ({ · with scanType := (n % 0x10000).toNat })
  | .SDB => let n ← pop; setGraphics ({ · with deltaBase := n % 0x10000 })
  | .SDS =>
    let n ← pop
    if n < 0 ∨ n > 6 then stop "a shift that is too far"
    setGraphics ({ · with deltaShift := n.toNat })
  -- measuring
  | .GC =>
    let p ← popNat
    push (← if !(← hasPoint g.zp2 p) then pure 0 else if flags = 0 then do projected (← current g.zp2 p) else do projectedOriginal (← original g.zp2 p))
  | .SCFS =>
    let value ← pop
    let p ← popPoint
    if !(← hasPoint g.zp2 p) then return ← lacks
    move g.zp2 p (cut r (value - (← projected (← current g.zp2 p))))
    if g.zp2 = 0 then begin_ p (← current 0 p)
  | .MD =>
    let p₁ ← popPoint
    let p₂ ← popPoint
    push (← if !(← hasPoint g.zp0 p₂) || !(← hasPoint g.zp1 p₁) then pure 0 else if flags = 0 then distance g.zp0 p₂ g.zp1 p₁ else originalDistance g.zp0 p₂ g.zp1 p₁)
  | .MPPEM => push (← measuredPpem)
  -- FreeType's version 35 has the same for both
  | .MPS => push (← if isFreeType && env.rendering.version < 40 then measuredPpem else pure (nearestOf (env.pointSize * 64)))
  -- points on the curve and beside it, which are those of the glyph whatever the zone is
  | .FLIPPT =>
    let all ← popPoints
    if (← frozen).2 then return
    for p in all do flip p none
  | .FLIPRGON | .FLIPRGOFF =>
    let high ← popPoint
    let low ← popPoint
    if high = 2 ^ 64 - 1 then stop "a range without an end"
    if (← frozen).2 then return
    let count := (← zone 1).current.size
    if high ≥ count ∨ (if isFreeType then low ≥ count else low > high + 1) then return ← lacks
    for p in [low : high + 1] do flip p (some (i = .FLIPRGON))
  -- shifts by the move of a reference point
  | .SHP =>
    let d? ← shiftOf? flags
    if d?.isNone && !isFreeType then stop "a point that is not there"
    let isThere := (← get).height ≥ g.loop
    let all ← popPoints 32
    match d? with
    | some (_, _, d) => for p in all do if ← hasPoint g.zp2 p then shift g.zp2 p d else lacks
    -- FreeType leaves the loop then
    | none => if isThere then setGraphics ({ · with loop := g.loop })
  | .SHC =>
    let contour ← popPoint
    -- the twilight zone has one contour, of all its points
    let z ← zone g.zp2
    let ends := if g.zp2 = 0 then #[z.current.size - 1] else z.ends
    let some last := ends[contour]? | return
    let some (k, q, d) ← shiftOf? flags | return ← lacks
    let first := if contour = 0 then 0 else ends[contour - 1]! + 1
    for p in [first : last + 1] do if ¬(k = g.zp2 ∧ q = p) then shift g.zp2 p d
  | .SHZ =>
    let e := wrap (← pop)
    if e ≠ 0 ∧ e ≠ 1 then return ← lacks
    let some (k, q, d) ← shiftOf? flags | return ← lacks
    -- skrifa takes the zone of `zp2` whatever the number is. The phantom points stay, and none is touched
    let e := if isFreeType then e.toNat else g.zp2
    for p in List.range ((← zone e).current.size - if e = 1 then 4 else 0) do if ¬(k = e ∧ q = p) then shift e p d false
  | .SHPIX =>
    let amount ← pop
    let all ← popPoints 32
    -- with the twilight zone for any of the three nothing is kept back
    let isKept := (← get).kept.isBackward && g.zp0 ≠ 0 && g.zp1 ≠ 0 && g.zp2 ≠ 0
    let by_ := (times r amount g.freedom.1 0x4000, times r amount g.freedom.2 0x4000)
    for p in all do
      if isKept && (← frozen).2 then pure ()
      else if !(← hasPoint g.zp2 p) then lacks
      else if !isKept || (← isDeltaKept g.zp2 p) then shift g.zp2 p by_
  | .MSIRP =>
    let d ← pop
    let p ← popPoint
    if !(← hasPoint g.zp1 p) || !(← hasPoint g.zp0 g.rp0) then return
    -- skrifa moves the original place that the point had, and not that of the reference point
    if g.zp1 = 0 then begin_ p (← movedBy (← if isFreeType then original g.zp0 g.rp0 else original g.zp1 p) d)
    move g.zp1 p (cut r (d - (← distance g.zp1 p g.zp0 g.rp0)))
    setBehind p (flags = 1)
  -- absolute moves
  | .MDAP =>
    let p ← popPoint
    if ← hasPoint g.zp0 p then
      let now ← projected (← current g.zp0 p)
      move g.zp0 p (cut r ((← roundDistance now (flags = 1)) - now))
      setReferences p
    else if !isFreeType then setReferences p
  | .MIAP =>
    let value? ← controlValue? (← popNat)
    let p ← popPoint
    match value?, ← hasPoint g.zp0 p with
    | some value, true =>
      if g.zp0 = 0 then begin_ p (times r value g.freedom.1 0x4000, times r value g.freedom.2 0x4000)
      let now ← projected (← current g.zp0 p)
      let value := if flags = 1 && (cut r (value - now)).natAbs > (← controlValueCutIn) then now else value
      move g.zp0 p (cut r ((← roundDistance value (flags = 1)) - now))
    | _, _ => lacks
    setReferences p
  -- relative moves, which set the reference points in any case
  | .MDRP =>
    let p ← popPoint
    if (← hasPoint g.zp1 p) && (← hasPoint g.zp0 g.rp0) then
      let before ← originalDistance g.zp1 p g.zp0 g.rp0
      let before := (← singleWidth? before).getD before
      let d ← roundDistance before (flags.testBit 2)
      let d ← if flags.testBit 3 then atLeast before d else pure d
      move g.zp1 p (cut r (d - (← distance g.zp1 p g.zp0 g.rp0)))
    setBehind p (flags.testBit 4)
  | .MIRP =>
    let entry ← pop
    let p ← popPoint
    -- the entry -1 has 0
    let value? ← if entry = -1 then pure (some 0) else controlValue? (entry % 2 ^ 64).toNat
    if let (some value, true, true) := (value?, ← hasPoint g.zp1 p, ← hasPoint g.zp0 g.rp0) then
      let value := (← singleWidth? value).getD value
      if g.zp1 = 0 then
        let start ← original g.zp0 g.rp0
        -- skrifa takes the parts of the vector for numbers with 16 bits behind the point here, and so a quarter of the distance
        let part (x : Int) : Int := times r value x (if isFreeType then 0x4000 else 0x10000)
        begin_ p (start.1 + part g.freedom.1, start.2 + part g.freedom.2)
      let before ← projectedOriginal (minus r (← original g.zp1 p) (← original g.zp0 g.rp0))
      -- 0 has the sign of what is above it
      let value := if g.autoFlip && (before < 0 : Bool) ≠ (value < 0 : Bool) then cut r (-value) else value
      -- nothing is between two zones
      let value := if flags.testBit 2 && g.zp0 = g.zp1 && (cut r (value - before)).natAbs > (← controlValueCutIn) then before else value
      let d ← roundDistance value (flags.testBit 2)
      let d ← if flags.testBit 3 then atLeast before d else pure d
      move g.zp1 p (cut r (d - (← distance g.zp1 p g.zp0 g.rp0)))
    setBehind p (flags.testBit 4)
  | .ALIGNRP =>
    for p in ← popPoints do
      if (← hasPoint g.zp1 p) && (← hasPoint g.zp0 g.rp0) then move g.zp1 p (cut r (-(← distance g.zp1 p g.zp0 g.rp0))) else lacks
  | .ISECT =>
    let b₁ ← popPoint
    let b₀ ← popPoint
    let a₁ ← popPoint
    let a₀ ← popPoint
    let p ← popPoint
    if !(← hasPoint g.zp1 a₀) || !(← hasPoint g.zp1 a₁) || !(← hasPoint g.zp0 b₀) || !(← hasPoint g.zp0 b₁) || !(← hasPoint g.zp2 p) then return ← lacks
    put g.zp2 p (meeting r (← current g.zp1 a₀) (← current g.zp1 a₁) (← current g.zp0 b₀) (← current g.zp0 b₁)) (true, true)
  | .ALIGNPTS =>
    -- the zones are the other way round than on the page, and both points move by the same, which is cut
    let p₂ ← popPoint
    let p₁ ← popPoint
    if !(← hasPoint g.zp1 p₁) || !(← hasPoint g.zp0 p₂) then return ← lacks
    let half := (← distance g.zp0 p₂ g.zp1 p₁).tdiv 2
    move g.zp1 p₁ half
    move g.zp0 p₂ (-half)
  | .IP =>
    let (isFirst, isSecond) := (← hasPoint g.zp0 g.rp1, ← hasPoint g.zp1 g.rp2)
    -- skrifa does nothing without both, and leaves the points on the stack
    if !isFreeType && !(isFirst && isSecond) then return ← setGraphics ({ · with loop := 1 })
    let all ← popPoints 32
    if !isFirst then return
    let one ← current g.zp0 g.rp1
    -- with a zone of its own for any of the three there are no units to measure in
    let isApart := g.zp0 = 0 ∨ g.zp1 = 0 ∨ g.zp2 = 0
    let distanceOf (k p : Nat) : Run Int := do
      if isApart then projectedOriginal (minus r (← original k p) (← original g.zp0 g.rp1)) else originalDistance k p g.zp0 g.rp1 true
    let (before, after) ← if isSecond then do pure (← distanceOf g.zp1 g.rp2, ← distance g.zp1 g.rp2 g.zp0 g.rp1) else pure (0, 0)
    for p in all do
      if ← hasPoint g.zp2 p then
        let own ← distanceOf g.zp2 p
        let now ← projected (minus r (← current g.zp2 p) one)
        let new := if before = 0 then own else share r own after before
        move g.zp2 p (cut r (new - now))
  | .UTP =>
    let p ← popPoint
    if !(← hasPoint g.zp0 p) then return ← lacks
    let z ← zone g.zp0
    setZone g.zp0 { z with touched := z.touched.modify p fun (x, y) => (x && g.freedom.1 = 0, y && g.freedom.2 = 0) }
  | .IUP =>
    if (← frozen).2 then return
    let isX := flags = 1
    modify fun m => { m with interpolated := (m.interpolated.1 || m.kept.isBackward && isX, m.interpolated.2 || m.kept.isBackward && !isX) }
    let z ← zone 1
    let of (all : Array Vector) : Array Int := all.map fun v => if isX then v.1 else v.2
    let (before, now, units) := (of z.original, of z.current, of z.units)
    -- with one touched point the others go as far as that from where they are
    let placed (one other p : Nat) : Int :=
      if one = other then cut r (now[p]! + (now[one]! - before[one]!))
      else between r (units[one]!, before[one]!, now[one]!) (units[other]!, before[other]!, now[other]!) units[p]! before[p]!
    let new := interpolate z.ends now (z.touched.map fun t => if isX then t.1 else t.2) placed
    setZone 1 { z with current := z.current.mapIdx fun k v => if isX then (new[k]!, v.2) else (v.1, new[k]!) }
  -- exceptions
  | .DELTAP1 => movesAt 0
  | .DELTAP2 => movesAt 1
  | .DELTAP3 => movesAt 2
  | .DELTAC1 => changesAt 0
  | .DELTAC2 => changesAt 1
  | .DELTAC3 => changesAt 2
  -- the stack
  | .DUP => if (← get).height = 0 then push 0 else i.run flags
  | .CINDEX | .MINDEX =>
    if (← get).height = 0 then return ← lacks
    let k ← pop
    let { stack, height, .. } ← get
    if 0 < k ∧ k ≤ height then
      if i = .MINDEX then modify fun m => { m with stack := stack.eraseIdx (k.toNat - 1), height := height - 1 }
      return ← push (stack[k.toNat - 1]!)
    -- in skrifa the 0 itself is the first one from the top
    if !isFreeType && (k ≠ 0 ∨ i = .MINDEX ∧ height = 0) then stop "an element that the stack does not have"
    if !isFreeType && i = .MINDEX then let _ ← pop
    if !isFreeType || i = .CINDEX then push 0
  -- the order
  | .JROT => let e ← pop; let offset ← pop; if e ≠ 0 then jumpBy offset
  | .JMPR => jumpBy (← pop)
  | .JROF => let e ← pop; let offset ← pop; if e = 0 then jumpBy offset
  | .IF | .ELSE =>
    i.run flags
    if !isFreeType && (← get).kept.skips > 1000000 then throw (.limit "instructions that a program goes over")
  -- numbers
  | .DIV =>
    let n₁ ← pop
    let n₂ ← pop
    if n₁ = 0 then stop "a division by 0"
    push (share r n₂ 64 n₁ false)
  | .MUL => let n₁ ← pop; let n₂ ← pop; push (share r n₂ n₁ 64)
  -- functions: an engine counts them, and not how far their numbers go, which have 16 bits in FreeType
  | .FDEF =>
    mustDefine
    let f ← popNat
    let others := (← get).functions.filter (·.1 ≠ f)
    if others.length ≥ env.numFunctions ∨ isFreeType ∧ f > 0xFFFF then stop "more functions than a font says"
    let own ← define
    modify fun m => { m with functions := (f, own) :: others }
  | .IDEF =>
    mustDefine
    let code ← popNat
    let others := (← get).definitions.filter (·.1 ≠ code)
    if others.length ≥ env.allowed.instructions ∨ isFreeType ∧ code > 0xFF then stop "more instructions than a font says"
    let own ← define
    modify fun m => { m with definitions := (code, own) :: others }
  | .CALL => let f ← popNat; call (some f) (← function f) 1
  | .LOOPCALL =>
    let f ← popNat
    let count ← pop
    if count ≤ 0 && !isFreeType then return
    let own ← function f
    modify fun m => { m with kept.loops := m.kept.loops + count.toNat }
    if (← get).kept.loops > env.allowed.loops then throw (.limit "calls of a function in a program")
    call (some f) own count.toNat
  | .DEBUG =>
    if isFreeType then stop "an instruction for finding mistakes"
    let _ ← pop
  | .GETINFO => push (← information ((← pop) % 0x100000000).toNat)
  | _ => i.run flags
where
  /-- What the relative moves set at their end. -/
  setBehind (p : Nat) (isNew : Bool) : Run Unit := setGraphics fun g => { g with rp1 := g.rp0, rp2 := p, rp0 := if isNew then p else g.rp0 }
  flip (p : Nat) (to? : Option Bool) : Run Unit := do
    if !(← hasPoint 1 p) then return ← lacks
    let z ← zone 1
    setZone 1 { z with isOn := z.isOn.modify p fun own => to?.getD !own }
  movesAt (range : Nat) : Run Unit := do
    let k := (← graphics).zp0
    forExceptions range true fun p distance => do
      if (← hasPoint k p) && (!(← get).kept.isBackward || (← isDeltaKept k p)) then move k p distance
  /-- An exception adds to a control value as it is kept, and not as it is along the projection vector. -/
  changesAt (range : Nat) : Run Unit := forExceptions range false fun n distance => do
    if n ≥ (← get).controlValues.size then return ← lacks
    let more ← keptValue distance
    changeControlValue n (· + more)

/-! ## Programs -/

/-- One step: the next instruction, or the definition that a font has for its code. `GETVARIATION` is there for a font with axes, and so is 0x92, which gives 17; 0x7F does nothing, and takes a number in FreeType.
FreeType has only numbers of 0 for an instruction that takes more of them than there are. -/
def step : Run Unit := do
  let (m, env, isFreeType) := (← get, ← read, ← isFreeType)
  if m.work = 0 then throw (.limit "work of the instructions of a glyph")
  modify fun m => { m with work := m.work - 1 }
  let code ← nextByte
  let isVaried := !env.axes.isEmpty
  if code = 0x7F then
    if isFreeType then let _ ← pop
    return
  if code = 0x92 ∧ isVaried then return ← push 17
  match (Instruction.of? code).filter fun (i, _) => i ≠ .GETVARIATION || isVaried with
  | some (i, flags) =>
    let n := takes i
    if isFreeType && m.height < n then modify fun m => { m with stack := .replicate n 0, height := n }
    run i flags
  | none =>
    let some (_, own) := m.definitions.find? (·.1 = code) | stop "an instruction that is not there"
    call none own 1

/-- A program to its end. In skrifa that is so as well where a function was left by a jump, and a program with one instruction more than there can be has done it when it ends. -/
def runAll (step : Run Unit) : (fuel : Nat) → Run Unit
  | 0 => throw (.limit "work of the instructions of a glyph")
  | fuel + 1 => do
    let (m, isFreeType) := (← get, ← isFreeType)
    if m.cursor.offset ≥ m.cursor.code.size then
      if isFreeType && !m.calls.isEmpty then stop "a function without its end" else return
    step
    if !isFreeType && (← get).work = 0 then throw (.limit "work of the instructions of a glyph")
    runAll step fuel

/-- A program, which can have 1,000,000 instructions. The stack is empty but for the one for control values in skrifa, which begins with what the font program left. -/
def runProgram (code : Bytes) (keepsStack : Bool := false) (step : Run Unit := step) : Run Unit := do
  let work := if ← isFreeType then 1000000 else 1000001
  modify fun m => { m with
    stack := if keepsStack then m.stack else [], height := if keepsStack then m.height else 0, cursor := { code }, calls := [], interpolated := (false, false), work
    kept := { m.kept with loops := 0, returns := 0, skips := 0 } }
  runAll step (work + 1)

/-- What a program makes of a machine, and why it ended if that was not its end. FreeType lets it see no more points of the twilight zone than twice as many as there are points and control values, but always 30, and no
more than the program before it in the same glyph. -/
def execute (code : Bytes) (env : Env) (m : Machine) (keepsStack : Bool := false) (step : Run Unit := step) : Option Fault × Machine :=
  let z := m.twilight
  let most := if env.numbers = .freeType then min m.kept.mostTwilight (max 30 (2 * (m.glyph.current.size + m.controlValues.size))) else z.current.size
  let seen : Zone := if most ≥ z.current.size then z else { original := z.original.extract 0 most, current := z.current.extract 0 most, touched := z.touched.extract 0 most, isOn := z.isOn.extract 0 most }
  let (fault?, after) := match ((runProgram code keepsStack step).run env).run { m with twilight := seen, kept.mostTwilight := most } with
    | .ok _ m => (none, m)
    | .error fault m => (some fault, m)
  let rest {α : Type} (part whole : Array α) : Array α := part ++ whole.extract part.size whole.size
  let own := after.twilight
  (fault?, { after with twilight := { z with original := rest own.original z.original, current := rest own.current z.current, touched := rest own.touched z.touched } })

end Fonts.TrueType.Engine
