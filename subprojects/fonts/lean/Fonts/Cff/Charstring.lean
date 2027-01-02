import Fonts.Cff.Scaled
import Fonts.Outline

/-!
# Charstrings

The glyphs of a CFF font are programs: numbers go on a stack, and operators take them to draw lines and curves, to declare hints and to
compute (Adobe Technical Note #5177, whose section numbers these are; `CFF2` has fewer operators and two for variations,
`cff2#charstring`).

A program is run into the steps it takes, in order: the stems it declares, the masks, and the path. A program that the
format does not allow, or whose result it calls undefined, has none: what an engine makes of it is the engine's.
-/

namespace Fonts.Cff

/-- What a charstring does, one after the other. Coordinates are absolute. -/
inductive Step where
  /-- A horizontal stem, from its bottom edge to its top edge. A height of -20 or -21 means an edge hint (§4.3). -/
  | hstem (low high : Rat)
  /-- A vertical stem, from its left edge to its right edge. -/
  | vstem (low high : Rat)
  /-- Which of the stems count from here on, in the order they were declared. -/
  | hintmask (active : Array Bool)
  /-- Stems with a counter between them. -/
  | cntrmask (stems : Array Bool)
  /-- A new contour begins. -/
  | moveTo (x y : Rat)
  | lineTo (x y : Rat)
  | curveTo (x1 y1 x2 y2 x3 y3 : Rat)
  /-- The next two curves are a flex, which can be drawn as a line when it is less deep than so many hundredths of a
  pixel (§4.1, flex). -/
  | flex (depth : Rat)
deriving Repr, DecidableEq, Inhabited

/-! ## Random numbers -/

/-- A number above 0 and up to 1 (§4.4, random). -/
abbrev Fraction := { r : Rat // 0 < r ∧ r ≤ 1 }

/-- One of 65,536 fractions. -/
def Fraction.of (n : Fin 0x10000) : Fraction :=
  ⟨((n.val + 1 : Nat) : Rat) / (0x10000 : Nat), by
    have h : (0 : Rat) < (0x10000 : Nat) := by decide +kernel
    have hn : (0 : Rat) < (n.val + 1 : Nat) := by exact_mod_cast Nat.succ_pos n.val
    refine ⟨by rw [Rat.div_def]; exact Rat.mul_pos hn (Rat.inv_pos.mpr h), ?_⟩
    refine Rat.le_of_mul_le_mul_right ?_ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h), Rat.one_mul]
    exact_mod_cast n.isLt⟩

/-- What `random` gives when nobody says something else: the k-th number of a generator that begins at a seed. The text asks for a number
that seems random and does not say which. This is SplitMix64 (G. L. Steele, D. Lea and C. H. Flood, "Fast splittable pseudorandom number
generators", 2014), whose highest 16 bits count. -/
def pseudoRandom (seed : Int) (k : Nat) : Fraction :=
  let z : UInt64 := UInt64.ofInt seed + UInt64.ofNat (k + 1) * 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  .of (Fin.ofNat 0x10000 (z >>> 48).toNat)

/-- The square root of a number that is not negative: the number itself when it is rational, and else cut to 1/65536, which
is what a number in a charstring can hold (§3.2). -/
def root (a : Rat) : Rat :=
  let (n, d) := (a.num.toNat.sqrt, a.den.sqrt)
  if n * n = a.num.toNat ∧ d * d = a.den then mkRat n d
  else mkRat (Nat.sqrt (a.num.toNat * 0x100000000 / a.den)) 0x10000

/-- The root as an engine has it: FreeType the nearest number. skrifa has what FreeType did before: from half of the number on (from all of it below 10/65536) the middle between a number and the quotient by it, rounded
up, until that is the number itself, which is the nearest one or the next above it. -/
def rootOf (r : Rounding) (a : Rat) : Rat :=
  let square := a.num.toNat * 0x100000000 / a.den
  match r with
  | .exact => root a
  | .freeType => let k := square.sqrt; mkRat (if square > k * k + k then k + 1 else k) 0x10000
  | .skrifa => if square = 0 then 0 else mkRat (go square 100 (let n := square / 0x10000; if n < 10 then n else n / 2)) 0x10000
where
  go (square : Nat) : (fuel k : Nat) → Nat
    | 0, k => k
    | fuel + 1, k => let next := (k + (square + k / 2) / k + 1) / 2; if next = k then k else go square fuel next

/-! ## The interpreter -/

/-- What a charstring needs from outside. -/
structure Env where
  cff2 : Bool
  globalSubrs : Index
  localSubrs : Index
  /-- The numbers that `random` gives, one after the other. -/
  random : Nat → Fraction := pseudoRandom 0
  /-- CFF2: the scalar of each region that `vsindex` picks, for the instance that is drawn. -/
  scalars : Nat → Read (Array Rat)
  /-- Whose numbers it counts with. -/
  rounding : Rounding := .exact
  /-- How long a number can get, and how many bytes all masks can have. -/
  mostBits : Nat := mostBits
  mostMasks : Nat := mostOperators

/-- The parts of a charstring, in their order (§3.1; CFF2, "CharString organization"): horizontal stems, vertical ones,
counters, masks, and the path, in which there can be more masks.
[`cff2#charstring-organization/2,4-8`] -/
inductive Part where
  | horizontal | vertical | counters | masks | path
deriving DecidableEq, Inhabited

/-- The state of the interpreter.
[`cff2#paths/9`] -/
structure State where
  /-- The argument stack, its bottom first. -/
  stack : Array Rat := #[]
  x : Rat
  y : Rat
  /-- The first operator that clears the stack can have one number more, the width (§4.1, Note 4). It has come. -/
  widthDone : Bool
  /-- The width, as the difference from `nominalWidthX`. -/
  width? : Option Rat := none
  part : Part := .horizontal
  stems : Nat := 0
  steps : Array Step := #[]
  transient : Array (Option Rat) := #[]
  /-- How many random numbers have been used. -/
  drawn : Nat := 0
  /-- CFF2: which list of regions `blend` uses, and whether the charstring can still pick another one. -/
  vsindex : Nat := 0
  canPick : Bool := true
  /-- The scalars of that list, once a `blend` has used them. -/
  scalars? : Option (Array Rat) := none
  /-- How many bytes the masks had so far. -/
  masks : Nat := 0
  /-- The operators that declared stems, the last one first: `hstem`, `hstemhm`, `vstem` and `vstemhm`. -/
  stemOperators : List Nat := []
  /-- Whether a mask had a bit for a stem that is not there. -/
  hasStrayBits : Bool := false
  /-- `endchar` has come. -/
  ended : Bool := false
  /-- What `endchar` had before it when it stands for two glyphs in one (Appendix C): `adx ady bchar achar`. -/
  accent? : Option (Rat × Rat × Nat × Nat) := none
deriving Inhabited

namespace State

/-! ### The stack -/

/-- The top of the stack, and the state without it.
[`cff2#decoding-dict-and-charstring-data-using-a-stack/7`, `cff2#organization-of-the-cff2-table/36`] -/
def pop (s : State) : Read (Rat × State) :=
  match s.stack.back? with
  | some v => .ok (v, { s with stack := s.stack.pop })
  | none => throw "an operator without enough numbers"

/-- The integer on top of the stack. -/
def popInt (s : State) : Read (Int × State) := do
  let (v, s) ← s.pop
  if v.den ≠ 1 then throw "a number that has to be an integer"
  return (v.num, s)

/-- No operator puts more on the stack than fits (Appendix B; `cff2#stack-based-cff2-decoding`).
[`cff2#paths/2`, `cff2#stack-based-cff2-decoding/11`, `glyphformatcomparison#other-cff2-versus-cff-differences/11`] -/
def push (env : Env) (s : State) (v : Rat) : Read State :=
  if s.stack.size ≥ (if env.cff2 then 513 else Limit.stack) then throw "too many numbers on the stack"
  else return { s with stack := s.stack.push (← bounded env.mostBits v) }

/-- The numbers of an operator that takes all of the stack, if it can have so many: `takes` says how many. The width
comes before those of the first such operator (§4.1, Note 4).
[`cff2#stack-notation/1,12-16,18-20`] -/
def take (env : Env) (s : State) (takes : Nat → Bool) : Read (Array Rat × State) := do
  let n := s.stack.size
  let rest := { s with stack := #[], widthDone := true }
  if takes n then return (← addable env.mostBits s.stack, rest)
  if !s.widthDone ∧ n > 0 ∧ takes (n - 1) then
    return (← addable env.mostBits (s.stack.extract 1 n), { rest with width? := s.stack[0]? })
  throw "an operator with a wrong number of numbers"

/-! ### The path -/

def add (s : State) (step : Step) : State := { s with steps := s.steps.push step }

/-- Begin a contour.
[`cff2#paths/4`] -/
def move (s : State) (dx dy : Rat) : State :=
  let x := s.x + dx
  let y := s.y + dy
  { s with x, y, part := .path, steps := s.steps.push (.moveTo x y) }

/-- Draw a line by a vector.
[`cff2#paths/5,10`] -/
def line (s : State) (dx dy : Rat) : State :=
  let x := s.x + dx
  let y := s.y + dy
  { s with x, y, steps := s.steps.push (.lineTo x y) }

/-- Draw a curve: each vector is from the point before it.
[`cff2#paths/6,11,12`] -/
def curve (s : State) (dxa dya dxb dyb dxc dyc : Rat) : State :=
  let x1 := s.x + dxa
  let y1 := s.y + dya
  let x2 := x1 + dxb
  let y2 := y1 + dyb
  let x3 := x2 + dxc
  let y3 := y2 + dyc
  { s with x := x3, y := y3, steps := s.steps.push (.curveTo x1 y1 x2 y2 x3 y3) }

/-- A contour begins with a move (§4.1).
[`cff2#charstring-organization/9`] -/
def takePath (env : Env) (s : State) (takes : Nat → Bool) : Read (Array Rat × State) := do
  if s.part ≠ .path then throw "a path that does not begin with a move"
  s.take env takes

/-- Lines from numbers of any count: pairs from `first` on.
[`cff2#paths/7`] -/
def lines (s : State) (a : Array Rat) (first count : Nat) : State :=
  (List.range count).foldl (init := s) fun s k => s.line a[first + 2 * k]! a[first + 2 * k + 1]!

/-- Curves from groups of six numbers, from `first` on. -/
def curves (s : State) (a : Array Rat) (first count : Nat) : State :=
  (List.range count).foldl (init := s) fun s k =>
    let n (i : Nat) := a[first + 6 * k + i]!
    s.curve (n 0) (n 1) (n 2) (n 3) (n 4) (n 5)

/-! ### Hints -/

/-- Declare the stems of some pairs of numbers, each relative to the one before it (§4.3, hstem).
[`cff2#blended-stem-and-edge-hints/12`, `cff2#charstring-hint-operators/3,4,6,7,10-12,14-16,45,51,70-72`, `cff2#charstringindex/9`, `cff2#hints/4,6,7,23,25-27,29,30,32,43,56,60,62`] -/
def declare (env : Env) (s : State) (operator : Nat) (isHorizontal : Bool) (a : Array Rat) : Read State := do
  let (steps, _) := (List.range (a.size / 2)).foldl (init := (s.steps, (0 : Rat))) fun (steps, edge) k =>
    let low := edge + a[2 * k]!
    let high := low + a[2 * k + 1]!
    (steps.push (if isHorizontal then .hstem low high else .vstem low high), high)
  let stems := s.stems + a.size / 2
  -- Appendix B; CFF2 has no such limit
  if stems > Limit.stems ∧ !env.cff2 then throw "too many stems"
  return { s with stems, steps, part := if isHorizontal then .horizontal else .vertical, stemOperators := List.replicate (a.size / 2) operator ++ s.stemOperators }

end State

/-- `hstem`, `vstem` and the two for charstrings with masks. They come before everything else (§4.3). -/
def stems (env : Env) (s : State) (operator : Nat) (isHorizontal : Bool) : Read State := do
  unless s.part = .horizontal ∨ s.part = .vertical ∧ !isHorizontal do throw "a stem after what has to follow it"
  let (a, s) ← s.take env fun n => n ≥ 2 ∧ n % 2 = 0
  s.declare env operator isHorizontal a

/-- `hintmask` and `cntrmask`, before the bits. Numbers before the first of them are vertical stems whose operator was left out, which a
charstring with horizontal stems can do (§4.3, hintmask). Fonts leave it out without horizontal stems too, and the numbers can be nothing
else then.
[`cff2#charstring-hint-operators/52,53`, `cff2#hints/66`] -/
def beginMask (env : Env) (s : State) (isHint : Bool) : Read State := do
  let (a, s) ← s.take env (· % 2 = 0)
  let s ← if a.isEmpty then pure s else
    if s.part = .horizontal ∨ s.part = .vertical then s.declare env CharString.vstemhm false a
    else throw "numbers before a mask that are no stems"
  -- a mask is for a charstring with stems (§3.1)
  if s.stems = 0 then throw "a mask without stems"
  if isHint then return if s.part = .path then s else { s with part := .masks }
  if s.part = .masks ∨ s.part = .path then throw "counters after a mask"
  return { s with part := .counters }

/-- The bits of a mask, one for each stem, the highest bit of the first byte first, and whether one of those that are left is set: they have to be 0 (§4.3), and mean nothing when
they are not.
[`cff2#blended-stem-and-edge-hints/13`, `cff2#charstring-hint-operators/19,20,22,24-31,36,46,49,50,55-58,60-64,73,75,76,78,79,81,82`, `cff2#hints/5,11,17`, `errata#/14`] -/
def readMask (b : Bytes) (offset stems : Nat) : Read (Array Bool × Bool) := do
  let bits ← (List.range ((stems + 7) / 8 * 8)).mapM fun k => return (← b.u8 (offset + k / 8)).testBit (7 - k % 8)
  return ((bits.take stems).toArray, (bits.drop stems).any id)

/-! ## Operators -/

/-- What an operator leads to. -/
inductive Next where
  /-- Go on, so many bytes after the operator's first one. -/
  | go (bytes : Nat) (s : State)
  /-- Run a subroutine, and then go on. -/
  | call (subr : Bytes) (bytes : Nat) (s : State)
  /-- Go back to the caller. -/
  | back (s : State)
  /-- The glyph is done. -/
  | done (s : State)

/-- What is added to the number of a subroutine (§4.7; #5176 §16). Charstrings of type 1 have the numbers themselves, and `glyphSteps` refuses these.
[`cff2#subroutines/24-27`] -/
def bias (count : Nat) : Int :=
  if count < 1240 then 107 else if count < 33900 then 1131 else 32768

/-- The subroutine that a number means. What a number means that names none is not defined (§4.7). Appendix B allows `Limit.subroutines`
of them, and no INDEX of `CFF ` can have more (`Index.read_keepsTheLimit`).
[`cff2#charstring-subroutine-operators/2-4,7-9`, `cff2#organization-of-the-cff2-table/19-21`, `cff2#overview-1/14`, `cff2#subroutines/10-12,22,23`] -/
def subroutine (subrs : Index) (n : Int) : Read Bytes := do
  let k := n + bias subrs.count
  if k < 0 then throw "no subroutine with this number"
  subrs.get k.toNat

/-- `vvcurveto`, `hhcurveto` (§4.1): curves that start and end along one axis, the first one perhaps not.
[`cff2#path-operators-that-draw-curves/9-13,15-19`] -/
def alongCurves (s : State) (isHorizontal : Bool) (a : Array Rat) : State :=
  let first := a.size % 4
  (List.range (a.size / 4)).foldl (init := s) fun s k =>
    let n (i : Nat) := a[first + 4 * k + i]!
    let across := if k = 0 ∧ first = 1 then a[0]! else 0
    if isHorizontal then s.curve (n 0) across (n 1) (n 2) (n 3) 0 else s.curve across (n 0) (n 1) (n 2) 0 (n 3)

/-- `hvcurveto`, `vhcurveto` (§4.1): curves that start along one axis and end along the other, by turns. The last one can
end off the axis.
[`cff2#path-operators-that-draw-curves/21-27,29-35`] -/
def turningCurves (s : State) (isHorizontal : Bool) (a : Array Rat) : State :=
  let count := a.size / 4
  (List.range count).foldl (init := s) fun s k =>
    let n (i : Nat) := a[4 * k + i]!
    let last := if k + 1 = count ∧ a.size % 4 = 1 then n 4 else 0
    if isHorizontal = (k % 2 = 0) then s.curve (n 0) 0 (n 1) (n 2) last (n 3) else s.curve 0 (n 0) (n 1) (n 2) (n 3) last

/-- `endchar` (§4.2). Four numbers before it stand for two glyphs in one (Appendix C). -/
def endchar (env : Env) (s : State) : Read State := do
  let (a, s) ← s.take env fun n => n = 0 ∨ n = 4
  if a.isEmpty then return { s with ended := true }
  unless [a[2]!, a[3]!].all fun code => code.den = 1 ∧ 0 ≤ code.num ∧ code.num < 256 do throw "no character with this code"
  return { s with ended := true, accent? := some (a[0]!, a[1]!, a[2]!.num.toNat, a[3]!.num.toNat) }

/-- The four operators for two curves that can be drawn as a line.
[`cff2#path-operators-that-draw-curves/54,58-61,64-66,68-72,74-76,78-82,84-87,89-92`, `cff2#paths/39`] -/
def flex (env : Env) (s : State) (operator : Nat) : Read State := do
  match operator with
  | CharString.hflex =>  -- dx1 dx2 dy2 dx3 dx4 dx5 dx6
    let (a, s) ← s.takePath env (· = 7)
    return ((s.add (.flex 50)).curve a[0]! 0 a[1]! a[2]! a[3]! 0).curve a[4]! 0 a[5]! (-a[2]!) a[6]! 0
  | CharString.flex =>  -- dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 dx5 dy5 dx6 dy6 fd
    let (a, s) ← s.takePath env (· = 13)
    return (s.add (.flex a[12]!)).curves a 0 2
  | CharString.hflex1 =>  -- dx1 dy1 dx2 dy2 dx3 dx4 dx5 dy5 dx6
    let (a, s) ← s.takePath env (· = 9)
    let back := -(a[1]! + a[3]! + a[7]!)
    return ((s.add (.flex 50)).curve a[0]! a[1]! a[2]! a[3]! a[4]! 0).curve a[5]! 0 a[6]! a[7]! a[8]! back
  | _ =>  -- `flex1`: dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 dx5 dy5 d6
    let (a, s) ← s.takePath env (· = 11)
    let sum (first : Nat) : Rat := (List.range 5).foldl (fun sum k => sum + a[first + 2 * k]!) 0
    let (dx, dy) := (sum 0, sum 1)
    -- the last number goes on in the direction in which the curves reach further, and back to the start in the other (§4.1, flex1)
    let (dx6, dy6) := if dx.abs > dy.abs then (a[10]!, -dy) else (-dx, a[10]!)
    return ((s.add (.flex 50)).curves a 0 1).curve a[6]! a[7]! a[8]! a[9]! dx6 dy6

/-- The operators of `CFF ` with two bytes that compute (§4.4 to §4.6). -/
def compute (env : Env) (s : State) (operator : Nat) : Read State := do
  let truth (b : Bool) : Rat := if b then 1 else 0
  let one (f : Rat → Read Rat) : Read State := do let (a, s) ← s.pop; s.push env (← f a)
  let two (f : Rat → Rat → Read Rat) : Read State := do let (b, s) ← s.pop; let (a, s) ← s.pop; s.push env (← f a b)
  match operator with
  | CharString.and => two fun a b => return truth (a ≠ 0 ∧ b ≠ 0)
  | CharString.or => two fun a b => return truth (a ≠ 0 ∨ b ≠ 0)
  | CharString.not => one fun a => return truth (a = 0)
  | CharString.abs => one fun a => return a.abs
  | CharString.add => two fun a b => return env.rounding.fixed (a + b)
  | CharString.sub => two fun a b => return env.rounding.fixed (a - b)
  -- a quotient that is too large is not defined (§4.4), and there is none here
  | CharString.div => two fun a b => if b = 0 then throw "a division by zero" else return env.rounding.fixed (a / b)
  | CharString.neg => one fun a => return -a
  | CharString.eq => two fun a b => return truth (a = b)
  | CharString.drop => return (← s.pop).2
  | CharString.put =>
    let (i, s) ← s.popInt; let (v, s) ← s.pop
    if i < 0 ∨ i ≥ Limit.transient then throw "a place that is not in the transient array"
    let t := if s.transient.isEmpty then Array.replicate Limit.transient none else s.transient
    return { s with transient := t.set! i.toNat (some v) }
  | CharString.get =>  -- what was never put there is not defined (§4.5)
    let (i, s) ← s.popInt
    let some (some v) := if i < 0 then none else s.transient[i.toNat]? | throw "get without put"
    s.push env v
  | CharString.ifelse =>  -- s1 s2 v1 v2
    let (v2, s) ← s.pop; let (v1, s) ← s.pop; let (s2, s) ← s.pop; let (s1, s) ← s.pop
    s.push env (if v1 ≤ v2 then s1 else s2)
  | CharString.random => do
    let s ← s.push env (env.random s.drawn).val
    return { s with drawn := s.drawn + 1 }
  | CharString.mul => two fun a b => return env.rounding.fixed (a * b)
  | CharString.sqrt => one fun a =>  -- the root of a number below 0 is not defined (§4.4)
    if a < 0 then throw "the root of a negative number" else return rootOf env.rounding a
  | CharString.dup => do let (a, _) ← s.pop; s.push env a
  | CharString.exch => do let (b, s) ← s.pop; let (a, s) ← s.pop; (← s.push env b).push env a
  | CharString.index =>  -- below 0 it is the uppermost one, and beyond the last one it is not defined (§4.4)
    let (i, s) ← s.popInt
    let i := i.toNat
    if i ≥ s.stack.size then throw "index beyond the bottom of the stack"
    s.push env s.stack[s.stack.size - 1 - i]!
  | CharString.roll =>  -- N J, and N is a whole number from 0 on (§4.4)
    let (j, s) ← s.popInt; let (n, s) ← s.popInt
    if n < 0 ∨ n.toNat > s.stack.size then throw "roll of more numbers than there are"
    let n := n.toNat
    let base := s.stack.size - n
    let part := s.stack.extract base s.stack.size
    -- an upward motion by J: what was at place k from the bottom goes to place k + J
    let turned := (Array.range n).map fun (k : Nat) => part[(((k : Int) - j) % n).toNat]!
    return { s with stack := s.stack.extract 0 base ++ turned }
  -- what an operator does that nobody knows is left open (§3.3)
  | _ => throw "an operator that is not defined"

/-- `vsindex`, which a charstring has once at most, and before its first `blend` (`cff2#variation-operators/14`).
[`cff2#charstring-organization/12`, `cff2#charstring-variation-operators/2,4,6`, `cff2#overview-2/10,14`, `cff2#privatedict-variation-operators/11`, `cff2#variation-operators/6,8,9,11,12`,
`cff2#variationstore/19`] -/
def pickRegions (env : Env) (s : State) : Read State := do
  if !s.canPick then throw "vsindex after blend, or a second time"
  let (a, s) ← s.take env (· = 1)
  unless a[0]!.den = 1 ∧ a[0]! ≥ 0 do throw "a vsindex that is no natural number"
  return { s with vsindex := a[0]!.num.toNat, canPick := false }

/-- One operator or number, from an offset inside of the bytes.
[`cff2#charstring-organization/10,11`, `cff2#charstring-path-operators/1`, `cff2#charstring-subroutine-operators/11`, `cff2#charstring-variation-operators/8,16`,
`cff2#decoding-dict-and-charstring-data-using-a-stack/2,3`, `cff2#encoded-number-formats/2,4,6,8-12,16-18,20`, `cff2#introduction/3`,
`cff2#operators-that-move-the-current-point-and-start-a-new-contour/2,3,5,6,8,9`, `cff2#overview-1/4`, `cff2#path-operators-that-draw-curves/2-7,37-41,43-47`,
`cff2#path-operators-that-draw-line-segments/2-5,7-11,14-16`, `cff2#stack-based-cff2-decoding/3,5-10,13,21,22,24-29`, `cff2#subroutines/21,30,31`,
`glyphformatcomparison#other-cff2-versus-cff-differences/12,13`] -/
def step (env : Env) (b : Bytes) (offset : Nat) (s : State) : Read Next := do
  let b0 ← b.u8 offset
  let number (v : Rat) (bytes : Nat) : Read Next := return .go bytes (← s.push env v)
  -- numbers (§3.2)
  if b0 ≥ 32 then
    if b0 ≤ 246 then number ((b0 : Int) - 139 : Int) 0
    else if b0 ≤ 250 then number (((b0 : Int) - 247) * 256 + (← b.u8 (offset + 1)) + 108 : Int) 1
    else if b0 ≤ 254 then number (-((b0 : Int) - 251) * 256 - (← b.u8 (offset + 1)) - 108 : Int) 1
    else number (mkRat (← b.i32 (offset + 1)) 0x10000) 4
  else match b0 with
  | CharString.shortint => number (← b.i16 (offset + 1)) 2
  | CharString.hstem | CharString.hstemhm => return .go 0 (← stems env s b0 true)
  | CharString.vstem | CharString.vstemhm => return .go 0 (← stems env s b0 false)
  | CharString.hintmask | CharString.cntrmask =>
    let isHint := b0 = CharString.hintmask
    let s ← beginMask env s isHint
    let size := (s.stems + 7) / 8
    -- CFF2 has as many stems as there are numbers for them, so a mask can be as long
    if s.masks + size > env.mostMasks then .error (.limit "operators of a charstring")
    let (mask, isStray) ← readMask b (offset + 1) s.stems
    let s := { s with masks := s.masks + size, hasStrayBits := s.hasStrayBits || isStray }
    return .go size (s.add (if isHint then .hintmask mask else .cntrmask mask))
  -- the path (§4.1)
  | CharString.rmoveto => do let (a, s) ← s.take env (· = 2); return .go 0 (s.move a[0]! a[1]!)
  | CharString.hmoveto => do let (a, s) ← s.take env (· = 1); return .go 0 (s.move a[0]! 0)
  | CharString.vmoveto => do let (a, s) ← s.take env (· = 1); return .go 0 (s.move 0 a[0]!)
  | CharString.rlineto => do
    let (a, s) ← s.takePath env fun n => n ≥ 2 ∧ n % 2 = 0
    return .go 0 (s.lines a 0 (a.size / 2))
  | CharString.hlineto | CharString.vlineto => do
    let (a, s) ← s.takePath env (· ≥ 1)
    return .go 0 ((List.range a.size).foldl (init := s) fun s k =>
      if decide (b0 = CharString.hlineto) = (k % 2 = 0) then s.line a[k]! 0 else s.line 0 a[k]!)
  | CharString.rrcurveto => do
    let (a, s) ← s.takePath env fun n => n ≥ 6 ∧ n % 6 = 0
    return .go 0 (s.curves a 0 (a.size / 6))
  | CharString.rcurveline => do
    let (a, s) ← s.takePath env fun n => n ≥ 8 ∧ n % 6 = 2
    return .go 0 ((s.curves a 0 (a.size / 6)).lines a (a.size - 2) 1)
  | CharString.rlinecurve => do
    let (a, s) ← s.takePath env fun n => n ≥ 8 ∧ n % 2 = 0
    return .go 0 ((s.lines a 0 ((a.size - 6) / 2)).curves a (a.size - 6) 1)
  | CharString.vvcurveto | CharString.hhcurveto | CharString.vhcurveto | CharString.hvcurveto => do
    let (a, s) ← s.takePath env fun n => n ≥ 4 ∧ n % 4 ≤ 1
    let isHorizontal := b0 = CharString.hhcurveto ∨ b0 = CharString.hvcurveto
    return .go 0 (if b0 = CharString.vvcurveto ∨ b0 = CharString.hhcurveto then alongCurves s isHorizontal a
      else turningCurves s isHorizontal a)
  -- subroutines (§4.7)
  | CharString.callsubr => do let (n, s) ← s.popInt; return .call (← subroutine env.localSubrs n) 0 s
  | CharString.callgsubr => do let (n, s) ← s.popInt; return .call (← subroutine env.globalSubrs n) 0 s
  | CharString.escape =>
    let operator := 0x0C00 + (← b.u8 (offset + 1))
    if CharString.hflex ≤ operator ∧ operator ≤ CharString.flex1 then return .go 1 (← flex env s operator)
    -- CFF2: an operator that nobody knows does nothing but clear the stack
    else if env.cff2 then return .go 1 { s with stack := #[] }
    -- `dotsection` does nothing but clear the stack, as its definition says (Appendix C). It is none of the operators that take the width
    -- (§4.1, Note 4)
    else if operator = CharString.dotsection then return .go 1 { s with stack := #[] }
    else return .go 1 (← compute env s operator)
  | _ =>
    if env.cff2 then match b0 with
      | CharString2.vsindex => return .go 0 (← pickRegions env s)
      | CharString2.blend =>
        -- no other list can be picked after the first `blend`, so its scalars stay the same
        let scalars ← match s.scalars? with
          | some scalars => pure scalars
          | none => env.scalars s.vsindex
        -- the state lets go of the stack first, which changes in place then
        let stack := s.stack
        let s := { s with stack := #[], canPick := false, scalars? := some scalars }
        return .go 0 { s with stack := ← blendWithin env.mostBits scalars stack env.rounding }
      | _ => return .go 0 { s with stack := #[] }
    else match b0 with
      | CharString.return => return .back s
      | CharString.endchar => return .done (← endchar env s)
      | _ => throw "an operator that is not defined"

/-- Run the bytes from an offset on, for at most `fuel` operators. `callers` are the places that subroutines go back to, the innermost
first. In CFF2 the end of the bytes is the end of the charstring, or of the subroutine; in `CFF ` a charstring ends with `endchar`, and a
subroutine with that or with `return` (§3, §2.3).
[`cff2#charstring-organization/14`, `cff2#charstring-subroutine-operators/12`, `cff2#subroutines/5,13,14,33-38`] -/
def run (env : Env) : (fuel : Nat) → (callers : List (Bytes × Nat)) → Bytes → (offset : Nat) → State → Read State
  | 0, _, _, _, _ => .error (.limit "operators of a charstring")
  | fuel + 1, callers, b, offset, s => do
    let next ← if offset < b.size then step env b offset s
      else if env.cff2 then pure (if callers.isEmpty then .done s else .back s)
      else throw "a charstring without an end"
    match next, callers with
    | .go bytes s, _ => do
      -- the point that is drawn from is a sum of all numbers before it
      let _ ← bounded env.mostBits s.x
      let _ ← bounded env.mostBits s.y
      run env fuel callers b (offset + 1 + bytes) s
    | .call subr bytes s, _ =>
      -- Appendix B; CFF2, "Subroutines"
      if callers.length ≥ Limit.nesting then throw "subroutines are nested too deep"
      run env fuel ((b, offset + 1 + bytes) :: callers) subr 0 s
    | .back s, (b, offset) :: callers => run env fuel callers b offset s
    | .back _, [] => throw "return outside of a subroutine"
    | .done s, _ => return s

/-- The steps of a glyph: its own, and for a glyph that stands for two in one, those of the accent and of the letter
below it. -/
structure GlyphSteps where
  /-- The width, as the difference from `nominalWidthX`; `none` is `defaultWidthX`. -/
  width? : Option Rat
  parts : Array (Array Step)
  /-- What makers of fonts have rules about (`Rules.ofCff`): for each stem the operator that declared it, also where it was left out, and whether bits are set for stems that are not there. -/
  stemOperators : List Nat := []
  hasStrayBits : Bool := false
deriving Inhabited

/-- Run the charstring of a glyph for at most so many operators and numbers, and as many bytes of masks. `random?` are the numbers
that `random` gives; without them they come from the seed in the Private DICT of the glyph (#5176, Table 23, initialRandomSeed).
[`cff2#gvar-table/2`, `cff2#overview-1/6,7`] -/
def glyphSteps (t : Table) (glyph : Nat) (mostOperators : Nat) (random? : Option (Nat → Fraction) := none)
    (mostBits : Nat := mostBits) : Read GlyphSteps := do
  -- OpenType has charstrings of type 2 only (`cff#/12`)
  if !t.cff2 ∧ (← t.top.natural? TopDict.CharstringType).getD 2 ≠ 2 then throw "charstrings of a type other than 2"
  let scalars := (scalars t.variations? t.instance_ · mostBits t.rounding)
  let run1 (glyph : Nat) (x y : Rat) (drawn : Nat) : Read State := do
    let f ← t.font glyph
    let seed ← match f.privateDict.get? PrivateDict.initialRandomSeed with
      | none => pure 0
      | some #[seed] => pure seed.floor
      | some _ => throw "an initialRandomSeed that is not one number"
    let env : Env := {
      cff2 := t.cff2, globalSubrs := t.globalSubrs, localSubrs := f.subrs, random := random?.getD (pseudoRandom seed), scalars, rounding := t.rounding
      mostBits, mostMasks := mostOperators }
    let b ← t.charStrings.get glyph
    if b.size > Limit.length then throw "a charstring that is too long"
    run env mostOperators [] b 0 { x, y, drawn, vsindex := f.vsindex, widthDone := t.cff2 }
  let s ← run1 glyph 0 0 0
  let { width?, hasStrayBits, .. } := s
  let stemOperators := s.stemOperators.reverse
  match s.accent? with
  | none => return { width?, parts := #[s.steps], stemOperators, hasStrayBits }
  | some (adx, ady, bchar, achar) =>
    -- the two codes are those of names in the Standard Encoding (Appendix C), and glyphs with CIDs have no names
    if t.isCid then throw "a glyph made of two in a font without names"
    let sids ← t.charset
    let named (code : Nat) : Read Nat := do
      let some glyph := if standardEncoding[code]! = 0 then none else sids.findIdx? (· = standardEncoding[code]!)
        | throw "a part of a glyph that is not in the font"
      return glyph
    let accent ← run1 (← named achar) adx ady s.drawn
    let base ← run1 (← named bchar) 0 0 accent.drawn
    -- a glyph of this kind is not made of others of its kind (Appendix C)
    if accent.accent?.isSome ∨ base.accent?.isSome then throw "a part of a glyph that has parts of its own"
    return { width?, parts := #[s.steps, accent.steps, base.steps], stemOperators, hasStrayBits }

/-- The width of a glyph, in the units of its charstring (#5176 §15): `defaultWidthX` where the charstring says nothing, and else what it says beside `nominalWidthX`. In a font of
OpenType `hmtx` has the widths, and `CFF2` has none. -/
def Table.width (t : Table) (glyph : Nat) (mostOperators : Nat := Fonts.mostOperators) : Read Rat := do
  let own := (← t.font glyph).privateDict
  let number (operator : Nat) : Read Rat := return (← own.number? privateDefaults operator).getD 0
  match (← glyphSteps t glyph mostOperators).width? with
  | none => number PrivateDict.defaultWidthX
  | some more => return more + (← number PrivateDict.nominalWidthX)

/-! ## The exact outline -/

/-- What draws an outline: the points so far, where the contour that is drawn has its first one, and where it begins. -/
structure Pen where
  outline : Outline Rat := {}
  first : Nat := 0
  start : Rat × Rat := (0, 0)

namespace Pen

/-- End a contour. The next move closes it (§4.1), with a line, so a last point that is the first one is left out. A contour of one point
draws nothing.
[`cff2#paths/16-19,21`] -/
def close (p : Pen) : Pen :=
  let { outline := { points, ends }, first, start } := p
  let isBack := points.size > first + 1 ∧ (points.back?.any fun q => q.kind = .on ∧ (q.x, q.y) = start) = true
  let points := if isBack then points.pop else points
  if points.size ≤ first + 1 then
    { outline := { points := if points.size > first then points.pop else points, ends }, first, start }
  else
    let last := points.size - 1
    { outline := { points, ends := ends.push last }, first := last + 1, start }

/-- Add points to the contour, which has its first one before them. -/
def add (p : Pen) (points : List (OutlinePoint Rat)) : Pen :=
  let o := p.outline
  let before := if o.points.size = p.first then o.points.push ⟨p.start.1, p.start.2, .on⟩ else o.points
  { p with outline := { o with points := points.foldl (·.push ·) before } }

end Pen

/-- Whether two curves are drawn as a line, on a device that takes charstrings to pixels by `device`: when the depth of the flex is less
than a hundredth of `fd` in pixels (`cff2#path-operators-that-draw-curves/62`). The depth is how far the point where they join is from the
last one, up or down when the curves are more horizontal than vertical, and across when not. Which one they are says how far the last
control point is from where they start (§4.1, flex and flex1 with Figure 3).
[`cff2#path-operators-that-draw-curves/49,50,52,67,77,88`] -/
def isShallow (device : FontMatrix) (fd : Rat) (first join control last : Rat × Rat) : Bool :=
  let isHorizontal := (control.1 - first.1).abs > (control.2 - first.2).abs
  let (x, y) := if isHorizontal then (0, join.2 - last.2) else (join.1 - last.1, 0)
  let (x, y) := (device.a * x + device.c * y, device.b * x + device.d * y)
  decide (0 < fd ∧ x * x + y * y < fd / 100 * (fd / 100))

/-- The outline that steps draw, with every contour closed. On a device a flex that is not deep is a line.
[`cff2#paths/1`] -/
def outlineOf (device? : Option FontMatrix) (steps : Array Step) : Outline Rat := Id.run do
  let mut pen : Pen := {}
  let mut here : Rat × Rat := (0, 0)
  -- how many of the next steps have been drawn
  let mut drawn := 0
  for h : i in [0:steps.size] do
    if drawn > 0 then drawn := drawn - 1; continue
    match steps[i] with
    | .moveTo x y =>
      pen := { pen.close with start := (x, y) }
      here := (x, y)
    | .lineTo x y =>
      pen := pen.add [⟨x, y, .on⟩]
      here := (x, y)
    | .curveTo x1 y1 x2 y2 x3 y3 =>
      pen := pen.add [⟨x1, y1, .cubic⟩, ⟨x2, y2, .cubic⟩, ⟨x3, y3, .on⟩]
      here := (x3, y3)
    | .flex fd =>
      if let (some device, some (.curveTo _ _ _ _ jx jy), some (.curveTo _ _ cx cy x y)) :=
          (device?, steps[i + 1]?, steps[i + 2]?) then
        if isShallow device fd here (jx, jy) (cx, cy) (x, y) then
          pen := pen.add [⟨x, y, .on⟩]
          here := (x, y)
          drawn := 2
    | _ => pure ()
  return pen.close.outline

/-- The exact outline of a glyph in units of the font, `unitsPerEm` to an em, which `head` never says is 0. `size?` are the pixels of
an em, across and up, for what depends on them. `Table.painting` says what is painted of it. -/
def exactOutline (t : Table) (unitsPerEm glyph mostOperators : Nat) (size? : Option (Rat × Rat) := none)
    (random? : Option (Nat → Fraction) := none) (mostBits : Nat := mostBits) : Read (Outline Rat) := do
  let g ← glyphSteps t glyph mostOperators random? mostBits
  let matrix? ← t.matrix? unitsPerEm glyph
  let device? ← match size? with
    | none => pure none
    | some (width, height) =>
      let toPixels : FontMatrix := ⟨width / unitsPerEm, 0, 0, height / unitsPerEm, 0, 0⟩
      pure (some (toPixels.after (matrix?.getD ⟨1, 0, 0, 1, 0, 0⟩)))
  let o := g.parts.foldl (fun o steps => o.append (outlineOf device? steps)) {}
  if t.rounding ≠ .exact then
    let whole := o.map fun x y => (t.rounding.coordinate x, t.rounding.coordinate y)
    return match ← t.scaledMatrix? unitsPerEm glyph with
      | none => whole
      | some (m, scale) => whole.map (m.apply scale)
  return match matrix? with
    | none => o
    | some m => o.map m.apply

end Fonts.Cff
