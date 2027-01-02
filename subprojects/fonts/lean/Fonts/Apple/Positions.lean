import Fonts.Apple.Kerning
import Fonts.Apple.Metamorphosis

/-!
# Kerning on a line

What the subtables of `kern` and `kerx` do to the glyphs of a line, one after the other (`apple/kern`, `apple/kerx`; OpenType, `kern#`). They go over the glyphs in the order of the line, from the left or from the top.
-/

namespace Fonts.Apple

open Layout

/-- What a subtable works with: the direction of the line, its glyphs in the order in which they stand there, the places of those that make pairs, and which ones are kerned along the line. -/
structure Track where
  direction : Direction
  how : KernManner := {}
  ends : Ends := {}
  glyphs : Array Nat
  letters : List Nat
  isOn : (place : Nat) → Bool := fun _ => true
  work : Nat := 1000000

/-- A line while subtables go over it. Its spots are in the order of the text, and all other arrays in that of the line. -/
structure Line where
  spots : Array Spot
  /-- What the pairs so far have between each letter and the one before it: a subtable can set a minimum for it, or replace it. -/
  sums : Array Rat
  /-- Whether there was a subtable across the line: from then on each glyph hangs on the one before it, but for those that a value of 0x8000 put on the line again (`kern#`). -/
  isChained : Bool := false
  resets : Array Bool
  /-- How far each glyph is across the line before there is any value: in a vertical one its origin is in its middle. -/
  origins : Array Rat
  /-- Whether any value across the line was applied, be it 0, or a point put on another one. -/
  hangs : Bool := false
deriving Inhabited

/-- Where a glyph of the line is in the text. -/
def Track.own (t : Track) (k : Nat) : Nat := if t.direction.isReversed then t.glyphs.size - 1 - k else k

/-- A change of one glyph. A place that no glyph has changes nothing. -/
def Line.change (l : Line) (t : Track) (k : Nat) (f : Spot → Spot) : Line := if k < t.glyphs.size then { l with spots := l.spots.modify (t.own k) f } else l

/-- In a vertical line a value above 0 makes the way down longer, or for some clients shorter. -/
def Track.sign (t : Track) : Rat := if !t.direction.isHorizontal && t.how.isUpwards then -1 else 1

/-- More space behind a glyph, and a glyph that is moved within its own space. -/
def Track.ahead (t : Track) (v : Rat) (s : Spot) : Spot := if t.direction.isHorizontal then { s with xAdvance := s.xAdvance + v } else { s with yAdvance := s.yAdvance + t.sign * v }
def Track.within (t : Track) (v : Rat) (s : Spot) : Spot := if t.direction.isHorizontal then { s with xPlacement := s.xPlacement + v } else { s with yPlacement := s.yPlacement - t.sign * v }

/-- Where a glyph is across the line. -/
def Track.across (t : Track) (s : Spot) : Rat := if t.direction.isHorizontal then s.yPlacement else s.xPlacement
def Track.setAcross (t : Track) (v : Rat) (s : Spot) : Spot := if t.direction.isHorizontal then { s with yPlacement := v } else { s with xPlacement := v }

/-- A value across the line, for one glyph and all that follow it. `replaces` says that it takes the place of what is there. -/
def Line.raise (l : Line) (t : Track) (k : Nat) (v : Rat) (replaces : Bool) : Line :=
  if k ≥ t.glyphs.size then l
  else if v = -0x8000 then { l.change t k fun s => { t.setAcross (if t.how.addsOrigins then 0 else l.origins.getD k 0) s with on? := none, isJoined := false, across? := none } with resets := l.resets.set! k true }
  else if t.how.replacesAcross && !replaces && l.resets.getD k false then l
  else { l.change t k fun s => t.setAcross (if replaces then v else t.across s + v) s with hangs := true }

/-- How far a glyph is across the line in all, with those that it hangs on. -/
def Line.acrossAll (l : Line) (t : Track) : (left at_ : Nat) → Rat
  | 0, _ => 0
  | left + 1, at_ => match l.spots[at_]? with
    | none => 0
    | some s => t.across s + (match s.on? with
      | some other => if s.isJoined then l.acrossAll t left other else s.across?.getD 0
      | none => 0)

/-- What a machine for kerning remembers: the glyphs that were pushed, the last one first, or the marked one. -/
structure Pushed where
  line : Line
  stack : List Nat := []
  mark? : Option Nat := none
deriving Inhabited

/-- Each value of a list is for the next glyph of the stack (`apple/kern#4`, `apple/kerx#4`). In `kern` an odd value ends the list: it counts too, without its lowest bit, as the example has it (`apple/kern#7`). In `kerx` 0xFFFF ends it and is no value itself. `count` is how many glyphs there are:
a place behind them has no value that could end the list. -/
def popped (value : (k : Nat) → Read Rat) (isExtended : Bool) (count : Nat) : (fuel k : Nat) → List Nat → Read (List (Nat × Rat) × List Nat)
  | 0, _, stack => return ([], stack)
  | _, _, [] => return ([], [])
  | fuel + 1, k, x :: stack => do
    let v ← value k
    if isExtended && v = -1 then return ([], x :: stack)
    if !isExtended && v.num % 2 ≠ 0 && x < count then return ([(x, v - 1)], stack)
    let (rest, stack) ← popped value isExtended count fuel (k + 1) stack
    return ((x, v) :: rest, stack)

/-- The values of a list for the glyphs of a ring (`KernManner.keepsStack`). -/
def around (value : (k : Nat) → Read Rat) (ring : Array Nat) : (fuel k : Nat) → Read (List (Nat × Rat))
  | 0, _ => .error (.limit "work for a text")
  | fuel + 1, k => do
    let v ← value k
    if v = -1 then return []
    return (ring.getD (k % ring.size) 0, v) :: (← around value ring fuel (k + 1))

/-- Whether a client that saves its time by it leaves a subtable out for a line (`KernManner.skipsIdle`): one for pairs when no glyph of the line is the first one of any. -/
def Subkern.isIdle (s : Subkern) (t : Track) : Read Bool := match s.kerning with
  | .pairs _ isFirst => return !(← t.glyphs.toList.anyM isFirst)
  | .contextual machine list _ => machine.isIdle (·.flags &&& pushes ≠ 0) (fun e => (list e).isSome) t.glyphs.toList
  | .points machine _ => machine.isIdle (·.flags &&& pushes ≠ 0) (·.others.any (· ≠ 0xFFFF)) t.glyphs.toList

/-- A line behind the pairs of a subtable: each adds its value, or takes the place of what is there, or sets the least that it is (`kern#/10`).
[`kern#/8,9`, `kern/KernPair record/4,5`] -/
def Line.pairs (l : Line) (s : Subkern) (value : (left right : Nat) → Read Rat) (t : Track) : Line := (t.letters.zip (t.letters.drop 1)).foldl (init := l) fun l (i, j) =>
  let (left, right) := (t.glyphs.getD i 0, t.glyphs.getD j 0)
  if !(t.isOn i && t.isOn j) then l
  else
    let v := (value left right).toOption.getD 0
    let isPlain := t.how.addsAll || !(s.minimum || s.override)
    if v = 0 && isPlain then l
    else if s.isCrossStream then l.raise t j v t.how.replacesAcross
    else if t.how.isSplit then
      -- half of it, rounded down, in front of the second one
      let first : Rat := (v / 2).floor
      (l.change t i (t.ahead first)).change t j fun s => t.within (v - first) (t.ahead (v - first) s)
    else
      let sum := l.sums.getD j 0
      let now := if isPlain then sum + v else if s.minimum then max sum v else v
      { l.change t i (t.ahead (now - sum)) with sums := l.sums.set! j now }

/-- A line behind a state table of values. -/
def Line.contextual (l : Line) (s : Subkern) (machine : Machine) (list : Entry → Option Nat) (value : (first k : Nat) → Read Rat) (t : Track) : Read Line := do
  let count := t.glyphs.size
  let glyphs := if s.isBackwards then t.glyphs.reverse else t.glyphs
  let own (place : Nat) : Nat := if s.isBackwards then count - 1 - place else place
  let act (p : Pushed) (place : Nat) (e : Entry) : Read (Step Pushed) := do
    let next := if e.flags &&& staysAt ≠ 0 then place else place + 1
    let p := if s.isExtended && !t.how.keepsStack && e.flags &&& clears ≠ 0 then { p with stack := [] } else p
    let p := if e.flags &&& pushes ≠ 0 && (place < count || t.how.pushesEnd) then
        -- behind the last glyph it is a place that no glyph has
        let at_ := if place < count then own place else count
        { p with stack := if !s.isExtended && t.how.clearsWhenFull && p.stack.length = mostPushed then [] else (at_ :: p.stack).take mostPushed }
      else p
    let some first := list e | return { state := p, next }
    let changes : Read (List (Nat × Rat) × List Nat) :=
      if !(s.isExtended && t.how.keepsStack) then popped (value first) s.isExtended count (mostPushed + 1) 0 p.stack
      else if p.stack.isEmpty then return ([], [])
      else return (← around (value first) (p.stack ++ List.replicate (mostPushed - p.stack.length) (own 0)).toArray 16384 0, p.stack)
    let (changes, stack) := changes.toOption.getD ([], [])
    let line := changes.foldl (init := p.line) fun l (k, v) =>
      if s.isCrossStream then l.raise t k v false else if t.isOn k then l.change t k fun s => t.within v (t.ahead v s) else l
    return { state := { p with line, stack }, next, cost := changes.length }
  return (← machine.run t.ends (fun _ k => glyphs[k]?) (fun _ _ => false) act t.work { line := l }).1.line

/-- A line behind a state table that puts points of glyphs on each other (`apple/kerx#6`): the current glyph goes where its point is on that of the marked one, and hangs on it from then on. -/
def Line.points (l : Line) (s : Subkern) (machine : Machine) (point? : (action marked current : Nat) → Read (Option ((Rat × Rat) × (Rat × Rat)))) (t : Track) : Read Line := do
  let count := t.glyphs.size
  let glyphs := if s.isBackwards then t.glyphs.reverse else t.glyphs
  let own (place : Nat) : Nat := if s.isBackwards then count - 1 - place else place
  let act (p : Pushed) (place : Nat) (e : Entry) : Read (Step Pushed) := do
    let k := own place
    let line := match p.mark?, (e.others.head?).filter (· ≠ 0xFFFF) with
      | some mark, some action =>
        if place ≥ count then p.line
        else if t.how.mostApart?.any (· < max mark k - min mark k) then p.line.change t k fun s => { s with on? := none, isJoined := false, across? := none }
        else match point? action (t.glyphs.getD mark 0) (t.glyphs.getD k 0) with
          | .ok (some ((mx, my), (cx, cy))) =>
            let there := t.own mark
            let across? := if t.how.putsAtOnce then some (p.line.acrossAll t count there) else none
            let place (s : Spot) : Spot := { s with xPlacement := mx - cx, yPlacement := my - cy }
            { p.line.change t k fun s => if mark = k then { (if t.how.putsAtOnce then t.setAcross (2 * t.across (place s)) (place s) else place s) with on? := none, isJoined := false, across? := none }
                else { place s with on? := some there, isJoined := false, across? } with resets := p.line.resets.set! k false, hangs := true }
          | _ => p.line
      | _, _ => p.line
    return { state := { p with line, mark? := if e.flags &&& pushes ≠ 0 && place < count then some k else p.mark? }, next := if e.flags &&& staysAt ≠ 0 then place else place + 1 }
  return (← machine.run t.ends (fun _ k => glyphs[k]?) (fun _ _ => false) act t.work { line := l }).1.line

/-- A line behind a subtable. The first one across the line lets each glyph hang on the one before it, so that it moves with that (`kern#`, `apple/kern#1`).
[`kern/table (values)/4-9`] -/
def Subkern.apply (s : Subkern) (t : Track) (l : Line) : Read Line := do
  if t.how.skipsIdle then
    if (s.isIdle t).toOption.getD false then return l
  let l := if !s.isCrossStream || l.isChained then l else
    { (List.range t.glyphs.size).foldl (init := l) fun l k => l.change t k fun s =>
        if s.on?.isSome && !t.how.chainsAll then s
        -- its own place, seen from that of the one before it
        else { t.setAcross (t.across s + s.across?.getD 0 - if k = 0 || t.how.addsOrigins then 0 else l.origins.getD (k - 1) 0) s with
          on? := if k = 0 then none else some (t.own (k - 1)), isJoined := k ≠ 0, across? := none } with isChained := true }
  match s.kerning with
  | .pairs value _ => return if s.isBackwards && t.how.skipsBackwardPairs then l else l.pairs s value t
  | .contextual machine list value => l.contextual s machine list value t
  | .points machine point? => l.points s machine point? t

/-- The kerning of a line on the spots of its glyphs, which are in the order of the text. Only subtables for the direction of the line count, and none of `kern` whose values are for a tuple of a variation font, of which the text says no more. A pair is two letters side by side, whatever marks stand between them (`docs/open-points.md`): the space behind the first one changes.
A state table goes over all glyphs, and what it does to one moves this one and all that follow it. A subtable that can't be read does nothing. `isOn` says which glyphs are kerned along the line. -/
def kerned (all : List Subkern) (d : Direction) (how : KernManner) (ends : Ends) (isLetter isOn : Item → Bool) (page : Page) : Read Page := do
  let count := page.items.size
  let item (k : Nat) : Item := page.items.getD (if d.isReversed then count - 1 - k else k) default
  let glyphs := ((List.range count).map fun k => (item k).glyph).toArray
  let t : Track := { direction := d, how, ends, glyphs, letters := (List.range count).filter fun k => isLetter (item k) || how.pairsFirstMark && k = 0, isOn := fun k => isOn (item k), work := page.work }
  let mut l : Line := { spots := page.spots, sums := Array.replicate count 0, resets := Array.replicate count false
                        origins := ((List.range count).map fun k => t.across (page.spots.getD (t.own k) {})).toArray }
  for s in all do
    if s.isVertical = d.isHorizontal || (!s.isExtended && s.isVariation) || !how.ignoresCoverage && s.coverage?.any fun bits => !glyphs.any (isCovered bits) then continue
    match s.apply t l with
    | .ok now => l := now
    | .error (.limit what) => .error (.limit what)
    | .error _ => pure ()
  -- where no value across the line was applied nothing hangs on anything
  return { page with spots := if l.hangs || !how.addsOrigins then l.spots else l.spots.map fun s => if s.isJoined then { s with on? := none, isJoined := false } else s }

/-- The subtables of `kern` in either version. OpenType's has formats 0 and 2, and Apple's 1 and 3 in the same place, which `Kern.subtables` leaves out. -/
def kernOf (b : Bytes) (glyphs : Nat) (how : KernManner := {}) : Read (List Subkern) := do
  if isOfApple b then return ← kernSubtables b glyphs how
  let (header, start) ← Kern.KernHeader.readThen b
  let mut at_ := start
  let mut known ← Kern.subtables b
  let mut all : List Subkern := []
  for k in [0:header.nTables] do
    let own ← b.drop at_
    let (length, coverage) := (← own.u16 2, Kern.KernCoverage.of (← own.u16 4))
    let make (kerning : Kerning) : Subkern := { isVertical := !coverage.horizontal, isCrossStream := coverage.crossStream, minimum := coverage.minimum, override := coverage.override, kerning }
    match coverage.format, known with
    | 0, t :: rest | 2, t :: rest =>
      known := rest
      -- the same pairs by Apple's page, where a client has format 2 as that has it, or asks which glyphs are the first ones of pairs
      let own? := if coverage.format = 0 || how.countsFromSubtable then (kerningOf own 6 coverage.format glyphs how).toOption.join else none
      all := make (own?.getD (.pairs fun x y => return (((← t.value x y) : Int) : Rat))) :: all
    | format, _ =>
      let window ← if k + 1 = header.nTables then pure own else own.sub 0 length
      if let .ok (some kerning) := kerningOf window 6 format glyphs how then all := make kerning :: all
    at_ := at_ + length
  return all.reverse

end Fonts.Apple
