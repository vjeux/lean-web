import Fonts.Apple.Tables
import Fonts.Table.Kern
import Fonts.Variations.Region
import Fonts.Variations.Tuple

/-!
# `kern`, `kerx`, `ankr` and `trak`: where glyphs stand in fonts for Apple's systems

Kerning by pairs, by classes and by state tables, points of glyphs that are put on each other, and space between all glyphs by the size of a text (`apple/kern`, `apple/kerx`, `apple/ankr`, `apple/trak`).

`kern` has two headers: the one of OpenType, with numbers of 16 bits, and Apple's, whose version is 1.0 in 32 bits, which the first 16 bits tell (`apple/kern#1`). The formats of the subtables are the same in both, and Apple has two more, 1 and 3. `kerx` is the larger table: its state tables are of the extended form,
its classes are lookup tables, its values can vary, and it can put points on each other.
-/

namespace Fonts.Apple

/-- What a state table for kerning does at a glyph (`apple/kern#4`, `apple/kerx#4`): pushes it on a stack, and stays. -/
def pushes : Nat := 0x8000
def staysAt : Nat := 0x4000
/-- In `kerx` a bit of its own that empties the stack. -/
def clears : Nat := 0x2000
/-- How many glyphs the stack has at most. -/
def mostPushed : Nat := 8

/-- What a value does to a glyph across the line: it moves the glyph, and all that follow, or puts the line back where it was. -/
inductive Kerned where
  | along (value : Rat)
  | across (value : Rat)
  | reset
deriving Repr, DecidableEq, Inhabited

/-- How a client applies kerning, where the texts leave it open (`docs/open-points.md`) or it does otherwise (`docs/disagreements.md`). -/
structure KernManner where
  /-- Half of the value of a pair is on each of the two glyphs, and not all of it behind the first one. -/
  isSplit : Bool := false
  /-- Values for a vertical line count upwards. -/
  isUpwards : Bool := false
  /-- Subtables with minimum values and those that replace what was there add theirs like all others. -/
  addsAll : Bool := false
  /-- Values of pairs across the line take the place of what an earlier subtable gave. A glyph that is on the line again hangs on none before it from then on, and stays so for later subtables; a state table moves it no more. -/
  replacesAcross : Bool := false
  /-- A list of values of `kerx` takes nothing from the stack. That is a ring of the last eight glyphs, with the first one of the line in each place that has none: each list begins at the one that was pushed last, and goes round as long as it has values. The flag that clears the stack is not looked at. By the text each value
  takes a glyph from the stack (`apple/kerx#4`). -/
  keepsStack : Bool := false
  /-- There are no points of outlines, and a subtable that puts them on each other does nothing. -/
  lacksOutlines : Bool := false
  /-- In a vertical line with values across it each glyph is as far from the origin of the one before it as this one from its own: half of all widths so far add up. A glyph that is on the line again stands with its own origin there. -/
  addsOrigins : Bool := false
  /-- An odd offset into the values of format 2 of `kerx` counts as the even one before it. -/
  halvesOffsets : Bool := false
  /-- The first subtable across the line lets each glyph hang on the one before it, also one that an earlier subtable had put on a point of another glyph. -/
  chainsAll : Bool := false
  /-- A glyph on a point of another one is as far across the line as that one was when it was put there, and one on a point of its own twice as far as that is. By the text the two points are on each other. -/
  putsAtOnce : Bool := false
  /-- A ninth glyph on the stack of `kern` clears it. -/
  clearsWhenFull : Bool := false
  /-- An entry behind the last glyph pushes that place, too. A value for it is for no glyph, and an odd one there doesn't end its list. -/
  pushesEnd : Bool := false
  /-- The first glyph of a line makes a pair with the next letter also when it is a mark. -/
  pairsFirstMark : Bool := false
  /-- In OpenType's `kern`, too, the class of the glyph on the left in format 2 is an offset from the beginning of the subtable. By its page both classes are added to the address of the array (`kern#format-2`). -/
  countsFromSubtable : Bool := false
  /-- Subtables of pairs with the flag for the direction are left out. By the text the flag counts only for state tables (`apple/kerx#1`). -/
  skipsBackwardPairs : Bool := false
  /-- Of a value that varies only the default counts. -/
  lacksTuples : Bool := false
  /-- An anchor that the font doesn't have is at the origin of its glyph. -/
  hasOriginForNone : Bool := false
  /-- A machine is not started where it looks idle (`Machine.isIdle`). -/
  skipsIdle : Bool := false
  /-- A glyph that a table of classes doesn't have makes no pair. By the text it has class 0, whose values a font should have as 0 (`apple/kerx#5`, `apple/kern#5`). -/
  needsClasses : Bool := false
  /-- In format 2 of `kerx` a table of classes in format 10 gives each of its glyphs class 0. -/
  lacksFormat10 : Bool := false
  /-- How far apart two glyphs can be in a line that has points of them on each other. A glyph that would hang on one further away hangs on none then, and stays as far from its own place as it was from the one before. -/
  mostApart? : Option Nat := none
  /-- The bits that tell a subtable's glyphs are not looked at. -/
  ignoresCoverage : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- A subtable of kerning, for a line whose glyphs are known. -/
inductive Kerning where
  /-- A value for each pair, 0 for one that it doesn't have, and which glyphs are the first ones of pairs. -/
  | pairs (value : (left right : Nat) → Read Rat) (isFirst : (glyph : Nat) → Read Bool := fun _ => return true)
  /-- A machine, with the values for the glyphs on its stack: where the list of an entry begins, if it has one, and each value of a list by its number, the first one for the glyph that was pushed last. -/
  | contextual (machine : Machine) (list : Entry → Option Nat) (value : (first k : Nat) → Read Rat)
  /-- A machine that puts a point of a glyph on one of the marked glyph, by the number of an action. -/
  | points (machine : Machine) (point? : (action marked current : Nat) → Read (Option ((Rat × Rat) × (Rat × Rat))))
deriving Inhabited

/-- A subtable with what its header says of it. -/
structure Subkern where
  isVertical : Bool
  isCrossStream : Bool
  /-- Whether its values are tuples for variation fonts in `kern`, whose meaning the text gives nowhere. -/
  isVariation : Bool := false
  /-- Whether the glyphs are looked at from the last one to the first. -/
  isBackwards : Bool := false
  /-- What OpenType's older header has besides (`Kern.KernCoverage`). -/
  minimum : Bool := false
  override : Bool := false
  /-- Whether it is one of `kerx`. -/
  isExtended : Bool := false
  kerning : Kerning
  coverage? : Option Bytes := none
deriving Inhabited

/-! ## `kern` -/

/-- The value of a pair in a list that is sorted by both glyphs together (`apple/kern#3`, `apple/kerx#3`): each pair has the two glyphs and a value, and `start` is where the first one is. -/
def pairValue (b : Bytes) (start count : Nat) (left right : Nat) : Read (Option Nat) := go (count + 1) 0 count
where
  key : Nat := left * 0x10000 + right
  go : (fuel low high : Nat) → Read (Option Nat)
    | 0, _, _ => return none
    | fuel + 1, low, high => do
      if high ≤ low then return none
      let middle := (low + high) / 2
      let own ← b.u32 (start + 6 * middle)
      if own = key then some <$> b.u16 (start + 6 * middle + 4) else if own < key then go fuel (middle + 1) high else go fuel low middle

/-- Whether a glyph is the first one of some pair of such a list. -/
def isFirstOf (b : Bytes) (start count : Nat) (left : Nat) : Read Bool := go (count + 1) 0 count
where
  go : (fuel low high : Nat) → Read Bool
    | 0, _, _ => return false
    | fuel + 1, low, high => do
      if high ≤ low then
        if low < count then return (← b.u16 (start + 6 * low)) = left
        return false
      let middle := (low + high) / 2
      if (← b.u16 (start + 6 * middle)) < left then go fuel (middle + 1) high else go fuel low middle

/-- A value of 16 bits with its sign. -/
def signed16 (n : Nat) : Int := Bytes.signed 16 n

/-- A subtable of `kern` in a format, from the beginning of its header on; `head` is how long that is.

- Format 0: pairs in their order.
- Format 1 (`apple/kern#4`): a state table, behind whose header is `valueTable`. An entry's offset is counted from the beginning of the state table, as in the example of the text (`apple/kern#7`), though it says that it is from that of the subtable; 0 is for none. An odd value ends the list.
- Format 2 (`apple/kern#5`): an array by classes. The class of the glyph on the left is an offset from the beginning of the subtable, that of the array for a glyph without one, and that on the right is 0 by default. A sum that is before the array has no value.
- Format 3 (`apple/kern#6`): the class of the glyph on the left times the number of classes on the right, and the class of the glyph there, count in an array of numbers of values. A glyph that the arrays don't have, or a class that is none, has the value 0. -/
def kerningOf (b : Bytes) (head format glyphs : Nat) (how : KernManner := {}) : Read (Option Kerning) := do
  match format with
  | 0 =>
    let count ← b.u16 head
    return some (.pairs (fun left right => return (((signed16 ((← pairValue b (head + 8) count left right).getD 0)) : Int) : Rat)) (isFirstOf b (head + 8) count))
  | 1 =>
    let own ← b.drop head
    let machine ← Machine.read own false 0 glyphs
    return some (.contextual machine (fun e => let offset := e.flags % 0x4000; if offset = 0 then none else some offset) fun first k => return ((signed16 (← own.u16 (first + 2 * k)) : Int) : Rat))
  | 2 =>
    let (left, right, array) := (← b.u16 (head + 2), ← b.u16 (head + 4), ← b.u16 (head + 6))
    let class? (at_ glyph : Nat) : Read (Option Nat) := do
      let (first, count) := (← b.u16 at_, ← b.u16 (at_ + 2))
      if first ≤ glyph ∧ glyph < first + count then some <$> b.u16 (at_ + 4 + 2 * (glyph - first)) else return none
    return some <| .pairs (isFirst := fun glyph => return (← class? left glyph).isSome) fun l r => do
      let (x?, y?) := (← class? left l, ← class? right r)
      if how.needsClasses && (x?.isNone || y?.isNone) then return 0
      let at_ := x?.getD array + y?.getD 0
      if at_ < array then return 0
      return ((signed16 (← b.u16 at_) : Int) : Rat)
  | 3 =>
    let (count, values, lefts, rights) := (← b.u16 head, ← b.u8 (head + 2), ← b.u8 (head + 3), ← b.u8 (head + 4))
    let first := head + 6
    let (leftClass, rightClass) := (first + 2 * values, first + 2 * values + count)
    return some (.pairs fun l r => do
      if count ≤ l ∨ count ≤ r then return 0
      let (x, y) := (← b.u8 (leftClass + l), ← b.u8 (rightClass + r))
      if lefts ≤ x ∨ rights ≤ y then return 0
      let k ← b.u8 (rightClass + count + x * rights + y)
      if values ≤ k then return 0
      return ((signed16 (← b.u16 (first + 2 * k)) : Int) : Rat))
  | _ => return none

/-- The subtables of `kern` in Apple's version (`apple/kern#1`). `tupleIndex` is for variation fonts and is not looked at: the text doesn't say what the values of such a subtable are. The last subtable goes to the end of the table, whatever its length says. -/
def kernSubtables (b : Bytes) (glyphs : Nat) (how : KernManner := {}) : Read (List Subkern) := do
  let count ← b.u32 4
  let mut at_ := 8
  let mut all := []
  for k in [0:min count b.size] do
    let own ← b.drop at_
    let (length, coverage) := (← own.u32 0, ← own.u16 4)
    let own ← if k + 1 = count then pure own else own.sub 0 length
    if let .ok (some kerning) := kerningOf own 8 (coverage % 0x100) glyphs how then
      all := { isVertical := coverage.testBit 15, isCrossStream := coverage.testBit 14, isVariation := coverage.testBit 13, kerning } :: all
    at_ := at_ + length
  return all.reverse

/-- Whether a table `kern` is Apple's: its version is 1.0 in 32 bits, where OpenType's older one has 0 in 16 bits. -/
def isOfApple (b : Bytes) : Bool := match b.u32 0 with
  | .ok version => version = 0x00010000
  | .error _ => false

/-! ## `ankr` -/

/-- An anchor point of a glyph (`apple/ankr#1`): an offset for each glyph from the beginning of the data on, where the number of its points is, and then each with its two coordinates. -/
def anchorPoint? (b : Bytes) (glyphs glyph point : Nat) : Read (Option (Rat × Rat)) := do
  if (← b.u16 0) ≠ 0 then return none
  let (lookup, data) := (← b.u32 4, ← b.u32 8)
  let some offset ← lookup? (← b.drop lookup) uint16 glyphs glyph | return none
  let own := data + offset
  if (← b.u32 own) ≤ point then return none
  return some (((signed16 (← b.u16 (own + 4 + 4 * point)) : Int) : Rat), ((signed16 (← b.u16 (own + 6 + 4 * point)) : Int) : Rat))

/-! ## `kerx` -/

/-- What `kerx` needs of the rest of the font: how many glyphs there are, the scalars of the global tuples of `gvar` in this instance (`apple/kerx#9`), the anchor points of a glyph, and the points of its outline. -/
structure Around where
  glyphs : Nat
  scalars : List Rat := []
  anchor? : (glyph point : Nat) → Read (Option (Rat × Rat)) := fun _ _ => return none
  outlinePoint? : (glyph point : Nat) → Read (Option (Rat × Rat)) := fun _ _ => return none
  how : KernManner := {}

/-- A value that varies (`apple/kerx#9`): the first number of a vector is the value by default, and each other one is multiplied by the scalar of its global tuple and added. One that isn't there is 0. -/
def varied (scalars : List Rat) (values : List Int) : Rat := match values with
  | [] => 0
  | first :: deltas => (deltas.zip scalars).foldl (init := ((first : Int) : Rat)) fun sum (delta, scalar) => sum + ((delta : Int) : Rat) * scalar

/-- The subtables of `kerx` (`apple/kerx#1`). A version that is none of 2, 3 and 4 says nothing. From version 3 on the bits for the glyphs of each subtable stand behind the last one (`apple/kerx#8`), where 0xFFFFFFFF says that there are none.

- Format 0 (`apple/kerx#3`): pairs, or with tuples the offsets of vectors from the beginning of the subtable on.
- Format 1 (`apple/kerx#4`): a state table; the third number of an entry says where its values begin, and 0xFFFF is for none. 0xFFFF ends a list, too.
- Format 2 (`apple/kerx#5`): the two classes are offsets into the array, 0 for glyphs without one, and are added.
- Format 4 (`apple/kerx#6`): points that are put on each other: of the outlines, of `ankr`, or as they stand in the action.
- Format 6 (`apple/kerx#7`): the same as format 2 with numbers in 16 or 32 bits. -/
def kerxSubtables (b : Bytes) (a : Around) : Read (List Subkern) := do
  let version ← b.u16 0
  if version < 2 ∨ 4 < version then return []
  let count ← b.u32 4
  let mut at_ := 8
  let mut all := []
  for k in [0:min count b.size] do
    let own ← b.drop at_
    let (length, coverage) := (← own.u32 0, ← own.u32 4)
    let tuples ← if version < 4 then pure 0 else own.u32 8
    let own ← if k + 1 = count then pure own else own.sub 0 length
    -- a value as it stands there, or that of the vector that is at an offset from `base` on
    let value (base stored : Nat) : Read Rat := do
      if tuples = 0 then return ((signed16 stored : Int) : Rat)
      return varied a.scalars (← (List.range (if a.how.lacksTuples then 1 else tuples)).mapM fun k => signed16 <$> own.u16 (base + stored + 2 * k))
    let kerning? : Read (Option Kerning) := do match coverage % 0x100 with
      | 0 =>
        let pairs ← own.u32 12
        pure <| some <| Kerning.pairs (isFirst := isFirstOf own 28 pairs) fun left right => do
          match ← pairValue own 28 pairs left right with
          | some stored => value 0 stored
          | none => return 0
      | 1 =>
        let table ← own.drop 12
        let machine ← Machine.read table true 1 a.glyphs
        let values ← table.u32 16
        -- with tuples each value has as many numbers
        let step := max 1 tuples
        pure <| some <| Kerning.contextual machine (fun e => (e.others.head?).filter (· ≠ 0xFFFF)) fun first k => do
          let at_ := values + 2 * (first + step * k)
          let own ← table.u16 at_
          if own = 0xFFFF then return -1
          if tuples = 0 then return ((signed16 own : Int) : Rat)
          return varied a.scalars (← (List.range (if a.how.lacksTuples then 1 else tuples)).mapM fun k => signed16 <$> table.u16 (at_ + 2 * k))
      | 2 =>
        let (left, right, array) := (← own.u32 16, ← own.u32 20, ← own.u32 24)
        let (lefts, rights) := (← own.drop left, ← own.drop right)
        let class? (table : Bytes) (glyph : Nat) : Read (Option Nat) := do
          let found? ← lookup? table uint16 a.glyphs glyph
          return if a.how.lacksFormat10 && (← table.u16 0) = 10 then found?.map fun _ => 0 else found?
        pure <| some <| Kerning.pairs (isFirst := fun glyph => return (← class? lefts glyph).isSome) fun l r => do
          let (x?, y?) := (← class? lefts l, ← class? rights r)
          if a.how.needsClasses && (x?.isNone || y?.isNone) then return 0
          let offset := x?.getD 0 + y?.getD 0
          value 0 (← own.u16 (array + if a.how.halvesOffsets then offset / 2 * 2 else offset))
      | 4 =>
        let table ← own.drop 12
        let machine ← Machine.read table true 1 a.glyphs
        let flags ← table.u32 16
        let (kind, actions) := (flags / 0x40000000, flags % 0x1000000)
        let point? (action marked current : Nat) : Read (Option ((Rat × Rat) × (Rat × Rat))) := do
          let number (k : Nat) : Read Nat := table.u16 (actions + 2 * k)
          let both (point? : (glyph point : Nat) → Read (Option (Rat × Rat))) (origin? : Option (Rat × Rat)) : Read (Option ((Rat × Rat) × (Rat × Rat))) := do
            let (some m, some c) := ((← point? marked (← number (2 * action))) <|> origin?, (← point? current (← number (2 * action + 1))) <|> origin?) | return none
            return some (m, c)
          match kind with
          | 0 => both a.outlinePoint? none
          | 1 => both a.anchor? (if a.how.hasOriginForNone then some (0, 0) else none)
          | 2 =>
            let at_ (k : Nat) : Read Rat := return ((signed16 (← number (4 * action + k)) : Int) : Rat)
            return some ((← at_ 0, ← at_ 1), (← at_ 2, ← at_ 3))
          | _ => return none
        pure <| some <| Kerning.points machine point?
      | 6 =>
        let flags ← own.u32 12
        let (rows, columns, array) := (← own.u32 20, ← own.u32 24, ← own.u32 28)
        let isLong := flags.testBit 0
        let vectors ← if tuples = 0 then pure 0 else own.u32 32
        let (lefts, rights) := (← own.drop rows, ← own.drop columns)
        let shape := if isLong then uint32 else uint16
        pure <| some <| Kerning.pairs (isFirst := fun glyph => return (← lookup? lefts shape a.glyphs glyph).isSome) fun l r => do
          let (x?, y?) := (← lookup? lefts shape a.glyphs l, ← lookup? rights shape a.glyphs r)
          if a.how.needsClasses && (x?.isNone || y?.isNone) then return 0
          let (x, y) := (x?.getD 0, y?.getD 0)
          let stored ← if isLong then own.u32 (array + 4 * (x + y)) else own.u16 (array + 2 * (x + y))
          if tuples = 0 && isLong then return ((Bytes.signed 32 stored : Int) : Rat) else value vectors stored
      | _ => pure none
    if let .ok (some kerning) := kerning? then
      all := (k, { isVertical := coverage.testBit 31, isCrossStream := coverage.testBit 30, isVariation := coverage.testBit 29, isBackwards := coverage.testBit 28, isExtended := true, kerning : Subkern }) :: all
    at_ := at_ + length
  let coverages ← if version < 3 then pure [] else do
    let table ← b.drop at_
    (List.range count).mapM fun k => do
      let offset ← table.u32 (4 * k)
      if offset = 0 ∨ offset = 0xFFFFFFFF then return none else some <$> table.drop offset
  return all.reverse.map fun (k, s) => { s with coverage? := (coverages[k]?).join }

/-! ## `trak` -/

/-- Where a table of tracks is read at a size (`apple/trak#1`): between two sizes in a straight line. Below the first size and above the last one the two nearest ones go on in the same line, or with `isHeld` the last value counts. One size has its value for all. -/
def atSize (sizes values : List Rat) (size : Rat) (isHeld : Bool) (round : Rat → Rat := id) : Rat :=
  let points := sizes.zip values
  match points with
  | [] => 0
  | [(_, v)] => v
  | first :: rest =>
    let last := rest.getLastD first
    if isHeld && size ≤ first.1 then first.2 else if isHeld && last.1 ≤ size then last.2
    else
      -- the two sizes around it, or the nearest two
      let pairs := points.zip rest
      let ((s, v), (t, w)) := (pairs.find? fun (_, b) => size ≤ b.1).getD (pairs.getLastD ((0, 0), (1, 0)))
      if s = t then v else round (v + round (round (round (size - s) / round (t - s)) * round (w - v)))

/-- The number of 24 bits that is nearest, and of two such the one whose last bit is 0: what a step of a program has that calculates in 32 bits. -/
def single (x : Rat) : Rat :=
  if x = 0 then 0 else
    let (n, d) := (x.num.natAbs, x.den)
    let e : Int := (n.log2 : Int) - d.log2 - 23
    let at_ (e : Int) : Rat := if e ≥ 0 then ((n : Int) : Rat) / (((d * 2 ^ e.toNat : Nat) : Int) : Rat) else (((n * 2 ^ (-e).toNat : Nat) : Int) : Rat) / ((d : Int) : Rat)
    let e := if at_ e < 0x800000 then e - 1 else e
    let m := at_ e
    let low := m.floor
    let rest := m - low
    let whole : Int := if rest > 1 / 2 || rest = 1 / 2 && low % 2 ≠ 0 then low + 1 else low
    let size : Rat := if e ≥ 0 then ((whole * 2 ^ e.toNat : Int) : Rat) else (whole : Rat) / (((2 ^ (-e).toNat : Nat) : Int) : Rat)
    if x < 0 then -size else size

/-- By how much each glyph is wider (`apple/trak#2`): the value of a track at a size in points, in the units of the font. A track that the table doesn't have is between its neighbors in the same way as a size. Without a table for the direction it is 0. -/
def tracking (b : Bytes) (isVertical : Bool) (track size : Rat) (isHeld : Bool := false) (round : Rat → Rat := id) : Read Rat := do
  if (← b.u32 0) ≠ 0x00010000 ∨ (← b.u16 4) ≠ 0 then return 0
  let offset ← b.u16 (if isVertical then 8 else 6)
  if offset = 0 then return 0
  let (tracks, sizes, sizeTable) := (← b.u16 offset, ← b.u16 (offset + 2), ← b.u32 (offset + 4))
  let fixed (at_ : Nat) : Read Rat := return ((Bytes.signed 32 (← b.u32 at_) : Int) : Rat) / 0x10000
  let own ← (List.range sizes).mapM fun k => fixed (sizeTable + 4 * k)
  let all ← (List.range tracks).mapM fun k => do
    let e := offset + 8 + 8 * k
    let from_ ← b.u16 (e + 6)
    let values ← (List.range sizes).mapM fun k => return ((signed16 (← b.u16 (from_ + 2 * k)) : Int) : Rat)
    return (← fixed e, atSize own values size isHeld round)
  match all.find? (·.1 = track) with
  | some (_, v) => return v
  | none =>
    let sorted := all.mergeSort fun a b => a.1 ≤ b.1
    return atSize (sorted.map (·.1)) (sorted.map (·.2)) track isHeld round

/-! ## `feat` and `ltag` -/

/-- A feature that a font tells of (`apple/feat#3`): its type, whether its settings exclude each other, the number of its name, its settings with the numbers of their names, and which one is on when nobody asks: the first one, or the one that it names (`apple/feat#5`). -/
structure FeatureName where
  type : Nat
  isExclusive : Bool
  name : Nat
  settings : List (Nat × Nat)
  /-- For a feature whose settings exclude each other. -/
  default? : Option Nat
deriving Repr, DecidableEq, Inhabited

def featureNames (b : Bytes) : Read (List FeatureName) := do
  if (← b.u32 0) ≠ 0x00010000 then return []
  (List.range (← b.u16 4)).mapM fun k => do
    let e := 12 + 12 * k
    let (type, count, table, flags, name) := (← b.u16 e, ← b.u16 (e + 2), ← b.u32 (e + 4), ← b.u16 (e + 8), ← b.u16 (e + 10))
    let settings ← (List.range count).mapM fun k => return (← b.u16 (table + 4 * k), ← b.u16 (table + 4 * k + 2))
    let isExclusive := flags.testBit 15
    let index := if flags.testBit 14 then flags % 0x100 else 0
    return { type, isExclusive, name, settings, default? := if isExclusive then settings[index]?.map (·.1) else none }

/-- The language tags of a font by their numbers (`apple/ltag#1`): each is a range of the table's bytes, in ASCII. -/
def languageTags (b : Bytes) : Read (List String) := do
  if (← b.u32 0) ≠ 1 then return []
  (List.range (← b.u32 8)).mapM fun k => do
    let (offset, length) := (← b.u16 (12 + 4 * k), ← b.u16 (14 + 4 * k))
    return String.ofList (← (List.range length).mapM fun k => return Char.ofNat (← b.u8 (offset + k)))

/-- The type of the feature for languages: a setting is one more than the number of a tag in `ltag` (`apple/feat#6`, `apple/ltag#1`). -/
def languageFeature : Nat := 39

end Fonts.Apple
