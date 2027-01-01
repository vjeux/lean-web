import Fonts.Sfnt

/-!
# What Apple's tables have in common

Lookup tables and state tables, of which `kern`, `kerx`, `mort`, `morx`, `ankr` and others are made (`apple/Tables`). Apple's TrueType Reference Manual is cited here by its pages and the numbers of their headings, `apple/Tables#3`: its words are Apple's.

A lookup table gives glyphs a value, in one of six formats. A state table is a machine: it goes from glyph to glyph, knows each by its class, and has for each class in each of its states an entry with the next
state and what is done there. In the first form of it everything is found by offsets in 16 bits and classes have 8 bits; in the extended one states and entries are numbers, and the classes are a lookup table.
-/

namespace Fonts.Apple

/-! ## Lookup tables (`apple/Tables#3`) -/

/-- How a value of a lookup table is stored: how many bytes it has, and what they say. -/
abbrev Value := Shape Nat

/-- What stands before the units of a search (`apple/Tables#2`): five numbers, of which the first two say how long each unit is and how many there are. The others follow from these, and nothing looks at them. A last unit for glyph 0xFFFF
ends a search and is not counted in `nUnits` by the examples of `morx`; some fonts count it, and it can't be found, since no glyph has that number. -/
structure Search where
  unitSize : Nat
  units : Nat
  start : Nat
deriving Inhabited

def Search.read (b : Bytes) (at_ : Nat) : Read Search := return { unitSize := ← b.u16 at_, units := ← b.u16 (at_ + 2), start := at_ + 10 }

/-- The first unit of a search whose first number is not below a glyph: they are in the order of these (`apple/Tables#5`). -/
def Search.first? (s : Search) (b : Bytes) (glyph : Nat) : Read (Option Nat) := go (s.units + 1) 0 s.units
where
  /-- The unit is somewhere from `low` on and before `high`, or it is `high`. -/
  go : (fuel low high : Nat) → Read (Option Nat)
    | 0, _, _ => return none
    | fuel + 1, low, high => do
      if high ≤ low then return if low < s.units then some (s.start + low * s.unitSize) else none
      let middle := (low + high) / 2
      if (← b.u16 (s.start + middle * s.unitSize)) < glyph then go fuel (middle + 1) high else go fuel low middle

/-- The value of a glyph in a lookup table, or nothing for one that the table doesn't have. `glyphs` is the number of glyphs of the font, which is how long an array of format 0 is.

- Format 0 (`apple/Tables#4`): a value for each glyph of the font.
- Format 2 (`apple/Tables#5`): segments of glyphs, each with its last one first, and with one value for all its glyphs.
- Format 4 (`apple/Tables#6`): the same segments, each with an offset to where its glyphs have a value each.
- Format 6 (`apple/Tables#7`): pairs of a glyph and its value.
- Format 8 (`apple/Tables#8`): an array from one glyph on, whose values have two bytes.
- Format 10 (`apple/Tables#9`): the same with values of 1, 2, 4 or 8 bytes, as it says itself.

A format that is none of these says nothing. -/
def lookup? (b : Bytes) (value : Value) (glyphs glyph : Nat) : Read (Option Nat) := do
  match ← b.u16 0 with
  | 0 => if glyph < glyphs then some <$> value.read b (2 + glyph * value.size) else return none
  | 2 =>
    let some at_ ← (← Search.read b 2).first? b glyph | return none
    if (← b.u16 (at_ + 2)) ≤ glyph then some <$> value.read b (at_ + 4) else return none
  | 4 =>
    let some at_ ← (← Search.read b 2).first? b glyph | return none
    let first ← b.u16 (at_ + 2)
    if first ≤ glyph then some <$> value.read b ((← b.u16 (at_ + 4)) + (glyph - first) * value.size) else return none
  | 6 =>
    let some at_ ← (← Search.read b 2).first? b glyph | return none
    if (← b.u16 at_) = glyph then some <$> value.read b (at_ + 2) else return none
  | 8 =>
    let first ← b.u16 2
    if first ≤ glyph ∧ glyph < first + (← b.u16 4) then some <$> b.u16 (6 + 2 * (glyph - first)) else return none
  | 10 =>
    let (size, first) := (← b.u16 2, ← b.u16 4)
    if !(first ≤ glyph ∧ glyph < first + (← b.u16 6)) then return none
    let at_ := 8 + size * (glyph - first)
    match size with
    | 1 => some <$> b.u8 at_
    | 2 => some <$> b.u16 at_
    | 4 => some <$> b.u32 at_
    | 8 => return some ((← b.u32 at_) * 0x100000000 + (← b.u32 (at_ + 4)))
    | _ => return none
  | _ => return none

/-! ## State tables (`apple/Tables#10`, `apple/Tables#14`) -/

/-- The classes that every state table has, 0 to 3 (`apple/Tables#11`). -/
def endOfText : Nat := 0
def outOfBounds : Nat := 1
def deletedClass : Nat := 2
def endOfLine : Nat := 3

/-- The number that a glyph has that was taken away: it stays in its place, for later tables to see (`apple/Tables#11`). -/
def deletedGlyph : Nat := 0xFFFF

/-- What a machine does at a glyph: the state that it goes to, its flags, and the other numbers of the entry. -/
structure Entry where
  newState : Nat
  flags : Nat
  /-- The numbers behind the flags, as many as this kind of table has. -/
  others : List Nat := []
deriving Repr, DecidableEq, Inhabited

/-- A state table of either form. Its states are numbers in the extended one, and their offsets in the other. -/
structure Machine where
  isExtended : Bool := false
  classes : Nat := 0
  /-- The class that the font has for a glyph, and nothing where it has none, which is out of bounds. -/
  own? : (glyph : Nat) → Read (Option Nat) := fun _ => return none
  class_ : (glyph : Nat) → Read Nat
  entry : (state class_ : Nat) → Read Entry
  /-- The state for the start of a text and for that of a line. -/
  startOfText : Nat
  startOfLine : Nat
instance : Inhabited Machine := ⟨{ class_ := fun _ => return outOfBounds, entry := fun _ _ => return default, startOfText := 0, startOfLine := 1 }⟩

/-- Where a text is in its paragraph: whether a line begins or ends with it, and not the text itself. -/
structure Ends where
  startsLine : Bool := false
  endsLine : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- A state table from its header on: the size of a state, and where the classes, the states and the entries are. `others` is how many numbers of 16 bits an entry has behind its flags.

- In the first form (`apple/Tables#11`, `apple/Tables#12`, `apple/Tables#13`) the classes are an array of 8 bits from one glyph on, and a glyph before or behind it is out of bounds. A state
  has 8 bits for each class, the number of an entry, and `newState` is where the next state begins, in bytes from the beginning of the table.
- In the extended form (`apple/Tables#14`) the classes are a lookup table, a state has 16 bits for each class, and `newState` is a number.
- The first form can have states before the one that a text begins in: a font can say so by where its states begin (`apple/kern#4`). So a state is its offset there.

A class that is not among the font's counts as out of bounds. -/
def Machine.read (b : Bytes) (isExtended : Bool) (others glyphs : Nat) : Read Machine := do
  let number (k : Nat) : Read Nat := if isExtended then b.u32 (4 * k) else b.u16 (2 * k)
  let (classes, classTable, stateArray, entryTable) := (← number 0, ← number 1, ← number 2, ← number 3)
  let inside (c : Nat) : Nat := if c < classes then c else outOfBounds
  let entry (state class_ : Nat) : Read Entry := do
    let k ← if isExtended then b.u16 (stateArray + 2 * (state * classes + class_)) else b.u8 (state + class_)
    let at_ := entryTable + k * (4 + 2 * others)
    return { newState := ← b.u16 at_, flags := ← b.u16 (at_ + 2), others := ← (List.range others).mapM fun k => b.u16 (at_ + 4 + 2 * k) }
  if classes < 4 then throw "a state table without the four classes that each has"
  if isExtended then
    let table ← b.drop classTable
    let class_ (glyph : Nat) : Read Nat := do
      if glyph = deletedGlyph then return deletedClass
      return inside ((← lookup? table uint16 glyphs glyph).getD outOfBounds)
    return { isExtended, classes, own? := lookup? table uint16 glyphs, class_, entry, startOfText := 0, startOfLine := 1 }
  else
    let (first, count) := (← b.u16 classTable, ← b.u16 (classTable + 2))
    let class_ (glyph : Nat) : Read Nat := do
      if glyph = deletedGlyph then return deletedClass
      if glyph < first ∨ first + count ≤ glyph then return outOfBounds
      return inside (← b.u8 (classTable + 4 + (glyph - first)))
    let own? (glyph : Nat) : Read (Option Nat) := if first ≤ glyph ∧ glyph < first + count then some <$> b.u8 (classTable + 4 + (glyph - first)) else return none
    return { classes, own?, class_, entry, startOfText := stateArray, startOfLine := stateArray + classes }

/-- Whether a client that saves its time by it doesn't start a machine for a line at all: when no glyph of the line has a class in the font that leads out of the first state or does something there; or, with an extended table in which nothing is done at the end of a text and for glyphs out of bounds, none that something is done for in any state. By the text a machine
goes over every line, and does something also for glyphs that the font gives no class, which are out of bounds. `starts` says of an entry that it marks something, and `acts` that it does something. -/
def Machine.isIdle (m : Machine) (starts acts : Entry → Bool) (glyphs : List Nat) : Read Bool := do
  let own ← glyphs.eraseDups.mapM fun g => do
    if g = deletedGlyph then return (g, some deletedClass)
    return (g, ← m.own? g)
  let hasOne (is : Nat → Bool) : Bool := own.any fun (_, c) => c.any is
  if m.classes > 512 then return own.all fun (_, c) => c.isNone
  let first ← (List.range m.classes).filterM fun c => do
    let e ← m.entry m.startOfText c
    return e.newState ≠ m.startOfText || starts e || acts e
  if !hasOne first.contains then return true
  if !m.isExtended then return false
  -- every state that one can come to, and the classes for which something is done in one
  let step (all : List Nat × List Nat × List Nat) : Read (List Nat × List Nat × List Nat) := do
    let (seen, open_, acting) := all
    let found ← open_.flatMapM fun s => (List.range m.classes).mapM fun c => return (c, ← m.entry s c)
    let next := ((found.map (·.2.newState)).eraseDups).filter (!seen.contains ·)
    return (seen ++ next, next, (acting ++ (found.filter fun (_, e) => acts e).map (·.1)).eraseDups)
  let (_, _, acting) ← (List.range 65536).foldlM (init := ([m.startOfText], [m.startOfText], [])) fun all _ => if all.2.1.isEmpty then return all else step all
  if acting.contains endOfText || acting.contains outOfBounds then return false
  return !hasOne acting.contains

/-- What a machine leaves behind at each step: a glyph can be changed, put in and taken out, and the place where it goes on is told. -/
structure Step (σ : Type) where
  state : σ
  /-- Where the next glyph is that it looks at. -/
  next : Nat
  /-- How much work it was besides the step itself. -/
  cost : Nat := 0
deriving Inhabited

/-- A machine goes from glyph to glyph, does at each what the entry for its class and the state says, and at last what the entry for the end of the text or the line says (`apple/Tables#10`).
State 0 is for the start of a text and state 1 for that of a line (`apple/Tables#12`), and `ends` says which one it is.

`glyph` gives the glyph at a place, or nothing behind the last one; `act` does what an entry says at a place and gives where to go on: at the same glyph where the entry says so. Behind the last glyph there is one action, and that is the end, unless it stays there and has put a glyph in. A machine that stays at a glyph for ever is one
of a broken font: when it has stayed 16,384 times in all it goes on each time. `isOff` says which glyphs the machine passes since their part of the text doesn't have its feature: it begins again behind them. The answer has what is left of the work, too. -/
def Machine.run {σ : Type} (m : Machine) (ends : Ends) (glyph : σ → Nat → Option Nat) (isOff : σ → Nat → Bool) (act : σ → (place : Nat) → Entry → Read (Step σ)) (work : Nat) (s : σ) : Read (σ × Nat) :=
  go work 0 (if ends.startsLine then m.startOfLine else m.startOfText) s 16384 work
where
  go : (fuel place state : Nat) → σ → (stays work : Nat) → Read (σ × Nat)
    | 0, _, _, _, _, _ => .error (.limit "work for a text")
    | fuel + 1, place, state, s, stays, work => do
      if work = 0 then .error (.limit "work for a text")
      match glyph s place with
      | none =>
        if place > 0 && isOff s (place - 1) then return (s, work - 1)
        let entry ← m.entry state (if ends.endsLine then endOfLine else endOfText)
        let step ← act s place entry
        if step.next ≤ place && (glyph step.state step.next).isSome && stays > 0 then go fuel step.next entry.newState step.state (stays - 1) (work - 1 - step.cost) else return (step.state, work - 1)
      | some g =>
        if isOff s place then go fuel (place + 1) m.startOfText s stays (work - 1)
        else
          let entry ← m.entry state (← m.class_ g)
          let step ← act s place entry
          let work := work - 1 - step.cost
          if step.next ≤ place then
            if stays = 0 then go fuel (place + 1) entry.newState step.state 0 work else go fuel step.next entry.newState step.state (stays - 1) work
          else go fuel step.next entry.newState step.state stays work

end Fonts.Apple
