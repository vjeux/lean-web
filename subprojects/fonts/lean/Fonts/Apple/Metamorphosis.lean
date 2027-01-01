import Fonts.Apple.Tables
import Fonts.Layout.Position
import Fonts.Layout.Substitute

/-!
# `morx` and `mort`: glyphs that become others

What stands in the place of `GSUB` in fonts for Apple's systems (`apple/morx`, `apple/mort`). The table has chains; each has the features that turn its parts on and off, and
subtables that go over the glyphs of a line one after the other: they change their order, put other glyphs in their place, make ligatures of them, and insert some. `mort` is the older table, with state tables of the first form
and offsets where `morx` has numbers.
-/

namespace Fonts.Apple

open Layout

/-! ## Features -/

/-- A setting of a feature, as a font and somebody who asks for it name it: its type and its selector in Apple's registry of features. -/
abbrev Setting := Nat × Nat

/-- An entry of the table of features. -/
structure FeatureEntry where
  setting : Setting
  enable : Nat
  disable : Nat
deriving Repr, DecidableEq, Inhabited

/-- The bits of a chain for what somebody asks for (`apple/morx#4`): those that it has by itself, and then for each entry in its order whose setting is asked for, without those that the entry takes away and with those that it gives. So of two entries
the later one has the last word, and the order of what is asked for doesn't count. -/
def flagsOf (standard : Nat) (entries : List FeatureEntry) (asked : List Setting) : Nat :=
  entries.foldl (init := standard) fun flags e => if asked.contains e.setting then (flags &&& e.disable) ||| e.enable else flags

/-- What somebody asks for in the end: of two settings of a feature whose settings exclude each other the later one counts, and of any other feature the later one of the two that turn the same thing on and off, for those are an even number and the next one (`apple/feat#3`). -/
def lastSettings (isExclusive : Nat → Bool) (asked : List Setting) : List Setting :=
  asked.foldl (init := []) fun all (type, own) => (type, own) :: all.filter fun (t, s) => !(t = type && (isExclusive type || s / 2 = own / 2))

/-- How a client goes over glyphs where it does something else than the text, or where that says nothing (`docs/disagreements.md`, `docs/open-points.md`). -/
structure MorphManner where
  /-- A value of 0 in a lookup table puts the glyph for missing characters there; by the text the glyph stays as it is (`apple/morx#14`). -/
  putsZero : Bool := false
  /-- Behind the last glyph a contextual substitution changes the last one again, if there is a marked glyph, and else does nothing. -/
  changesLastAtEnd : Bool := false
  /-- A ligature is made only in front of a glyph, and not at the end of the text. -/
  needsNextForLigature : Bool := false
  /-- A list of actions makes one ligature: a second one takes the first one in, and what the components have is added up over both. -/
  hasOneLigature : Bool := false
  /-- How many components the stack has: 16 (`apple/mort#8`). -/
  mostComponents : Nat := 16
  /-- Without a marked glyph the first one is it, and the first of those that change their order. The text doesn't say what an entry does that asks for a glyph that nothing marked. -/
  marksFirst : Bool := false
  /-- How many glyphs can change their order together. -/
  mostRearranged? : Option Nat := none
  /-- `mort` has a table of the glyphs that are inserted, whose place stands behind the header, and its entries have numbers of glyphs in it, 0xFFFF for none, as those of `morx`. By its page they have offsets, and 0 for none (`apple/mort#10`). -/
  hasInsertionTable : Bool := false
  /-- A machine that stays where it has inserted glyphs behind the current one looks at this one again. By the text it goes on with the first one inserted (`apple/morx#12`). -/
  staysBeforeInserted : Bool := false
  /-- Glyphs that are inserted at the marked one don't move the mark that the same entry sets. -/
  forgetsMoved : Bool := false
  /-- Lookup tables of format 10 have no values here. -/
  lacksFormat10 : Bool := false
  /-- A subtable whose bits for glyphs have none of those of the text is applied all the same. By the text it can be left out (`apple/morx#6`). -/
  ignoresCoverage : Bool := false
  /-- A machine is not started where it looks idle (`Machine.isIdle`). -/
  skipsIdle : Bool := false
  /-- A glyph before which others are inserted has the class of the last one of them from then on, and is deleted with one of them. -/
  givesClassOn : Bool := false
  /-- A glyph that was deleted, and what is inserted for it, goes in the end though a later subtable gives it another number. By the text only the deleted glyph itself is taken away (`apple/morx#10`). -/
  staysDeleted : Bool := false
deriving Repr, DecidableEq, Inhabited

/-! ## Chains -/

/-- A subtable of a chain (`apple/morx#7`, `apple/mort#5`): what it is for, and its bytes behind its header, up to its end. -/
structure Subtable where
  kind : Nat
  /-- Whether it is for vertical lines, and else for horizontal ones, unless it is for both. -/
  isVertical : Bool
  isForBoth : Bool
  /-- Whether it goes from the last glyph to the first one. -/
  isDescending : Bool
  /-- Whether it goes in the order of the text, or against that, and not in that of the line. -/
  isLogical : Bool
  /-- The features whose bits turn it on. -/
  flags : Nat
  bytes : Bytes
  /-- Which glyphs it is for, by a bit each, in version 3 of `morx` (`apple/morx#6`). A subtable without the bits is for all. -/
  coverage? : Option Bytes := none
deriving Inhabited

structure Chain where
  standard : Nat
  features : List FeatureEntry
  subtables : List Subtable
deriving Inhabited

/-- What the bits of a subtable's `coverage` say, of which `mort` has the upper sixteen but for the one that says that the order is that of the text, and three for the kind. -/
def subtableOf (isExtended : Bool) (coverage flags : Nat) (bytes : Bytes) : Subtable :=
  let bit (k : Nat) : Bool := coverage.testBit (if isExtended then k else k - 16)
  { kind := coverage % (if isExtended then 0x100 else 8), isVertical := bit 31, isDescending := bit 30, isForBoth := bit 29, isLogical := isExtended && bit 28, flags, bytes }

/-- The chains of `morx` (`isExtended`, `apple/morx#3`) or `mort` (`apple/mort#3`). Each says how long it is, and so does each subtable; the last subtable of a chain is as long as its chain, whatever it says, for fonts have subtables whose length is wrong. The
coverage of glyphs stands behind the last subtable from version 3 on (`apple/morx#6`), and an offset of 0 in it is for a subtable that has none. A version that is none of these says nothing. -/
def chains (b : Bytes) (isExtended : Bool) : Read (List Chain) := do
  let version ← if isExtended then b.u16 0 else (· / 0x10000) <$> b.u32 0
  unless (if isExtended then version = 2 ∨ version = 3 else version = 1) do return []
  let count ← b.u32 4
  let mut at_ := 8
  let mut all := []
  for _ in [0:min count b.size] do
    let own ← b.drop at_
    let (standard, length) := (← own.u32 0, ← own.u32 4)
    let (featureCount, subtableCount, start) ← if isExtended then pure (← own.u32 8, ← own.u32 12, 16) else pure (← own.u16 8, ← own.u16 10, 12)
    let features ← (List.range (min featureCount own.size)).mapM fun k => do
      let e := start + 12 * k
      return { setting := (← own.u16 e, ← own.u16 (e + 2)), enable := ← own.u32 (e + 4), disable := ← own.u32 (e + 8) : FeatureEntry }
    let mut from_ := start + 12 * featureCount
    let mut subtables := []
    for k in [0:min subtableCount own.size] do
      let (size, coverage, flags, head) ← if isExtended then pure (← own.u32 from_, ← own.u32 (from_ + 4), ← own.u32 (from_ + 8), 12)
        else pure (← own.u16 from_, ← own.u16 (from_ + 2), ← own.u32 (from_ + 4), 8)
      let window ← if k + 1 = subtableCount then own.drop (from_ + head) else own.sub (from_ + head) (size - head)
      subtables := subtableOf isExtended coverage flags window :: subtables
      from_ := from_ + size
    let coverages ← if isExtended && version = 3 then do
        let table ← own.drop from_
        (List.range subtableCount).mapM fun k => do
          let offset ← table.u32 (4 * k)
          if offset = 0 then return none else some <$> table.drop offset
      else pure []
    let own := subtables.reverse.zipIdx.map fun (s, k) => { s with coverage? := (coverages[k]?).join }
    all := { standard, features, subtables := own } :: all
    at_ := at_ + length
  return all.reverse

/-- Whether the bit of a glyph is set (`apple/morx#6`): the lowest one of a byte is for its first glyph. A glyph behind the end of the bits has none. -/
def isCovered (bits : Bytes) (glyph : Nat) : Bool := match bits.u8 (glyph / 8) with
  | .ok n => n.testBit (glyph % 8)
  | .error _ => false

/-! ## Glyphs on their way

A subtable works on the glyphs of a line in the order in which it goes over them. A glyph that is taken away becomes the deleted glyph, 0xFFFF, which later subtables see, and which goes only at the end. -/

/-- The glyphs, and what a machine remembers. -/
structure Glyphs where
  items : Array Item
  /-- The marked glyph, or the first one of those that change their order, and the last one of these. -/
  mark? : Option Nat := none
  last? : Option Nat := none
  /-- The places of the components of a ligature, the last one first. -/
  stack : List Nat := []
deriving Inhabited

def Glyphs.glyph (g : Glyphs) (place : Nat) : Option Nat := g.items[place]?.map (·.glyph)

/-- What a step does with a glyph that takes the place of another one. -/
abbrev Change := Item → (glyph : Nat) → Item

/-- The flag of an entry for staying at the glyph where the machine is (`apple/morx#8`, `apple/morx#9`, `apple/morx#10`, `apple/morx#12`). -/
def dontAdvance : Nat := 0x4000
/-- The flag for the current glyph to be the marked one, the first one of a rearrangement, or a component. -/
def setMark : Nat := 0x8000

def nextOf (place flags : Nat) : Nat := if flags &&& dontAdvance ≠ 0 then place else place + 1

/-! ### Rearrangement (`apple/morx#8`, `apple/mort#6`) -/

/-- What each verb does: how many glyphs it takes from the start and from the end, and whether each of these pairs is turned round. `A` and `B` stand at the start, `C` and `D` at the end: `ABxCD => DCxBA` is 2, 2, and both turned. -/
def verbs : List (Nat × Nat × Bool × Bool) := [
  (0, 0, false, false), (1, 0, false, false), (0, 1, false, false), (1, 1, false, false), (2, 0, false, false), (2, 0, true, false), (0, 2, false, false), (0, 2, false, true),
  (1, 2, false, false), (1, 2, false, true), (2, 1, false, false), (2, 1, true, false), (2, 2, false, false), (2, 2, true, false), (2, 2, false, true), (2, 2, true, true)]

/-- The glyphs from the first to the last one in their new order: those of the end, what is between, and those of the start. A verb that takes more glyphs than there are does nothing. -/
def rearranged {α : Type} (verb : Nat) (all : List α) : List α :=
  let (front, back, isFrontTurned, isBackTurned) := verbs.getD verb (0, 0, false, false)
  if all.length < front + back then all
  else
    let (start, end_) := (all.take front, all.drop (all.length - back))
    let turned (is : Bool) (l : List α) : List α := if is then l.reverse else l
    turned isBackTurned end_ ++ (all.drop front).take (all.length - front - back) ++ turned isFrontTurned start

/-- One step: the first and the last glyph are set by the flags, and then the verb is done. Behind the last glyph of the text the last one is that (`docs/open-points.md`). Glyphs that change their places have one cluster then, that of the first of their characters. -/
def rearrange (how : MorphManner) (join : List Item → List Item) (g : Glyphs) (place : Nat) (e : Entry) : Read (Step Glyphs) := do
  -- behind the last glyph there is no first one, and so nothing to rearrange
  let g := if e.flags &&& setMark ≠ 0 then { g with mark? := some place } else g
  let g := if e.flags &&& 0x2000 ≠ 0 && g.items.size > 0 then { g with last? := some (min place (g.items.size - 1)) } else g
  let verb := e.flags % 16
  match g.mark? <|> (if how.marksFirst then some 0 else none), g.last? with
  | some first, some last =>
    let count := last + 1 - first
    let (front, back, _, _) := verbs.getD verb (0, 0, false, false)
    if verb = 0 || count < max 1 (front + back) || how.mostRearranged?.any (· < count) then return { state := g, next := nextOf place e.flags }
    let all := (List.range' first count).filterMap (g.items[·]?)
    -- the glyphs up to the current one belong together with those that moved
    let further := (List.range' (last + 1) (place - last)).filterMap (g.items[·]?)
    let { items, mark?, last?, stack } := g
    let items := (join (rearranged verb all ++ further)).zipIdx.foldl (init := items) fun items (x, k) => items.set! (first + k) x
    return { state := { items, mark?, last?, stack }, next := nextOf place e.flags, cost := count + further.length }
  | _, _ => return { state := g, next := nextOf place e.flags }

/-! ### Contextual substitution (`apple/morx#9`, `apple/mort#7`) -/

/-- One step: the marked glyph and the current one are looked up in the tables that the entry names, and only then can the current one become the marked one. `replacement` has the glyph for one in the table with a number,
or nothing: a value of 0 leaves the glyph as it is (`apple/morx#14`). -/
def substitute (how : MorphManner) (change : Change) (replacement : (table glyph : Nat) → Read (Option Nat)) (g : Glyphs) (place : Nat) (e : Entry) : Read (Step Glyphs) := do
  let (forMark, forCurrent) := (e.others.getD 0 0xFFFF, e.others.getD 1 0xFFFF)
  if how.changesLastAtEnd && place ≥ g.items.size && g.mark?.isNone then return { state := g, next := place + 1 }
  let replaced (items : Array Item) (at_ table : Nat) : Read (Array Item) := do
    let some x := items[at_]? | return items
    match ← replacement table x.glyph with
    | some glyph => return items.set! at_ (change x glyph)
    | none => return items
  -- taken apart, so that nobody else holds the line while one of its glyphs changes, and it isn't copied
  let { items, mark?, last?, stack } := g
  let items ← match mark? <|> (if how.marksFirst then some 0 else none) with
    | some mark => replaced items mark forMark
    | none => pure items
  -- behind the last glyph there is none to change
  let items ← if place < items.size then replaced items place forCurrent else if how.changesLastAtEnd then replaced items (items.size - 1) forCurrent else pure items
  let mark? := if e.flags &&& setMark ≠ 0 && place < items.size then some place else mark?
  return { state := { items, mark?, last?, stack }, next := nextOf place e.flags }

/-! ### Ligatures (`apple/morx#10`, `apple/mort#8`) -/

/-- Where the parts of a table of ligatures are: the actions, the components and the ligatures themselves, by their numbers. -/
structure Ligatures where
  /-- An action by its number: an offset of `mort` is one. -/
  action : Nat → Read Nat
  /-- What a component adds, for the number that comes of an action and a glyph. -/
  component : Int → Read Nat
  /-- The ligature for the sum of what its components have. -/
  ligature : Nat → Read Nat

/-- The lower 30 bits of an action, with their sign. -/
def signed30 (action : Nat) : Int := Bytes.signed 30 (action % 0x40000000)

/-- The actions for the glyphs on the stack, one for each from the one that was pushed last. Each adds what its component has. One that stores puts the ligature in the
place of its glyph, and the sum starts from 0 again; the glyphs that were popped since the last one become the deleted glyph. The last action of a list stores, too, and ends it. What is left on the stack, and the ligatures that were made, are there for the next ones:
a ligature can be a component of another one (`apple/mort#8`). An empty stack ends it too. -/
def Ligatures.act (l : Ligatures) (how : MorphManner) (change : Change) (merge : Array Item → (first last : Nat) → Array Item) : (fuel : Nat) → (action : Nat) → (sum : Nat) → (popped made : List Nat) → Glyphs → Read Glyphs
  | 0, _, _, _, made, g => return { g with stack := made.reverse ++ g.stack }
  | fuel + 1, at_, sum, popped, made, g => match g.stack with
    -- without a glyph for an action what was popped stays as it is
    | [] => return { g with stack := if how.hasOneLigature then [] else made.reverse }
    | place :: stack => do
      let some x := g.items[place]? | return { g with stack := [] }
      -- an action that can't be read ends the list, and the glyphs that no ligature has taken are still on the stack
      let broken : Glyphs := { g with stack := made.reverse ++ popped.reverse ++ (place :: stack) }
      let some (action, sum) := (do let action ← l.action at_; return (action, sum + (← l.component (signed30 action + x.glyph))) : Read (Nat × Nat)).toOption | return broken
      let (isLast, stores) := (action.testBit 31, action.testBit 31 || action.testBit 30)
      if !stores then act l how change merge fuel (at_ + 1) sum (place :: popped) made { g with stack }
      else
        let some glyph := (l.ligature sum).toOption | return broken
        let g := { g with stack }
        let ligature := change x glyph
        let items := g.items.set! place { ligature with isLigature := !popped.isEmpty }
        let items := popped.foldl (fun items k => items.modify k fun y => { y with glyph := deletedGlyph, isDeleted := true }) items
        let g := { g with items := merge items place (popped.foldl max place) }
        if isLast then return { g with stack := made.reverse ++ (place :: g.stack) }
        else if how.hasOneLigature then act l how change merge fuel (at_ + 1) sum [place] made g
        else act l how change merge fuel (at_ + 1) 0 [] (place :: made) g

/-- One step of a machine for ligatures. `start?` is where the actions of an entry begin, if it has some. A glyph that is a component is pushed once, though the machine stays at it. -/
def ligate (l : Ligatures) (how : MorphManner) (start? : Entry → Option Nat) (change : Change) (merge : Array Item → (first last : Nat) → Array Item) (g : Glyphs) (place : Nat) (e : Entry) : Read (Step Glyphs) := do
  let g := if e.flags &&& setMark ≠ 0 && place < g.items.size && g.stack.head? ≠ some place then { g with stack := (place :: g.stack).take how.mostComponents } else g
  let g ← match start? e with
    | some first => if how.needsNextForLigature && place ≥ g.items.size then pure g else l.act how change merge (how.mostComponents + 1) first 0 [] [] g
    | none => pure g
  return { state := g, next := nextOf place e.flags }

/-! ### Insertion (`apple/morx#12`, `apple/mort#10`) -/

/-- The glyphs of a line on both sides of a place, so that some can be put in there: those before it, and those from it on. -/
structure Sides where
  front : Array Item
  back : List Item
  mark? : Option Nat := none
deriving Inhabited

def Sides.at? (l : Sides) (place : Nat) : Option Item := if place < l.front.size then l.front[place]? else l.back[place - l.front.size]?

/-- The same with the place between the two sides further on. -/
def Sides.goTo (l : Sides) (place : Nat) : Sides :=
  let { front, back, mark? } := l
  let (front, back) := go back front
  { front, back, mark? }
where
  go : List Item → Array Item → Array Item × List Item
    | [], front => (front, [])
    | x :: rest, front => if front.size < place then go rest (front.push x) else (front, x :: rest)

/-- A change of one glyph. -/
def Sides.change (l : Sides) (place : Nat) (f : Item → Item) : Sides := if place < l.front.size then { l with front := l.front.modify place f } else { l with back := l.back.modify (place - l.front.size) f }

/-- Some glyphs put in before a place that is not behind the current glyph, or right behind it. -/
def Sides.put (l : Sides) (k : Nat) (new : List Item) : Sides :=
  let { front, back, mark? } := l
  if k ≤ front.size then
    let (front, moved) := (List.range (front.size - k)).foldl (init := (front, ([] : List Item))) fun (front, moved) _ => match front.back? with
      | some x => (front.pop, x :: moved)
      | none => (front, moved)
    { front := moved.foldl Array.push (new.foldl Array.push front), back, mark? }
  else match back with
    | x :: rest => { front, back := x :: (new ++ rest), mark? }
    | [] => { front, back := new, mark? }

/-- The glyphs that an entry inserts, before or behind a glyph: at the marked one first, and then at the current one. A machine that stays goes on with the first glyph inserted behind the current one, and one that goes on passes all that were inserted: these are not
looked at. `list` has some glyphs from a number on. A glyph that is inserted stands for the characters of the one that it is inserted at, and one at the end of the text for those of the last glyph. -/
def insert (how : MorphManner) (list : (first count : Nat) → Read (List Nat)) (made : Item → Nat → Item) (l : Sides) (place : Nat) (e : Entry) : Read (Step Sides) := do
  let (forCurrent, forMark) := (e.others.getD 0 0xFFFF, e.others.getD 1 0xFFFF)
  let l := l.goTo place
  let before := place
  let some last := l.back.head? <|> l.front.back? | return { state := l, next := place + 1 }
  -- the glyphs, and whether the one that they are inserted at is deleted with one of them
  let glyphs (x : Item) (first count : Nat) : Read (List Item × Bool) := do
    if first = 0xFFFF then return ([], false)
    let all ← list first count
    let new := all.foldl (init := (([] : List Item), false)) fun (new, isOver) glyph =>
      let isOver := isOver || how.givesClassOn && glyph = deletedGlyph
      ({ made x glyph with isDeleted := x.isDeleted || isOver || glyph = deletedGlyph } :: new, isOver)
    return (new.1.reverse, new.2)
  let taken (new : List Item) (isOver : Bool) (x : Item) : Item := match new.getLast? with
    | some last => if how.givesClassOn then { x with isDeleted := x.isDeleted || isOver, class_ := last.class_ } else x
    | none => x
  let (l, place, cost) ← match (l.mark? <|> (if how.marksFirst then some 0 else none)).bind fun mark => (l.at? mark).map (mark, ·) with
    | some (mark, x) => do
      let (new, isOver) ← glyphs x forMark (e.flags % 0x20)
      let isBefore := e.flags &&& 0x0400 ≠ 0
      let l := if isBefore && how.givesClassOn && !new.isEmpty then l.change mark (taken new isOver) else l
      let k := if isBefore then mark else mark + 1
      -- what stands behind the place of the insertion moves on, the marked glyph too when they are before it
      let further := if k ≤ place || how.forgetsMoved && mark = place then place + new.length else place
      -- read before the glyphs are put in, so that nobody else holds the line then and it isn't copied
      let old? := l.mark?
      let put := if new.isEmpty then l else l.put k new
      pure ({ put with mark? := if new.isEmpty then old? else some (if isBefore && !how.forgetsMoved then mark + new.length else mark) }, further, if new.isEmpty then 0 else max place mark - min place mark + new.length)
    | none => pure (l, place, 0)
  let l := l.goTo place
  let l := if e.flags &&& setMark ≠ 0 && !l.back.isEmpty then { l with mark? := some (if how.forgetsMoved then before else place) } else l
  let isStill := e.flags &&& dontAdvance ≠ 0
  let (new, isOver) ← glyphs (l.back.head?.getD last) forCurrent (e.flags / 0x20 % 0x20)
  if new.isEmpty then return { state := l, next := if isStill then place else place + 1, cost }
  let isBefore := e.flags &&& 0x0800 ≠ 0 || l.back.isEmpty
  let mark? := l.mark?.map fun mark => if !how.forgetsMoved && (mark > place || (mark = place && isBefore)) then mark + new.length else mark
  let { front, back, .. } := l
  let back := match back with
    | x :: rest => if isBefore then new ++ taken new isOver x :: rest else x :: (new ++ rest)
    | [] => new
  let next := if isStill then (if isBefore || how.staysBeforeInserted then place else place + 1) else place + 1 + new.length
  return { state := { front, back, mark? }, next, cost := cost + new.length }

/-! ## A line -/

/-- What a subtable does to some glyphs, in the order in which it goes over them. -/
structure Tools where
  /-- How many glyphs the font has. -/
  count : Nat
  change : Change
  /-- What glyphs that change their order become, and those from the first to the last component of a ligature. -/
  join : List Item → List Item
  merge : Array Item → (first last : Nat) → Array Item
  ends : Ends := {}
  how : MorphManner := {}

/-- The place of a glyph in a table of `mort` that is indexed by words from the beginning of the state table (`apple/mort#7`, `apple/mort#8`). -/
def wordAt (b : Bytes) (n : Int) : Read Nat := if n < 0 then throw "a place before the beginning of a table" else b.u16 (2 * n.toNat)

/-- The glyphs behind a subtable, and what is left of the work. One of a kind that nobody knows changes nothing. -/
def Subtable.run (s : Subtable) (isExtended : Bool) (t : Tools) (isOff : Item → Bool) (work : Nat) (items : Array Item) : Read (Array Item × Nat) := do
  let b := s.bytes
  let number (k : Nat) : Read Nat := if isExtended then b.u32 (16 + 4 * k) else b.u16 (8 + 2 * k)
  let machine (others : Nat) : Read Machine := Machine.read b isExtended others t.count
  let go (m : Machine) (act : Glyphs → Nat → Entry → Read (Step Glyphs)) : Read (Array Item × Nat) := return (fun (g, left) => (g.items, left)) (← m.run t.ends Glyphs.glyph (fun g k => (g.items[k]?).any isOff) act work { items })
  -- what a kind of machine starts with, and what it does
  let isIdle (m : Machine) (starts acts : Entry → Bool) : Bool := t.how.skipsIdle && (m.isIdle starts acts (items.toList.map (·.glyph))).toOption.getD false
  let marks (e : Entry) : Bool := e.flags &&& setMark ≠ 0
  let putIn (list : (first count : Nat) → Read (List Nat)) (none_ : Nat) : Read (Array Item × Nat) := do
    let act (l : Sides) (place : Nat) (e : Entry) := insert t.how list t.change l place { e with others := e.others.map fun n => if n = none_ then 0xFFFF else n }
    let m ← machine 2
    if isIdle m marks (fun e => e.flags % 0x400 ≠ 0 && e.others.any (· ≠ none_)) then return (items, work)
    let (l, left) ← m.run t.ends (fun l k => (l.at? k).map (·.glyph)) (fun l k => (l.at? k).any isOff) act work { front := Array.emptyWithCapacity items.size, back := items.toList }
    return (l.back.foldl Array.push l.front, left)
  let looked? (table : Bytes) (glyph : Nat) : Read (Option Nat) := do
    if t.how.lacksFormat10 && (← table.u16 0) = 10 then return none
    return (← lookup? table uint16 t.count glyph).filter fun n => n ≠ 0 || t.how.putsZero
  match s.kind with
  | 0 =>
    let m ← machine 0
    if isIdle m marks (·.flags % 16 ≠ 0) then return (items, work)
    go m (rearrange t.how t.join)
  | 1 =>
    let tables ← number 0
    let replacement (table glyph : Nat) : Read (Option Nat) := do
      if isExtended then
        if table = 0xFFFF then return none
        let own ← b.drop (tables + (← b.u32 (tables + 4 * table)))
        looked? own glyph
      else
        -- an offset of 0 is for none
        if table = 0 || glyph = deletedGlyph then return none
        return some (← wordAt b (Bytes.signed 16 table + glyph)) |>.filter (· ≠ 0)
    let m ← machine 2
    if isIdle m marks (·.others.any (· ≠ if isExtended then 0xFFFF else 0)) then return (items, work)
    go m (substitute t.how t.change replacement)
  | 2 =>
    if isExtended then
      let (actions, components, ligatures) := (← number 0, ← number 1, ← number 2)
      let l : Ligatures := { action := fun k => b.u32 (actions + 4 * k), component := fun n => if n < 0 then throw "a component before the first one" else b.u16 (components + 2 * n.toNat), ligature := fun n => b.u16 (ligatures + 2 * n) }
      let m ← machine 1
      if isIdle m marks (·.flags &&& 0x2000 ≠ 0) then return (items, work)
      go m (ligate l t.how (fun e => if e.flags &&& 0x2000 ≠ 0 then e.others.head? else none) t.change t.merge)
    else
      -- everything is an offset from the beginning of the table: the actions in bytes, the components in words, and the sums in bytes
      let (components, ligatures) := (← number 1, ← number 2)
      let l : Ligatures := { action := fun k => b.u32 (4 * k), component := fun n => if 2 * n < components then throw "a component before the first one" else wordAt b n
                             ligature := fun n => if n < ligatures then throw "a ligature before the first one" else b.u16 n }
      let m ← machine 0
      if isIdle m marks (·.flags % 0x4000 ≠ 0) then return (items, work)
      go m (ligate l t.how (fun e => let offset := e.flags % 0x4000; if offset = 0 then none else some (offset / 4)) t.change t.merge)
  | 4 =>
    if work < items.size then .error (.limit "work for a text")
    let items ← items.mapM fun x => do
      if isOff x then return x
      match ← looked? b x.glyph with
      | some glyph => return t.change x glyph
      | none => return x
    return (items, work - items.size)
  | 5 =>
    if isExtended || t.how.hasInsertionTable then
      let glyphs ← number 0
      putIn (fun first count => (List.range count).mapM fun k => b.u16 (glyphs + 2 * (first + k))) 0xFFFF
    else putIn (fun first count => (List.range count).mapM fun k => b.u16 (first + 2 * k)) 0
  | _ => return (items, work)

/-- Whether a subtable goes over the glyphs of a line from its last one to its first one, for glyphs in the order of the text (`apple/morx#7`). By default a subtable goes in the order of the line, from the left or from the top, or against it; with the bit for it in the order of the text, or against that. -/
def Subtable.isAgainstText (s : Subtable) (d : Direction) : Bool := if s.isLogical then s.isDescending else s.isDescending ≠ d.isReversed

/-- Whether a subtable is for text in this direction. -/
def Subtable.isFor (s : Subtable) (d : Direction) : Bool := s.isForBoth || s.isVertical = !d.isHorizontal

/-- The glyphs of a text, in its order, behind all chains: a subtable is on when one of its bits is among those of its chain (`apple/morx#7`). A subtable none of whose glyphs is in the text is skipped, which its bits for glyphs tell. `whole` has the settings that are asked for the whole text, and `parts` those for each character where they are not the same for all.
A subtable that can't be read does nothing. -/
def metamorphosed (all : List Chain) (isExtended : Bool) (d : Direction) (whole : List Setting) (parts : Array (List Setting)) (t : Tools) (work : Nat) (items : Array Item) : Read (Array Item) := do
  let mut items := items
  let mut work := work
  for chain in all do
    let flags := flagsOf chain.standard chain.features whole
    let own := parts.map (flagsOf chain.standard chain.features)
    for s in chain.subtables do
      let isOff (x : Item) : Bool := s.flags &&& own.getD x.cluster flags = 0
      if !s.isFor d || items.all isOff then continue
      if !t.how.ignoresCoverage && s.coverage?.any fun bits => !items.any fun x => isCovered bits x.glyph then continue
      let isBackwards := s.isAgainstText d
      let t := { t with change := fun x glyph => let new := t.change x glyph; { new with isDeleted := x.isDeleted || glyph = deletedGlyph } }
      match s.run isExtended t isOff work (if isBackwards then items.reverse else items) with
      | .ok (own, left) =>
        items := if isBackwards then own.reverse else own
        work := left
      | .error (.limit what) => .error (.limit what)
      | .error _ => pure ()
  return items

/-- The glyphs without the deleted ones. The characters of one go to the glyph before it if that stands for later ones, and at the start of the text to the next one. -/
def withoutDeleted (isDeleted : Item → Bool) (items : List Item) : List Item := (go items none []).reverse
where
  low (c : Nat) (y : Item) : Item := { y with cluster := min c y.cluster, origin := min c y.origin }
  go : List Item → (left? : Option Nat) → List Item → List Item
    | [], _, done => done
    | x :: rest, left?, done =>
      let x := left?.elim x (low · x)
      if !isDeleted x then go rest none (x :: done)
      else match done with
        | y :: done => go rest none (low x.cluster y :: done)
        | [] => go rest (some x.cluster) []

end Fonts.Apple
