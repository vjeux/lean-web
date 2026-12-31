import Fonts.Gen.Kern

/-!
# `kern`: kerning

How the table is stored (OpenType, "kern — Kerning"). Apple has other versions and formats of it, which are not here.
-/

namespace Fonts.Kern

/-- What the bits of `KernSubtableHeader.coverage` say (`kern#`). -/
structure KernCoverage where
  horizontal : Bool
  minimum : Bool
  crossStream : Bool
  /-- The values take the place of what the subtables before gave. -/
  override : Bool
  format : Nat
deriving DecidableEq, Inhabited

def KernCoverage.of (coverage : Nat) : KernCoverage :=
  let bit := coverage.testBit
  { horizontal := bit CoverageBit.horizontal, minimum := bit CoverageBit.minimum, crossStream := bit CoverageBit.crossStream,
    override := bit CoverageBit.override, format := coverage / 2 ^ CoverageBit.format.1 }

/-- The class values that follow a `KernClassTable`: a `uint16` for each of its glyphs. -/
def KernClassTable.values (t : KernClassTable) (b : Bytes) : Read (Elems Nat) := Elems.of uint16 b 4 t.nGlyphs

/-- A subtable: what it is for, and the value that it has for two glyphs, 0 for a pair that it does not have. -/
structure KernSubtable where
  coverage : KernCoverage
  value : (left right : Nat) → Read Int

/-- The class of a glyph in format 2 (`kern#format-2`, `kern#format-2:1`), which is an offset into the array: a glyph that the table does not have is
in the first row or column, where there are only zeros. -/
def classOf (first : Nat) (values : Array Nat) (glyph : Nat) : Nat := if glyph < first then 0 else (values[glyph - first]?).getD 0

/-- The subtables of `kern`, in their order (`kern#`). One in a format that is not defined says nothing.

- A subtable of format 0 is sorted by both glyphs together, so that a pair is found by halving.
- In format 2 the two classes are added to the address of the array.
- The last subtable goes to the end of the table whatever its length says: 10,920 pairs are the most whose length its 16 bits can say, and fonts
  have more (`docs/open-points.md`). -/
def subtables (b : Bytes) : Read (List KernSubtable) := do
  let (header, start) ← KernHeader.readThen b
  let mut offset := start
  let mut out := []
  for k in [0:header.nTables] do
    let window ← b.drop offset
    let (own, after) ← KernSubtableHeader.readThen window
    let window ← if k + 1 = header.nTables then pure window else window.sub 0 own.length
    let coverage := KernCoverage.of own.coverage
    match coverage.format with
    | 0 =>
      let t ← KernSubtableFormat0.read window after
      out := { coverage, value := fun left right => do
        let key := left * 0x10000 + right
        let some k ← t.kernPairs.first? fun p => key ≤ p.left * 0x10000 + p.right | return 0
        let p ← t.kernPairs.get k
        return if p.left = left ∧ p.right = right then p.value else 0 } :: out
    | 2 =>
      let t ← KernSubtableFormat2.read window window after
      let classes (l : Link KernClassTable) : Read (Nat × Array Nat) := do
        let table ← l.get
        return (table.firstGlyph, ← (← l.toPlace.read table.values).toArray)
      let (firstLeft, lefts) ← classes t.leftClassOffset
      let (firstRight, rights) ← classes t.rightClassOffset
      out := { coverage, value := fun left right =>
        FWORD.read window (t.kerningArrayOffset.offset + classOf firstLeft lefts left + classOf firstRight rights right) } :: out
    | _ => pure ()
    offset := offset + own.length
  return out.reverse

/-- What the subtables of a pair do one after the other: each adds its value, or takes the place of what is there, or sets the least that it is
(`kern#:1`). Only those for the direction of the line count, and those across it are for the other coordinate. -/
def total (subtables : List (KernCoverage × Int)) (isHorizontal isCrossStream : Bool) : Int :=
  subtables.foldl (init := 0) fun sum (c, value) =>
    if c.horizontal ≠ isHorizontal ∨ c.crossStream ≠ isCrossStream then sum
    else if c.minimum then max sum value
    else if c.override then value
    else sum + value

/-- How far the text is away from its line behind a pair (`kern#`, "cross-stream"): as far as before it and what the pair has for that, or not at
all where a subtable has the value 0x8000. -/
def shiftBehind (shift : Int) (subtables : List (KernCoverage × Int)) (isHorizontal : Bool) : Int :=
  if subtables.any fun (c, value) => c.horizontal = isHorizontal && c.crossStream && value = -0x8000 then 0
  else shift + total subtables isHorizontal true

end Fonts.Kern
