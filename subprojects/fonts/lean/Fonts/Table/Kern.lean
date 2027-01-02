import Fonts.Gen.Kern

/-!
# `kern`: kerning

How the table is stored (OpenType, "kern — Kerning"). Apple's version and its other formats are in `Fonts.Apple.Kerning`, and what the subtables do to a line in `Fonts.Apple.Positions`.
-/

namespace Fonts.Kern

/-- What the bits of `KernSubtableHeader.coverage` say (`kern#`).
[`kern#/6,7`, `kern/table (values)/1-3`] -/
structure KernCoverage where
  horizontal : Bool
  minimum : Bool
  crossStream : Bool
  /-- The values take the place of what the subtables before gave. -/
  override : Bool
  format : Nat
deriving DecidableEq, Inhabited

/-- [`kern/table (values)/12`] -/
def KernCoverage.of (coverage : Nat) : KernCoverage :=
  let bit := coverage.testBit
  { horizontal := bit CoverageBit.horizontal, minimum := bit CoverageBit.minimum, crossStream := bit CoverageBit.crossStream,
    override := bit CoverageBit.override, format := coverage / 2 ^ CoverageBit.format.1 }

/-- The class values that follow a `KernClassTable`: a `uint16` for each of its glyphs.
[`kern#format-2/12`] -/
def KernClassTable.values (t : KernClassTable) (b : Bytes) : Read (Elems Nat) := Elems.of uint16 b 4 t.nGlyphs

/-- A subtable: what it is for, and the value that it has for two glyphs, 0 for a pair that it does not have. -/
structure KernSubtable where
  coverage : KernCoverage
  value : (left right : Nat) → Read Int

/-- The class of a glyph in format 2 (`kern#format-2`, `kern#format-2/13`), which is an offset into the array: a glyph that the table does not have is
in the first row or column, where there are only zeros.
[`kern#format-2/6`] -/
def classOf (first : Nat) (values : Array Nat) (glyph : Nat) : Nat := if glyph < first then 0 else (values[glyph - first]?).getD 0

/-- The subtables of `kern`, in their order (`kern#`). One in a format that is not defined says nothing.

- A subtable of format 0 is sorted by both glyphs together, so that a pair is found by halving.
- In format 2 the two classes are added to the address of the array.
- The last subtable goes to the end of the table whatever its length says: 10,920 pairs are the most whose length its 16 bits can say, and fonts
  have more (`docs/open-points.md`).
[`kern#/5,12,16,17`, `kern#format-2/1,2,5,7,9,14,15`, `kern/table (values)/13,14`] -/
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

end Fonts.Kern
