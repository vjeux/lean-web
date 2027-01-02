import Fonts.Gen.Head
import Fonts.Sfnt

/-!
# The headers of a font, and the metrics of its glyphs

`head`, `maxp`, `hhea` with `hmtx`, and `vhea` with `vmtx` and `VORG`.
-/

namespace Fonts

/-- The advance of a glyph and its bearing on the side where it starts, in font design units. -/
structure Metric where
  advance : Nat
  bearing : Int
deriving Repr, DecidableEq, Inhabited

/-- `hmtx` and `vmtx`: advances with bearings for the first glyphs, and bearings alone for the rest, whose advance is
the last one. -/
structure Metrics where
  long : Elems Metric
  bearings : Elems Int
deriving Inhabited

namespace Metrics

/-- `hmtx`, in a font whose first `numberOfHMetrics` glyphs have an advance of their own.
[`hmtx#/22,28`] -/
def ofHmtx (b : Bytes) (numGlyphs numberOfHMetrics : Nat) : Read Metrics := do
  let t ← Hmtx.read numGlyphs numberOfHMetrics b
  return ⟨t.hMetrics.map fun r => ⟨r.advanceWidth, r.lsb⟩, t.leftSideBearings⟩

/-- `vmtx`, the same for heights.
[`vmtx#overview/8`, `vmtx#table-formats/1,4-6,8,10-12,14,15`] -/
def ofVmtx (b : Bytes) (numGlyphs numOfLongVerMetrics : Nat) : Read Metrics := do
  let long ← Elems.of LongVerMetric.shape b 0 numOfLongVerMetrics
  let rest ← TopSideBearings.read (numGlyphs - numOfLongVerMetrics) b (numOfLongVerMetrics * LongVerMetric.shape.size)
  return ⟨long.map fun r => ⟨r.advanceHeight, r.topSideBearing⟩, rest.topSideBearing⟩

/-- The metrics of a glyph.
[`cff2#hmtx-and-hvar-tables/1`, `cff2#overview-1/16`, `cff2#vmtx-and-vvar-tables/1`, `hmtx#/23,24,27`, `hmtx/Horizontal Metrics Table/1-3`, `sbix#table-dependencies/2`,
`vmtx#table-formats/7,13`] -/
def get (m : Metrics) (glyph : Nat) : Read Metric := do
  if glyph < m.long.count then m.long.get glyph
  else if m.long.count = 0 then throw "metrics without an advance"
  else
    let last ← m.long.get (m.long.count - 1)
    return ⟨last.advance, ← m.bearings.get (glyph - m.long.count)⟩

end Metrics

/-! ## The tables of a font

Every reader of a table looks at its version first (`otff#table-version-numbers/19`), as `known` says in the modules of `Fonts/Gen/`. One
with a major version that is known is read, whatever its minor version is; and a version of one number says as much as a minor one, so a
higher one is read, too. One with another major version is not read, and counts as missing (`otff#table-version-numbers/28,29`): who can do
without the table goes on (`Font.known?`), and the others say its fault, which has the name of the structure.

Numbers and bits that are reserved are read, and nothing asks for them (`otff#table-version-numbers/25`). Who writes a font has 0 there,
and who checks one says so (`otff#table-version-numbers/26,27`). -/

namespace Font

/-- The font header. The numbers of units for an em that the standard allows are from 16 on. Another one has a meaning, but 0 has
none. -/
def head (f : Font) : Read Head := do
  let t ← Head.read (← f.table (.of "head"))
  if t.unitsPerEm = 0 then throw "a font without units for its em"
  return t

/-- The table `maxp`: what every version has, and the maximum profile, if the table has one. -/
def maxp (f : Font) : Read (MaxpBase × Option MaxpTrueType) := do
  let b ← f.table (.of "maxp")
  let (base, offset) ← MaxpBase.readThen b
  if base.version < 0x00010000 then return (base, none) else return (base, some (← MaxpTrueType.read b offset))

/-- How many glyphs the font has.
[`glyf#table-organization/3`] -/
def numGlyphs (f : Font) : Read Nat := do return (← MaxpBase.read (← f.table (.of "maxp"))).numGlyphs

def hhea (f : Font) : Read Hhea := do Hhea.read (← f.table (.of "hhea"))

/-- [`hmtx#/3,26`] -/
def horizontalMetrics (f : Font) : Read Metrics := do
  Metrics.ofHmtx (← f.table (.of "hmtx")) (← f.numGlyphs) (← f.hhea).numberOfHMetrics

def vhea? (f : Font) : Read (Option Vhea) := return (← f.known? (.of "vhea") Vhea.read).map (·.2)

/-- The vertical metrics, if the font has `vhea` and `vmtx`.
[`vorg#/6`] -/
def verticalMetrics? (f : Font) : Read (Option Metrics) := do
  let some header ← f.vhea? | return none
  let some b ← f.table? (.of "vmtx") | return none
  return some (← Metrics.ofVmtx b (← f.numGlyphs) header.numOfLongVerMetrics)

end Font

end Fonts
