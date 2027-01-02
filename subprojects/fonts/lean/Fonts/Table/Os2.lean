import Fonts.Gen.Os2
import Fonts.Sfnt

/-!
# OS/2 and Windows metrics

Each version of the table has the fields of the one before it and some more. A version 0 table can end after `usLastCharIndex`: Apple's
documentation stops there, and how long a table of version 0 is says whether it has the others (`os2#version-0/5`). -/

namespace Fonts

/-- The table, with the fields that its version and its length give it. Two of these, `usDefaultChar` and `usBreakChar`, cannot have every character, and applications are not to use them
(`os2#usdefaultchar/4`, `os2#usbreakchar/5`): here `Run.metricsOf` tells the first one, and nothing goes by either. A character without a glyph is glyph 0. -/
structure Os2 where
  base : Os2Base
  typo? : Option Os2Typo
  codePages? : Option Os2CodePages
  heights? : Option Os2Heights
  opticalSizes? : Option Os2OpticalSizes

/-- [`os2#os2-table-formats/1`, `os2#scapheight/7-9`, `os2#sxheight/6-8`, `os2#ulcodepagerange/15`, `os2#usbreakchar/6-8`, `os2#usdefaultchar/5-7`, `os2#usloweropticalpointsize/14-16`,
`os2#usmaxcontext/7-9`, `os2#usupperopticalpointsize/15-17`, `os2#version-0/3,4`, `os2#version-1/2`, `os2#version-2/2,3`, `os2#version-3/2,4`, `os2#version-4/2`, `os2#version-5/1`] -/
def Os2.read (b : Bytes) : Read Os2 := do
  let (base, offset) ← Os2Base.readThen b
  if base.version = 0 ∧ b.size < offset + 10 then return ⟨base, none, none, none, none⟩
  let (typo, offset) ← Os2Typo.readThen b offset
  if base.version < 1 then return ⟨base, typo, none, none, none⟩
  let (pages, offset) ← Os2CodePages.readThen b offset
  if base.version < 2 then return ⟨base, typo, pages, none, none⟩
  let (heights, offset) ← Os2Heights.readThen b offset
  if base.version < 5 then return ⟨base, typo, pages, heights, none⟩
  return ⟨base, typo, pages, heights, ← Os2OpticalSizes.read b offset⟩

def Font.os2? (f : Font) : Read (Option Os2) := do
  let some b ← f.table? (.of "OS/2") | return none
  return some (← Os2.read b)

end Fonts
