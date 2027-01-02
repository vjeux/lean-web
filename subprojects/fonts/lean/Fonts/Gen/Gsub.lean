-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Gen.Numbers

/-!
# `GSUB`: glyphs that take the place of others

How the table is stored (the page `gsub` of the OpenType specification).
-/

namespace Fonts.Gsub

/-- The start of the table. -/
record Header in "gsub" "GSUB Header, version 1.0" to lookupListOffset,
    "gsub" "GSUB Header, version 1.1" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  scriptListOffset : Offset16 → Common.ScriptList
  featureListOffset : Offset16 → Common.FeatureList
  lookupListOffset : Offset16 → Common.LookupList
  featureVariationsOffset : Offset32 → Common.FeatureVariations if (minorVersion ≥ 1)

/-- Glyphs whose numbers all change by the same, modulo 65536. -/
record SingleSubstFormat1 in "gsub" "SingleSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  deltaGlyphID : int16

/-- Another glyph for each one, in the order of the coverage table. -/
record SingleSubstFormat2 in "gsub" "SingleSubstFormat2 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  glyphCount : uint16
  substituteGlyphIDs : uint16[glyphCount]

/-- The glyphs that take the place of one. There is always one at least (`gsub/Sequence table/2`), and what a sequence without glyphs does
is an open question for shaping. -/
record Sequence in "gsub" "Sequence table" where
  glyphCount : uint16
  substituteGlyphIDs : uint16[glyphCount]

/-- Some glyphs for each one. -/
record MultipleSubstFormat1 in "gsub" "MultipleSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  sequenceCount : uint16
  sequenceOffsets : Offset16[sequenceCount] → Sequence

/-- The glyphs that can take the place of one. -/
record AlternateSet in "gsub" "AlternateSet table" where
  glyphCount : uint16
  alternateGlyphIDs : uint16[glyphCount]

/-- Glyphs of which one is chosen, for each one. -/
record AlternateSubstFormat1 in "gsub" "AlternateSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  alternateSetCount : uint16
  alternateSetOffsets : Offset16[alternateSetCount] → AlternateSet

/-- A glyph for a sequence of others, and these from the second one on. -/
record Ligature in "gsub" "Ligature table" where
  ligatureGlyph : uint16
  componentCount : uint16
  componentGlyphIDs : uint16[componentCount - 1]

/-- The ligatures that begin with one glyph. The first one that fits counts. -/
record LigatureSet in "gsub" "LigatureSet table" where
  ligatureCount : uint16
  ligatureOffsets "ligatureOffsets[LigatureCount]" : Offset16[ligatureCount] → Ligature

/-- Ligatures, by their first glyph. -/
record LigatureSubstFormat1 in "gsub" "LigatureSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  ligatureSetCount : uint16
  ligatureSetOffsets : Offset16[ligatureSetCount] → LigatureSet

/-- A subtable of another type at a 32-bit offset. -/
record SubstExtensionFormat1 in "gsub" "SubstExtensionFormat1 subtable" where
  format : uint16
  extensionLookupType : uint16
  extensionOffset : Offset32 → "lookup subtable"

/-- Another glyph for one that has some before and after it. It goes over the text from the end to the start. -/
record ReverseChainSingleSubstFormat1 in "gsub" "ReverseChainSingleSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  backtrackGlyphCount : uint16
  backtrackCoverageOffsets : Offset16[backtrackGlyphCount] → Common.Coverage
  lookaheadGlyphCount : uint16
  lookaheadCoverageOffsets : Offset16[lookaheadGlyphCount] → Common.Coverage
  glyphCount : uint16
  substituteGlyphIDs : uint16[glyphCount]

/-- One glyph for one. -/
variants SingleSubst by uint16 where
  | 1 => format1 : SingleSubstFormat1
  | 2 => format2 : SingleSubstFormat2

/-- Several glyphs for one. -/
variants MultipleSubst by uint16 where
  | 1 => format1 : MultipleSubstFormat1

/-- One of several glyphs for one. -/
variants AlternateSubst by uint16 where
  | 1 => format1 : AlternateSubstFormat1

/-- One glyph for several. -/
variants LigatureSubst by uint16 where
  | 1 => format1 : LigatureSubstFormat1

/-- A subtable that is further away. -/
variants SubstExtension by uint16 where
  | 1 => format1 : SubstExtensionFormat1

/-- One glyph for one in a context, from the end of the text. -/
variants ReverseChainSingleSubst by uint16 where
  | 1 => format1 : ReverseChainSingleSubstFormat1

/-- What a lookup does, by its type. -/
variants LookupSubtable (lookupType : Nat) by lookupType where
  | 1 => single : SingleSubst
  | 2 => multiple : MultipleSubst
  | 3 => alternate : AlternateSubst
  | 4 => ligature : LigatureSubst
  | 5 => contextual : Common.SequenceContext
  | 6 => chainedContexts : Common.ChainedSequenceContext
  | 7 => extension : SubstExtension
  | 8 => reverseChaining : ReverseChainSingleSubst

end Fonts.Gsub
