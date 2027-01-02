-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Table.Parts
import Fonts.Gen.Numbers

/-!
# Layout tables: what `GSUB`, `GPOS`, `GDEF` and `BASE` share

The page `chapter2` of the OpenType specification: scripts, languages, features and lookups, sets and classes of glyphs, contexts,
corrections for sizes and instances, and other lookups for parts of a variation space. This file says how all of it is stored;
what is done with it is in `Fonts.Layout.*`.
-/

namespace Fonts.Common

/-- Corrections of a value in pixels, one for each size from `startSize` to `endSize`, for fonts without variations. -/
record Device in "chapter2" "Device table" where
  startSize : uint16
  endSize : uint16
  deltaFormat : uint16
  deltaValue "deltaValue[ ]" : uint16[deltaWords startSize endSize deltaFormat]

/-- The row of an item variation store that says how a value changes with the instance, for fonts with variations. -/
record VariationIndex in "chapter2" "VariationIndex table" where
  deltaSetOuterIndex : uint16
  deltaSetInnerIndex : uint16
  deltaFormat : uint16

/-- The features of a language in a script. Index 0xFFFF is no required feature. `lookupOrderOffset` is reserved and leads nowhere. -/
record LangSys in "chapter2" "LangSys table" where
  lookupOrderOffset : Offset16
  requiredFeatureIndex : uint16
  featureIndexCount : uint16
  featureIndices : uint16[featureIndexCount]

/-- A language with features of its own. -/
record LangSysRecord (table : Bytes) in "chapter2" "LangSysRecord" where
  langSysTag : Tag
  langSysOffset : Offset16 → LangSys from table

/-- The features of a script, by language, and those for all other languages. -/
record Script in "chapter2" "Script table" where
  defaultLangSysOffset : Offset16 → LangSys
  langSysCount : uint16
  langSysRecords : LangSysRecord(here)[langSysCount]

/-- A script that has features of its own. -/
record ScriptRecord (table : Bytes) in "chapter2" "ScriptRecord" where
  scriptTag : Tag
  scriptOffset : Offset16 → Script from table

/-- The scripts, in the order of their tags. `DFLT` is for text in a script that is not here, or in none. -/
record ScriptList in "chapter2" "ScriptList table" where
  scriptCount : uint16
  scriptRecords : ScriptRecord(here)[scriptCount]

/-- The lookups of a feature. -/
record Feature in "chapter2" "Feature table" where
  featureParamsOffset : Offset16 → "feature parameters table"
  lookupIndexCount : uint16
  lookupListIndices : uint16[lookupIndexCount]

/-- A feature. Several can have the same tag, for different scripts and languages. -/
record FeatureRecord (table : Bytes) in "chapter2" "FeatureRecord" where
  featureTag : Tag
  featureOffset : Offset16 → Feature from table

/-- The features, in the order of their tags. -/
record FeatureList in "chapter2" "FeatureList table" where
  featureCount : uint16
  featureRecords : FeatureRecord(here)[featureCount]

/-- Some steps of one kind: its subtables are tried in order, and the first one that fits counts. What they are depends on the table that
has the lookup, and on `lookupType`. -/
record Lookup in "chapter2" "Lookup table" where
  lookupType : uint16
  lookupFlag : uint16
  subTableCount : uint16
  subtableOffsets : Offset16[subTableCount] → "lookup subtable"
  markFilteringSet : uint16 if (has lookupFlag LookupFlag.USE_MARK_FILTERING_SET)

/-- The lookups, in the order in which they are applied. -/
record LookupList in "chapter2" "LookupList table" where
  lookupCount : uint16
  lookupOffsets : Offset16[lookupCount] → Lookup

/-- A set of glyphs, in the order of their numbers. The place of a glyph in the array is its coverage index. -/
record CoverageFormat1 in "chapter2" "CoverageFormat1 table: Individual glyph indices" where
  format : uint16
  glyphCount : uint16
  glyphArray : uint16[glyphCount]

/-- A range of glyphs, and the coverage index of its first one. -/
record RangeRecord in "chapter2" "RangeRecord" where
  startGlyphID : uint16
  endGlyphID : uint16
  startCoverageIndex : uint16

/-- A set of glyphs as ranges, in the order of their numbers. -/
record CoverageFormat2 in "chapter2" "CoverageFormat2 table: Range of glyphs" where
  format : uint16
  rangeCount : uint16
  rangeRecords : RangeRecord[rangeCount]

/-- The classes of some glyphs with numbers in a row. All others have class 0. -/
record ClassDefFormat1 in "chapter2" "ClassDefFormat1 table: Class array" where
  format : uint16
  startGlyphID : uint16
  glyphCount : uint16
  classValues : uint16[glyphCount]

/-- A range of glyphs that have one class. -/
record ClassRange in "chapter2" "ClassRange record" where
  startGlyphID : uint16
  endGlyphID : uint16
  class_ "class" : uint16

/-- The classes of glyphs by ranges, in the order of their numbers. All others have class 0. -/
record ClassDefFormat2 in "chapter2" "ClassDefFormat2 table: Class ranges" where
  format : uint16
  classRangeCount : uint16
  classRangeRecords : ClassRange[classRangeCount]

/-- A lookup that is applied to one glyph of a sequence that was found. -/
record SequenceLookup in "chapter2" "SequenceLookup record" where
  sequenceIndex : uint16
  lookupListIndex : uint16

/-- A set of glyphs, each with a number of its own, its coverage index. -/
variants Coverage by uint16 where
  | 1 => format1 : CoverageFormat1
  | 2 => format2 : CoverageFormat2

/-- A sequence of glyphs, from the second one on, and what is done with it. -/
record SequenceRule in "chapter2" "SequenceRule table" where
  glyphCount : uint16
  seqLookupCount : uint16
  inputSequence : uint16[glyphCount - 1]
  seqLookupRecords : SequenceLookup[seqLookupCount]

/-- The sequences that begin with one glyph. The first one that fits counts. -/
record SequenceRuleSet in "chapter2" "SequenceRuleSet table—all contexts beginning with the same glyph" where
  seqRuleCount : uint16
  seqRuleOffsets : Offset16[seqRuleCount] → SequenceRule

/-- Sequences of glyphs. The first glyph of each is in the coverage table. -/
record SequenceContextFormat1 in "chapter2" "SequenceContextFormat1 table" where
  format : uint16
  coverageOffset : Offset16 → Coverage
  seqRuleSetCount : uint16
  seqRuleSetOffsets : Offset16[seqRuleSetCount] → SequenceRuleSet

/-- The classes of glyphs. -/
variants ClassDef by uint16 where
  | 1 => format1 : ClassDefFormat1
  | 2 => format2 : ClassDefFormat2

/-- A sequence of classes, from the second one on, and what is done with it. -/
record ClassSequenceRule in "chapter2" "ClassSequenceRule table" where
  glyphCount : uint16
  seqLookupCount : uint16
  inputSequence : uint16[glyphCount - 1]
  seqLookupRecords : SequenceLookup[seqLookupCount]

/-- The sequences that begin with one class. The first one that fits counts. -/
record ClassSequenceRuleSet in "chapter2" "ClassSequenceRuleSet table" where
  classSeqRuleCount : uint16
  classSeqRuleOffsets : Offset16[classSeqRuleCount] → ClassSequenceRule

/-- Sequences of classes. The first glyph has to be in the coverage table, too. -/
record SequenceContextFormat2 in "chapter2" "SequenceContextFormat2 table" where
  format : uint16
  coverageOffset : Offset16 → Coverage
  classDefOffset : Offset16 → ClassDef
  classSeqRuleSetCount : uint16
  classSeqRuleSetOffsets : Offset16[classSeqRuleSetCount] → ClassSequenceRuleSet

/-- One sequence, with a set of glyphs for each place. -/
record SequenceContextFormat3 in "chapter2" "SequenceContextFormat3 table" where
  format : uint16
  glyphCount : uint16
  seqLookupCount : uint16
  coverageOffsets : Offset16[glyphCount] → Coverage
  seqLookupRecords : SequenceLookup[seqLookupCount]

/-- A sequence of glyphs with others before it, in reverse order, and after it, and what is done with it. -/
record ChainedSequenceRule in "chapter2" "ChainedSequenceRule table" where
  backtrackGlyphCount : uint16
  backtrackSequence : uint16[backtrackGlyphCount]
  inputGlyphCount : uint16
  inputSequence : uint16[inputGlyphCount - 1]
  lookaheadGlyphCount : uint16
  lookaheadSequence : uint16[lookaheadGlyphCount]
  seqLookupCount : uint16
  seqLookupRecords : SequenceLookup[seqLookupCount]

/-- The sequences whose input begins with one glyph. The first one that fits counts. -/
record ChainedSequenceRuleSet in "chapter2" "ChainedSequenceRuleSet table" where
  chainedSeqRuleCount : uint16
  chainedSeqRuleOffsets : Offset16[chainedSeqRuleCount] → ChainedSequenceRule

/-- Sequences of glyphs with others before and after them. -/
record ChainedSequenceContextFormat1 in "chapter2" "ChainedSequenceContextFormat1 table" where
  format : uint16
  coverageOffset : Offset16 → Coverage
  chainedSeqRuleSetCount : uint16
  chainedSeqRuleSetOffsets : Offset16[chainedSeqRuleSetCount] → ChainedSequenceRuleSet

/-- A sequence of classes with others before it, in reverse order, and after it, and what is done with it. -/
record ChainedClassSequenceRule in "chapter2" "ChainedClassSequenceRule table" where
  backtrackGlyphCount : uint16
  backtrackSequence : uint16[backtrackGlyphCount]
  inputGlyphCount : uint16
  inputSequence : uint16[inputGlyphCount - 1]
  lookaheadGlyphCount : uint16
  lookaheadSequence : uint16[lookaheadGlyphCount]
  seqLookupCount : uint16
  seqLookupRecords : SequenceLookup[seqLookupCount]

/-- The sequences whose input begins with one class. The first one that fits counts. -/
record ChainedClassSequenceRuleSet in "chapter2" "ChainedClassSequenceRuleSet table" where
  chainedClassSeqRuleCount : uint16
  chainedClassSeqRuleOffsets : Offset16[chainedClassSeqRuleCount] → ChainedClassSequenceRule

/-- Sequences of classes with others before and after them, each part with classes of its own. -/
record ChainedSequenceContextFormat2 in "chapter2" "ChainedSequenceContextFormat2 table" where
  format : uint16
  coverageOffset : Offset16 → Coverage
  backtrackClassDefOffset : Offset16 → ClassDef
  inputClassDefOffset : Offset16 → ClassDef
  lookaheadClassDefOffset : Offset16 → ClassDef
  chainedClassSeqRuleSetCount : uint16
  chainedClassSeqRuleSetOffsets : Offset16[chainedClassSeqRuleSetCount] → ChainedClassSequenceRuleSet

/-- One sequence with others before and after it, with a set of glyphs for each place. -/
record ChainedSequenceContextFormat3 in "chapter2" "ChainedSequenceContextFormat3 table" where
  format : uint16
  backtrackGlyphCount : uint16
  backtrackCoverageOffsets : Offset16[backtrackGlyphCount] → Coverage
  inputGlyphCount : uint16
  inputCoverageOffsets : Offset16[inputGlyphCount] → Coverage
  lookaheadGlyphCount : uint16
  lookaheadCoverageOffsets : Offset16[lookaheadGlyphCount] → Coverage
  seqLookupCount : uint16
  seqLookupRecords : SequenceLookup[seqLookupCount]

/-- An axis has a value in a range, both ends included. -/
record ConditionFormat1 in "chapter2" "ConditionFormat1 table" where
  format : uint16
  axisIndex : uint16
  filterRangeMinValue : F2DOT14
  filterRangeMaxValue : F2DOT14

/-- A condition for the instance. One with a format that is not known does not hold. -/
variants Condition by uint16 where
  | 1 => format1 : ConditionFormat1

/-- Conditions that have to hold together. -/
record ConditionSet in "chapter2" "ConditionSet Table" where
  conditionCount : uint16
  conditionOffsets : Offset32[conditionCount] → Condition

/-- A feature by its index, and the table that is used in its place. -/
record FeatureTableSubstitutionRecord (table : Bytes) in "chapter2" "FeatureTableSubstitutionRecord" where
  featureIndex : uint16
  alternateFeatureOffset : Offset32 → Feature from table

/-- The features that are replaced, in the order of their indices. -/
record FeatureTableSubstitution in "chapter2" "FeatureTableSubstitution table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  substitutionCount : uint16
  substitutions : FeatureTableSubstitutionRecord(here)[substitutionCount]

/-- Features that are replaced when some conditions hold. -/
record FeatureVariationRecord (table : Bytes) in "chapter2" "FeatureVariationRecord" where
  conditionSetOffset : Offset32 → ConditionSet from table
  featureTableSubstitutionOffset : Offset32 → FeatureTableSubstitution from table

/-- Other lookups for some features in parts of the variation space. The first record whose conditions hold counts. -/
record FeatureVariations in "chapter2" "FeatureVariations table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  featureVariationRecordCount : uint32
  featureVariationRecords : FeatureVariationRecord(here)[featureVariationRecordCount]

/-- What a feature `cv01` to `cv99` says of itself: names for menus, and the characters that it has other glyphs for. Without names for its
parameters `firstParamUiLabelNameId` is 0 (`features_ae/Tag: 'cv01' – 'cv99'/9`). -/
record CharacterVariantParams in "features_ae" "Tag: 'cv01' – 'cv99'" where
  format : uint16
  featUiLabelNameId : uint16
  featUiTooltipTextNameId : uint16
  sampleTextNameId : uint16
  numNamedParameters : uint16
  firstParamUiLabelNameId : uint16
  charCount : uint16
  character : uint24[charCount]

/-- What a contextual lookup looks for. -/
variants SequenceContext by uint16 where
  | 1 => format1 : SequenceContextFormat1
  | 2 => format2 : SequenceContextFormat2
  | 3 => format3 : SequenceContextFormat3

/-- What a chained contextual lookup looks for. -/
variants ChainedSequenceContext by uint16 where
  | 1 => format1 : ChainedSequenceContextFormat1
  | 2 => format2 : ChainedSequenceContextFormat2
  | 3 => format3 : ChainedSequenceContextFormat3

end Fonts.Common
