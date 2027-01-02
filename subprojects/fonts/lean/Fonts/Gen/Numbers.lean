-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Record

/-!
# The tables of numbers

What masks and other numbers stand for, from the pages of OpenType.
-/

namespace Fonts

/-- The tables that every font needs (`otff#required-tables/1`). `Font.missingTables` has those that one does not have. -/
table_of RequiredTables in "otff" "Required Tables" where
  cmap "Character to glyph mapping" := tag "cmap"
  head "Font header" := tag "head"
  hhea "Horizontal header" := tag "hhea"
  hmtx "Horizontal metrics" := tag "hmtx"
  maxp "Maximum profile" := tag "maxp"
  name "Naming table" := tag "name"
  OS2 "OS/2 and Windows specific metrics" := tag "OS/2"
  post "PostScript information" := tag "post"

/-- What fonts with TrueType outlines can have. -/
table_of TrueTypeTables in "otff" "Tables Related to TrueType Outlines" where
  cvt "Control Value Table (optional table)" := tag "cvt "
  fpgm "Font program (optional table)" := tag "fpgm"
  glyf "Glyph data" := tag "glyf"
  loca "Index to location" := tag "loca"
  prep "Control Value Program (optional table)" := tag "prep"
  gasp "Grid-fitting/Scan-conversion (optional table)" := tag "gasp"

/-- What fonts with CFF outlines can have. A font for vertical text is better with `VORG` (`otff#tables-related-to-cff-outlines/2`). -/
table_of CffTables in "otff" "Tables Related to CFF Outlines" where
  CFF "Compact Font Format 1.0" := tag "CFF "
  CFF2 "Compact Font Format 2.0" := tag "CFF2"
  VORG "Vertical Origin (optional table)" := tag "VORG"

/-- SVG images for glyphs. -/
table_of SvgTables in "otff" "Table Related to SVG Outlines" where
  SVG "The SVG (Scalable Vector Graphics) table" := tag "SVG "

/-- Bitmaps for glyphs. -/
table_of BitmapTables in "otff" "Tables Related to Bitmap Glyphs" where
  EBDT "Embedded bitmap data" := tag "EBDT"
  EBLC "Embedded bitmap location data" := tag "EBLC"
  EBSC "Embedded bitmap scaling data" := tag "EBSC"
  CBDT "Color bitmap data" := tag "CBDT"
  CBLC "Color bitmap location data" := tag "CBLC"
  sbix "Standard bitmap graphics" := tag "sbix"

/-- The tables for layout. -/
table_of LayoutTables in "otff" "Advanced Typographic Tables" where
  BASE "Baseline data" := tag "BASE"
  GDEF "Glyph definition data" := tag "GDEF"
  GPOS "Glyph positioning data" := tag "GPOS"
  GSUB "Glyph substitution data" := tag "GSUB"
  JSTF "Justification data" := tag "JSTF"
  MATH "Math layout data" := tag "MATH"

/-- What fonts with variations can have. Which of these they need is in the overview (`otff#tables-used-for-opentype-font-variations/2`). -/
table_of VariationTables in "otff" "Tables used for OpenType Font Variations" where
  avar "Axis variations" := tag "avar"
  cvar "CVT variations (TrueType outlines only)" := tag "cvar"
  fvar "Font variations" := tag "fvar"
  gvar "Glyph variations (TrueType outlines only)" := tag "gvar"
  HVAR "Horizontal metrics variations" := tag "HVAR"
  MVAR "Metrics variations" := tag "MVAR"
  STAT "Style attributes (required for variable fonts, optional for non-variable fonts)" := tag "STAT"
  VVAR "Vertical metrics variations" := tag "VVAR"

/-- What fonts with colors can have. Some of these are in other lists too. -/
table_of ColorTables in "otff" "Tables Related to Color Fonts" where
  COLR "Color table" := tag "COLR"
  CPAL "Color palette table" := tag "CPAL"
  CBDT "Color bitmap data" := tag "CBDT"
  CBLC "Color bitmap location data" := tag "CBLC"
  sbix "Standard bitmap graphics" := tag "sbix"
  SVG "The SVG (Scalable Vector Graphics) table" := tag "SVG "

/-- The rest. A font with variations needs `STAT` (`otff#other-opentype-tables/1`). -/
table_of OtherTables in "otff" "Other OpenType Tables" where
  DSIG "Digital signature" := tag "DSIG"
  hdmx "Horizontal device metrics" := tag "hdmx"
  kern "Kerning" := tag "kern"
  LTSH "Linear threshold data" := tag "LTSH"
  MERG "Merge" := tag "MERG"
  meta_ "Metadata" := tag "meta"
  STAT "Style attributes" := tag "STAT"
  PCLT "PCL 5 data" := tag "PCLT"
  VDMX "Vertical device metrics" := tag "VDMX"
  vhea "Vertical Metrics header" := tag "vhea"
  vmtx "Vertical Metrics" := tag "vmtx"

end Fonts

namespace Fonts

/-- The weights. A font can have others from 1 to 1000. -/
table_of WeightClass in "os2" "usWeightClass" where
  FW_THIN := 100
  FW_EXTRALIGHT := 200
  FW_LIGHT := 300
  FW_NORMAL := 400
  FW_MEDIUM := 500
  FW_SEMIBOLD := 600
  FW_BOLD := 700
  FW_EXTRABOLD := 800
  FW_BLACK := 900

/-- The widths. -/
table_of WidthClass in "os2" "usWidthClass" where
  FWIDTH_ULTRA_CONDENSED := 1
  FWIDTH_EXTRA_CONDENSED := 2
  FWIDTH_CONDENSED := 3
  FWIDTH_SEMI_CONDENSED := 4
  FWIDTH_NORMAL := 5
  FWIDTH_SEMI_EXPANDED := 6
  FWIDTH_EXPANDED := 7
  FWIDTH_EXTRA_EXPANDED := 8
  FWIDTH_ULTRA_EXPANDED := 9

/-- How a font can be put into a document (`fsType`), which binds whoever puts it there and nothing here. The first four bits are one
number: 0 for no restriction, 2 for a font that only its owner can let somebody embed, 4 for documents that can be read and printed only, 8
for documents that can be changed (`os2/fsType/1,5,7`). Bit 8 is against taking only a part of the font, and the reserved bits are 0
(`os2/fsType/11,12`). -/
table_of EmbeddingType in "os2" "fsType" where
  usagePermissions "Usage permissions" := 0x000F
  reservedMustBeZero₁ "Reserved, must be zero" := 0x00F0
  noSubsetting "No subsetting: When this bit is set, the font must not be subsetted prior to embedding" := 0x0100
  bitmapEmbeddingOnly "Bitmap embedding only: When this bit is set, only bitmaps contained in the font may be embedded" := 0x0200
  reservedMustBeZero₂ "Reserved, must be zero" := 0xFC00

/-- What the bits of `fsSelection` are. With USE_TYPO_METRICS the lines of the font are as far apart as its `sTypo` metrics say
(`os2/fsSelection/8`). -/
table_of SelectionBit in "os2" "fsSelection" where
  ITALIC := 0
  UNDERSCORE := 1
  NEGATIVE := 2
  OUTLINED := 3
  STRIKEOUT := 4
  BOLD := 5
  REGULAR := 6
  USE_TYPO_METRICS := 7
  WWS := 8
  OBLIQUE := 9
  reserved "Reserved" := 10 to 15

/-- Which code pages the bits of `ulCodePageRange1` and `ulCodePageRange2` stand for, those of the second from 32 on. -/
table_of CodePageBit in "os2" "ulCodePageRange*" where
  latin1 "Latin 1" := 0
  latin2EasternEurope "Latin 2: Eastern Europe" := 1
  cyrillic "Cyrillic" := 2
  greek "Greek" := 3
  turkish "Turkish" := 4
  hebrew₁ "Hebrew" := 5
  arabic₁ "Arabic" := 6
  windowsBaltic "Windows Baltic" := 7
  vietnamese "Vietnamese" := 8
  reservedForAlternateANSI "Reserved for Alternate ANSI" := 9 to 15
  thai "Thai" := 16
  jisJapan "JIS/Japan" := 17
  chineseSimplifiedCharsPRCAndSingapore "Chinese: Simplified chars—PRC and Singapore" := 18
  koreanWansung "Korean Wansung" := 19
  chineseTraditionalCharsTaiwanAndHongKongSAR "Chinese: Traditional chars—Taiwan and Hong Kong SAR" := 20
  koreanJohab "Korean Johab" := 21
  reservedForAlternateANSIOrOEM "Reserved for Alternate ANSI or OEM" := 22 to 28
  macintoshCharacterSet "Macintosh Character Set (US Roman)" := 29
  oemCharacterSet "OEM Character Set" := 30
  symbolCharacterSet "Symbol Character Set" := 31
  reservedForOEM "Reserved for OEM" := 32 to 47
  ibmGreek "IBM Greek" := 48
  msDOSRussian "MS-DOS Russian" := 49
  msDOSNordic "MS-DOS Nordic" := 50
  arabic₂ "Arabic" := 51
  msDOSCanadianFrench "MS-DOS Canadian French" := 52
  hebrew₂ "Hebrew" := 53
  msDOSIcelandic "MS-DOS Icelandic" := 54
  msDOSPortuguese "MS-DOS Portuguese" := 55
  ibmTurkish "IBM Turkish" := 56
  ibmCyrillic "IBM Cyrillic; primarily Russian" := 57
  latin2 "Latin 2" := 58
  msDOSBaltic "MS-DOS Baltic" := 59
  greekFormer437G "Greek; former 437 G" := 60
  arabicASMO708 "Arabic; ASMO 708" := 61
  weLatin1 "WE/Latin 1" := 62
  US := 63

/-- Which blocks the bits of the four `ulUnicodeRange` fields stand for, the first of several. -/
table_of UnicodeRangeBit in "os2" "ulUnicodeRange*" where
  basicLatin "Basic Latin" := 0
  latin1Supplement "Latin-1 Supplement" := 1
  latinExtendedA "Latin Extended-A" := 2
  latinExtendedB "Latin Extended-B" := 3
  ipaExtensions "IPA Extensions" := 4
  spacingModifierLetters "Spacing Modifier Letters" := 5
  combiningDiacriticalMarks "Combining Diacritical Marks" := 6
  greekAndCoptic "Greek and Coptic" := 7
  coptic "Coptic" := 8
  cyrillic "Cyrillic" := 9
  armenian "Armenian" := 10
  hebrew "Hebrew" := 11
  vai "Vai" := 12
  arabic "Arabic" := 13
  NKo := 14
  devanagari "Devanagari" := 15
  bangla "Bangla" := 16
  gurmukhi "Gurmukhi" := 17
  gujarati "Gujarati" := 18
  odia "Odia" := 19
  tamil "Tamil" := 20
  telugu "Telugu" := 21
  kannada "Kannada" := 22
  malayalam "Malayalam" := 23
  thai "Thai" := 24
  lao "Lao" := 25
  georgian "Georgian" := 26
  balinese "Balinese" := 27
  hangulJamo "Hangul Jamo" := 28
  latinExtendedAdditional "Latin Extended Additional" := 29
  greekExtended "Greek Extended" := 30
  generalPunctuation "General Punctuation" := 31
  superscriptsAndSubscripts "Superscripts And Subscripts" := 32
  currencySymbols "Currency Symbols" := 33
  combiningDiacriticalMarksForSymbols "Combining Diacritical Marks For Symbols" := 34
  letterlikeSymbols "Letterlike Symbols" := 35
  numberForms "Number Forms" := 36
  arrows "Arrows" := 37
  mathematicalOperators "Mathematical Operators" := 38
  miscellaneousTechnical "Miscellaneous Technical" := 39
  controlPictures "Control Pictures" := 40
  opticalCharacterRecognition "Optical Character Recognition" := 41
  enclosedAlphanumerics "Enclosed Alphanumerics" := 42
  boxDrawing "Box Drawing" := 43
  blockElements "Block Elements" := 44
  geometricShapes "Geometric Shapes" := 45
  miscellaneousSymbols "Miscellaneous Symbols" := 46
  dingbats "Dingbats" := 47
  cjkSymbolsAndPunctuation "CJK Symbols And Punctuation" := 48
  hiragana "Hiragana" := 49
  katakana "Katakana" := 50
  bopomofo "Bopomofo" := 51
  hangulCompatibilityJamo "Hangul Compatibility Jamo" := 52
  phagsPa "Phags-pa" := 53
  enclosedCJKLettersAndMonths "Enclosed CJK Letters And Months" := 54
  cjkCompatibility "CJK Compatibility" := 55
  hangulSyllables "Hangul Syllables" := 56
  nonPlane0 "Non-Plane 0" := 57
  phoenician "Phoenician" := 58
  cjkUnifiedIdeographs "CJK Unified Ideographs" := 59
  privateUseArea "Private Use Area (plane 0)" := 60
  cjkStrokes "CJK Strokes" := 61
  alphabeticPresentationForms "Alphabetic Presentation Forms" := 62
  arabicPresentationFormsA "Arabic Presentation Forms-A" := 63
  combiningHalfMarks "Combining Half Marks" := 64
  verticalForms "Vertical Forms" := 65
  smallFormVariants "Small Form Variants" := 66
  arabicPresentationFormsB "Arabic Presentation Forms-B" := 67
  halfwidthAndFullwidthForms "Halfwidth And Fullwidth Forms" := 68
  specials "Specials" := 69
  tibetan "Tibetan" := 70
  syriac "Syriac" := 71
  thaana "Thaana" := 72
  sinhala "Sinhala" := 73
  myanmar "Myanmar" := 74
  ethiopic "Ethiopic" := 75
  cherokee "Cherokee" := 76
  unifiedCanadianAboriginalSyllabics "Unified Canadian Aboriginal Syllabics" := 77
  ogham "Ogham" := 78
  runic "Runic" := 79
  khmer "Khmer" := 80
  mongolian "Mongolian" := 81
  braillePatterns "Braille Patterns" := 82
  yiSyllables "Yi Syllables" := 83
  tagalog "Tagalog" := 84
  oldItalic "Old Italic" := 85
  gothic "Gothic" := 86
  deseret "Deseret" := 87
  byzantineMusicalSymbols "Byzantine Musical Symbols" := 88
  mathematicalAlphanumericSymbols "Mathematical Alphanumeric Symbols" := 89
  privateUse "Private Use (plane 15)" := 90
  variationSelectors "Variation Selectors" := 91
  tags "Tags" := 92
  limbu "Limbu" := 93
  taiLe "Tai Le" := 94
  newTaiLue "New Tai Lue" := 95
  buginese "Buginese" := 96
  glagolitic "Glagolitic" := 97
  tifinagh "Tifinagh" := 98
  yijingHexagramSymbols "Yijing Hexagram Symbols" := 99
  sylotiNagri "Syloti Nagri" := 100
  linearBSyllabary "Linear B Syllabary" := 101
  ancientGreekNumbers "Ancient Greek Numbers" := 102
  ugaritic "Ugaritic" := 103
  oldPersian "Old Persian" := 104
  shavian "Shavian" := 105
  osmanya "Osmanya" := 106
  cypriotSyllabary "Cypriot Syllabary" := 107
  kharoshthi "Kharoshthi" := 108
  taiXuanJingSymbols "Tai Xuan Jing Symbols" := 109
  cuneiform "Cuneiform" := 110
  countingRodNumerals "Counting Rod Numerals" := 111
  sundanese "Sundanese" := 112
  lepcha "Lepcha" := 113
  olChiki "Ol Chiki" := 114
  saurashtra "Saurashtra" := 115
  kayahLi "Kayah Li" := 116
  rejang "Rejang" := 117
  cham "Cham" := 118
  ancientSymbols "Ancient Symbols" := 119
  phaistosDisc "Phaistos Disc" := 120
  carian "Carian" := 121
  dominoTiles "Domino Tiles" := 122
  reserved "Reserved" := 123 to 127

end Fonts

namespace Fonts

/-- What a user interface does with an axis: it does not show a hidden one (`fvar/VariationAxisRecord (values)/1`). -/
table_of AxisFlag in "fvar" "VariationAxisRecord" where
  HIDDEN_AXIS := 0x0001
  reserved "Reserved" := 0xFFFE

end Fonts

namespace Fonts

/-- How many deltas of a row are the longer ones, and whether both kinds are twice as long. -/
table_of WordDeltaCount in "otvarcommonformats" "Item Variation Store Header and Item Variation Data Subtables" where
  LONG_WORDS := 0x8000
  WORD_DELTA_COUNT_MASK := 0x7FFF

/-- How many bits of an entry are the inner number, less one, and how many bytes an entry has, less one. -/
table_of EntryFormat in "otvarcommonformats" "entryFormat field masks" where
  INNER_INDEX_BIT_COUNT_MASK := 0x0F
  MAP_ENTRY_SIZE_MASK := 0x30
  reserved "Reserved" := 0xC0

end Fonts

namespace Fonts

/-- How many regions there are, and whether several of them have the same points. -/
table_of TupleVariationCount in "otvarcommonformats" "Tuple Variation Store Header" where
  SHARED_POINT_NUMBERS := 0x8000
  reserved "Reserved" := 0x7000
  COUNT_MASK := 0x0FFF

/-- Where a region is described, and its points. `cvar` has no tuples that are shared, so EMBEDDED_PEAK_TUPLE is always set there
(`otvarcommonformats/tupleIndex format/3`). -/
table_of TupleIndex in "otvarcommonformats" "tupleIndex format" where
  EMBEDDED_PEAK_TUPLE := 0x8000
  INTERMEDIATE_REGION := 0x4000
  PRIVATE_POINT_NUMBERS := 0x2000
  reserved "Reserved" := 0x1000
  TUPLE_INDEX_MASK := 0x0FFF

/-- How many numbers of points a run has, less one, and of what size they are. -/
table_of PointRun in "otvarcommonformats" "Packed “Point” Numbers" where
  POINTS_ARE_WORDS := 0x80
  POINT_RUN_COUNT_MASK := 0x7F

/-- How many deltas a run has, less one, and of what size they are, or that they are all 0. -/
table_of DeltaRun in "otvarcommonformats" "Packed Deltas" where
  DELTAS_ARE_ZERO := 0x80
  DELTAS_ARE_WORDS := 0x40
  DELTA_RUN_COUNT_MASK := 0x3F

end Fonts

namespace Fonts.TrueType

/-- What a simple glyph says of each of its points. OVERLAP_SIMPLE is about all of the glyph, and only the flag of its first point has it
(`glyf/Simple Glyph flags/23`). Contours can overlap without it (`glyf/Simple Glyph flags/22`). -/
table_of PointFlag in "glyf" "Simple Glyph flags" where
  ON_CURVE_POINT := 0x01
  X_SHORT_VECTOR := 0x02
  Y_SHORT_VECTOR := 0x04
  REPEAT_FLAG := 0x08
  X_IS_SAME_OR_POSITIVE_X_SHORT_VECTOR := 0x10
  Y_IS_SAME_OR_POSITIVE_Y_SHORT_VECTOR := 0x20
  /-- Counts on the first flag. -/
  OVERLAP_SIMPLE := 0x40
  reserved "Reserved" := 0x80

/-- What a composite glyph says of each of its parts. OVERLAP_COMPOUND is about all of the glyph, and only its first component has it
(`glyf/Component Glyph flags/15`). Components can overlap without it (`glyf/Component Glyph flags/14`). -/
table_of ComponentFlag in "glyf" "Component Glyph flags" where
  ARG_1_AND_2_ARE_WORDS := 0x0001
  ARGS_ARE_XY_VALUES := 0x0002
  ROUND_XY_TO_GRID := 0x0004
  WE_HAVE_A_SCALE := 0x0008
  MORE_COMPONENTS := 0x0020
  WE_HAVE_AN_X_AND_Y_SCALE := 0x0040
  WE_HAVE_A_TWO_BY_TWO := 0x0080
  WE_HAVE_INSTRUCTIONS := 0x0100
  USE_MY_METRICS := 0x0200
  /-- Counts on the first part. -/
  OVERLAP_COMPOUND := 0x0400
  SCALED_COMPONENT_OFFSET := 0x0800
  UNSCALED_COMPONENT_OFFSET := 0x1000
  reserved "Reserved" := 0xE010

end Fonts.TrueType

namespace Fonts.Cff

/-- The operators of the TopDICT of `CFF2`. -/
table_of TopDict2 in "cff2" "TopDICT operator summary" where
  CharStringINDEXOffset := 0x11
  VariationStoreOffset := 0x18
  FontDICTINDEXOffset := 0x0C24
  FontDICTSelectOffset := 0x0C25
  FontMatrix := 0x0C07

/-- The operators of a PrivateDICT of `CFF2`. -/
table_of PrivateDict2 in "cff2" "PrivateDICT operator summary" where
  LocalSubrINDEXOffset := 0x13
  vsindex := 0x16
  blend := 0x17
  BlueValues := 0x06
  OtherBlues := 0x07
  FamilyBlues := 0x08
  FamilyOtherBlues := 0x09
  BlueScale := 0x0C09
  BlueShift := 0x0C0A
  BlueFuzz := 0x0C0B
  StdHW := 0x0A
  StdVW := 0x0B
  StemSnapH := 0x0C0C
  StemSnapV := 0x0C0D
  LanguageGroup := 0x0C11
  ExpansionFactor := 0x0C12

/-- The operators of a charstring of `CFF2`. -/
table_of CharString2 in "cff2" "CharString operator summary" where
  rmoveto := 0x15
  hmoveto := 0x16
  vmoveto := 0x04
  rlineto := 0x05
  hlineto := 0x06
  vlineto := 0x07
  rrcurveto := 0x08
  hhcurveto := 0x1B
  vvcurveto := 0x1A
  hvcurveto := 0x1F
  vhcurveto := 0x1E
  rcurveline := 0x18
  rlinecurve := 0x19
  flex := 0x0C23
  hflex := 0x0C22
  hflex1 := 0x0C24
  flex1 := 0x0C25
  hstem := 0x01
  vstem := 0x03
  hstemhm := 0x12
  vstemhm := 0x17
  hintmask := 0x13
  cntrmask := 0x14
  callsubr := 0x0A
  callgsubr := 0x1D
  vsindex := 0x0F
  blend := 0x10

end Fonts.Cff

namespace Fonts.Common

/-- What a lookup does with the glyphs that it goes over. -/
table_of LookupFlag in "chapter2" "LookupFlag bit enumeration" where
  /-- Only for cursive attachment: the last glyph of a chain stays on the baseline, and not the first one. -/
  RIGHT_TO_LEFT := 0x0001
  IGNORE_BASE_GLYPHS := 0x0002
  IGNORE_LIGATURES := 0x0004
  IGNORE_MARKS := 0x0008
  /-- Marks that are not in the set of `GDEF` that `markFilteringSet` names are ignored. -/
  USE_MARK_FILTERING_SET := 0x0010
  reserved := 0x00E0
  /-- If it is not 0, marks of another class of `GDEF`'s mark attachment classes are ignored. -/
  MARK_ATTACHMENT_CLASS_FILTER := 0xFF00

/-- How the corrections of a `Device` table are packed, or that it is a `VariationIndex` table. -/
table_of DeltaFormat in "chapter2" "DeltaFormat values" where
  LOCAL_2_BIT_DELTAS := 0x0001
  LOCAL_4_BIT_DELTAS := 0x0002
  LOCAL_8_BIT_DELTAS := 0x0003
  VARIATION_INDEX := 0x8000
  reserved "Reserved" := 0x7FFC

end Fonts.Common

namespace Fonts.Gsub

/-- What the subtables of a lookup do. -/
table_of LookupType in "gsub" "GsubLookupType enumeration" where
  single "Single" := 1
  multiple "Multiple" := 2
  alternate "Alternate" := 3
  ligature "Ligature" := 4
  contextualSubstitution "Contextual substitution" := 5
  chainedContextsSubstitution "Chained contexts substitution" := 6
  substitutionExtension "Substitution extension" := 7
  reverseChainingContextSingle "Reverse chaining context single" := 8

end Fonts.Gsub

namespace Fonts.Gdef

/-- The classes of `glyphClassDefOffset`. A glyph of class 0 is none of these. -/
table_of GlyphClass in "gdef" "GlyphClassDef enumeration" where
  baseGlyph "Base glyph (single character, spacing glyph)" := 1
  ligatureGlyph "Ligature glyph (multiple character, spacing glyph)" := 2
  markGlyph "Mark glyph (non-spacing combining glyph)" := 3
  componentGlyph "Component glyph (part of single character, spacing glyph)" := 4

end Fonts.Gdef

namespace Fonts.Gpos

/-- What the subtables of a lookup do. -/
table_of LookupType in "gpos" "GposLookupType enumeration" where
  singleAdjustment "Single adjustment" := 1
  pairAdjustment "Pair adjustment" := 2
  cursiveAttachment "Cursive attachment" := 3
  markToBaseAttachment "Mark-to-base attachment" := 4
  markToLigatureAttachment "Mark-to-ligature attachment" := 5
  markToMarkAttachment "Mark-to-mark attachment" := 6
  contextualPositioning "Contextual positioning" := 7
  chainedContextsPositioning "Chained contexts positioning" := 8
  positioningExtension "Positioning extension" := 9

/-- The fields that a `ValueRecord` has. -/
table_of ValueFormat in "gpos" "ValueFormat flags" where
  X_PLACEMENT := 0x0001
  Y_PLACEMENT := 0x0002
  X_ADVANCE := 0x0004
  Y_ADVANCE := 0x0008
  X_PLACEMENT_DEVICE := 0x0010
  Y_PLACEMENT_DEVICE := 0x0020
  X_ADVANCE_DEVICE := 0x0040
  Y_ADVANCE_DEVICE := 0x0080
  reserved "Reserved" := 0xFF00

end Fonts.Gpos

namespace Fonts.Kern

/-- What the bits of `KernSubtableHeader.coverage` are. With the last one a value takes the place of the sum so far (`kern/table
(values)/10`). -/
table_of CoverageBit in "kern" "" where
  horizontal := 0
  minimum := 1
  crossStream "cross-stream" := 2
  override := 3
  reserved1 := 4 to 7
  format := 8 to 15

end Fonts.Kern

namespace Fonts

/-- What an encoding is of. -/
table_of Platform in "cmap" "Platform IDs",
    "name" "Platform IDs" without iso custom where
  unicode "Unicode" := 0
  macintosh "Macintosh" := 1
  iso "ISO [deprecated]" := 2
  windows "Windows" := 3
  custom "Custom" := 4

/-- The encodings of the platform `Platform.unicode`. -/
table_of UnicodeEncoding in "cmap" "Unicode platform (platform ID = 0)",
    "name" "Unicode platform (platform ID = 0)" to unicode20AndOnwardsSemanticsUnicodeFullRepertoire where
  unicode10Semantics "Unicode 1.0 semantics—deprecated" := 0
  unicode11Semantics "Unicode 1.1 semantics—deprecated" := 1
  isoIEC10646Semantics "ISO/IEC 10646 semantics—deprecated" := 2
  unicode20AndOnwardsSemanticsUnicodeBMPOnly "Unicode 2.0 and onwards semantics, Unicode BMP only" := 3
  unicode20AndOnwardsSemanticsUnicodeFullRepertoire "Unicode 2.0 and onwards semantics, Unicode full repertoire" := 4
  unicodeVariationSequences "Unicode variation sequences—for use with subtable format 14" := 5
  unicodeFullRepertoire "Unicode full repertoire—for use with subtable format 13" := 6

/-- The encodings of the platform `Platform.iso`. -/
table_of IsoEncoding in "cmap" "ISO platform (platform ID = 2)" where
  ascii "7-bit ASCII" := 0
  iso10646 "ISO 10646" := 1
  iso88591 "ISO 8859-1" := 2

/-- The encodings of the platform `Platform.windows`. -/
table_of WindowsEncoding in "cmap" "Windows platform (platform ID = 3)",
    "name" "Windows encoding IDs" where
  symbol "Symbol" := 0
  unicodeBMP "Unicode BMP" := 1
  ShiftJIS := 2
  PRC := 3
  Big5 := 4
  wansung "Wansung" := 5
  johab "Johab" := 6
  reserved₁ "Reserved" := 7
  reserved₂ "Reserved" := 8
  reserved₃ "Reserved" := 9
  unicodeFullRepertoire "Unicode full repertoire" := 10

/-- The encodings of the platform `Platform.custom`. -/
table_of CustomEncoding in "cmap" "Custom platform (platform ID = 4) and OTF Windows NT compatibility mapping" where
  otfWindowsNTCompatibilityMapping "OTF Windows NT compatibility mapping" := 0 to 255

/-- The encodings of the platform `Platform.macintosh`: scripts. -/
table_of MacintoshEncoding in "name" "Macintosh encoding IDs (script manager codes)" where
  roman "Roman" := 0
  japanese "Japanese" := 1
  chineseTraditional "Chinese (Traditional)" := 2
  korean "Korean" := 3
  arabic "Arabic" := 4
  hebrew "Hebrew" := 5
  greek "Greek" := 6
  russian "Russian" := 7
  RSymbol := 8
  devanagari "Devanagari" := 9
  gurmukhi "Gurmukhi" := 10
  gujarati "Gujarati" := 11
  odia "Odia" := 12
  bangla "Bangla" := 13
  tamil "Tamil" := 14
  telugu "Telugu" := 15
  kannada "Kannada" := 16
  malayalam "Malayalam" := 17
  sinhalese "Sinhalese" := 18
  burmese "Burmese" := 19
  khmer "Khmer" := 20
  thai "Thai" := 21
  laotian "Laotian" := 22
  georgian "Georgian" := 23
  armenian "Armenian" := 24
  chineseSimplified "Chinese (Simplified)" := 25
  tibetan "Tibetan" := 26
  mongolian "Mongolian" := 27
  geez "Geez" := 28
  slavic "Slavic" := 29
  vietnamese "Vietnamese" := 30
  sindhi "Sindhi" := 31
  uninterpreted "Uninterpreted" := 32

end Fonts

namespace Fonts.Name

/-- What a string is. The rules are for who makes a font, and for what shows its names. -/
table_of NameID in "name" "Name IDs" where
  copyrightNotice "Copyright notice" := 0
  /-- At most four fonts have it in common: the regular, the italic, the bold and the bold italic one, as bits 0 and 5 of `fsSelection` say
  too (`name/Name IDs/2,3,5`). In a larger family the other fonts have a name of their own here, and all of them have 16 and 17 for the
  whole family (`name/Name IDs/6,11,13`). -/
  fontFamilyName "Font Family name" := 1
  /-- Which of the four it is, and nothing else (`name/Name IDs/16,18`): what else a font of a larger family is, 17 says beside the 16 that
  they share (`name/Name IDs/22`). A font of its own that is neither bold nor italic is "Regular" in English (`name/Name IDs/23`). -/
  fontSubfamilyName "Font Subfamily name" := 2
  uniqueFontIdentifier "Unique font identifier" := 3
  /-- A font whose subfamily is "Regular" only by the rule of four has 16 and 17, and this name is made of those (`name/Name IDs/31`). -/
  fullName "Full font name that reflects all family and relevant subfamily descriptors" := 4
  /-- It begins with the word "Version" in any letters, a space, and two numbers below 65,535 with a full stop between them (`name/Name
  IDs/32,33`). -/
  versionString "Version string" := 5
  /-- At most 63 characters of ASCII from 33 to 126, without brackets of any of the four kinds, `/` and `%` (`name/Name IDs/40`). -/
  postScriptNameForTheFont "PostScript name for the font" := 6
  /-- What it says is for lawyers (`name/Name IDs/45`). -/
  trademark "Trademark" := 7
  manufacturerName "Manufacturer Name" := 8
  designer "Designer" := 9
  description "Description" := 10
  urlOfVendor "URL of Vendor" := 11
  urlOfDesigner "URL of Designer" := 12
  licenseDescription "License Description" := 13
  licenseInfoURL "License Info URL" := 14
  reserved "Reserved" := 15
  typographicFamilyName "Typographic Family name" := 16
  /-- No two fonts of a family have the same (`name/Name IDs/66`). -/
  typographicSubfamilyName "Typographic Subfamily name" := 17
  compatibleFull "Compatible Full (Macintosh only)" := 18
  sampleText "Sample text" := 19
  /-- The characters that the name for PostScript can have, and any number of them (`name/Name IDs/78`). -/
  postScriptCIDFindfontName "PostScript CID findfont name" := 20
  /-- Only where bit 8 of `fsSelection` is not set, for that bit says that 16 does already (`name/Name IDs/83,84`). -/
  wwsFamilyName "WWS Family Name" := 21
  /-- Like 21, only without bit 8 of `fsSelection` (`name/Name IDs/90`). -/
  wwsSubfamilyName "WWS Subfamily Name" := 22
  lightBackgroundPalette "Light Background Palette" := 23
  darkBackgroundPalette "Dark Background Palette" := 24
  /-- It is the same in every language (`name/Name IDs/101`). -/
  variationsPostScriptNamePrefix "Variations PostScript Name Prefix" := 25

end Fonts.Name

namespace Fonts.Hints

/-- What is done with glyphs at some sizes. -/
table_of GaspBehavior in "gasp" "RangeGaspBehavior flags" where
  GASP_GRIDFIT := 0x0001
  GASP_DOGRAY := 0x0002
  GASP_SYMMETRIC_GRIDFIT := 0x0004
  GASP_SYMMETRIC_SMOOTHING := 0x0008
  reserved "Reserved" := 0xFFF0

/-- Which glyphs a group of version 0 is about. -/
table_of CharacterSet0 in "vdmx" "Character Set Values, Version 0" where
  noSubset "No subset; the VDMX group applies to all glyphs in the font" := 0
  windowsANSISubset "Windows ANSI subset; the VDMX group was computed using only the glyphs required to complete the Windows ANSI character set" := 1

/-- The same in version 1. 0 is for groups that were added to a font which had those of the Windows characters alone (`vdmx/Character Set
Values, Version 1/3`). -/
table_of CharacterSet1 in "vdmx" "Character Set Values, Version 1" where
  noSubsetTheVDMXGroupAppliesToAllGlyphsInTheFont₁ "No subset; the VDMX group applies to all glyphs in the font" := 0
  noSubsetTheVDMXGroupAppliesToAllGlyphsInTheFont₂ "No subset; the VDMX group applies to all glyphs in the font" := 1

end Fonts.Hints

namespace Fonts.Colr

/-- What is left and right of a color line. Any other number stands for EXTEND_PAD (`colr#color-references-colorstop-and-colorline/31`). -/
table_of Extend in "colr" "Extend enumeration" where
  EXTEND_PAD := 0
  EXTEND_REPEAT := 1
  EXTEND_REFLECT := 2

/-- How two paints are put together, as W3C's Compositing and Blending Level 1 defines it (`colr#format-32-paintcomposite/5`). -/
table_of CompositeMode in "colr" "CompositeMode enumeration" where
  COMPOSITE_CLEAR := 0
  COMPOSITE_SRC := 1
  COMPOSITE_DEST := 2
  COMPOSITE_SRC_OVER := 3
  COMPOSITE_DEST_OVER := 4
  COMPOSITE_SRC_IN := 5
  COMPOSITE_DEST_IN := 6
  COMPOSITE_SRC_OUT := 7
  COMPOSITE_DEST_OUT := 8
  COMPOSITE_SRC_ATOP := 9
  COMPOSITE_DEST_ATOP := 10
  COMPOSITE_XOR := 11
  COMPOSITE_PLUS := 12
  COMPOSITE_SCREEN := 13
  COMPOSITE_OVERLAY := 14
  COMPOSITE_DARKEN := 15
  COMPOSITE_LIGHTEN := 16
  COMPOSITE_COLOR_DODGE := 17
  COMPOSITE_COLOR_BURN := 18
  COMPOSITE_HARD_LIGHT := 19
  COMPOSITE_SOFT_LIGHT := 20
  COMPOSITE_DIFFERENCE := 21
  COMPOSITE_EXCLUSION := 22
  COMPOSITE_MULTIPLY := 23
  COMPOSITE_HSL_HUE := 24
  COMPOSITE_HSL_SATURATION := 25
  COMPOSITE_HSL_COLOR := 26
  COMPOSITE_HSL_LUMINOSITY := 27

end Fonts.Colr

namespace Fonts.Cpal

/-- What a palette is for. -/
table_of PaletteType in "cpal" "Palette types array" where
  USABLE_WITH_LIGHT_BACKGROUND := 0x0001
  USABLE_WITH_DARK_BACKGROUND := 0x0002
  reserved "Reserved" := 0xFFFC

end Fonts.Cpal

namespace Fonts.Bitmap

/-- How many levels of gray a pixel can have, or that it is a color (32, only in `CBLC`). -/
table_of BitDepth in "eblc" "Table structure" where
  blackWhite "black/white" := 1
  levels4 "4 levels of gray" := 2
  levels16 "16 levels of gray" := 4
  levels256 "256 levels of gray" := 8

/-- What small glyph metrics are about. -/
table_of BitmapFlag in "eblc" "Bitmap flags enumeration" where
  HORIZONTAL_METRICS := 0x01
  VERTICAL_METRICS := 0x02
  reserved "Reserved" := 0xFC

end Fonts.Bitmap

namespace Fonts.Stat

/-- What is said of an axis value. -/
table_of AxisValueFlag in "stat" "Flags" where
  /-- It is about another font of the family. -/
  OLDER_SIBLING_FONT_ATTRIBUTE := 0x0001
  /-- It is the normal value, whose name can be left out. -/
  ELIDABLE_AXIS_VALUE_NAME := 0x0002
  reserved "Reserved" := 0xFFFC

end Fonts.Stat

namespace Fonts.Merg

/-- What is done with two glyphs, each flag for one direction. -/
table_of MergeEntryFlag in "merg" "Merge entry flags" where
  MERGE_LTR := 0x01
  GROUP_LTR := 0x02
  SECOND_IS_SUBORDINATE_LTR := 0x04
  reserved₁ "Reserved" := 0x08
  MERGE_RTL := 0x10
  GROUP_RTL := 0x20
  SECOND_IS_SUBORDINATE_RTL := 0x40
  reserved₂ "Reserved" := 0x80

end Fonts.Merg

namespace Fonts.Pclt

/-- What bits 5 to 9 of `style` say. -/
table_of Structure in "pclt" "style" where
  solid "Solid (normal, black)" := 0
  outline "Outline (hollow)" := 1
  inline "Inline (incised, engraved)" := 2
  contourEdgedAntiqueDistressed "Contour, edged (antique, distressed)" := 3
  solidWithShadow "Solid with shadow" := 4
  outlineWithShadow "Outline with shadow" := 5
  inlineWithShadow "Inline with shadow" := 6
  contourOrEdgedWithShadow "Contour, or edged, with shadow" := 7
  patternFilled "Pattern filled" := 8
  patternFilled1 "Pattern filled #1 (when more than one pattern)" := 9
  patternFilled2 "Pattern filled #2 (when more than two patterns)" := 10
  patternFilled3 "Pattern filled #3 (when more than three patterns)" := 11
  patternFilledWithShadow "Pattern filled with shadow" := 12
  patternFilledWithShadow1 "Pattern filled with shadow #1 (when more than one pattern or shadow)" := 13
  patternFilledWithShadow2 "Pattern filled with shadow #2 (when more than two patterns or shadows)" := 14
  patternFilledWithShadow3 "Pattern filled with shadow #3 (when more than three patterns or shadows)" := 15
  inverse "Inverse" := 16
  inverseWithBorder "Inverse with border" := 17
  reserved "(reserved)" := 18 to 31

/-- What bits 2 to 4 of `style` say. -/
table_of Width in "pclt" "style (2)" where
  normal := 0
  condensed := 1
  compressed "compressed, extra condensed" := 2
  extraCompressed "extra compressed" := 3
  ultraCompressed "ultra compressed" := 4
  reserved "(reserved)" := 5
  expanded "expanded, extended" := 6
  extraExpanded "extra expanded, extra extended" := 7

/-- What bits 0 and 1 of `style` say. -/
table_of Posture in "pclt" "style (3)" where
  upright := 0
  oblique "oblique, italic" := 1
  alternateItalic "alternate italic (backslanted, cursive, swash)" := 2
  reserved "(reserved)" := 3

/-- What bits 12 to 15 of `typeFamily` say. -/
table_of Vendor in "pclt" "typeFamily" where
  reserved₁ "(reserved)" := 0
  agfaCorporation "Agfa Corporation" := 1
  bitstreamInc "Bitstream Inc" := 2
  linotypeCompany "Linotype Company" := 3
  monotypeTypographyLtd "Monotype Typography Ltd" := 4
  adobeSystems "Adobe Systems" := 5
  fontRepackagers "font repackagers" := 6
  vendorsOfUniqueTypefaces "vendors of unique typefaces" := 7
  reserved₂ "(reserved)" := 8 to 15

/-- What bits of `characterComplement` say. -/
table_of Complement in "pclt" "characterComplement" where
  ascii "ASCII (supports several standard interpretations)" := 31
  latin1Extensions "Latin 1 extensions" := 30
  latin2Extensions "Latin 2 extensions" := 29
  latin5Extensions "Latin 5 extensions" := 28
  desktopPublishingExtensions "Desktop Publishing Extensions" := 27
  accentExtensions "Accent Extensions (East and West Europe)" := 26
  pclExtensions "PCL Extensions" := 25
  macintoshExtensions "Macintosh Extensions" := 24
  postScriptExtensions "PostScript Extensions" := 23
  codePageExtensions "Code Page Extensions" := 22

/-- What `strokeWeight` says. -/
table_of StrokeWeight in "pclt" "strokeWeight" where
  ultraThin "Ultra Thin" := -7
  extraThin "Extra Thin" := -6
  thin "Thin" := -5
  extraLight "Extra Light" := -4
  light "Light" := -3
  demilight "Demilight" := -2
  semilight "Semilight" := -1
  book "Book, text, regular, etc" := 0
  semibold "Semibold (Medium, when darker than Book)" := 1
  demibold "Demibold" := 2
  bold "Bold" := 3
  extraBold "Extra Bold" := 4
  black "Black" := 5
  extraBlack "Extra Black" := 6
  ultraBlack "Ultra Black, or Ultra" := 7

/-- What `widthType` says. -/
table_of WidthType in "pclt" "widthType" where
  ultraCompressed "Ultra Compressed" := -5
  extraCompressed "Extra Compressed" := -4
  compressed "Compressed, or Extra Condensed" := -3
  condensed "Condensed" := -2
  normal "Normal" := 0
  expanded "Expanded" := 2
  extraExpanded "Extra Expanded" := 3

/-- What the 6 lower bits of `serifStyle` say. -/
table_of SerifStyle in "pclt" "Bottom 6 bit values" where
  sansSerifSquare "Sans Serif Square" := 0
  sansSerifRound "Sans Serif Round" := 1
  serifLine "Serif Line" := 2
  serifTriangle "Serif Triangle" := 3
  serifSwath "Serif Swath" := 4
  serifBlock "Serif Block" := 5
  serifBracket "Serif Bracket" := 6
  roundedBracket "Rounded Bracket" := 7
  flairSerif "Flair Serif, Modified Sans" := 8
  scriptNonconnecting "Script Nonconnecting" := 9
  scriptJoining "Script Joining" := 10
  scriptCalligraphic "Script Calligraphic" := 11
  scriptBrokenLetter "Script Broken Letter" := 12

/-- What the 2 upper bits of `serifStyle` say. -/
table_of SerifContrast in "pclt" "Top 2 bit values" where
  reserved₁ "(reserved)" := 0
  sansSerifMonoline "Sans Serif/Monoline" := 1
  serifContrasting "Serif/Contrasting" := 2
  reserved₂ "(reserved)" := 3

end Fonts.Pclt

namespace Fonts.TrueType

/-- What bits 6 and 7 of the byte of `SROUND` say. -/
table_of RoundingPeriod in "tt_instructions" "period" where
  periodGridPeriod2₁ "period = gridPeriod/2" := 0
  periodGridPeriod "period = gridPeriod" := 1
  periodGridPeriod2₂ "period = gridPeriod * 2" := 2
  reserved "Reserved" := 3

/-- What bits 4 and 5 say. -/
table_of RoundingPhase in "tt_instructions" "phase" where
  phase0 "phase = 0" := 0
  phasePeriod4 "phase = period/4" := 1
  phasePeriod2 "phase = period/2" := 2
  phaseGridPeriod34 "phase = gridPeriod * 3/4" := 3

/-- What the low four bits say. `RoundState.ofByte?` computes all three. -/
table_of RoundingThreshold in "tt_instructions" "threshold" where
  thresholdPeriod1 "threshold = period -1" := 0
  threshold38Period₁ "threshold = -3/8 * period" := 1
  threshold28Period₁ "threshold = -2/8 * period" := 2
  threshold18Period₁ "threshold = -1/8 * period" := 3
  threshold08Period "threshold = 0/8 * period" := 4
  threshold18Period₂ "threshold = 1/8 * period" := 5
  threshold28Period₂ "threshold = 2/8 * period" := 6
  threshold38Period₂ "threshold =3/8 * period" := 7
  threshold48Period "threshold = 4/8 * period" := 8
  threshold58Period "threshold = 5/8 * period" := 9
  threshold68Period "threshold = 6/8 * period" := 10
  threshold78Period "threshold = 7/8 * period" := 11
  threshold88Period "threshold = 8/8 * period" := 12
  threshold98Period "threshold = 9/8 * period" := 13
  threshold108Period "threshold = 10/8 * period" := 14
  threshold118Period "threshold = 11/8 * period" := 15

/-- What some words of `SCANCTRL` mean. `Scan.isDropoutOn` computes it. -/
table_of DropoutExamples in "tt_instructions" "For example" where
  noDropoutControlIsInvoked "No dropout control is invoked" := 0x0000
  alwaysDoDropoutControl "Always do dropout control" := 0x01FF
  doDropoutControlIfTheGlyphIsRotatedAndHasLessThan16PixelsPerEm "Do dropout control if the glyph is rotated and has less than 16 pixels per-em" := 0x0A10

end Fonts.TrueType
