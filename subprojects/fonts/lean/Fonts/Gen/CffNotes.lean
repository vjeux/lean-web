-- Written by `fonts-tables gen` from the tables of Adobe's Technical Notes #5176 and #5177, and not by hand.
import Fonts.Record

/-!
# The tables of Adobe's notes on CFF

The operators by their names, and the strings, encodings and charsets that the format has built in. An operator with two bytes is
0x0C00 with the second byte.
-/

namespace Fonts.Cff

/-- The operators of a Top DICT, a Font DICT and the DICT of a synthetic font in `CFF ` (#5176, Tables 9 and 10, and Appendix H). -/
table_of TopDict in "#5176" "Tables 9 and 10" where
  /-- Operands: SID. No default (FontInfo). -/
  version := 0
  /-- Operands: SID. No default (FontInfo). -/
  Notice := 1
  /-- Operands: SID. No default (FontInfo). -/
  Copyright := 0x0C00
  /-- Operands: SID. No default (FontInfo). -/
  FullName := 2
  /-- Operands: SID. No default (FontInfo). -/
  FamilyName := 3
  /-- Operands: SID. No default (FontInfo). -/
  Weight := 4
  /-- Operands: boolean. Default: 0 (false) (FontInfo). -/
  isFixedPitch := 0x0C01
  /-- Operands: number. Default: 0 (FontInfo). -/
  ItalicAngle := 0x0C02
  /-- Operands: number. Default: –100 (FontInfo). -/
  UnderlinePosition := 0x0C03
  /-- Operands: number. Default: 50 (FontInfo). -/
  UnderlineThickness := 0x0C04
  /-- Operands: number. Default: 0. -/
  PaintType := 0x0C05
  /-- Operands: number. Default: 2. -/
  CharstringType := 0x0C06
  /-- Operands: array. Default: 0.001 0 0 0.001 0 0. -/
  FontMatrix := 0x0C07
  /-- Operands: number. No default. -/
  UniqueID := 13
  /-- Operands: array. Default: 0 0 0 0. -/
  FontBBox := 5
  /-- Operands: number. Default: 0. -/
  StrokeWidth := 0x0C08
  /-- Operands: array. No default. -/
  XUID := 14
  /-- Operands: number. Default: 0 (charset offset (0)). -/
  charset := 15
  /-- Operands: number. Default: 0 (encoding offset (0)). -/
  Encoding := 16
  /-- Operands: number. No default (CharStrings offset (0)). -/
  CharStrings := 17
  /-- Operands: number number. No default (Private DICT size and offset (0)). -/
  Private := 18
  /-- Operands: number. No default (synthetic base font index). -/
  SyntheticBase := 0x0C14
  /-- Operands: SID. No default (embedded PostScript language code). -/
  PostScript := 0x0C15
  /-- Operands: SID. No default ((added as needed by Adobe-based technology)). -/
  BaseFontName := 0x0C16
  /-- Operands: delta. No default ((added as needed by Adobe-based technology)). -/
  BaseFontBlend := 0x0C17
  /-- Operands: SID SID number. No default (Registry Ordering Supplement). -/
  ROS := 0x0C1E
  /-- Operands: number. Default: 0. -/
  CIDFontVersion := 0x0C1F
  /-- Operands: number. Default: 0. -/
  CIDFontRevision := 0x0C20
  /-- Operands: number. Default: 0. -/
  CIDFontType := 0x0C21
  /-- Operands: number. Default: 8720. -/
  CIDCount := 0x0C22
  /-- Operands: number. No default. -/
  UIDBase := 0x0C23
  /-- Operands: number. No default (Font DICT (FD) INDEX offset (0)). -/
  FDArray := 0x0C24
  /-- Operands: number. No default (FDSelect offset (0)). -/
  FDSelect := 0x0C25
  /-- Operands: SID. No default (FD FontName). -/
  FontName := 0x0C26

/-- The operators of a Private DICT in `CFF ` (#5176, Table 23). -/
table_of PrivateDict in "#5176" "Table 23" where
  /-- Operands: delta. No default. -/
  BlueValues := 6
  /-- Operands: delta. No default. -/
  OtherBlues := 7
  /-- Operands: delta. No default. -/
  FamilyBlues := 8
  /-- Operands: delta. No default. -/
  FamilyOtherBlues := 9
  /-- Operands: number. Default: 0.039625. -/
  BlueScale := 0x0C09
  /-- Operands: number. Default: 7. -/
  BlueShift := 0x0C0A
  /-- Operands: number. Default: 1. -/
  BlueFuzz := 0x0C0B
  /-- Operands: number. No default. -/
  StdHW := 10
  /-- Operands: number. No default. -/
  StdVW := 11
  /-- Operands: delta. No default. -/
  StemSnapH := 0x0C0C
  /-- Operands: delta. No default. -/
  StemSnapV := 0x0C0D
  /-- Operands: boolean. Default: false. -/
  ForceBold := 0x0C0E
  /-- Operands: number. Default: 0. -/
  LanguageGroup := 0x0C11
  /-- Operands: number. Default: 0.06. -/
  ExpansionFactor := 0x0C12
  /-- Operands: number. Default: 0. -/
  initialRandomSeed := 0x0C13
  /-- Operands: number. No default (Offset (self) to local subrs). -/
  Subrs := 19
  /-- Operands: number. Default: 0 (see below). -/
  defaultWidthX := 20
  /-- Operands: number. Default: 0 (see below). -/
  nominalWidthX := 21

/-- What the operators of a Top DICT mean that are not there (#5176, 4 and Tables 9 and 10), but for those without a default. A boolean
is 0 or 1. -/
def topDefaults : List (Nat × Array Rat) := [
  (TopDict.isFixedPitch, #[0]),
  (TopDict.ItalicAngle, #[0]),
  (TopDict.UnderlinePosition, #[-100]),
  (TopDict.UnderlineThickness, #[50]),
  (TopDict.PaintType, #[0]),
  (TopDict.CharstringType, #[2]),
  (TopDict.FontMatrix, #[mkRat 1 1000, 0, 0, mkRat 1 1000, 0, 0]),
  (TopDict.FontBBox, #[0, 0, 0, 0]),
  (TopDict.StrokeWidth, #[0]),
  (TopDict.charset, #[0]),
  (TopDict.Encoding, #[0]),
  (TopDict.CIDFontVersion, #[0]),
  (TopDict.CIDFontRevision, #[0]),
  (TopDict.CIDFontType, #[0]),
  (TopDict.CIDCount, #[8720])]

/-- What the operators of a Private DICT mean that are not there (#5176, 4 and Table 23). -/
def privateDefaults : List (Nat × Array Rat) := [
  (PrivateDict.BlueScale, #[mkRat 39625 1000000]),
  (PrivateDict.BlueShift, #[7]),
  (PrivateDict.BlueFuzz, #[1]),
  (PrivateDict.ForceBold, #[0]),
  (PrivateDict.LanguageGroup, #[0]),
  (PrivateDict.ExpansionFactor, #[mkRat 6 100]),
  (PrivateDict.initialRandomSeed, #[0]),
  (PrivateDict.defaultWidthX, #[0]),
  (PrivateDict.nominalWidthX, #[0])]

/-- The types of what stands before an operator of a DICT (#5176, 4, Table 6). -/
inductive Operand where
  | number | boolean | sid | array | delta
deriving Repr, DecidableEq

/-- What the operators of a Top DICT have before them (#5176, Tables 9 and 10). -/
def topOperands : List (Nat × List Operand) := [
  (TopDict.version, [.sid]),
  (TopDict.Notice, [.sid]),
  (TopDict.Copyright, [.sid]),
  (TopDict.FullName, [.sid]),
  (TopDict.FamilyName, [.sid]),
  (TopDict.Weight, [.sid]),
  (TopDict.isFixedPitch, [.boolean]),
  (TopDict.ItalicAngle, [.number]),
  (TopDict.UnderlinePosition, [.number]),
  (TopDict.UnderlineThickness, [.number]),
  (TopDict.PaintType, [.number]),
  (TopDict.CharstringType, [.number]),
  (TopDict.FontMatrix, [.array]),
  (TopDict.UniqueID, [.number]),
  (TopDict.FontBBox, [.array]),
  (TopDict.StrokeWidth, [.number]),
  (TopDict.XUID, [.array]),
  (TopDict.charset, [.number]),
  (TopDict.Encoding, [.number]),
  (TopDict.CharStrings, [.number]),
  (TopDict.Private, [.number, .number]),
  (TopDict.SyntheticBase, [.number]),
  (TopDict.PostScript, [.sid]),
  (TopDict.BaseFontName, [.sid]),
  (TopDict.BaseFontBlend, [.delta]),
  (TopDict.ROS, [.sid, .sid, .number]),
  (TopDict.CIDFontVersion, [.number]),
  (TopDict.CIDFontRevision, [.number]),
  (TopDict.CIDFontType, [.number]),
  (TopDict.CIDCount, [.number]),
  (TopDict.UIDBase, [.number]),
  (TopDict.FDArray, [.number]),
  (TopDict.FDSelect, [.number]),
  (TopDict.FontName, [.sid])]

/-- What the operators of a Private DICT have before them (#5176, Table 23). -/
def privateOperands : List (Nat × List Operand) := [
  (PrivateDict.BlueValues, [.delta]),
  (PrivateDict.OtherBlues, [.delta]),
  (PrivateDict.FamilyBlues, [.delta]),
  (PrivateDict.FamilyOtherBlues, [.delta]),
  (PrivateDict.BlueScale, [.number]),
  (PrivateDict.BlueShift, [.number]),
  (PrivateDict.BlueFuzz, [.number]),
  (PrivateDict.StdHW, [.number]),
  (PrivateDict.StdVW, [.number]),
  (PrivateDict.StemSnapH, [.delta]),
  (PrivateDict.StemSnapV, [.delta]),
  (PrivateDict.ForceBold, [.boolean]),
  (PrivateDict.LanguageGroup, [.number]),
  (PrivateDict.ExpansionFactor, [.number]),
  (PrivateDict.initialRandomSeed, [.number]),
  (PrivateDict.Subrs, [.number]),
  (PrivateDict.defaultWidthX, [.number]),
  (PrivateDict.nominalWidthX, [.number])]

/-- The operators of a charstring in `CFF ` (#5177, Appendix A, and `dotsection` of Appendix C). -/
table_of CharString in "#5177" "Appendix A" where
  /-- `⊢ y dy {dya dyb}* → ⊢`. -/
  hstem := 1
  /-- `⊢ x dx {dxa dxb}* → ⊢`. -/
  vstem := 3
  /-- `⊢ dy1 → ⊢`. -/
  vmoveto := 4
  /-- `⊢ {dxa dya}+ → ⊢`. -/
  rlineto := 5
  /-- `⊢ dx1 {dya dxb}* → ⊢` or `⊢ {dxa dyb}+ → ⊢`. -/
  hlineto := 6
  /-- `⊢ dy1 {dxa dyb}* → ⊢` or `⊢ {dya dxb}+ → ⊢`. -/
  vlineto := 7
  /-- `⊢ {dxa dya dxb dyb dxc dyc}+ → ⊢`. -/
  rrcurveto := 8
  /-- `subr# → –`. -/
  callsubr := 10
  /-- `– → –`. -/
  «return» := 11
  /-- First byte of a 2-byte operator. -/
  escape := 12
  /-- `– → ⊢` or `– adx ady bchar achar → ⊢`. -/
  endchar := 14
  /-- `⊢ y dy {dya dyb}* → ⊢`. -/
  hstemhm := 18
  /-- `⊢ → ⊢`. -/
  hintmask := 19
  /-- `⊢ → ⊢`. -/
  cntrmask := 20
  /-- `⊢ dx1 dy1 → ⊢`. -/
  rmoveto := 21
  /-- `⊢ dx1 → ⊢`. -/
  hmoveto := 22
  /-- `⊢ x dx {dxa dxb}* → ⊢`. -/
  vstemhm := 23
  /-- `⊢ {dxa dya dxb dyb dxc dyc}+ dxd dyd → ⊢`. -/
  rcurveline := 24
  /-- `⊢ {dxa dya}+ dxb dyb dxc dyc dxd dyd → ⊢`. -/
  rlinecurve := 25
  /-- `⊢ dx1? {dya dxb dyb dyc}+ → ⊢`. -/
  vvcurveto := 26
  /-- `⊢ dy1? {dxa dxb dyb dxc}+ → ⊢`. -/
  hhcurveto := 27
  /-- First byte of a 3-byte sequence specifying a number. -/
  shortint := 28
  /-- `globalsubr# → –`. -/
  callgsubr := 29
  /-- `⊢ dy1 dx2 dy2 dx3 {dxa dxb dyb dyc dyd dxe dye dxf}* dyf? → ⊢` or `⊢ {dya dxb dyb dxc dxd dxe dye dyf}+ dxf? → ⊢`. -/
  vhcurveto := 30
  /-- `⊢ dx1 dx2 dy2 dy3 {dya dxb dyb dxc dxd dxe dye dyf}* dxf? → ⊢` or `⊢ {dxa dxb dyb dyc dyd dxe dye dxf}+ dyf? → ⊢`. -/
  hvcurveto := 31
  /-- `⊢ → ⊢`. -/
  dotsection := 0x0C00
  /-- `num1 num2 → 1_or_0`. -/
  and := 0x0C03
  /-- `num1 num2 → 1_or_0`. -/
  or := 0x0C04
  /-- `num1 → 1_or_0`. -/
  not := 0x0C05
  /-- `num → num2`. -/
  abs := 0x0C09
  /-- `num1 num2 → sum`. -/
  add := 0x0C0A
  /-- `num1 num2 → difference`. -/
  sub := 0x0C0B
  /-- `num1 num2 → quotient`. -/
  div := 0x0C0C
  /-- `num → num2`. -/
  neg := 0x0C0E
  /-- `num1 num2 → 1_or_0`. -/
  eq := 0x0C0F
  /-- `num → –`. -/
  drop := 0x0C12
  /-- `val i → –`. -/
  put := 0x0C14
  /-- `i → val`. -/
  get := 0x0C15
  /-- `s1 s2 v1 v2 → s1_or_s2`. -/
  ifelse := 0x0C16
  /-- `→ num2`. -/
  random := 0x0C17
  /-- `num1 num2 → product`. -/
  mul := 0x0C18
  /-- `num → num2`. -/
  sqrt := 0x0C1A
  /-- `any → any any`. -/
  dup := 0x0C1B
  /-- `num1 num2 → num2 num1`. -/
  exch := 0x0C1C
  /-- `numX ... num0 i → numX ... num0 numi`. -/
  index := 0x0C1D
  /-- `num(N–1) ... num0 N J → num((J–1) mod N) ... num0 num(N–1) ... num(J mod N)`. -/
  roll := 0x0C1E
  /-- `⊢ dx1 dx2 dy2 dx3 dx4 dx5 dx6 → ⊢`. -/
  hflex := 0x0C22
  /-- `⊢ dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 dx5 dy5 dx6 dy6 fd → ⊢`. -/
  flex := 0x0C23
  /-- `⊢ dx1 dy1 dx2 dy2 dx3 dx4 dx5 dy5 dx6 → ⊢`. -/
  hflex1 := 0x0C24
  /-- `⊢ dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 dx5 dy5 d6 → ⊢`. -/
  flex1 := 0x0C25

/-- How much an interpreter of charstrings has to do, and a charstring can ask for (#5177, Appendix B). -/
table_of Limit in "#5177" "Appendix B" where
  stack "Argument stack" := 48
  stems "Number of stem hints (H/V total)" := 96
  nesting "Subr nesting, stack limit" := 10
  length "Charstring length" := 65535
  subroutines "maximum (g)subrs count" := 65536
  transient "TransientArray elements" := 32

/-- The standard strings (#5176, Appendix A), each at its number, the SID. None has a space in it. -/
def standardStrings : Array String := ("
  .notdef space exclam quotedbl numbersign dollar percent ampersand quoteright parenleft parenright asterisk plus comma hyphen period slash
  zero one two three four five six seven eight nine colon semicolon less equal greater question at A B C D E F G H I J K L M N O P Q R S T
  U V W X Y Z bracketleft backslash bracketright asciicircum underscore quoteleft a b c d e f g h i j k l m n o p q r s t u v w x y z
  braceleft bar braceright asciitilde exclamdown cent sterling fraction yen florin section currency quotesingle quotedblleft guillemotleft
  guilsinglleft guilsinglright fi fl endash dagger daggerdbl periodcentered paragraph bullet quotesinglbase quotedblbase quotedblright
  guillemotright ellipsis perthousand questiondown grave acute circumflex tilde macron breve dotaccent dieresis ring cedilla hungarumlaut
  ogonek caron emdash AE ordfeminine Lslash Oslash OE ordmasculine ae dotlessi lslash oslash oe germandbls onesuperior logicalnot mu
  trademark Eth onehalf plusminus Thorn onequarter divide brokenbar degree thorn threequarters twosuperior registered minus eth multiply
  threesuperior copyright Aacute Acircumflex Adieresis Agrave Aring Atilde Ccedilla Eacute Ecircumflex Edieresis Egrave Iacute Icircumflex
  Idieresis Igrave Ntilde Oacute Ocircumflex Odieresis Ograve Otilde Scaron Uacute Ucircumflex Udieresis Ugrave Yacute Ydieresis Zcaron
  aacute acircumflex adieresis agrave aring atilde ccedilla eacute ecircumflex edieresis egrave iacute icircumflex idieresis igrave ntilde
  oacute ocircumflex odieresis ograve otilde scaron uacute ucircumflex udieresis ugrave yacute ydieresis zcaron exclamsmall
  Hungarumlautsmall dollaroldstyle dollarsuperior ampersandsmall Acutesmall parenleftsuperior parenrightsuperior twodotenleader
  onedotenleader zerooldstyle oneoldstyle twooldstyle threeoldstyle fouroldstyle fiveoldstyle sixoldstyle sevenoldstyle eightoldstyle
  nineoldstyle commasuperior threequartersemdash periodsuperior questionsmall asuperior bsuperior centsuperior dsuperior esuperior
  isuperior lsuperior msuperior nsuperior osuperior rsuperior ssuperior tsuperior ff ffi ffl parenleftinferior parenrightinferior
  Circumflexsmall hyphensuperior Gravesmall Asmall Bsmall Csmall Dsmall Esmall Fsmall Gsmall Hsmall Ismall Jsmall Ksmall Lsmall Msmall
  Nsmall Osmall Psmall Qsmall Rsmall Ssmall Tsmall Usmall Vsmall Wsmall Xsmall Ysmall Zsmall colonmonetary onefitted rupiah Tildesmall
  exclamdownsmall centoldstyle Lslashsmall Scaronsmall Zcaronsmall Dieresissmall Brevesmall Caronsmall Dotaccentsmall Macronsmall
  figuredash hypheninferior Ogoneksmall Ringsmall Cedillasmall questiondownsmall oneeighth threeeighths fiveeighths seveneighths onethird
  twothirds zerosuperior foursuperior fivesuperior sixsuperior sevensuperior eightsuperior ninesuperior zeroinferior oneinferior
  twoinferior threeinferior fourinferior fiveinferior sixinferior seveninferior eightinferior nineinferior centinferior dollarinferior
  periodinferior commainferior Agravesmall Aacutesmall Acircumflexsmall Atildesmall Adieresissmall Aringsmall AEsmall Ccedillasmall
  Egravesmall Eacutesmall Ecircumflexsmall Edieresissmall Igravesmall Iacutesmall Icircumflexsmall Idieresissmall Ethsmall Ntildesmall
  Ogravesmall Oacutesmall Ocircumflexsmall Otildesmall Odieresissmall OEsmall Oslashsmall Ugravesmall Uacutesmall Ucircumflexsmall
  Udieresissmall Yacutesmall Thornsmall Ydieresissmall 001.000 001.001 001.002 001.003 Black Bold Book Light Medium Regular Roman Semibold
  ".splitToList (·.isWhitespace) |>.filter (· ≠ "")).toArray

/-- The Standard Encoding (#5176, Appendix B): the SID of each code. -/
def standardEncoding : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
  82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 0, 111, 112, 113, 114, 0, 115, 116, 117, 118,
  119, 120, 121, 122, 0, 123, 0, 124, 125, 126, 127, 128, 129, 130, 131, 0, 132, 133, 0, 134, 135, 136, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 138, 0, 139, 0, 0, 0, 0, 140, 141, 142, 143, 0, 0, 0, 0, 0, 144, 0, 0, 0, 145, 0, 0, 146, 147, 148, 149, 0, 0, 0, 0]

/-- The Expert Encoding (#5176, Appendix B): the SID of each code. -/
def expertEncoding : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 229, 230, 0, 231, 232, 233, 234, 235,
  236, 237, 238, 13, 14, 15, 99, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 27, 28, 249, 250, 251, 252, 0, 253, 254, 255, 256, 257,
  0, 0, 0, 258, 0, 0, 259, 260, 261, 262, 0, 0, 263, 264, 265, 0, 266, 109, 110, 267, 268, 269, 0, 270, 271, 272, 273, 274, 275, 276, 277,
  278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 305, 306, 0, 0, 307, 308, 309, 310, 311,
  0, 312, 0, 0, 313, 0, 0, 314, 315, 0, 0, 316, 317, 318, 0, 0, 0, 158, 155, 163, 319, 320, 321, 322, 323, 324, 325, 0, 0, 326, 150, 164,
  169, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
  353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378]

/-- The charset ISOAdobe (#5176, Appendix C): the SID of each glyph, with `.notdef` as glyph 0, which the note doesn't show. -/
def isoAdobeCharset : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
  37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103,
  104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
  131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157,
  158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184,
  185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211,
  212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228]

/-- The charset Expert (#5176, Appendix C): the SID of each glyph, with `.notdef` as glyph 0, which the note doesn't show. -/
def expertCharset : Array Nat := #[
  0, 1, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 13, 14, 15, 99, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 27, 28, 249,
  250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 109, 110, 267, 268, 269, 270, 271, 272, 273, 274,
  275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301,
  302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 158, 155, 163, 319, 320, 321, 322, 323, 324, 325,
  326, 150, 164, 169, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349,
  350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376,
  377, 378]

/-- The charset Expert Subset (#5176, Appendix C): the SID of each glyph, with `.notdef` as glyph 0, which the note doesn't show. -/
def expertSubsetCharset : Array Nat := #[
  0, 1, 231, 232, 235, 236, 237, 238, 13, 14, 15, 99, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 27, 28, 249, 250, 251, 253, 254,
  255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 109, 110, 267, 268, 269, 270, 272, 300, 301, 302, 305, 314, 315, 158, 155,
  163, 320, 321, 322, 323, 324, 325, 326, 150, 164, 169, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342,
  343, 344, 345, 346]

end Fonts.Cff
