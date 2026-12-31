import Pdf.Data

namespace Pdf.Gen

/-- Table 33. -/
def compatibilityOperators : List Operator := [
  { operands := [[]], name := "BX", needs := [.since ⟨1, 1⟩], prose := [0x2220f0d0, 0x434d9dcf] },
  { operands := [[]], name := "EX", needs := [.since ⟨1, 1⟩], prose := [0x3d005ec0, 0xb038bc2b] }]

/-- Table 50. -/
def operatorCategories : List OperatorCategory := [
  { category := .generalState, operators := ["w", "J", "j", "M", "d", "ri", "i", "gs", "q", "Q"], refers := [.table "56"] },
  { category := .specialState, operators := ["cm"], refers := [.table "56"] },
  { category := .pathConstruction, operators := ["m", "l", "c", "v", "y", "h", "re"], refers := [.table "58"] },
  { category := .pathPainting, operators := ["S", "s", "f", "F", "f*", "B", "B*", "b", "b*", "n"], refers := [.table "59"] },
  { category := .clippingPath, operators := ["W", "W*"], refers := [.table "60"] },
  { category := .textObject, operators := ["BT", "ET"], refers := [.table "105"] },
  { category := .textState, operators := ["Tc", "Tw", "Tz", "TL", "Tf", "Tr", "Ts"], refers := [.table "103"] },
  { category := .textPosition, operators := ["Td", "TD", "Tm", "T*"], refers := [.table "106"] },
  { category := .textShowing, operators := ["Tj", "TJ", "'", "\""], refers := [.table "107"] },
  { category := .type3Font, operators := ["d0", "d1"], refers := [.table "111"] },
  { category := .color, operators := ["CS", "cs", "SC", "SCN", "sc", "scn", "G", "g", "RG", "rg", "K", "k"], refers := [.table "73"] },
  { category := .shading, operators := ["sh"], refers := [.table "76"] },
  { category := .inlineImage, operators := ["BI", "ID", "EI"], refers := [.table "90"] },
  { category := .xobject, operators := ["Do"], refers := [.table "86"] },
  { category := .markedContent, operators := ["MP", "DP", "BMC", "BDC", "EMC"], refers := [.table "352"] },
  { category := .compatibility, operators := ["BX", "EX"], refers := [.table "33"] }]

/-- Table 56. -/
def graphicsStateOperators : List Operator := [
  { operands := [[]], name := "q", refers := [.clause "8.4.2"], prose := [0x576165d3] },
  { operands := [[]], name := "Q", refers := [.clause "8.4.2"], prose := [0x53a604fb] },
  { operands := [["a", "b", "c", "d", "e", "f"]], name := "cm", refers := [.clause "8.3.2"], prose := [0xce86a958, 0x11b851f8] },
  { operands := [["lineWidth"]], name := "w", refers := [.clause "8.4.3.2"], prose := [0xd7a2a861] },
  { operands := [["lineCap"]], name := "J", refers := [.clause "8.4.3.3"], prose := [0xb595f6b8] },
  { operands := [["lineJoin"]], name := "j", refers := [.clause "8.4.3.4"], prose := [0x2afeafc5] },
  { operands := [["miterLimit"]], name := "M", refers := [.clause "8.4.3.5"], prose := [0x63cc81b1] },
  { operands := [["dashArray", "dashPhase"]], name := "d", refers := [.clause "8.4.3.6"], prose := [0xd9d6c6d8] },
  { operands := [["intent"]], name := "ri", needs := [.since ⟨1, 1⟩], refers := [.clause "8.6.5.8"], prose := [0xb7f79255] },
  { operands := [["flatness"]], name := "i", refers := [.clause "10.7.2"], prose := [0x02552a8b] },
  { operands := [["dictName"]], name := "gs", needs := [.since ⟨1, 2⟩], prose := [0xc3a7d36d] }]

/-- Table 58. -/
def pathConstructionOperators : List Operator := [
  { operands := [["x", "y"]], name := "m", prose := [0xbc501f61, 0x294d21d5] },
  { operands := [["x", "y"]], name := "l", prose := [0x23cbbbcc, 0x7c259db6, 0x3efc17c5] },
  { operands := [["x1", "y1", "x2", "y2", "x3", "y3"]],
    name := "c",
    refers := [.clause "8.5.2.2"],
    prose := [0xbb021e6e, 0xc510b990, 0x768224ec] },
  { operands := [["x2", "y2", "x3", "y3"]], name := "v", refers := [.clause "8.5.2.2"], prose := [0xbb021e6e, 0x915f9615, 0x768224ec] },
  { operands := [["x1", "y1", "x3", "y3"]], name := "y", refers := [.clause "8.5.2.2"], prose := [0xbb021e6e, 0x7c321438, 0x768224ec] },
  { operands := [[]], name := "h", prose := [0x75765582, 0x8064cc29, 0xe045024d, 0x086c4212] },
  { operands := [["x", "y", "width", "height"]], name := "re", prose := [0x8fff0ce9, 0xabadc318, 0x5eb60dfb, 0x5fcba0c2] }]

/-- Table 59. -/
def pathPaintingOperators : List Operator := [
  { operands := [[]], name := "S", prose := [0x5b1cc5bd] },
  { operands := [[]], name := "s", prose := [0x4358c2c5, 0x25c2d16f] },
  { operands := [[]], name := "f", refers := [.clause "8.5.3.3.2"], prose := [0x1b4018d0, 0x0495f607] },
  { operands := [[]], name := "F", prose := [0xa739929a, 0xbec9c23a] },
  { operands := [[]], name := "f*", refers := [.clause "8.5.3.3.3"], prose := [0xaafe142d] },
  { operands := [[]], name := "B", prose := [0xe0bf4b98, 0xb19af2da] },
  { operands := [[]], name := "B*", refers := [.clause "11.7.4.4"], prose := [0x212a50c8, 0x2c813aa1, 0x91b14129] },
  { operands := [[]], name := "b", refers := [.clause "11.7.4.4"], prose := [0xf03be7ac, 0xc5029cf2, 0x91b14129] },
  { operands := [[]], name := "b*", refers := [.clause "11.7.4.4"], prose := [0xe10dcb79, 0xdc4be0c0, 0x91b14129] },
  { operands := [[]], name := "n", refers := [.clause "8.5.4"], prose := [0xeb94ecd3, 0x1b983c30] }]

/-- Table 60. -/
def clippingPathOperators : List Operator := [
  { operands := [[]], name := "W", prose := [0x86d93998] },
  { operands := [[]], name := "W*", prose := [0x60815e46] }]

/-- Table 73. -/
def colorOperators : List Operator := [
  { operands := [["name"]],
    name := "CS",
    needs := [.since ⟨1, 1⟩],
    refers := [.clause "7.8.3"],
    prose := [0x1b61d2e6, 0x6362d41f, 0x7bcd02c7, 0xfaee159f, 0x06a2f050, 0x7905c0d9, 0xe35fb74c, 0xd14be23a, 0xd62b1ca8, 0x55070c20,
      0x02ac8e9e, 0x65aadab1] },
  { operands := [["name"]], name := "cs", needs := [.since ⟨1, 1⟩], prose := [0x245826cb] },
  { operands := [["c1…", "cn"]],
    name := "SC",
    needs := [.since ⟨1, 1⟩],
    prose := [0x895fcdec, 0x21d3b1ba, 0xf24a1a02, 0x68e150ac, 0xcb4637f1] },
  { operands := [["c1…", "cn"], ["c1…", "cn", "name"]],
    name := "SCN",
    needs := [.since ⟨1, 2⟩],
    refers := [.clause "7.8.3"],
    prose := [0x68c20633, 0x34f007ba, 0x374f5207, 0x2f79ded8, 0x2e63cc9b, 0x6a7c2f9d] },
  { operands := [["c1…", "cn"]], name := "sc", needs := [.since ⟨1, 1⟩], prose := [0xbc636dcc] },
  { operands := [["c1…", "cn"], ["c1…", "cn", "name"]], name := "scn", needs := [.since ⟨1, 2⟩], prose := [0x0f42aa81] },
  { operands := [["gray"]], name := "G", refers := [.clause "8.6.5.6"], prose := [0xaf9cd79c] },
  { operands := [["gray"]], name := "g", prose := [0x9de0b12c] },
  { operands := [["r", "g", "b"]], name := "RG", refers := [.clause "8.6.5.6"], prose := [0x2593c49b, 0x44d459cb] },
  { operands := [["r", "g", "b"]], name := "rg", prose := [0x3674f6f3] },
  { operands := [["c", "m", "y", "k"]],
    name := "K",
    refers := [.clause "8.6.5.6", .clause "8.6.7"],
    prose := [0x2ab00d2d, 0xa1ff1cfb, 0x38f2ab67] },
  { operands := [["c", "m", "y", "k"]], name := "k", prose := [0x98bb7ae0] }]

/-- Table 76. -/
def shadingOperators : List Operator := [
  { operands := [["name"]],
    name := "sh",
    needs := [.since ⟨1, 3⟩],
    refers := [.clause "7.8.3", .table "77"],
    prose := [0xf1daed80, 0x6a161193, 0x6054db74, 0xe9118849, 0x215bb8f1, 0x5b2ab8d2, 0x27b90423, 0x58206dda, 0xc5689dd9, 0x3e001f55] }]

/-- Table 86. -/
def xobjectOperators : List Operator := [
  { operands := [["name"]],
    name := "Do",
    refers := [.clause "7.8.3", .clause "8.9.5", .clause "8.10"],
    prose := [0x4848ac4d, 0x3fdda44b, 0x3a3b6b65, 0x48bf5a59] }]

/-- Table 90. -/
def inlineImageOperators : List Operator := [
  { operands := [[]], name := "BI", prose := [0x43ff91b6] },
  { operands := [[]], name := "ID", prose := [0xf0997876] },
  { operands := [[]], name := "EI", prose := [0x221b6eed] }]

/-- Table 103. -/
def textStateOperators : List Operator := [
  { operands := [["charSpace"]], name := "Tc", prose := [0xb27ea4a4, 0x43a4f342, 0x8f4ef6db] },
  { operands := [["wordSpace"]], name := "Tw", prose := [0xf27553d4, 0x9c843e5e, 0x8f4ef6db] },
  { operands := [["scale"]], name := "Tz", prose := [0x8b21c24f, 0x18138b06, 0x2069d0c6] },
  { operands := [["leading"]], name := "TL", prose := [0xc825382c, 0x9d5e8ff4, 0x8f4ef6db] },
  { operands := [["font", "size"]], name := "Tf", prose := [0x8595551c, 0x3fb064c6, 0x0dff8369] },
  { operands := [["render"]], name := "Tr", prose := [0xb361c1f4, 0x8f4ef6db] },
  { operands := [["rise"]], name := "Ts", prose := [0x120b2550, 0x8f4ef6db] }]

/-- Table 105. -/
def textObjectOperators : List Operator := [
  { operands := [[]], name := "BT", prose := [0x0a84fc0b, 0xf924239b] },
  { operands := [[]], name := "ET", prose := [0x6cefa690] }]

/-- Table 106. -/
def textPositioningOperators : List Operator := [
  { operands := [["tx", "ty"]], name := "Td", prose := [0x8fd979b8, 0xab5c9cd6, 0x18efb3fe] },
  { operands := [["tx", "ty"]], name := "TD", prose := [0x8fd979b8, 0x631d5395, 0x391895c7, 0x1132862b, 0xca414626] },
  { operands := [["a", "b", "c", "d", "e", "f"]], name := "Tm", prose := [0xde607204, 0xe06cbb5d, 0xb9a0a53f, 0x3150750d] },
  { operands := [[]], name := "T*", prose := [0x972d1ae7, 0x95b3a511, 0x2ac7d679, 0xc3c2cc11, 0x82c39bda, 0x69392160] }]

/-- Table 107. -/
def textShowingOperators : List Operator := [
  { operands := [["string"]], name := "Tj", prose := [0xe2765caf] },
  { operands := [["string"]], name := "'", prose := [0x0aede9c7, 0x94ef157c, 0x6c1e9a19, 0x6f47b3fd] },
  { operands := [["aw", "ac", "string"]],
    name := "\"",
    prose := [0x4e865415, 0x3861f4b4, 0x391895c7, 0xd04b299d, 0x0620039f, 0x8cac0068] },
  { operands := [["Array"]],
    name := "TJ",
    refers := [.clause "9.4.4"],
    prose := [0xc4a6543e, 0x4e68986c, 0x9d8221b5, 0xd3ca1b18, 0x00c4d4c6, 0x0679e6e4, 0x1080befd, 0xceb742bb] }]

/-- Table 111. -/
def type3Operators : List Operator := [
  { operands := [["wx", "wy"]],
    name := "d0",
    refers := [.clause "9.2.4"],
    prose := [0x88b73711, 0xbf513fdb, 0x19f432c6, 0x3b5f44a5, 0x29247de4] },
  { operands := [["wx", "wy", "llx", "lly", "urx", "ury"]],
    name := "d1",
    refers := [.clause "9.2.4", .clause "8.6.8"],
    prose := [0x1143fc05, 0xbf513fdb, 0x19f432c6, 0xcd36f52c, 0xe36ef23f, 0xb882b329, 0x078d3e30, 0xf7a0ab4d, 0x50a4521a, 0x0b5f58ba,
      0xaa2b510f, 0x853ed881] }]

/-- Table 352. -/
def markedContentOperators : List Operator := [
  { operands := [["tag"]], name := "MP", prose := [0x676b0790, 0xace6e8c1] },
  { operands := [["tag", "properties"]], name := "DP", refers := [.clause "14.6.2"], prose := [0x74dbed7a, 0xace6e8c1, 0x2ec3fe8b] },
  { operands := [["tag"]], name := "BMC", prose := [0x1853dbe9, 0x2235af7e] },
  { operands := [["tag", "properties"]], name := "BDC", refers := [.clause "14.6.2"], prose := [0x40cb6105, 0x2235af7e, 0x2ec3fe8b] },
  { operands := [[]], name := "EMC", prose := [0x0accce8a] }]

/-- Table A.1. -/
def contentOperators : List ContentOperator := [
  { name := "b", postScript := ["closepath", "fill", "stroke"], refers := [.table "59"], prose := [0x29a664e2] },
  { name := "B", postScript := ["fill", "stroke"], refers := [.table "59"], prose := [0x8e95d9c9] },
  { name := "b*", postScript := ["closepath", "eofill", "stroke"], refers := [.table "59"], prose := [0x7a31fa23] },
  { name := "B*", postScript := ["eofill", "stroke"], refers := [.table "59"], prose := [0x7809055d] },
  { name := "BDC", postScript := [], needs := [.since ⟨1, 2⟩], refers := [.table "352"], prose := [0x8500840d] },
  { name := "BI", postScript := [], refers := [.table "90"], prose := [0x1f2d8ed1] },
  { name := "BMC", postScript := [], needs := [.since ⟨1, 2⟩], refers := [.table "352"], prose := [0xbb084de0] },
  { name := "BT", postScript := [], refers := [.table "105"], prose := [0x392cd989] },
  { name := "BX", postScript := [], needs := [.since ⟨1, 1⟩], refers := [.table "33"], prose := [0xafea40ad] },
  { name := "c", postScript := ["curveto"], refers := [.table "58"], prose := [0x91398a7c] },
  { name := "cm", postScript := ["concat"], refers := [.table "56"], prose := [0xf0f0e6c6] },
  { name := "CS", postScript := ["setcolorspace"], needs := [.since ⟨1, 1⟩], refers := [.table "73"], prose := [0xbef9d20d] },
  { name := "cs", postScript := ["setcolorspace"], needs := [.since ⟨1, 1⟩], refers := [.table "73"], prose := [0xc5fe06d1] },
  { name := "d", postScript := ["setdash"], refers := [.table "56"], prose := [0x93dfe3d2] },
  { name := "d0", postScript := ["setcharwidth"], refers := [.table "111"], prose := [0x42763f1a] },
  { name := "d1", postScript := ["setcachedevice"], refers := [.table "111"], prose := [0x50c17b86] },
  { name := "Do", postScript := [], refers := [.table "86"], prose := [0xd702cce9] },
  { name := "DP", postScript := [], needs := [.since ⟨1, 2⟩], refers := [.table "352"], prose := [0xdb3c4e8f] },
  { name := "EI", postScript := [], refers := [.table "90"], prose := [0x54e26f28] },
  { name := "EMC", postScript := [], needs := [.since ⟨1, 2⟩], refers := [.table "352"], prose := [0x4d6dd712] },
  { name := "ET", postScript := [], refers := [.table "105"], prose := [0x6bbf2da7] },
  { name := "EX", postScript := [], needs := [.since ⟨1, 1⟩], refers := [.table "33"], prose := [0x9321565c] },
  { name := "f", postScript := ["fill"], refers := [.table "59"], prose := [0x9d5b4e53] },
  { name := "F", postScript := ["fill"], refers := [.table "59"], prose := [0x9d634d0c] },
  { name := "f*", postScript := ["eofill"], refers := [.table "59"], prose := [0xc56d8893] },
  { name := "G", postScript := ["setgray"], refers := [.table "73"], prose := [0x653ef2c5] },
  { name := "g", postScript := ["setgray"], refers := [.table "73"], prose := [0xcf40b952] },
  { name := "gs", postScript := [], needs := [.since ⟨1, 2⟩], refers := [.table "56"], prose := [0xa4cec8c5] },
  { name := "h", postScript := ["closepath"], refers := [.table "58"], prose := [0x8ce39db0] },
  { name := "i", postScript := ["setflat"], refers := [.table "56"], prose := [0x14cb62d5] },
  { name := "ID", postScript := [], refers := [.table "90"], prose := [0xf468f107] },
  { name := "j", postScript := ["setlinejoin"], refers := [.table "56"], prose := [0x33366a79] },
  { name := "J", postScript := ["setlinecap"], refers := [.table "56"], prose := [0x982fe838] },
  { name := "K", postScript := ["setcmykcolor"], refers := [.table "73"], prose := [0x36436453] },
  { name := "k", postScript := ["setcmykcolor"], refers := [.table "73"], prose := [0xef6492be] },
  { name := "l", postScript := ["lineto"], refers := [.table "58"], prose := [0x7182b2c3] },
  { name := "m", postScript := ["moveto"], refers := [.table "58"], prose := [0xce187ba5] },
  { name := "M", postScript := ["setmiterlimit"], refers := [.table "56"], prose := [0xa73b1048] },
  { name := "MP", postScript := [], needs := [.since ⟨1, 2⟩], refers := [.table "352"], prose := [0x3e926501] },
  { name := "n", postScript := [], refers := [.table "59"], prose := [0x1d0d0dac] },
  { name := "q", postScript := ["gsave"], refers := [.table "56"], prose := [0x8d4a97b4] },
  { name := "Q", postScript := ["grestore"], refers := [.table "56"], prose := [0xbc855a69] },
  { name := "re", postScript := [], refers := [.table "58"], prose := [0x9a9c7376] },
  { name := "RG", postScript := ["setrgbcolor"], refers := [.table "73"], prose := [0x484bb390] },
  { name := "rg", postScript := ["setrgbcolor"], refers := [.table "73"], prose := [0x311a6c89] },
  { name := "ri", postScript := [], refers := [.table "56"], prose := [0xe9bfb48c] },
  { name := "s", postScript := ["closepath", "stroke"], refers := [.table "59"], prose := [0x30eff0a2] },
  { name := "S", postScript := ["stroke"], refers := [.table "59"], prose := [0x1702ef3d] },
  { name := "SC", postScript := ["setcolor"], needs := [.since ⟨1, 1⟩], refers := [.table "73"], prose := [0x827589a0] },
  { name := "sc", postScript := ["setcolor"], needs := [.since ⟨1, 1⟩], refers := [.table "73"], prose := [0x07751224] },
  { name := "SCN", postScript := ["setcolor"], needs := [.since ⟨1, 2⟩], refers := [.table "73"], prose := [0x463ab8de] },
  { name := "scn", postScript := ["setcolor"], needs := [.since ⟨1, 2⟩], refers := [.table "73"], prose := [0x9864824e] },
  { name := "sh", postScript := ["shfill"], needs := [.since ⟨1, 3⟩], refers := [.table "76"], prose := [0x5cee6503] },
  { name := "T*", postScript := [], refers := [.table "106"], prose := [0x6833a841] },
  { name := "Tc", postScript := [], refers := [.table "103"], prose := [0x40bd7bdb] },
  { name := "Td", postScript := [], refers := [.table "106"], prose := [0x2488ebde] },
  { name := "TD", postScript := [], refers := [.table "106"], prose := [0xe85ad734] },
  { name := "Tf", postScript := ["selectfont"], refers := [.table "103"], prose := [0x4c955c3a] },
  { name := "Tj", postScript := ["show"], refers := [.table "107"], prose := [0xa0896e52] },
  { name := "TJ", postScript := [], refers := [.table "107"], prose := [0xfdff42ba] },
  { name := "TL", postScript := [], refers := [.table "103"], prose := [0xcc70b4f1] },
  { name := "Tm", postScript := [], refers := [.table "106"], prose := [0xd7736a95] },
  { name := "Tr", postScript := [], refers := [.table "103"], prose := [0x97e7c5c1] },
  { name := "Ts", postScript := [], refers := [.table "103"], prose := [0x053fd8c9] },
  { name := "Tw", postScript := [], refers := [.table "103"], prose := [0x46659964] },
  { name := "Tz", postScript := [], refers := [.table "103"], prose := [0xe70b8df5] },
  { name := "v", postScript := ["curveto"], refers := [.table "58"], prose := [0xfad9f800] },
  { name := "w", postScript := ["setlinewidth"], refers := [.table "56"], prose := [0x23dcbf9a] },
  { name := "W", postScript := ["clip"], refers := [.table "60"], prose := [0xfdd364e3] },
  { name := "W*", postScript := ["eoclip"], refers := [.table "60"], prose := [0x400a4077] },
  { name := "y", postScript := ["curveto"], refers := [.table "58"], prose := [0x1aca9ae8] },
  { name := "'", postScript := [], refers := [.table "107"], prose := [0x948b71f4] },
  { name := "\"", postScript := [], refers := [.table "107"], prose := [0xadf78d72] }]

/-- Table B.2-1. -/
def arithmeticOperators : List FunctionOperator := [
  { operands := ["num1", "num2"], name := "add", results := ["sum"], prose := [0x8415a3d4] },
  { operands := ["num1", "num2"], name := "sub", results := ["difference"], prose := [0xf5ac6868] },
  { operands := ["num1", "num2"], name := "mul", results := ["product"], prose := [0xa755550c] },
  { operands := ["num1", "num2"], name := "div", results := ["quotient"], prose := [0xfb1a8675] },
  { operands := ["int1", "int2"], name := "idiv", results := ["quotient"], prose := [0x8bdf1e1c] },
  { operands := ["int1", "int2"], name := "mod", results := ["remainder"], prose := [0x556058b1] },
  { operands := ["num1"], name := "neg", results := ["num2"], prose := [0x7798b7d9] },
  { operands := ["num1"], name := "abs", results := ["num2"], prose := [0x847d5ab8] },
  { operands := ["num1"], name := "ceiling", results := ["num2"], prose := [0x76bcf0fd] },
  { operands := ["num1"], name := "floor", results := ["num2"], prose := [0x23f0d99f] },
  { operands := ["num1"], name := "round", results := ["num2"], prose := [0x306cce30] },
  { operands := ["num1"], name := "truncate", results := ["num2"], prose := [0x73e6b4f8] },
  { operands := ["num"], name := "sqrt", results := ["real"], prose := [0xa921a924] },
  { operands := ["angle"], name := "sin", results := ["real"], prose := [0x5e12b857] },
  { operands := ["angle"], name := "cos", results := ["real"], prose := [0x19c9c849] },
  { operands := ["num", "den"], name := "atan", results := ["angle"], prose := [0x645798f1] },
  { operands := ["base", "exponent"], name := "exp", results := ["real"], prose := [0xe74ba406] },
  { operands := ["num"], name := "ln", results := ["real"], prose := [0xe59359e1] },
  { operands := ["num"], name := "log", results := ["real"], prose := [0x156f69b4] },
  { operands := ["num"], name := "cvi", results := ["int"], prose := [0xee32bd7d] },
  { operands := ["num"], name := "cvr", results := ["real"], prose := [0x41e45ddf] }]

/-- Table B.3-1. -/
def relationalOperators : List FunctionOperator := [
  { operands := ["any1", "any2"], name := "eq", results := ["bool"], prose := [0x1ba060f0] },
  { operands := ["any1", "any2"], name := "ne", results := ["bool"], prose := [0x95ce4552] },
  { operands := ["num1", "num2"], name := "gt", results := ["bool"], prose := [0xbf751b28] },
  { operands := ["num1", "num2"], name := "ge", results := ["bool"], prose := [0xc0cb3682] },
  { operands := ["num1", "num2"], name := "lt", results := ["bool"], prose := [0x790f4bc0] },
  { operands := ["num1", "num2"], name := "le", results := ["bool"], prose := [0x68862e8c] },
  { operands := ["bool1", "|", "int1", "bool2", "|", "int2"], name := "and", results := ["bool3", "|", "int3"], prose := [0xa46ac01c] },
  { operands := ["bool1", "|", "int1", "bool2", "|", "int2"], name := "or", results := ["bool3", "|", "int3"], prose := [0x09f0c552] },
  { operands := ["bool1", "|", "int1", "bool2", "|", "int2"], name := "xor", results := ["bool3", "|", "int3"], prose := [0xb8f2a2f8] },
  { operands := ["bool1", "|", "int1"], name := "not", results := ["bool2", "|", "int2"], prose := [0x1c895e9f] },
  { operands := ["int1", "shift"], name := "bitshift", results := ["int2"], prose := [0x294247d5] },
  { operands := [], name := "true", results := ["true"], prose := [0xdf2ed85e] },
  { operands := [], name := "false", results := ["false"], prose := [0x970ad55e] }]

/-- Table B.4-1. -/
def conditionalOperators : List FunctionOperator := [
  { operands := ["bool", "{", "expr", "}"], name := "if", results := [], prose := [0xea2bcd76] },
  { operands := ["bool", "{", "expr1", "}", "{", "expr2", "}"], name := "ifelse", results := [], prose := [0xa4f84c93] }]

/-- Table B.5-1. -/
def stackOperators : List FunctionOperator := [
  { operands := ["any"], name := "pop", results := [], prose := [0xbf713183] },
  { operands := ["any1", "any2"], name := "exch", results := ["any2", "any1"], prose := [0xb7e75648] },
  { operands := ["any"], name := "dup", results := ["any", "any"], prose := [0x43c762aa] },
  { operands := ["any1", "…", "anyn", "n"], name := "copy", results := ["any1", "…", "anyn", "any1", "…", "anyn"], prose := [0xb8b19535] },
  { operands := ["anyn", "…", "any0", "n"], name := "index", results := ["anyn", "…", "any0", "anyn"], prose := [0xcfbb84c8] },
  { operands := ["anyn-1", "…", "any0", "n", "j"],
    name := "roll",
    results := ["any(j-1", ")", "mod", "n", "…", "any0", "anyn", "…", "anyj", "mod", "n"],
    prose := [0x2a8dec40] }]

end Pdf.Gen
