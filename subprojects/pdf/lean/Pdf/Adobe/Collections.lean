import Pdf.Adobe.Gen.Cns1
import Pdf.Adobe.Gen.Gb1
import Pdf.Adobe.Gen.Japan1
import Pdf.Adobe.Gen.Korea1
import Pdf.Adobe.Gen.Kr

/-!
# The characters of Chinese, Japanese and Korean (ISO 32000-2, 9.7.5.2 and 9.10.2)

A font with very many glyphs knows its characters by their numbers in a collection of Adobe. Two tables go with these: the predefined CMaps,
which say what number a code of some encoding has (table 116), and the characters of each collection in Unicode. A file names them and has
none of them itself, so a reader has to (0xb6335dfe), for each of the four with the supplement that is named there or a later one. They are
data of Adobe, and read only when a font asks for them.
-/

namespace Pdf.Adobe

/-- The collections (9.10.2, 0x358545c8; table 116). Korea1 is for old files, and KR is there in its place. -/
def collections : List CharacterSet := [Gen.gb1, Gen.cns1, Gen.japan1, Gen.korea1, Gen.kr]

/-- The map that a name means (table 116), but for `Identity-H` and `Identity-V`, which are no list of codes (`CMap.read`).

Each gives the numbers of a collection for codes of an encoding, and one whose name ends with `V` is that for lines from top to bottom:
- of GB 2312, as EUC and as Mac OS has it (0xeb4d4ec7, 0x50df4d02, 0x9610c21f, 0xd8c838c0), of GBK, and with Latin letters that are as wide
  as they are (0x9623ad94, 0x93bbf2c4, 0xb1907fb5, 0xa609770f), and of GB 18030 (0x0a343368, 0x2080a800);
- of Big Five as Mac OS has it (0xa76a1d77, 0x79498424), with the characters of Hong Kong (0x120a082b, 0xd9f23f88) and with those of ETen
  (0xe4e34c0c, 0xd2d49b9a, 0xf13174cc, 0x7879b93f), and of CNS 11643 (0xb8ccc0df, 0xe91d88aa);
- of JIS X 0208 as shifted codes of Mac OS and Windows (0x998b3c8c, 0xe10f356a, 0xf1f1245e, 0x3cc53a6f, 0x12ca9d50, 0xd1f49fe9), of Fujitsu
  and NEC (0x65fd0136, 0x692df8ad, 0x6932b3b1, 0x222e305f), as EUC (0x690f9d46, 0x532fbf5c) and by two codes of seven bits (0x1514e17a,
  0x48b9b3fd);
- of KS X 1001 as EUC (0x88977568, 0x79eea234, 0x303cd7ed) and with all syllables of Windows (0x3f5d3d3e, 0xfd0819ac, 0xaf92edb3,
  0x4f929499);
- of Unicode, by units of two bytes and by UTF-16, for each of the four (0xcdd92b72, 0xd4972521, 0x4db4e021, 0x7080191d; 0x3f848fa4,
  0xd044e30e, 0xfb69457d, 0x52fa1ced; 0xe8af3338, 0xdc911c11, 0x150274a2, 0xf8d2c577, 0x1357e04c, 0x385b2517; 0x4cff3fda, 0x6a2b663f,
  0x35de4456, 0x177e9c80). -/
def predefined? (name : String) : Option CMap := do
  let own ← collections.find? (·.maps.any (·.name == name))
  PredefinedMap.find? own.maps name

/-- What the characters of a collection are in Unicode. -/
structure Characters where
  ordering : String
  table : CodeTable
  /-- Those that are several code points there, such as a Chinese character with a sign that says which of its forms is meant. -/
  several : Array String

/-- Texts with a 0 behind each. -/
def textsOf (numbers : List Nat) : Array String :=
  (numbers.foldl (init := (([] : List Char), (#[] : Array String))) fun (own, done) n =>
    if n = 0 then ([], done.push (String.ofList own.reverse)) else (Char.ofNat n :: own, done)).2

def Characters.of (collection : CharacterSet) : Characters :=
  { ordering := collection.ordering, table := .read collection.characters, several := textsOf (CodeTable.numbers collection.several) }

/-- The text of a character, as the list of its collection has it. -/
def Characters.textOf? (characters : Characters) (character : Nat) : Option String :=
  (characters.table.find? character).bind fun n =>
    if n < 0x110000 then some (String.singleton (Char.ofNat n)) else characters.several[n - 0x110000]?

/-- The lists of all collections, each read when somebody asks for it. -/
def lists : List (String × Thunk Characters) := collections.map fun one => (one.ordering, Thunk.mk fun _ => Characters.of one)

/-- The text of a character by its number in a collection, which is known by its registry and its ordering (9.10.2: 0x9179d072, 0x45beffb8,
0x7653661e, 0x4ec42974, 0x454f1862): the list whose name has both, as in `Adobe-Japan1-UCS2`. -/
def textOfCollection? (registry ordering : String) (character : Nat) : Option String :=
  if registry != "Adobe" then none else (lists.lookup ordering).bind fun list => list.get.textOf? character

end Pdf.Adobe
