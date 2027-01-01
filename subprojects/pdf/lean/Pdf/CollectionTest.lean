import Pdf.Adobe.Collections

/-!
# The predefined CMaps and the characters of their collections (ISO 32000-2, 9.7.5.2 and 9.10.2)

What each map has to say is known from two encodings of one character: by the code of each in its standard, both have to give the same number of
the collection. And Adobe's lists say which character of Unicode that is.
-/

namespace Pdf.CollectionTest

open Adobe

/-- spec 070 FR10: these are all names of table 116, whose two others are no lists, and each is found with the one that it goes on from. -/
def every_predefined_map_is_there : Bool :=
  let all := collections.flatMap fun one => one.maps.map (·.name)
  all ++ ["Identity-H", "Identity-V"] == Gen.predefinedCmaps.map (·.name)
    && (all.all fun name => (predefined? name).any fun map => !map.codespace.isEmpty && !map.tables.isEmpty && map.isVertical == name.endsWith "V")
    && (predefined? "Identity-H").isNone && (predefined? "GB-EUC").isNone

#guard every_predefined_map_is_there

/-- spec 070 FR10: one character has one number in its collection, by whichever encoding a string gives it. `あ` is 82A0 as a shifted code of
JIS X 0208, 2422 as its two bytes of seven bits, A4A2 in EUC and 3042 in Unicode (row 4, place 2); `中` is D6D0 in GB 2312 and GBK, A4A4 in Big
Five; `가` is B0A1 in KS X 1001. And each number is that character in Adobe's list. -/
def encodings_agree : Bool :=
  let number (name : String) (code : List UInt8) : Option Nat := (predefined? name).bind fun map =>
    let (own, isKnown) := map.next (code ++ [0x20])
    if own == code && isKnown then some (map.character code isKnown) else none
  let same (ordering character : String) (all : List (String × List UInt8)) : Bool :=
    match all.map fun (name, code) => number name code with
    | some first :: rest => rest.all (· == some first) && textOfCollection? "Adobe" ordering first == some character
    | _ => false
  let unicode (name : String) (high low : UInt8) : List (String × List UInt8) := [(s!"{name}-UCS2-H", [high, low]), (s!"{name}-UTF16-H", [high, low])]
  same "Japan1" "あ" ([("90ms-RKSJ-H", [0x82, 0xA0]), ("83pv-RKSJ-H", [0x82, 0xA0]), ("90pv-RKSJ-H", [0x82, 0xA0]), ("Add-RKSJ-H", [0x82, 0xA0]),
      ("Ext-RKSJ-V", [0x82, 0xA0]), ("H", [0x24, 0x22]), ("V", [0x24, 0x22]), ("EUC-H", [0xA4, 0xA2])] ++ unicode "UniJIS" 0x30 0x42)
    && same "GB1" "中" ([("GB-EUC-H", [0xD6, 0xD0]), ("GBpc-EUC-V", [0xD6, 0xD0]), ("GBK-EUC-H", [0xD6, 0xD0]), ("GBKp-EUC-H", [0xD6, 0xD0]),
      ("GBK2K-V", [0xD6, 0xD0])] ++ unicode "UniGB" 0x4E 0x2D)
    && same "CNS1" "中" ([("B5pc-H", [0xA4, 0xA4]), ("HKscs-B5-H", [0xA4, 0xA4]), ("ETen-B5-V", [0xA4, 0xA4]), ("ETenms-B5-V", [0xA4, 0xA4])]
      ++ unicode "UniCNS" 0x4E 0x2D)
    && same "Korea1" "가" ([("KSC-EUC-H", [0xB0, 0xA1]), ("KSCms-UHC-V", [0xB0, 0xA1]), ("KSCms-UHC-HW-H", [0xB0, 0xA1]), ("KSCpc-EUC-H", [0xB0, 0xA1])]
      ++ unicode "UniKS" 0xAC 0x00)

#guard encodings_agree

/-- spec 070 FR10: what the names say: a Latin letter is half as wide as a Chinese character in `HW`, and as wide as it is in the others, which is another number;
`V` has other signs for lines from top to bottom, such as the comma; a map for UTF-16 has codes of four bytes, and one for GB 18030 as well; and a code for which
there is nothing has the number of a space for control characters, or 0. -/
def names_of_maps_say_what_they_are : Bool :=
  let number (name : String) (code : List UInt8) : Option Nat := (predefined? name).map fun map => map.character code (map.next code).2
  number "KSCms-UHC-H" [0x41] != number "KSCms-UHC-HW-H" [0x41] && number "90ms-RKSJ-H" [0x41] != number "90msp-RKSJ-H" [0x41]
    && number "90msp-RKSJ-H" [0x41] == some 34 && number "UniJIS-UTF16-H" [0, 0x41] == some 34 && number "UniJIS-UCS2-HW-H" [0, 0x41] == number "90ms-RKSJ-H" [0x41]
    && number "H" [0x21, 0x22] != number "V" [0x21, 0x22] && number "H" [0x24, 0x22] == number "V" [0x24, 0x22]
    && ((predefined? "UniJIS-UTF16-H").map (·.next [0xD8, 0x40, 0xDC, 0x0B])) == some ([0xD8, 0x40, 0xDC, 0x0B], true)
    && ((predefined? "GBK2K-H").map (·.next [0x81, 0x39, 0xEF, 0x31])) == some ([0x81, 0x39, 0xEF, 0x31], true)
    && number "90ms-RKSJ-H" [0x0A] == some 231 && number "90msp-RKSJ-H" [0x0A] == some 1 && number "H" [0x7E, 0x7E] == some 0

#guard names_of_maps_say_what_they_are

/-- spec 070 FR10: a number that means several code points, one that means none, one beyond the end of the list, and a collection that nobody has. -/
def characters_can_be_several : Bool :=
  textOfCollection? "Adobe" "Korea1" 8209 == some "((" && textOfCollection? "Adobe" "Japan1" 0 == none
    && textOfCollection? "Adobe" "Japan1" 23060 == none && (textOfCollection? "Adobe" "Japan1" 7651).map String.length == some 2
    && textOfCollection? "Adobe" "Japan3" 34 == none && textOfCollection? "Mine" "Japan1" 34 == none && textOfCollection? "Adobe" "KR" 0xDD == some "가"

#guard characters_can_be_several

end Pdf.CollectionTest
