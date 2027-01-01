import Pdf.DocumentTest
import Pdf.Interchange.Production
import Pdf.Interchange.Tables
import Pdf.Interchange.Text
import Pdf.Interchange.WebCapture

/-!
# What the second reading of clause 14 found (ISO 32000-2)
-/

namespace Pdf.StructureTest

open DocumentTest PageTest Structure

/-- A document whose elements are the objects from 11 on, each with its type, the one that it is in, and its kids. -/
def tree? (elements : List (String × Nat × List Nat × Dictionary)) : Option Tree := do
  let file ← file? [("StructTreeRoot", .reference 10 0), ("MarkInfo", .dictionary [("Marked", .boolean true)])] []
    (.dictionary [("Type", name "StructTreeRoot"), ("K", .reference 11 0)] :: elements.map fun (type, above, kids, more) =>
      .dictionary ([("Type", name "StructElem"), ("S", name type), ("P", .reference above 0), ("K", .array (kids.map (.reference · 0)))] ++ more))
  (← file.structure?.toOption)

/-- spec 070 FR25: in one document all headings are of one kind, wherever in it they are, and one in another document counts for that one (14.8.4.3). -/
def headings_are_of_one_kind : Bool :=
  let wrong (elements : List (String × Nat × List Nat)) : Option (List (String × List String)) :=
    (tree? (elements.map fun (type, above, kids) => (type, above, kids, []))).map fun tree => tree.problems.map fun (element, why) => (element.type, why)
  wrong [("Document", 10, [12, 13]), ("Sect", 11, [14]), ("Sect", 11, [15]), ("H", 12, []), ("H1", 13, [])] == some [("Document", ["H"])]
    && wrong [("Document", 10, [12, 13]), ("Sect", 11, [14]), ("Sect", 11, [15]), ("H", 12, []), ("H", 13, [])] == some []
    && wrong [("Document", 10, [12, 13]), ("Sect", 11, [14]), ("Document", 11, [15]), ("H", 12, []), ("H2", 13, [])] == some []
    -- The older namespace has no `DocumentFragment` (annex M).
    && wrong [("Document", 10, [12]), ("DocumentFragment", 11, [13, 14]), ("Sect", 12, [15]), ("Sect", 12, [16]), ("H", 13, []), ("H2", 14, [])]
      == some [("DocumentFragment", ["DocumentFragment", "H"])]

#guard headings_are_of_one_kind

/-- spec 070 FR25: the edges of a border by their styles (table 378): `null` is none, and one without a style, or a hidden one, has no thickness. -/
def borders_by_their_edges : Bool :=
  let layout (more : Dictionary) : Option (List String × List Rat) := do
    let tree ← tree? [("P", 10, [], [("A", .dictionary (("O", name "Layout") :: more))])]
    let own := tree.layout [] [] (← tree.elements.head?)
    let edges {α : Type} (all : Edges α) : List α := [all.before, all.after, all.start, all.stop]
    return (edges own.borderStyle, edges own.borderWidth)
  let thick := ("BorderThickness", Object.integer 3)
  layout [("BorderStyle", .array [name "Solid", .null, name "None", name "Hidden"]), thick] == some (["Solid", "None", "None", "Hidden"], [3, 0, 0, 0])
    && layout [("BorderStyle", name "Solid"), ("BorderThickness", .array [.integer 1, .null, .integer 2, .integer 0])]
      == some (["Solid", "Solid", "Solid", "Solid"], [1, 0, 2, 0])
    && layout [thick] == some (["None", "None", "None", "None"], [0, 0, 0, 0]) && (borderBands "None" true).isEmpty

#guard borders_by_their_edges

/-- spec 070 FR25: a trap network has the inks of its process by themselves, and those that are named beside them (table 404). -/
def traps_have_the_inks_of_their_process : Bool :=
  let inks (process : String) (names : List String) : Option (List String) :=
    (file? [] []).bind fun file => (Production.TrapNetwork.read? file.place ⟨none, "TrapNet", [], ⟨0, 0, 1, 1⟩⟩
      ([("PCM", name process)] ++ if names.isEmpty then [] else [("SeparationColorNames", .array (names.map name))])).map (·.inks)
  let process := ["Cyan", "Magenta", "Yellow", "Black"]
  inks "DeviceCMYK" ["PANTONE"] == some (process ++ ["PANTONE"]) && inks "DeviceCMYK" [] == some process
    && inks "DeviceCMYK" ["Black", "Gold"] == some (process ++ ["Gold"]) && inks "DeviceN" ["Gold"] == some ["Gold"]

#guard traps_have_the_inks_of_their_process

/-- spec 070 FR25: a list is numbered with the letters of its language (table 382), also where its tag says more, and the small ones are by the rules of that
language. -/
def lists_have_the_letters_of_their_language : Bool :=
  let labels (numbering language : String) (at' : List Nat) : List String := at'.map fun i => (listLabel numbering language i).2
  labels "UpperAlpha" "en" [0, 25, 26] == ["A", "Z", "AA"] && labels "LowerAlpha" "" [0, 1] == ["a", "b"]
    && labels "UpperAlpha" "sv-SE" [25, 26, 28, 29] == ["Z", "Å", "Ö", "AA"] && labels "UpperAlpha" "RU" [1, 6] == ["Б", "Ё"]
    && labels "LowerAlpha" "tr-TR" [3, 9, 10] == ["ç", "ı", "i"] && labels "UpperAlpha" "sr" [1] == ["Б"]
    && labels "UpperAlpha" "sr-Latn-RS" [3] == ["Č"] && labels "LowerAlpha" "el" [0, 23, 24] == ["α", "ω", "αα"] && labels "UpperAlpha" "xx" [2] == ["C"]
    && labels "Decimal" "ru" [1] == ["2"] && (listLabel "UpperAlpha" "ru" 0).1

#guard lists_have_the_letters_of_their_language

/-- spec 070 FR25: the language of an element is the one that is said nearest (14.9.2.3), and what is no language is unknown. -/
def languages_go_down_the_tree : Bool :=
  let of (outer inner : Dictionary) : Option String := do
    let tree ← tree? [("Sect", 10, [12], outer), ("L", 11, [], inner)]
    let (list, above) ← tree.all[1]?
    return tree.languageAt "en" above list
  let lang (tag : String) : Dictionary := [("Lang", DocumentTest.text tag)]
  of [] [] == some "en" && of (lang "ru") [] == some "ru" && of (lang "ru") (lang "el") == some "el" && of (lang "ru") (lang "") == some ""

#guard languages_go_down_the_tree

end Pdf.StructureTest
