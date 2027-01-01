import Fonts.Cff.Said
import Fonts.Cff.Test
import Fonts.Rules.All

/-!
# Fonts in a set, and what a Top DICT says of its font

The font that Adobe #5176 prints with all its bytes, sets of several fonts, synthetic ones, names and CIDs of glyphs, their widths, how they are painted, and the rules for
whoever makes such fonts.
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- The 147 bytes of the font in Appendix D of #5176, a part of Times Roman with two glyphs that have no outline. -/
def times : List UInt8 := [
  0x01, 0x00, 0x04, 0x01, 0x00, 0x01, 0x01, 0x01, 0x13, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x2b, 0x54, 0x69, 0x6d, 0x65, 0x73, 0x2d, 0x52, 0x6f, 0x6d, 0x61, 0x6e, 0x00, 0x01, 0x01, 0x01, 0x1f,
  0xf8, 0x1b, 0x00, 0xf8, 0x1c, 0x02, 0xf8, 0x1d, 0x03, 0xf8, 0x19, 0x04, 0x1c, 0x6f, 0x00, 0x0d, 0xfb, 0x3c, 0xfb, 0x6e, 0xfa, 0x7c, 0xfa, 0x16, 0x05, 0xe9, 0x11, 0xb8, 0xf1, 0x12, 0x00, 0x03,
  0x01, 0x01, 0x08, 0x13, 0x18, 0x30, 0x30, 0x31, 0x2e, 0x30, 0x30, 0x37, 0x54, 0x69, 0x6d, 0x65, 0x73, 0x20, 0x52, 0x6f, 0x6d, 0x61, 0x6e, 0x54, 0x69, 0x6d, 0x65, 0x73, 0x00, 0x00, 0x00, 0x02,
  0x01, 0x01, 0x02, 0x03, 0x0e, 0x0e, 0x7d, 0x99, 0xf9, 0x2a, 0x99, 0xfb, 0x76, 0x95, 0xf7, 0x73, 0x8b, 0x06, 0xf7, 0x9a, 0x93, 0xfc, 0x7c, 0x8c, 0x07, 0x7d, 0x99, 0xf8, 0x56, 0x95, 0xf7, 0x5e,
  0x99, 0x08, 0xfb, 0x6e, 0x8c, 0xf8, 0x73, 0x93, 0xf7, 0x10, 0x8b, 0x09, 0xa7, 0x0a, 0xdf, 0x0b, 0xf7, 0x8e, 0x14]

/-- spec 064 FR2: the font of Appendix D is what the note says of it: its name, the strings and the numbers of both DICTs, whose deltas are printed as they are in the file, the
glyphs with their names by the predefined charset and encoding, and their width, which both charstrings leave out. -/
def the_font_of_the_note : Bool :=
  let of {α : Type} (get : FontSet → Table → Read α) : Option α := (do let s ← FontSet.read (window times); get s (← s.font 0) : Read α).toOption
  let string (operator : Nat) : Option String := of fun _ t => do t.string ((← t.top.natural? operator).getD 0)
  let own (get : Dict → Array Rat) : Option (Array Rat) := of fun _ t => return get (← t.font 1).privateDict
  of (fun s _ => s.name? 0) == some (some ("ABCDEF+Times-Roman".toList.map (·.toNat))) && of (fun s _ => s.find? "ABCDEF+Times-Roman") == some (some 0) &&
  [TopDict.version, TopDict.FullName, TopDict.FamilyName, TopDict.Weight].map string == [some "001.007", some "Times Roman", some "Times", some "Roman"] &&
  of (fun _ t => return (t.top.value topDefaults TopDict.UniqueID, t.top.value topDefaults TopDict.FontBBox)) == some (#[28416], #[-168, -218, 1000, 898]) &&
  own (·.deltas PrivateDict.BlueValues) == some #[-14, 0, 662, 676, 450, 460, 683, 683] && own (·.deltas PrivateDict.OtherBlues) == some #[262, 270, -218, -217] &&
  own (·.value privateDefaults PrivateDict.StdHW) == some #[28] && own (·.value privateDefaults PrivateDict.StdVW) == some #[84] &&
  of (fun _ t => t.charset) == some #[0, 1] && of (fun _ t => return (← t.encoding)[32]!) == some 1 &&
  of (fun _ t => t.glyphNamed? "space") == some (some 1) && of (fun _ t => t.glyphNamed? "A") == some none &&
  of (fun _ t => t.width 0) == some 250 && of (fun _ t => t.width 1) == some 250 && of (fun _ t => t.painting 1) == some .filled

#guard the_font_of_the_note

/-- spec 064 FR2: each value of a DICT has the type that the note's tables give its operator (§4, Table 6): a string for an SID, a text that is true or false for a boolean, and the sums of a delta. What the font leaves out has its default (§9, §15). -/
def values_of_the_note : Bool :=
  let said : Option (List (String × List Value) × List (List (String × List Value) × List (String × List Value))) := (do let t ← (← FontSet.read (window times)).font 0; return (← t.topSaid, ← t.dictsSaid) : Read _).toOption
  let top (name : String) := (said.bind (·.1.lookup name)).getD []
  let own (name : String) := ((said.bind (·.2.head?)).bind (·.2.lookup name)).getD []
  ["version", "Notice", "FullName", "FamilyName", "Weight", "isFixedPitch", "ItalicAngle", "FontMatrix", "UniqueID", "FontBBox", "Private", "ROS", "CIDCount"].map top ==
    [[.string "001.007"], [], [.string "Times Roman"], [.string "Times"], [.string "Roman"], [.boolean false], [.number 0], [.numbers #[1 / 1000, 0, 0, 1 / 1000, 0, 0]], [.number 28416], [.numbers #[-168, -218, 1000, 898]], [.number 45, .number 102], [], []] &&
  ["BlueValues", "OtherBlues", "StdHW", "ForceBold", "BlueScale", "defaultWidthX", "nominalWidthX", "Subrs"].map own ==
    [[.numbers #[-14, 0, 662, 676, 450, 460, 683, 683]], [.numbers #[262, 270, -218, -217]], [.number 28], [.boolean false], [.number (317 / 8000)], [.number 250], [.number 0], []] &&
  (said.map fun (_, dicts) => dicts.map (·.1)) == some [[]]

#guard values_of_the_note

/-- spec 064 FR2: numbers that are none of their type are refused: more or fewer than an operator takes, a boolean of 2, and an SID that is below 0 or has a fraction. -/
def values_of_no_type : Bool :=
  let t : Table := { (default : Table) with strings := { (default : Index) with count := 0 } }
  let of (operands : List Operand) (numbers : List Rat) := (valuesOf t operands numbers).toOption
  of [.number, .number] [3, 4] == some [.number 3, .number 4] && of [.number] [3, 4] == none && of [.number] [] == none && of [] [3] == none && of [] [] == some [] &&
    of [.boolean] [1] == some [.boolean true] && of [.boolean] [0] == some [.boolean false] && of [.boolean] [2] == none && of [.boolean] [1 / 2] == none &&
    of [.sid, .sid, .number] [1, 34, 7] == some [.string "space", .string "A", .number 7] && of [.sid] [-1] == none && of [.sid] [3 / 2] == none &&
    of [.array] [] == some [.numbers #[]] && of [.array] [5, -3, 2] == some [.numbers #[5, -3, 2]] && of [.delta] [5, -3, 2] == some [.numbers #[5, 2, 4]]

#guard values_of_no_type

/-- A set of fonts by their names and their Top DICTs, each of which can use the offset of the INDEX with these charstrings. -/
def set (names : List (List UInt8)) (tops : List (Nat → List UInt8)) (charStrings : List (List UInt8) := [[14], [n 9, 14]]) (strings : List (List UInt8) := []) : List UInt8 :=
  let before (at_ : Nat) := [1, 0, 4, 1] ++ index names ++ index (tops.map (· at_)) ++ index strings ++ index []
  before (before 0).length ++ index charStrings

/-- What only leads to the charstrings. -/
def plain (at_ : Nat) : List UInt8 := number at_ ++ [17]

/-- spec 064 FR2: each font of a set has a name and a Top DICT of its own (§7, §8). One whose name begins with a 0 was taken out, and is found no more. -/
theorem fonts_of_a_set :
    let s := FontSet.read (window (set [[0x41], [0, 0x42], [0x43]] [plain, plain, plain]))
    (do let s ← s; [0, 1, 2].mapM s.name? : Read _).toOption = some [some [0x41], none, some [0x43]] ∧
    (do let s ← s; ["C", "B", "D"].mapM s.find? : Read _).toOption = some [some 2, none, none] ∧
    (do return (← (← s).font 2).charStrings.count : Read _).toOption = some 2 ∧
    fault (FontSet.read (window (set [[0x41]] [plain, plain]))) = some (.broken "fonts without a name and a Top DICT for each") ∧
    fault (FontSet.read (window (set [] []))) = some (.broken "fonts without a name and a Top DICT for each") := by
  decide +kernel

/-- spec 064 FR2: a synthetic font (§17) has the glyphs of its base and a matrix of its own, here one that slants. Its base has to be a font that is neither synthetic nor has CIDs. -/
theorem synthetic_fonts :
    let slanted (base : Int) : Nat → List UInt8 := fun _ => [n base, 12, 20, n 1, n 0, n 2, n 1, n 0, n 0, 12, 7]
    let cid (at_ : Nat) : List UInt8 := [n 0, n 0, n 0, 12, 30] ++ plain at_
    let font (second : Nat → List UInt8) (k : Nat) : Read Table := do (← FontSet.read (window (set [[0x41], [0x42]] [plain, second]))).font k
    (do let t ← font (slanted 0) 1; return (t.top.get? TopDict.FontMatrix, t.charStrings.count) : Read _).toOption = some (some #[1, 0, 2, 1, 0, 0], 2) ∧
    (do return (← font (slanted 0) 0).top.get? TopDict.FontMatrix : Read _).toOption = some none ∧
    fault (font (slanted 1) 1) = some (.broken "a synthetic font whose base is synthetic or has CIDs") ∧
    fault (do (← FontSet.read (window (set [[0x41], [0x42]] [cid, slanted 0]))).font 1) = some (.broken "a synthetic font whose base is synthetic or has CIDs") := by
  decide +kernel

/-- spec 064 FR2: what a key means that is not there (§4, Tables 9, 10 and 23), and one that has no default. -/
theorem defaults_of_dicts :
    let none' : Dict := []
    let shift (numbers : Array Rat) : Dict := [(PrivateDict.BlueShift, numbers)]
    none'.value topDefaults TopDict.FontMatrix = #[1 / 1000, 0, 0, 1 / 1000, 0, 0] ∧
    (none'.number? topDefaults TopDict.CIDCount).toOption = some (some 8720) ∧
    (none'.number? topDefaults TopDict.UniqueID).toOption = some none ∧
    (none'.number? privateDefaults PrivateDict.BlueScale).toOption = some (some (39625 / 1000000)) ∧
    ((shift #[3]).number? privateDefaults PrivateDict.BlueShift).toOption = some (some 3) ∧
    fault ((shift #[3, 4]).number? privateDefaults PrivateDict.BlueShift) = some (.broken "an operator of a DICT without one number") := by
  decide +kernel

/-- spec 064 FR2: a width is what the charstring says beside `nominalWidthX`, or `defaultWidthX` where it says none (§15). -/
theorem widths_of_glyphs :
    let widths (privateDict : List UInt8) : Option (List Rat) := (do
      let f ← Font.ofFile (cff [[14], [n 9, 14], [n 9, n 1, n 2, 21, 14]] [] privateDict)
      let some t ← f.cff? | throw "no CFF"
      [0, 1, 2].mapM (t.width ·) : Read _).toOption
    widths [] = some [0, 9, 9] ∧ widths [n 50, 20, n 100, 21] = some [50, 109, 109] := by
  decide +kernel

/-- spec 064 FR2: a glyph is filled, or has a line along its outline ([PLRM] 5.2.1), which a Font DICT can say for its own glyphs. Such a glyph has no path to fill. -/
theorem paintings :
    let painting (top : List UInt8) : Option Table.Painting := (do
      let f ← Font.ofFile (cff [[14], triangle] top)
      (← f.outlines).painting 1 : Read _).toOption
    painting [] = some .filled ∧ painting [n 0, 12, 5] = some .filled ∧ painting [n 2, 12, 5, n 7, 12, 8] = some (.stroked 7) ∧ painting [n 2, 12, 5] = some (.stroked 0) ∧
    painting [n 1, 12, 5] = none ∧
    (points (cff [[14], triangle] [n 2, 12, 5])).isSome ∧
    fault (do (← Font.ofFile (cff [[14], triangle] [n 2, 12, 5])).path #[] 1 10) =
      some (.unsupported "a path to fill for a glyph that is stroked (Adobe #5176, Table 9, PaintType)") := by
  decide +kernel

/-- spec 064 FR2: a glyph of a CIDFont has a CID and no name, one of another font a name and no CID (§18). -/
def names_and_cids : Bool :=
  let table (isCid : Bool) : Table := {
    (default : Table) with
    top := if isCid then [(TopDict.ROS, #[0, 0, 0]), (TopDict.charset, #[4])] else [(TopDict.charset, #[4])]
    bytes := window ([0, 0, 0, 0, 0] ++ words [34, 700])
    charStrings := { (default : Index) with count := 3 } }
  ((table true).glyphOfCid? 700).toOption == some (some 2) && ((table true).glyphNamed? "A").toOption == some none &&
    ((table false).glyphNamed? "A").toOption == some (some 1) && ((table false).glyphOfCid? 700).toOption == some none &&
    -- the strings 0 and 1 are those of every font
    { table true with top := [(TopDict.ROS, #[1, 34, 7])] }.collection?.toOption == some (some ("space", "A", 7)) && (table false).collection?.toOption == some none &&
    fault { table true with top := [(TopDict.ROS, #[1, 34])] }.collection? == some (.broken "an ROS without three numbers")

#guard names_and_cids

/-! ## Hints -/

/-- What a charstring does before its path. -/
def hints (charString : List UInt8) : Option (List Step) := (do
  let f ← Font.ofFile (cff [[14], charString ++ [n 0, 22, 14]])
  let some t ← f.cff? | throw "no CFF"
  return ((← glyphSteps t 1 1000).parts[0]?.getD #[]).toList.takeWhile fun s => !(s matches .moveTo ..) : Read _).toOption

/-- The stems of one direction in a list of steps, as edges and pairs. -/
def stemsIn (isHorizontal : Bool) (steps : Option (List Step)) : Option (List StemHint) := steps.map fun s => stemsOf s.toArray isHorizontal

/-- spec 064 FR2: the examples that Adobe #5177 has of its hints: two edges without a stem (§4.3, Figure 4), stems over each other (Figure 5), the same with a vertical one
whose operator is left out, and a mask that takes the first and the third (Figure 6). -/
def examples_of_stems : Bool :=
  stemsIn true (hints [28, 0, 121, n (-21), 28, 1, 144, n (-20), 1]) == some [.edge 100 false, .edge 500 true] &&
  stemsIn true (hints [28, 1, 24, n 100, n (-70), n 40, 1]) == some [.stem 280 380, .stem 310 350] &&
  hints [28, 1, 24, n 100, n (-70), n 40, 18, 28, 1, 144, n 50, 19, 0xA0] ==
    some [.hstem 280 380, .hstem 310 350, .vstem 400 450, .hintmask #[true, false, true]]

#guard examples_of_stems

/-- spec 064 FR2: the counters of Adobe #5177, §2.1 with Figure 1: eight horizontal and five vertical stems, and two masks of two bytes each, the first of which counts more. -/
def examples_of_counters : Bool :=
  let stems (count : Nat) : List UInt8 := (List.replicate count [n 1, n 1]).flatten
  let taken (names : List String) : Array Bool := #["H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8", "V1", "V2", "V3", "V4", "V5"].map names.contains
  (hints (stems 8 ++ [18] ++ stems 5 ++ [23, 20, 0xB5, 0xE8, 20, 0x4A, 0x00])).map (·.drop 13) ==
    some [.cntrmask (taken ["H1", "H3", "H4", "H6", "H8", "V1", "V2", "V3", "V5"]), .cntrmask (taken ["H2", "H5", "H7"])]

#guard examples_of_counters

/-! ## Rules -/

/-- spec 064 FR2: the matrices that PostScript's manual has for a move, for a scale and for a turn ([PLRM] 4.3.3): these by a quarter and by an angle whose sine is 3/5. Which of two
comes first matters: a move by 10 and then twice the size is a move by 20. -/
theorem common_matrices :
    let move (x y : Rat) : FontMatrix := ⟨1, 0, 0, 1, x, y⟩
    let scale (x y : Rat) : FontMatrix := ⟨x, 0, 0, y, 0, 0⟩
    let turn (cosine sine : Rat) : FontMatrix := ⟨cosine, sine, -sine, cosine, 0, 0⟩
    (move 3 4).apply 10 20 = (13, 24) ∧ (scale 2 3).apply 10 20 = (20, 60) ∧
    (turn 0 1).apply 10 20 = (-20, 10) ∧ (turn (4 / 5) (3 / 5)).apply 10 20 = (-4, 22) ∧
    ((scale 2 2).after (move 10 0)).apply 1 1 = (22, 2) ∧ ((move 10 0).after (scale 2 2)).apply 1 1 = (12, 2) := by
  decide +kernel

/-- spec 064 FR2: a FontBBox is the box around all glyphs, four zeros say nothing ([PLRM] 5.2.1), and a font whose glyph goes beyond its box breaks a rule, also where only the
middle of a curve does. -/
def boxes_of_fonts : Bool :=
  let box (numbers : List UInt8) := (do
    let f ← Font.ofFile (cff [[14], triangle] (numbers ++ [5]))
    let some t ← f.cff? | throw "no CFF"
    t.box? : Read _)
  -- up to (0, 9), with both control points at 20
  let bent : List UInt8 := [n 0, 22, n 0, n 20, n 9, n 0, n 0, n (-20), 8, 14]
  let of (charString numbers : List UInt8) := breaks (cff [[14], charString] (numbers ++ [5]))
  (box [n 0, n 0, n 9, n 9]).toOption == some (some (0, 0, 9, 9)) && (box [n 0, n 0, n 0, n 0]).toOption == some none &&
    fault (box [n 0, n 0, n 9]) == some (.broken "a FontBBox without four numbers") &&
    of triangle [n 0, n 0, n 9, n 9] == some [] && of triangle [n 0, n 0, n 9, n 8] == some ["plrm#5.2.1:35"] &&
    of bent [n 0, n 0, n 9, n 15] == some [] && of bent [n 0, n 0, n 9, n 14] == some ["plrm#5.2.1:35"]
where
  /-- Which rules of Adobe's notes a font breaks. -/
  breaks (data : ByteArray) : Option (List String) :=
    (Font.ofFile data).toOption.map fun f => (Rules.ofCff.filter fun r => r.verdict f = .broken).map (·.source)

#guard boxes_of_fonts

/-- Which rules of Adobe's notes a font breaks. -/
def breaks (data : ByteArray) : Option (List String) :=
  (Font.ofFile data).toOption.map fun f => (Rules.ofCff.filter fun r => r.verdict f = .broken).map (·.source)

/-- A font with this charstring, and with what else can be said. -/
def withGlyph (charString : List UInt8) (top privateDict : List UInt8 := []) (charset? : Option (List Int) := none) : Option (List String) :=
  breaks (cff [[14], charString] top privateDict (charset? := charset?))

/-- One that is 5 units deep and 60 long. -/
def longFlex : List UInt8 := [n 0, 22, n 10, n 0, n 10, n 5, n 10, n 0, n 10, n 0, n 10, n (-5), n 10, n 0, n 50, 12, 35, 14]

/-- spec 064 FR2: each rule for the makers of a font finds one that breaks it, and leaves the others alone. -/
def rules_for_makers : Bool :=
  withGlyph triangle == some [] &&
  -- an SID beyond 64999, and a glyph that is there twice
  withGlyph triangle (charset? := some [-1]) == some ["5176#10:10"] &&
  breaks (cff [[14], [14], [14]] (charset? := some [5, 5])) == some ["5176#11:3"] &&
  -- `OtherBlues` before `BlueValues`
  withGlyph triangle [] [n 1, n 2, 7, n 1, n 2, 6] == some ["5176#15:27"] && withGlyph triangle [] [n 1, n 2, 6, n 1, n 2, 7] == some [] &&
  -- a stem with a negative width, one after a higher one, and two over each other
  withGlyph ([n 5, n (-7), 1] ++ triangle) == some ["5177#2.1:9"] && withGlyph ([n 5, n (-20), 1] ++ triangle) == some [] &&
  withGlyph ([n 50, n 5, n (-40), n 5, 1] ++ triangle) == some ["5177#4.3:5"] &&
  withGlyph ([n 5, n 10, n (-3), n 10, 1] ++ triangle) == some ["5177#4.3:18"] &&
  -- `vstemhm` before `vstem`, and `hstem` with a mask
  withGlyph ([n 5, n 6, 23, n 5, n 60, 3] ++ triangle) == some ["5177#3.1:13", "5177#4.3:18"] &&
  withGlyph ([n 5, n 6, 1, 19, 0x80] ++ triangle) == some ["5177#4.3:37"] && withGlyph ([n 5, n 6, 18, 19, 0x80] ++ triangle) == some [] &&
  -- a bit for a stem that is not there
  withGlyph ([n 5, n 6, 18, 19, 0xC0] ++ triangle) == some ["5177#4.3:50"] &&
  -- a flex that is deeper than it is long
  withGlyph [n 0, 22, n 1, n 0, n 1, n 50, n 1, n 0, n 1, n 0, n 1, n (-50), n 1, n 0, n 50, 12, 35, 14] == some ["5177#2.2:9"] &&
  withGlyph longFlex == some []

#guard rules_for_makers

/-- spec 064 FR2: names of fonts are in order and of letters that every program can read, and the first operator says which kind of font it is. -/
def rules_for_names : Bool :=
  let of (table : List UInt8) := breaks (fontFile (Tag.of "OTTO").code [("CFF ", table), ("head", headTable 1000 100), ("maxp", words [0, 0x5000, 2])])
  let late (at_ : Nat) : List UInt8 := plain at_ ++ [n 0, 12, 20]
  of (set [[0x42], [0x41]] [plain, plain]) == some ["5176#7:2"] && of (set [[0x41], [0x41, 0x42]] [plain, plain]) == some [] &&
  of (set [[0x41, 0x42], [0x41]] [plain, plain]) == some ["5176#7:2"] &&
  of (set [[0x41, 0x20]] [plain]) == some ["5176#7:6", "5176#7:7", "5176#15:28"] && of (set [[0x41, 0xE9]] [plain]) == some ["5176#7:7", "5176#15:28"] &&
  of (set [[0x41], [0x42]] [plain, late]) == some ["5176#17:9"] &&
  of (set [[0x41]] [plain] (strings := [[0x61], [0x62], [0x61]])) == some ["5176#10:2", "5176#15:28"]

#guard rules_for_names

end Fonts.Cff.Test
