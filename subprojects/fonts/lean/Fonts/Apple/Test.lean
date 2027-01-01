import Fonts.FileTest
import Fonts.Layout.HarfBuzz
import Fonts.Layout.Shape

/-!
# Apple's tables, with the examples of the manual

The manual has two tables `morx`, one `mort`, one `kern`, one `trak`, one `feat` and two `ltag` with their numbers. Each is here, and what the text says it does. Where two of its numbers don't fit together the ones are used that do what the text says (`docs/spec-issues/`).
-/

namespace Fonts.Apple.Test

open Fonts.FileTest Layout

/-- Numbers of 32 bits, and of 8, as bytes. -/
def longs (numbers : List Nat) : List UInt8 := numbers.flatMap long
def bytes (numbers : List Nat) : List UInt8 := numbers.map .ofNat

/-- A chain of `morx` with one subtable: its features, and the bits of the subtable. -/
def morx (features : List (Nat × Nat × Nat × Nat)) (standard coverage : Nat) (body : List UInt8) : List UInt8 :=
  let subtable := longs [12 + body.length, coverage, 1] ++ body
  words [2, 0] ++ longs [1, standard, 16 + 12 * features.length + subtable.length, features.length, 1] ++
    features.flatMap (fun (type, setting, enable, disable) => words [type, setting] ++ longs [enable, disable]) ++ subtable

/-- The glyphs behind the subtables of a table, with none but the given settings. -/
def shaped (table : List UInt8) (isExtended : Bool) (glyphs : List Nat) (asked : List Setting := []) (d : Direction := .leftToRight) (how : MorphManner := {}) : Option (List Nat) :=
  (do
    let tools : Tools := { count := 2000, change := fun x glyph => { x with glyph }, join := id, merge := fun items _ _ => items, how }
    let items := (glyphs.map fun glyph => ({ glyph } : Item)).toArray
    return (← metamorphosed (← chains (.ofFile ⟨table.toArray⟩) isExtended) isExtended d asked #[] tools 100000 items).toList.map (·.glyph) : Read (List Nat)).toOption

/-! ## `morx`: a contextual substitution, and ligatures of three letters -/

/-- A state table like the first example (`apple/morx#16`), with fewer glyphs: glyph 2 behind glyph 1 becomes glyph 9. -/
def contextual : List UInt8 :=
  -- six classes: glyphs 1 and 2 have the classes 4 and 5
  longs [6, 20, 32, 68, 92] ++ words [8, 1, 2, 4, 5, 0] ++
  -- the states: the start of a text, that of a line, and behind the first glyph
  words [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2] ++
  -- the entries: nothing; go on to state 2; and the current glyph by the first table
  words [0, 0, 0xFFFF, 0xFFFF, 2, 0, 0xFFFF, 0xFFFF, 0, 0, 0xFFFF, 0] ++ longs [4] ++ words [6, 4, 1, 4, 0, 0, 2, 9]

/-- spec 064 FR6: a contextual substitution (`apple/morx#9`). A glyph becomes another one behind a certain one, and else stays. -/
theorem a_glyph_behind_another_one :
    shaped (morx [] 1 1 contextual) true [1, 2, 2, 1, 2] = some [1, 9, 2, 1, 9] ∧ shaped (morx [] 1 1 contextual) true [2, 1] = some [2, 1] ∧
    -- against the order of the line, and in a line from the right the last glyph of the text is the first one
    shaped (morx [] 1 0x40000001 contextual) true [2, 1, 2] = some [9, 1, 2] ∧ shaped (morx [] 1 1 contextual) true [2, 1, 2] (d := .rightToLeft) = some [9, 1, 2] ∧
    -- in the order of the text, whatever that of the line is
    shaped (morx [] 1 0x10000001 contextual) true [2, 1, 2] (d := .rightToLeft) = some [2, 1, 9] ∧ shaped (morx [] 1 0x50000001 contextual) true [2, 1, 2] = some [9, 1, 2] ∧
    -- for vertical lines only, and for all
    shaped (morx [] 1 0x80000001 contextual) true [1, 2] = some [1, 2] ∧ shaped (morx [] 1 0x80000001 contextual) true [1, 2] (d := .topToBottom) = some [1, 9] ∧
    shaped (morx [] 1 1 contextual) true [1, 2] (d := .topToBottom) = some [1, 2] ∧ shaped (morx [] 1 0x20000001 contextual) true [1, 2] (d := .topToBottom) = some [1, 9] := by
  decide +kernel

/-- The second example of `apple/morx#17`: 24 ligatures of three letters, of 20 to 22, 23 and 24, and 25 to 28. Its numbers are the manual's but for the third segment, where its table has those of the second one again, and its words have 25 to 28. -/
def ligatures : List UInt8 :=
  longs [7, 28, 64, 120, 144, 156, 174] ++ words [2, 6, 3, 12, 1, 6, 22, 20, 4, 24, 23, 5, 28, 25, 6, 0xFFFF, 0xFFFF, 1] ++
  words [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 2, 3] ++
  words [0, 0, 0, 2, 0x8000, 0, 3, 0x8000, 0, 0, 0xA000, 0] ++ longs [0x3FFFFFE7, 0x3FFFFFED, 0xBFFFFFF2] ++ words [0, 1, 2, 3, 0, 4, 0, 8, 16] ++
  words [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1511]

/-- spec 064 FR6: every ligature of the manual's example (`apple/morx#17`): the glyphs of the second and the third letter are deleted ones, and what isn't a whole ligature stays. -/
theorem ligatures_of_the_manual :
    (List.range 24).all (fun k =>
      let made := [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1511]
      shaped (morx [] 1 2 ligatures) true [20 + k / 8, 23 + k / 4 % 2, 25 + k % 4, 30] = (made[k]?).map ([·, 0xFFFF, 0xFFFF, 30])) = true ∧
    shaped (morx [] 1 2 ligatures) true [20, 23, 30, 25] = some [20, 23, 30, 25] ∧
    -- at the end of a text
    shaped (morx [] 1 2 ligatures) true [22, 24, 28] = some [1511, 0xFFFF, 0xFFFF] := by
  decide +kernel

/-! ## Features -/

/-- One glyph for another one, 1 for 2 and 2 for 1: a subtable without a context, whose lookup table has format 8. -/
def swap : List UInt8 := words [8, 1, 2, 2, 1]

/-- spec 064 FR6: a feature turns a subtable on and off (`apple/morx#4`): the later entry has the last word, and what nobody asks for is as the chain has it. A setting excludes another one of its feature (`apple/feat#3`). -/
theorem features_of_a_chain :
    let own := [(4, 0, 1, 0xFFFFFFFF), (4, 1, 0, 0xFFFFFFFE), (0, 1, 0, 0)]
    let of (standard : Nat) (asked : List Setting) := shaped (morx own standard 4 swap) true [1, 2, 3] asked
    of 1 [] = some [2, 1, 3] ∧ of 0 [] = some [1, 2, 3] ∧ of 0 [(4, 0)] = some [2, 1, 3] ∧ of 1 [(4, 1)] = some [1, 2, 3] ∧ of 0 [(4, 1), (4, 0)] = some [1, 2, 3] ∧ of 1 [(0, 1)] = some [1, 2, 3] ∧
    lastSettings (· = 3) [(3, 1), (1, 2), (3, 4), (1, 3), (1, 4)] = [(1, 4), (1, 3), (3, 4)] := by
  decide +kernel

/-! ## `mort` -/

/-- The example of `apple/mort#13`: in vertical lines the glyphs 11 and 12 become 135 and 136. Its number for the coverage says so, and its words that it is for horizontal text. -/
def parentheses : List UInt8 :=
  longs [0x00010000, 1, 1, 80] ++ words [3, 1, 4, 0] ++ longs [1, 0xFFFFFFFF] ++ words [4, 1] ++ longs [0, 0xFFFFFFFE] ++ words [0, 1] ++ longs [0, 0] ++
  words [32, 0x8004] ++ longs [1] ++ words [6, 4, 2, 8, 1, 0, 11, 135, 12, 136, 0xFFFF, 0xFFFF]

/-- spec 064 FR6: the example of `mort`, by the direction of the line and with its feature off. -/
theorem parentheses_of_a_vertical_line :
    shaped parentheses false [11, 5, 12] (d := .topToBottom) = some [135, 5, 136] ∧ shaped parentheses false [11, 5, 12] = some [11, 5, 12] ∧
    shaped parentheses false [11, 5, 12] [(4, 1)] (d := .topToBottom) = some [11, 5, 12] := by
  decide +kernel

/-- spec 064 FR6: every verb of a rearrangement (`apple/morx#8`), on two glyphs at the start, one between, and two at the end. A verb that needs more glyphs than there are does nothing. -/
theorem verbs_of_a_rearrangement :
    (List.range 16).map (rearranged · "ABxCD".toList |> String.ofList) =
      ["ABxCD", "BxCDA", "DABxC", "DBxCA", "xCDAB", "xCDBA", "CDABx", "DCABx", "CDBxA", "DCBxA", "DxCAB", "DxCBA", "CDxAB", "CDxBA", "DCxAB", "DCxBA"] ∧
    rearranged 12 [1, 2, 3] = [1, 2, 3] ∧ rearranged 3 [1, 2] = [2, 1] := by
  decide +kernel

/-! ## `kern` -/

/-- A table of Apple's with one subtable. -/
def kern (coverage : Nat) (body : List UInt8) : List UInt8 := longs [0x00010000, 1, 8 + body.length] ++ words [coverage, 0] ++ body

/-- The example of `apple/kern#7`, with its own numbers for the states, the entries and the values, and fewer glyphs: a letter, glyph 4 or 5 here, goes up by 682 from the one before it, a space, glyph 3, puts the line back, and punctuation, glyph 2, stays where the line is. -/
def rising : List UInt8 :=
  let at_ (n : Int) : Int := n - 210
  kern 0x4001 <| words [7, 10, at_ 228, at_ 250, at_ 274] ++ words [2, 4] ++ bytes [6, 5, 4, 4] ++
  -- the start of a text, that of a line, and within a word
  bytes [2, 0, 0, 2, 1, 0, 0, 2, 0, 0, 2, 1, 0, 0, 2, 3, 3, 2, 4, 5, 1, 0] ++
  words [at_ 228, at_ 0x8112, at_ 242, at_ 0x8112, at_ 228, 0, at_ 242, 0, at_ 242, at_ 0x8114, at_ 228, at_ 0x8116] ++ words [1, 683, 0x8001]

/-- What a line of glyphs that are 100 wide has for the space behind each and the place of each across the line. -/
def kernedLine (table : List UInt8) (d : Direction) (how : KernManner) (glyphs : List Nat) : Option (List (Rat × Rat)) :=
  (do
    let items := (glyphs.map fun glyph => ({ glyph } : Item)).toArray
    let page ← kerned (← kernOf (.ofFile ⟨table.toArray⟩) 6) d how {} (fun _ => true) (fun _ => true) { items, spots := items.map fun _ => { xAdvance := 100 } }
    return (page.settle d).toList.map fun s => (s.xAdvance, s.yPlacement) : Read (List (Rat × Rat))).toOption

/-- spec 064 FR6: a state table for kerning across the line, as the manual's example has it. -/
def a_line_that_rises : Bool := kernedLine rising .leftToRight {} [4, 5, 2, 4, 5, 3, 4, 5] = some [(100, 0), (100, 682), (100, 682), (100, 1364), (100, 2046), (100, 0), (100, 0), (100, 682)]

#guard a_line_that_rises

/-- spec 064 FR6: the arrays of formats 2 and 3 (`apple/kern#5`, `apple/kern#6`), and pairs (`apple/kern#3`): 50 between the glyphs 1 and 2, and nothing between others. -/
def kerning_by_arrays : Bool :=
    let two := kern 2 (words [4, 16, 22, 28] ++ words [1, 1, 32] ++ words [2, 1, 2] ++ words [0, 0, 0, 50])
    let three := kern 3 (words [6] ++ bytes [2, 2, 2, 0] ++ words [0, 50] ++ bytes [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1])
    let pairs := kern 0 (words [1, 6, 0, 0, 1, 2, 50])
    [two, three, pairs].all (fun table => kernedLine table .leftToRight {} [1, 2, 1, 1] = some [(150, 0), (100, 0), (100, 0), (100, 0)])

#guard kerning_by_arrays

/-! ## `trak`, `feat` and `ltag` -/

/-- The example of `apple/trak#3`: tight, normal and loose text at 12 and 24 points. -/
def tracks : List UInt8 :=
  longs [0x00010000] ++ words [0, 12, 0, 0, 3, 2] ++ longs [44, 0xFFFF0000] ++ words [256, 52] ++ longs [0] ++ words [258, 60] ++ longs [0x00010000] ++ words [257, 56] ++
  longs [0x000C0000, 0x00180000] ++ words [-15, -7, 50, 20, 0, 0]

/-- spec 064 FR6: the values of the example at its sizes, between them, and beyond them in the same line, or as at the last one for a client that holds them (`apple/trak#1`). -/
def tracks_of_the_manual : Bool :=
  let of (track size : Rat) (isHeld : Bool := false) := (tracking (.ofFile ⟨tracks.toArray⟩) false track size isHeld).toOption
  of (-1) 12 = some (-15) && of (-1) 24 = some (-7) && of 0 12 = some 0 && of 1 12 = some 50 && of 1 24 = some 20 && of 1 18 = some 35 && of 1 6 = some 65 && of 1 36 = some (-10) &&
  of 1 6 true = some 50 && of 1 36 true = some 20 && of (1 / 2) 12 = some 25 && (tracking (.ofFile ⟨tracks.toArray⟩) true 1 12).toOption = some 0

#guard tracks_of_the_manual

/-- The example of `apple/feat#7`. -/
def names : List UInt8 :=
  longs [0x00010000] ++ words [4, 0] ++ longs [0] ++ words [0, 1] ++ longs [60] ++ words [0, 260, 1, 1] ++ longs [64] ++ words [0, 256, 3, 3] ++ longs [68] ++ words [0x8000, 262, 6, 2] ++ longs [80] ++ words [0xC001, 258] ++
  words [0, 261, 2, 257, 0, 268, 3, 264, 4, 265, 0, 259, 1, 260]

/-- spec 064 FR6: which setting of a feature is on when nobody asks (`apple/feat#5`), and the tags of a font's languages (`apple/ltag#1`). -/
theorem names_of_the_manual :
    ((featureNames (.ofFile ⟨names.toArray⟩)).toOption.getD []).map (fun n => (n.type, n.isExclusive, n.settings.map (·.1), n.default?)) =
      [(0, false, [0], none), (1, false, [2], none), (3, true, [0, 3, 4], some 0), (6, true, [0, 1], some 1)] ∧
    (languageTags (.ofFile ⟨(longs [1, 0, 3] ++ words [24, 2, 26, 2, 28, 2] ++ "enspsr".toUTF8.toList).toArray⟩)).toOption = some ["en", "sp", "sr"] := by
  decide +kernel

end Fonts.Apple.Test
