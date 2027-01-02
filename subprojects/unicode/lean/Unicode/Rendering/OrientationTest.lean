import Unicode.Rendering.Orientation

/-!
# Vertical text, by the sentences of UAX #50

Each statement names its sentence.
-/

namespace Unicode.OrientationTest

open Database

/-- spec 061 FR9: UAX #50 §3.1/table-1: a letter of Hiragana stands upright, a Latin one is rotated, an ideographic comma has a glyph of its own and is upright without it, and so has an angle bracket, which is rotated without it. [UAX #50: 3.1/table-1] -/
theorem values_by_table_1 :
    [0x3042, 0x41, 0x3001, 0x2329].map reference.verticalOrientation = [.Upright, .Rotated, .Transformed_Upright, .Transformed_Rotated] ∧
    [VerticalOrientation.Upright, .Rotated, .Transformed_Upright, .Transformed_Rotated].map (fun v => (v.isUpright, v.isTransformed)) = [(true, false), (false, false), (true, true), (false, true)] := by
  decide +kernel

/-- spec 061 FR9: UAX #50 §3.2.1/requirement-1, §3.2.1/prose-2 and §3.2.1/prose-3: a cluster goes by its first character, whatever its marks have: a letter with an accent, and a Hiragana letter with an accent that is rotated alone; an enclosing mark makes the whole of it upright, also behind another mark and where the first character has a glyph
of its own; and a mark that only takes no room does not. [UAX #50: 3.2.1/requirement-1/2, prose-2, prose-3] -/
theorem clusters_by_their_first_character :
    [[0x61, 0x301], [0x3042, 0x301], [0x3001, 0x301], [0x2329]].map reference.clusterOrientation? = [some .Rotated, some .Upright, some .Transformed_Upright, some .Transformed_Rotated] ∧
    [[0x61, 0x20DD], [0x61, 0x301, 0x20DD], [0x2329, 0x20DD], [0x3001, 0x20E3], [0x20DD]].map reference.clusterOrientation? = .replicate 5 (some .Upright) ∧
    [[0x61, 0x20D0], [0x20D0], []].map reference.clusterOrientation? = [some .Rotated, some .Rotated, none] := by
  decide +kernel

end Unicode.OrientationTest
