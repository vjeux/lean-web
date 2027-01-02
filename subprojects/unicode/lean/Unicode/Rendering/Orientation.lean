import Unicode.Gen.Editions

/-!
# Vertical text (UAX #50)

The property Vertical_Orientation says of a character how it stands in a vertical line when nothing else does (§2/prose-1): a document, a font or a layout that wants something else has the last word. What is laid out is a cluster, and not a character.
-/

namespace Unicode

/-- UAX #50 §3.1/table-1: whether a character stands upright, or is rotated by 90 degrees to the right. Of the two values `Tu` and `Tr` this is what happens when the font has no other glyph for vertical lines. [UAX #50: 3.1/table-1] -/
def VerticalOrientation.isUpright : VerticalOrientation → Bool
  | .Upright | .Transformed_Upright => true
  | .Rotated | .Transformed_Rotated => false

/-- UAX #50 §3.1/table-1: whether a character wants another glyph in vertical lines than the one of the code charts, where the font has one. [UAX #50: 3.1/table-1] -/
def VerticalOrientation.isTransformed : VerticalOrientation → Bool
  | .Transformed_Upright | .Transformed_Rotated => true
  | .Upright | .Rotated => false

/-- UAX #50 §3.2.1/requirement-1, §3.2.1/prose-2 and §3.2.1/prose-3: the orientation of a whole grapheme cluster is that of its first character, but an enclosing mark in it makes it upright. Whoever calls it has divided the text into clusters, legacy or extended ones. [UAX #50: 3.2.1/requirement-1/2, prose-2, prose-3; explains: 3.2.1/requirement-1/1] -/
def Database.clusterOrientation? (db : Database) (cluster : List Nat) : Option VerticalOrientation :=
  if cluster.any (db.generalCategory · == .Me) then some .Upright else cluster.head?.map db.verticalOrientation

end Unicode
