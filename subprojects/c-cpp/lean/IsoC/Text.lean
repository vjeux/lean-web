/-!
# Places in the two texts, and what their grammars and lists are written with

What is generated from the texts has numbers, names and places, and none of their sentences (spec 072 FR5, FR8).
-/

namespace IsoC

/-- A paragraph of a text, by its clause and its number there: `⟨"6.5.7", 10⟩` is C23 6.5.7p10, and `⟨"expr.add", 4⟩` is C++23 [expr.add]p4. -/
structure Place where
  clause : String
  paragraph : Nat
deriving DecidableEq, Repr, Inhabited, Hashable

/-- `6.5.7p10` -/
def Place.show (place : Place) : String :=
  s!"{place.clause}p{place.paragraph}"

instance : ToString Place := ⟨Place.show⟩

/-- A sign of a production (C23 6.1p1): what stands for itself, a syntactic category, one that can be left out, or what the text says in words. These have a number, by
which whoever gives the grammar its meaning says what they mean. -/
inductive Sign (Rule : Type) where
  | word (text : String)
  | rule (name : Rule)
  /-- C23 6.1p1/4 to 6.1p1/6 -/
  | optional (sign : Sign Rule)
  | prose (number : Nat)
deriving Repr

/-- An entry of a list of what a text leaves open: its number there, and the paragraphs that it is about. -/
structure Entry where
  number : Nat
  places : List Place
deriving DecidableEq, Repr

end IsoC
