import Compression.Lzw.Test

/-!
# LZW decoders that are wrong, and the statements that refuse them (spec 005 FR13)

What `Compression.Lzw.Laws` says of LZW is not so of the decoders here.
-/

namespace Compression.Lzw.WrongTest

open Compression.Test (stream)

/-- spec 005 FR13, spec 062 FR2, FR7, FR13: the rules of Firefox and WebKit, where an entry can lead to itself, and what comes
out can depend on the table that the decoder begins with. -/
theorem rules_that_go_on_are_refused :
    ¬ SeriesEnd .firefox ∧ ¬ SeriesEnd .webkit ∧ ¬ ForgetsMemory .firefox ∧ ¬ ForgetsMemory .webkit := by
  let itself := stream [(4, 3), (6, 3), (1, 3), (6, 3)]
  let codes := stream [(4, 3), (6, 3), (7, 3), (5, 3)]
  let memory : Table := #[{}, {}, {}, {}, {}, {}, ⟨3, 9⟩]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (by decide +kernel) (h 2 itself {} #[] none)
  · exact absurd (by decide +kernel) (h 2 itself {} #[] none)
  · exact absurd (h 2 codes {} memory none) (by decide +kernel)
  · exact absurd (h 2 codes {} memory none) (by decide +kernel)

/-- An image of `n` values: what `Format.IsUpTo` says of it, for every series of codes. -/
def HasItsArea (image : (data : ByteArray) → (n : Nat) → Decoded Error) : Prop :=
  ∀ data n, Format.IsUpTo n (image data n) (decode 2 data)

/-- It gives the first values, and says of what follows them that it is wrong. -/
def looksBehind (data : ByteArray) (n : Nat) : Decoded Error := let d := decode 2 data; { d with output := d.output.extract 0 n }

/-- It gives a code's whole series, though there is no room for it. -/
def goesOver (data : ByteArray) (n : Nat) : Decoded Error :=
  let d := decode 2 data
  if n ≤ d.output.size then { d with ended := .done } else d

/-- It says that an image is done that has too few values. -/
def takesFewer (data : ByteArray) (n : Nat) : Decoded Error := { decode 2 data {} .standard #[] (some n) with ended := .done }

/-- spec 005 FR13, spec 062 FR2: images that do not have the values that they should. -/
theorem wrong_areas_are_refused :
    HasItsArea (fun data n => decode 2 data (area := some n)) ∧
    ¬ HasItsArea looksBehind ∧ ¬ HasItsArea goesOver ∧ ¬ HasItsArea takesFewer := by
  refine ⟨fun data n => an_image_has_its_area rfl data {} #[] n, fun h => ?_, fun h => ?_, fun h => ?_⟩
  -- Two values, and then a code that the table does not have.
  · exact absurd ((h (stream [(1, 3), (2, 3), (7, 3)]) 2).2 (by decide +kernel)).1 (by decide +kernel)
  -- Three values from two codes.
  · exact absurd ((h (stream [(1, 3), (6, 3), (5, 3)]) 2).2 (by decide +kernel)).2 (by decide +kernel)
  -- One value, and another one from the bits that fill the byte.
  · exact absurd ((h (stream [(1, 3)]) 3).1 (by decide +kernel)) (by decide +kernel)

end Compression.Lzw.WrongTest
