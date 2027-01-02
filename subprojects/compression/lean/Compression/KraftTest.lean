import Compression.Kraft

/-!
# Codes that are wrong, and the theorem that refuses them (spec 005 FR13)
-/

namespace Compression.KraftTest

instance (c d : List Bool) : Decidable (Meets c d) := inferInstanceAs (Decidable (_ ∨ _))

/-- The numbers of the symbols that have a length, one after the other, whatever the lengths are. -/
def countsOn (_ : Nat) (lengths : List Nat) : List (Nat × List Bool) :=
  (lengths.zipIdx.filter (·.1 ≠ 0)).zipIdx.map fun ((l, s), i) => (s, codeBits l i)

/-- No codes at all, which never meet. -/
def givesNone (_ : Nat) (_ : List Nat) : List (Nat × List Bool) := []

/-- RFC 1951's codes, without those that there is no room for. -/
def leavesOut (most : Nat) (lengths : List Nat) : List (Nat × List Bool) :=
  if kraft most lengths ≤ 2 ^ most then codesOf most lengths else (codesOf most lengths).take 1

/-- spec 005 FR13, spec 062 FR4: codes that meet though there is room for all, and ones that do not meet because some are
missing. -/
theorem wrong_codes_are_refused : ¬ KeepsKraft countsOn ∧ ¬ KeepsKraft givesNone ∧ ¬ KeepsKraft leavesOut := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- 0 and 01 for the lengths 1 and 2.
    have := (h.free 2 [1, 2] (by decide)).2 (by decide)
    exact absurd this (by decide)
  · exact absurd (h.lengths 1 [1]) (by decide)
  · exact absurd (h.lengths 1 [1, 1, 1]) (by decide)

/-- spec 062 FR4: the sums of the lengths of the fixed codes of RFC 1951 §3.2.6, which are complete, and of ones with too many
codes and too few. -/
theorem sums_of_known_codes :
    kraft 15 (List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8) = 2 ^ 15 ∧
    kraft 15 (List.replicate 32 5) = 2 ^ 15 ∧ kraft 15 (List.replicate 30 5) < 2 ^ 15 ∧ kraft 2 [1, 1, 2] > 2 ^ 2 ∧
    (codesOf 2 [1, 1, 2]).length = 3 := by
  decide +kernel

/-- spec 062 FR4: a symbol without a code, whose length is 0, adds nothing to the sum. -/
theorem symbols_without_a_code_add_nothing : kraft 2 [0, 1, 0, 1] = 2 ^ 2 ∧ kraft 2 [0, 0, 0] = 0 ∧ kraft 15 [] = 0 := by
  decide +kernel

end Compression.KraftTest
