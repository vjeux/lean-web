import Unicode.Gen.Editions
import Unicode.Segmentation.Clusters

/-! # What holds of every text and its grapheme clusters -/

namespace Unicode.Segmentation

/-- spec 061 FR4: a text has its two ends among its boundaries, in every version: nobody can take a part of its last cluster away, or come behind its end. -/
theorem boundaries_end (db : Database) (before : List Nat) (offset : Nat) (after : List Nat) :
    (boundariesFrom db before offset after).getLast? = some (offset + after.length) := by
  induction after generalizing before offset with
  | nil => simp [boundariesFrom]
  | cons c after ih =>
    have h := ih (c :: before) (offset + 1)
    have e : offset + 1 + after.length = offset + (after.length + 1) := by omega
    simp only [boundariesFrom, List.length_cons]
    split
    · rw [List.getLast?_cons, h]; simp [e]
    · rw [h, e]

/-- spec 061 FR4: what one key deletes is at least one character, and never more than there are. -/
theorem lastCluster_bounds (db : Database) (c : Nat) (before : List Nat) : 1 ≤ lastCluster db (c :: before) ∧ lastCluster db (c :: before) ≤ before.length + 1 := by
  induction before generalizing c with
  | nil => simp [lastCluster, isBoundary]
  | cons d before ih =>
    have h := ih d
    rw [lastCluster]
    split
    · simp
    · simp only [List.length_cons]; omega

/-- spec 061 FR4: the next cluster ends at the end of the text at the latest. -/
theorem nextCluster_le (db : Database) (before after : List Nat) : nextCluster db before after ≤ after.length := by
  induction after generalizing before with
  | nil => simp [nextCluster]
  | cons c after ih =>
    have h := ih (c :: before)
    rw [nextCluster]
    split
    · simp
    · simp only [List.length_cons]; omega

/-- spec 061 FR4, FR7: GB9c by both versions: a linker between two consonants keeps them together in each, and behind a letter that is no consonant only since 18.0.0. -/
theorem conjuncts_of_two_versions :
    editions.map (fun db => (boundaries db [0x915, 0x94D, 0x937], boundaries db [0x61, 0x94D, 0x937])) = [([0, 3], [0, 2, 3]), ([0, 3], [0, 3])] := by decide +kernel

end Unicode.Segmentation
