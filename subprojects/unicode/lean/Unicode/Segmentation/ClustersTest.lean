import Unicode.Gen.Editions
import Unicode.Properties.PointSets
import Unicode.Segmentation.Clusters

/-! # What holds of every text and its grapheme clusters -/

namespace Unicode.Segmentation

open PointSets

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

/-- spec 061 FR4: every boundary of extended clusters is one of legacy clusters, too, in every text: an extended cluster is a legacy one with more characters behind or in front of it. [UAX #29: 3/requirement-10/1] -/
theorem isBoundary_legacy (db : Database) (before : List Nat) (next : Nat) (h : isBoundary db before next = true) : isBoundary db before next .legacy = true := by
  cases before with
  | nil => rfl
  | cons last rest =>
    simp only [isBoundary] at h ⊢
    split at h
    · exact absurd h (by decide)
    · simp only [show (ClusterVariant.legacy == .extended) = false from rfl, show (ClusterVariant.extended == .extended) = true from rfl, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false] at h ⊢
      generalize hx : (db.graphemeClusterBreak next == .SpacingMark || db.graphemeClusterBreak last == .Prepend || db.indicConjunctBreak next == .Consonant && followsALinker db false (last :: rest)) = x at h
      cases x with
      | false => simpa using h
      | true =>
        simp only [ite_true] at h ⊢
        revert h
        repeat' split
        all_goals simp_all

/-- spec 061 FR4, FR14: the three rules that only extended clusters have, GB9a, GB9b and GB9c, each with a text that it keeps together and that is divided without it; and a digit with a keycap, a flag, and a family are one cluster of
both kinds. [UAX #29: 3/table-1; 3.1.1/requirement-3] -/
theorem clusters_of_two_variants :
    let of (text : List Nat) := (boundaries reference text, boundaries reference text .legacy)
    of [0x937, 0x93F] = ([0, 2], [0, 1, 2]) ∧ of [0x600, 0x31] = ([0, 2], [0, 1, 2]) ∧ of [0x915, 0x94D, 0x937] = ([0, 3], [0, 2, 3]) ∧ of [0x31, 0xFE0F, 0x20E3] = ([0, 3], [0, 3]) ∧ of [0x1F1EB, 0x1F1F7] = ([0, 2], [0, 2]) ∧
    of [0x1F468, 0x200D, 0x1F469, 0x200D, 0x1F467] = ([0, 5], [0, 5]) ∧ of [0x23, 0xFE0F, 0x20E3, 0x200D, 0x1F468] = ([0, 4, 5], [0, 4, 5]) := by decide +kernel

/-- spec 061 FR4: U+200C is no boundary, with a consonant in front of it and a virama behind it, in Bengali, Khmer, Malayalam and Oriya. [UAX #29: 3/requirement-9/2, 3, 4] -/
theorem non_joiners_divide_nothing :
    ([(0x995, 0x9CD), (0x1780, 0x17D2), (0xD15, 0xD4D), (0xB15, 0xB4D)].all fun (c, v) => boundaries reference [c, 0x200C, v] .legacy == [0, 3]) = true ∧ reference.graphemeClusterBreak 0x200C = .Extend := by decide +kernel

/-- spec 061 FR4: the vowel signs of Kirat Rai that come behind a syllable conjoin as those of Hangul do, and every other character with the value V is one of Hangul. [UAX #29: 3.1.1/prose-5/1, 2, 3] -/
theorem conjoining_vowels :
    ([0x16D63, 0x16D67, 0x16D68, 0x16D69, 0x16D6A].all fun c => reference.script c == .Kirat_Rai && boundaries reference [c, c] == [0, 2]) = true ∧
    having Gen.graphemeClusterBreakOfClass (fun n => GraphemeClusterBreak.ofNat n == .V) =
      Nat.lor (having Gen.hangulSyllableTypeOfClass fun n => HangulSyllableType.ofNat n == .Vowel_Jamo) (points [0x16D63, 0x16D67, 0x16D68, 0x16D69, 0x16D6A]) := by decide +kernel

end Unicode.Segmentation
