import Fonts.Gen.Merg

/-!
# `MERG`: which glyphs are joined before they are smoothed

What the table says of a run of glyphs. How it is stored is in `Fonts.Gen.Merg`. A font without it asks for glyphs that are always joined
first (`merg#/12`), and no browser reads it. -/

namespace Fonts.Merg

/-! ## Classes -/

/-- Whether the glyphs of the class definitions come one after the other, in the order in which the definitions are read (`merg#table-formats/17`). `ranges` has the first and the last glyph of each
range, and its class.
[`merg#table-formats/18`] -/
def areInOrder : (ranges : List (Nat × Nat × Nat)) → Bool
  | a :: b :: rest => a.1 ≤ a.2.1 && a.2.1 < b.1 && areInOrder (b :: rest)
  | [a] => a.1 ≤ a.2.1
  | [] => true

/-! ## Processing -/

/-- Glyphs of a run that are handled as one (`merg#processing`).
[`merg#processing/4-6`] -/
structure MergeGroup where
  /-- How many glyphs it has. -/
  size : Nat
  /-- Whether its glyphs are merged before they are smoothed. -/
  mergeRequired : Bool
  mergeClass : Nat
deriving Repr, DecidableEq

/-- What a merge entry says of one direction, as the steps ask for it.
[`merg#grouping-of-glyphs/13`] -/
structure Asked where
  merge : Bool
  group : Bool
  secondIsSubordinate : Bool

/-- [`merg#/15`, `merg#processing/3`] -/
def Asked.of (entry : Nat) (isRightToLeft : Bool) : Asked :=
  if isRightToLeft then
    ⟨has entry MergeEntryFlag.MERGE_RTL, has entry MergeEntryFlag.GROUP_RTL, has entry MergeEntryFlag.SECOND_IS_SUBORDINATE_RTL⟩
  else ⟨has entry MergeEntryFlag.MERGE_LTR, has entry MergeEntryFlag.GROUP_LTR, has entry MergeEntryFlag.SECOND_IS_SUBORDINATE_LTR⟩

/-- The groups of a run whose glyphs have these merge classes, in logical order (OpenType, "MERG", "Processing", whose steps the numbers
are). `asked` gives what the merge entry of two classes says of the direction of the run. An entry with flags for the other direction
alone is not zero, and no step is about it: it says nothing of this direction, so it counts as zero.
[`merg#/10,14`, `merg#grouping-of-glyphs/8,14,15`, `merg#processing/1,7-28,30`, `merg#table-formats/6-9,22,28,30`] -/
def mergeGroups (mergeClassCount : Nat) (asked : Nat → Nat → Asked) : List Nat → List MergeGroup
  | [] => []
  -- 1 and 2
  | class_ :: rest => go ⟨1, false, class_⟩ rest
where
  /-- The rest of the run, after the glyphs of a group. -/
  go (group : MergeGroup) : List Nat → List MergeGroup
    | [] => [group]
    -- 3 and 4
    | next :: rest =>
      let a := asked group.mergeClass next
      -- 5, 6 and 7
      if group.mergeClass ≥ mergeClassCount ∨ next ≥ mergeClassCount ∨ ¬ (a.merge ∨ a.group) then
        -- 10
        group :: go ⟨1, false, next⟩ rest
      else
        -- 8 and 9
        go ⟨group.size + 1, group.mergeRequired || a.merge, if a.secondIsSubordinate then group.mergeClass else next⟩ rest

/-- What is asked of the groups of a run: they are all of it, and none is empty. -/
def AreTheRun (groups : (Nat → Nat → Asked) → List Nat → List MergeGroup) : Prop :=
  ∀ asked run, ((groups asked run).map (·.size)).sum = run.length ∧ ∀ g ∈ groups asked run, 0 < g.size

/-- spec 064 FR1: the groups of `MERG` have each glyph of a run once, in its order. -/
theorem mergeGroups_areTheRun (n : Nat) : AreTheRun (mergeGroups n) := by
  intro asked run
  have of_go : ∀ (rest : List Nat) (g : MergeGroup), 0 < g.size →
      ((mergeGroups.go n asked g rest).map (·.size)).sum = g.size + rest.length ∧
        ∀ h ∈ mergeGroups.go n asked g rest, 0 < h.size := by
    intro rest
    induction rest with
    | nil => intro g hg; simpa [mergeGroups.go] using hg
    | cons next rest ih =>
      intro g hg
      unfold mergeGroups.go
      dsimp only
      split
      · obtain ⟨sum, sizes⟩ := ih ⟨1, false, next⟩ Nat.one_pos
        refine ⟨?_, ?_⟩
        · rw [List.map_cons, List.sum_cons, sum, List.length_cons]
          show g.size + (1 + rest.length) = _
          omega
        · intro h hh
          rcases List.mem_cons.mp hh with rfl | hh
          · exact hg
          · exact sizes h hh
      · obtain ⟨sum, sizes⟩ := ih ⟨g.size + 1, _, _⟩ (Nat.succ_pos _)
        refine ⟨?_, sizes⟩
        rw [sum, List.length_cons]
        show g.size + 1 + rest.length = _
        omega
  cases run with
  | nil => simp [mergeGroups]
  | cons c rest =>
    obtain ⟨sum, sizes⟩ := of_go rest ⟨1, false, c⟩ Nat.one_pos
    refine ⟨?_, sizes⟩
    show ((mergeGroups.go n asked ⟨1, false, c⟩ rest).map (·.size)).sum = _
    rw [sum, List.length_cons]
    exact Nat.add_comm _ _

/-- spec 064 FR1: `mergeGroups_areTheRun` refuses groups that leave out the glyph at which one ends (spec 005 FR13). -/
theorem groups_without_a_glyph_are_wrong : ¬ AreTheRun fun _ run => (run.drop 1).map fun c => ⟨1, false, c⟩ :=
  fun h => absurd (h (fun _ _ => .of 0 false) [0]).1 (by decide)

end Fonts.Merg
