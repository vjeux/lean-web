import Unicode.Bidi.Display

/-!
# What holds of every text in two directions (UAX #9)

A line shows each of its characters once (`reorder_perm`), a text has a level for each of its characters (`length_levelsOf`), no level is above 126 (`levelsOf_le`), and a line that only goes to the right is seen as it is written
(`reorder_of_zero`).
-/

namespace Unicode.Bidi

/-! ## The order on a line -/

theorem perm_reverseRuns (level : Nat) (done run line : List (Nat × Nat)) : (reverseRuns level done run line).Perm (done ++ run ++ line) := by
  induction line generalizing done run with
  | nil => simpa [reverseRuns] using (List.reverse_perm done).append_right run
  | cons c line ih =>
    rw [reverseRuns]
    split
    · refine (ih done (c :: run)).trans ?_
      have h : (done ++ c :: run ++ line).Perm (c :: (done ++ run ++ line)) := by simp
      exact h.trans (List.perm_middle (a := c) (l₁ := done ++ run) (l₂ := line)).symm
    · refine (ih _ []).trans ?_
      have h : (run.reverse ++ done).Perm (done ++ run) := ((List.reverse_perm run).append_right done).trans List.perm_append_comm
      simpa using ((h.append_right line).cons c).trans (List.perm_middle (a := c) (l₁ := done ++ run) (l₂ := line)).symm

theorem perm_reorderFrom (level : Nat) (line : List (Nat × Nat)) : (reorderFrom level line).Perm line := by
  induction level generalizing line with
  | zero => exact List.Perm.refl _
  | succ level ih => exact (ih _).trans (by simpa using perm_reverseRuns (level + 1) [] [] line)

/-- spec 061 FR20: L2 shows every character of a line once, and nothing else: the places that it gives are those of all characters that have a level. [UAX #9: 3.4/prose-11/1, 2] -/
theorem reorder_perm (levels : List (Option Nat)) : (reorder levels).Perm ((levels.zipIdx.filter (·.1.isSome)).map (·.2)) := by
  have h : ((levels.zipIdx.filterMap fun (level, i) => level.map (i, ·)).map (·.1)) = (levels.zipIdx.filter (·.1.isSome)).map (·.2) := by
    generalize levels.zipIdx = all
    induction all with
    | nil => rfl
    | cons c all ih => obtain ⟨_ | level, i⟩ := c <;> simp_all
  rw [reorder, ← h]
  exact (perm_reorderFrom _ _).map _

theorem reverseRuns_of_lt {level : Nat} {line : List (Nat × Nat)} (h : ∀ c ∈ line, c.2 < level) (done : List (Nat × Nat)) : reverseRuns level done [] line = done.reverse ++ line := by
  induction line generalizing done with
  | nil => simp [reverseRuns]
  | cons c line ih =>
    rw [reverseRuns, ite_eq_right (by have := h c (by simp); omega), ih fun d hd => h d (by simp [hd])]
    simp

/-- spec 061 FR20: a line whose characters are all at level 0 is seen as it is written. [UAX #9: 3.4/prose-11/1, 2] -/
theorem reorder_of_zero (n : Nat) : reorder (List.replicate n (some 0)) = List.range n := by
  have h : ((List.replicate n (some 0)).zipIdx.filterMap fun (level, i) => level.map (i, ·)) = (List.range n).map (·, 0) := by
    rw [List.zipIdx_eq_zip_range']
    simp only [List.length_replicate]
    rw [← List.range_eq_range']
    have (l : List Nat) : ((List.replicate l.length (some 0)).zip l).filterMap (fun (level, i) => level.map (i, ·)) = l.map (·, 0) := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.replicate_succ, ih]
    simpa using this (List.range n)
  rw [reorder]
  simp only [h]
  have hm : (((List.range n).map (·, 0)).map (·.2)).foldl max 0 = 0 := by
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  rw [hm, reorderFrom, List.map_map]
  exact List.map_id' _

/-! ## How deep a text can be -/

/-- What the stack keeps to: no entry is deeper than the limit. -/
def State.IsValid (s : State) : Prop := s.last.level ≤ maxDepth ∧ ∀ entry ∈ s.below, entry.level ≤ maxDepth

theorem State.IsValid.push {s : State} (h : s.IsValid) {entry : Status} (he : entry.level ≤ maxDepth) : (s.push entry).IsValid := by
  refine ⟨he, fun own ho => ?_⟩
  rcases List.mem_cons.1 ho with rfl | ho
  · exact h.1
  · exact h.2 own ho

theorem State.IsValid.pop {s : State} (h : s.IsValid) : s.pop.IsValid := by
  obtain ⟨last, below, a, b, c⟩ := s
  cases below with
  | nil => exact h
  | cons entry below => exact ⟨h.2 entry (List.mem_cons_self ..), fun own ho => h.2 own (List.mem_cons_of_mem _ ho)⟩

theorem State.allows_le {s : State} {level : Nat} (h : s.allows level = true) : level ≤ maxDepth := by
  simp only [allows, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem State.IsValid.embed {s : State} (h : s.IsValid) (direction : Direction) (override : Option Direction) : (s.embed direction override).IsValid := by
  simp only [State.embed]
  split
  next ha => exact h.push (allows_le ha)
  next => split <;> exact h

theorem State.IsValid.isolate {s : State} (h : s.IsValid) (direction : Direction) : (s.isolate direction).IsValid := by
  simp only [State.isolate]
  split
  next ha => exact h.push (allows_le ha)
  next => exact h

/-- spec 061 FR3: where something is open beyond the depth limit, an isolate of either direction does the same, which `directionOfFsi` takes. -/
theorem isolate_of_overflow {s : State} (h : 0 < s.overflowIsolates ∨ 0 < s.overflowEmbeddings) (a b : Direction) : s.isolate a = s.isolate b := by
  have no (level : Nat) : s.allows level = false := by
    simp only [State.allows, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [State.isolate, no]

theorem dropEmbeddings_le {last : Status} {below : List Status} (h : last.level ≤ maxDepth) (hb : ∀ entry ∈ below, entry.level ≤ maxDepth) :
    (dropEmbeddings last below).1.level ≤ maxDepth ∧ ∀ entry ∈ (dropEmbeddings last below).2, entry.level ≤ maxDepth := by
  induction below generalizing last with
  | nil => exact ⟨h, by simp [dropEmbeddings]⟩
  | cons next below ih =>
    rw [dropEmbeddings]
    split
    · exact ⟨h, hb⟩
    · exact ih (hb next (by simp)) fun entry he => hb entry (by simp [he])

theorem State.IsValid.popIsolate {s : State} (h : s.IsValid) : s.popIsolate.IsValid := by
  rw [State.popIsolate]
  split
  · exact h
  · split
    · exact h
    · have hd := dropEmbeddings_le h.1 h.2
      have hp : State.IsValid { s with last := (dropEmbeddings s.last s.below).1, below := (dropEmbeddings s.last s.below).2 } := hd
      exact ⟨hp.pop.1, hp.pop.2⟩

theorem State.IsValid.popEmbedding {s : State} (h : s.IsValid) : s.popEmbedding.IsValid := by
  rw [State.popEmbedding]
  repeat' split
  all_goals first | exact h | exact h.pop

/-- spec 061 FR3, FR20: formatting characters give no level above 125, in any text. [UAX #9: 3.1.1/prose-2/1, 3; 3.3.2/prose-16/1, 2; explains: 3.1.1/prose-2/2; 3.3.2/prose-16/3] -/
theorem explicitLevels_le {level : Nat} (hl : level ≤ maxDepth) (types : List BidiClass) {done : List (Option (Nat × BidiClass))} (hd : ∀ own ∈ done, ∀ c ∈ own, c.1 ≤ maxDepth) {s : State} (hs : s.IsValid) :
    ∀ own ∈ explicitLevels level done s types, ∀ c ∈ own, c.1 ≤ maxDepth := by
  have start : State.IsValid (.start level) := ⟨hl, by simp [State.start]⟩
  have more {own : Option (Nat × BidiClass)} (ho : ∀ c ∈ own, c.1 ≤ maxDepth) : ∀ one ∈ own :: done, ∀ c ∈ one, c.1 ≤ maxDepth := by
    intro one h
    rcases List.mem_cons.1 h with rfl | h
    · exact ho
    · exact hd one h
  have none' : ∀ one ∈ none :: done, ∀ c ∈ one, c.1 ≤ maxDepth := more (by simp)
  have some' {own : Status} (h : own.level ≤ maxDepth) (type : BidiClass) : ∀ one ∈ some (own.give type) :: done, ∀ c ∈ one, c.1 ≤ maxDepth := more (by simpa [Status.give] using h)
  induction types generalizing done s with
  | nil => simpa [explicitLevels] using hd
  | cons type types ih =>
    have next {done : List (Option (Nat × BidiClass))} {s : State} (hd : ∀ own ∈ done, ∀ c ∈ own, c.1 ≤ maxDepth) (hs : s.IsValid) := by
      refine ih hd hs ?_ ?_ ?_
      · intro own ho one h
        rcases List.mem_cons.1 h with rfl | h
        · exact ho
        · exact hd one h
      · intro one h
        rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact hd one h
      · intro own h type one ho
        rcases List.mem_cons.1 ho with rfl | ho
        · simpa [Status.give] using h
        · exact hd one ho
    cases type
    case RLE => exact next none' (hs.embed ..)
    case LRE => exact next none' (hs.embed ..)
    case RLO => exact next none' (hs.embed ..)
    case LRO => exact next none' (hs.embed ..)
    case PDF => exact next none' hs.popEmbedding
    case BN => exact next none' hs
    case RLI => exact next (some' hs.1 _) (hs.isolate _)
    case LRI => exact next (some' hs.1 _) (hs.isolate _)
    case FSI => exact next (some' hs.1 _) (hs.isolate _)
    case PDI => exact next (some' hs.popIsolate.1 _) hs.popIsolate
    case B => exact next (more (by simpa using hl)) start
    all_goals exact next (some' hs.1 _) hs

/-- spec 061 FR20: a character goes at most two levels up by its type, and one from the deepest level that there is, so that no level is above 126. [UAX #9: 3.3.6/requirement-1/2, 3; 3.3.2/prose-16/1, 2;
explains: 3.3.6/requirement-1/1, 4, 5; 3.3.2/prose-16/3] -/
theorem implicitLevel_le {level : Nat} (h : level ≤ maxDepth) (type : BidiClass) : implicitLevel level type ≤ maxDepth + 1 := by
  have hd : maxDepth = 125 := rfl
  rw [hd] at h ⊢
  by_cases he : level % 2 = 0
  · have : level ≤ 124 := by omega
    have hl : directionOf level = .left := by simp [directionOf, he]
    simp only [implicitLevel, hl]
    split <;> first | omega | simp_all
  · have hl : directionOf level = .right := by simp [directionOf, he]
    simp only [implicitLevel, hl]
    split <;> first | omega | simp_all

/-- What holds of each character that X9 leaves holds of the first one of each level run. -/
theorem first_of_levelRuns {P : Item → Prop} {items : List Item} (h : ∀ item ∈ items, P item) (paragraph : Nat) : ∀ run ∈ levelRuns paragraph items, P run.first := by
  have from' (items : List Item) (h : ∀ item ∈ items, P item) (done : List Run) (hd : ∀ run ∈ done, P run.first) (before : Nat) (first : Item) (hf : P first) (others : List Item) :
      ∀ run ∈ runsFrom paragraph done before first others items, P run.first := by
    induction items generalizing done before first others with
    | nil => simpa [runsFrom, or_imp, forall_and] using ⟨hd, hf⟩
    | cons item items ih =>
      rw [runsFrom]
      split
      · exact ih (fun one ho => h one (by simp [ho])) done hd before first hf _
      · refine ih (fun one ho => h one (by simp [ho])) _ (fun run hr => ?_) _ item (h item (by simp)) _
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hf
        · exact hd run hr
  cases items with
  | nil => simp [levelRuns]
  | cons item items => exact from' items (fun one ho => h one (by simp [ho])) [] (by simp) paragraph item (h item (by simp)) []

/-- What holds of each level run holds of those of every sequence. -/
theorem runs_of_sequencesFrom {P : Run → Prop} {runs : List Run} (h : ∀ run ∈ runs, P run) {done waiting : List (List Run)} (hd : ∀ own ∈ done, ∀ run ∈ own, P run) (hw : ∀ own ∈ waiting, ∀ run ∈ own, P run) :
    ∀ own ∈ sequencesFrom done waiting runs, ∀ run ∈ own, P run := by
  induction runs generalizing done waiting with
  | nil =>
    intro own ho
    rcases List.mem_append.1 ho with ho | ho
    · exact hd own (by simpa using ho)
    · exact hw own ho
  | cons run runs ih =>
    have hr := h run (by simp)
    have ih := fun {done waiting} => ih (fun one ho => h one (by simp [ho])) (done := done) (waiting := waiting)
    have more {all : List (List Run)} {own : List Run} (ha : ∀ own ∈ all, ∀ run ∈ own, P run) (ho : ∀ run ∈ own, P run) : ∀ one ∈ own :: all, ∀ run ∈ one, P run := by
      intro one h
      rcases List.mem_cons.1 h with rfl | h
      · exact ho
      · exact ha one h
    have single : ∀ one ∈ [run], P one := by simpa using hr
    have goes {own : List Run} {waiting : List (List Run)} (ho : ∀ one ∈ own, P one) (hw : ∀ own ∈ waiting, ∀ run ∈ own, P run) :
        ∀ one ∈ (if isIsolateInitiator run.last.original then sequencesFrom done (own :: waiting) runs else sequencesFrom (own :: done) waiting runs), ∀ run ∈ one, P run := by
      split
      · exact ih hd (more hw ho)
      · exact ih (more hd ho) hw
    cases hp : run.first.original == .PDI with
    | false => simpa only [sequencesFrom, hp] using goes single hw
    | true => cases waiting with
      | nil => simpa only [sequencesFrom, hp] using goes single hw
      | cons last waiting =>
        have hl : ∀ one ∈ run :: last, P one := by
          intro one h
          rcases List.mem_cons.1 h with rfl | h
          · exact hr
          · exact hw last (List.mem_cons_self ..) one h
        simpa only [sequencesFrom, hp] using goes hl fun own ho => hw own (List.mem_cons_of_mem _ ho)

/-- spec 061 FR20: no character of a paragraph is above level 126, whatever its text and its formatting characters are. [UAX #9: 3.3.6/requirement-1/4] -/
theorem resolvedLevels_le (db : Database) (digits : Option BidiClass) {level : Nat} (h : level ≤ maxDepth) (text : List (Nat × BidiClass)) : ∀ own ∈ resolvedLevels db digits level text, ∀ n ∈ own, n ≤ maxDepth + 1 := by
  have hi : ∀ item ∈ itemsOf text (explicitLevels level [] (.start level) (text.map (·.2))), item.level ≤ maxDepth := by
    intro item hm
    obtain ⟨⟨⟨⟨point, original⟩, own⟩, place⟩, hz, he⟩ := List.mem_filterMap.1 hm
    have ho := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hz)).2
    cases own with
    | none => simp at he
    | some own =>
      obtain rfl := Option.some.inj he
      exact explicitLevels_le h (text.map (·.2)) (by simp) (s := .start level) ⟨h, by simp [State.start]⟩ _ ho own rfl
  have hs : ∀ s ∈ sequences level (itemsOf text (explicitLevels level [] (.start level) (text.map (·.2)))), s.level ≤ maxDepth := by
    intro s hm
    obtain ⟨runs, hr, he⟩ := List.mem_filterMap.1 hm
    have hl := runs_of_sequencesFrom (P := fun run => run.first.level ≤ maxDepth) (first_of_levelRuns hi level) (by simp) (by simp) runs hr
    cases runs with
    | nil => simp [sequenceOf] at he
    | cons last runs =>
      obtain rfl := Option.some.inj he
      exact hl last (by simp)
  have one (own : List (Nat × Nat)) (ho : ∀ c ∈ own, c.2 ≤ maxDepth + 1) (levels : Array (Option Nat)) (hl : ∀ own ∈ levels, ∀ n ∈ own, n ≤ maxDepth + 1) :
      ∀ one ∈ own.foldl (fun levels (place, own) => levels.setIfInBounds place (some own)) levels, ∀ n ∈ one, n ≤ maxDepth + 1 := by
    induction own generalizing levels with
    | nil => exact hl
    | cons c own ih =>
      refine ih (fun d hd => ho d (by simp [hd])) _ fun one hm => ?_
      rcases Array.mem_or_eq_of_mem_setIfInBounds hm with hm | rfl
      · exact hl one hm
      · simpa using ho c (by simp)
  have all (rows : List Sequence) (hr : ∀ s ∈ rows, s.level ≤ maxDepth) (levels : Array (Option Nat)) (hl : ∀ own ∈ levels, ∀ n ∈ own, n ≤ maxDepth + 1) :
      ∀ one ∈ rows.foldl (fun levels s => (resolveSequence db digits s).foldl (fun levels (place, own) => levels.setIfInBounds place (some own)) levels) levels, ∀ n ∈ one, n ≤ maxDepth + 1 := by
    induction rows generalizing levels with
    | nil => exact hl
    | cons s rows ih =>
      refine ih (fun t ht => hr t (by simp [ht])) _ (one _ (fun c hc => ?_) _ hl)
      obtain ⟨⟨item, type⟩, _, rfl⟩ := List.mem_map.1 hc
      exact implicitLevel_le (hr s (by simp)) type
  intro own ho
  exact all _ hs _ (by simp) own (Array.mem_toList_iff.1 ho)

/-- spec 061 FR3, FR20: no character of a text is above level 126, whatever markup or a protocol puts into it. -/
theorem levelsOf_le (db : Database) (protocol : Protocol) (text : List Piece) : ∀ own ∈ (levelsOf db protocol text).levels, ∀ n ∈ own, n ≤ maxDepth + 1 := by
  intro own ho
  obtain ⟨⟨paragraph, level, levels⟩, hp, hl⟩ := List.mem_flatMap.1 ho
  obtain ⟨paragraph, _, he⟩ := List.mem_map.1 hp
  obtain ⟨⟨piece, own⟩, hz, rfl⟩ := List.mem_map.1 hl
  have hm := (List.of_mem_zip (List.mem_filter.1 hz).1).2
  obtain ⟨rfl, hr⟩ := Prod.mk.inj he
  rw [← (Prod.mk.inj hr).2] at hm
  have hd (direction : Direction) : direction.level ≤ maxDepth := by cases direction <;> decide
  have hb (types : List BidiClass) (direction : Direction) : paragraphLevel types direction.level ≤ maxDepth := by
    rw [paragraphLevel]
    split
    · decide
    · decide
    · exact hd direction
  have hlevel (types : List BidiClass) : (match protocol.base with | .is direction => direction.level | .auto default => paragraphLevel types default.level) ≤ maxDepth := by
    split
    · exact hd _
    · exact hb types _
  simp only at hm
  split at hm
  all_goals
    rcases List.mem_append.1 hm with hm | hm
    · exact resolvedLevels_le db _ (hlevel _) _ own (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    · exact resolvedLevels_le db _ (hlevel _) _ own (List.mem_of_mem_drop (List.mem_of_mem_drop hm))

/-! ## A level for each character -/

theorem length_scanFrom {σ α β : Type} (step : σ → α → β × σ) (done : List β) (seen : σ) (list : List α) : (scanFrom step done seen list).length = done.length + list.length := by
  induction list generalizing done seen with
  | nil => simp [scanFrom]
  | cons a list ih => simp [scanFrom, ih, Nat.add_assoc, Nat.add_comm 1]

theorem length_scan {σ α β : Type} (step : σ → α → β × σ) (seen : σ) (list : List α) : (scan step seen list).length = list.length := by simp [scan, length_scanFrom]

theorem length_scanBack {σ α β : Type} (step : σ → α → β × σ) (seen : σ) (list : List α) : (scanBack step seen list).length = list.length := by simp [scanBack, length_scan]

/-- spec 061 FR20: L1 gives each character of a line one level, and takes none away. -/
theorem length_lineLevels (line : List (BidiClass × Option Nat × Nat)) : (lineLevels line).length = line.length := length_scanBack ..

theorem length_resolvedLevels (db : Database) (digits : Option BidiClass) (level : Nat) (text : List (Nat × BidiClass)) : (resolvedLevels db digits level text).length = text.length := by
  have one (own : List (Nat × Nat)) (levels : Array (Option Nat)) : (own.foldl (fun levels (place, own) => levels.setIfInBounds place (some own)) levels).size = levels.size := by
    induction own generalizing levels with
    | nil => rfl
    | cons c own ih => simp [ih]
  have all (rows : List Sequence) (levels : Array (Option Nat)) :
      (rows.foldl (fun levels s => (resolveSequence db digits s).foldl (fun levels (place, own) => levels.setIfInBounds place (some own)) levels) levels).size = levels.size := by
    induction rows generalizing levels with
    | nil => rfl
    | cons s rows ih => rw [List.foldl_cons, ih, one]
  simp [resolvedLevels, all]

/-- The paragraphs of a text are all of it, one behind the other. -/
theorem flatten_paragraphsFrom {α : Type} (isEnd : α → Option α → Bool) (through : List (List α)) (done text : List α) : (paragraphsFrom isEnd through done text).flatten = through.reverse.flatten ++ done.reverse ++ text := by
  induction text generalizing through done with
  | nil => cases done <;> simp [paragraphsFrom]
  | cons c text ih => rw [paragraphsFrom]; split <;> simp [ih]

theorem length_paragraphLevels (db : Database) (protocol : Protocol) (text : List Piece) : (paragraphLevels db protocol text).2.length = text.length := by
  have around (type : Option BidiClass) : (type.toList.map fun t => ((0, t) : Nat × BidiClass)).length = type.toList.length := by simp
  simp only [paragraphLevels]
  split
  next _ h =>
    have hn : text ≠ [] := by rintro rfl; simp at h
    have : 0 < text.length := List.length_pos_iff.2 hn
    simp only [List.length_append, List.length_take, List.length_drop, length_resolvedLevels, List.length_map, List.length_dropLast]
    omega
  next =>
    simp only [List.length_append, List.length_take, List.length_drop, length_resolvedLevels, List.length_map, List.length_nil]
    omega

/-- spec 061 FR20: a text has one level for each of its characters, or the word that X9 removes it, whatever a protocol puts in front of it, behind it or into it. [UAX #9: 3.3.1/prose-1/1 to 4] -/
theorem length_levelsOf (db : Database) (protocol : Protocol) (text : List Piece) : (levelsOf db protocol text).levels.length = (text.filter Piece.isCharacter).length := by
  have one (own : List Piece) (levels : List (Option Nat)) (h : levels.length = own.length) : (((own.zip levels).filter (·.1.isCharacter)).map (·.2)).length = (own.filter Piece.isCharacter).length := by
    induction own generalizing levels with
    | nil => simp
    | cons c own ih => match levels, h with
      | level :: levels, h =>
        have := ih levels (by simpa using h)
        simp only [List.length_map] at this
        cases hc : c.isCharacter <;> simp [hc, this]
  have all (rows : List (List Piece)) :
      ((rows.map fun own => (own, paragraphLevels db protocol own)).flatMap fun (own, _, levels) => ((own.zip levels).filter (·.1.isCharacter)).map (·.2)).length = (rows.flatten.filter Piece.isCharacter).length := by
    induction rows with
    | nil => rfl
    | cons own rows ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.flatten_cons, List.filter_append]
      rw [one own _ (length_paragraphLevels db protocol own), ih]
  rw [levelsOf]
  simp only
  rw [all, flatten_paragraphsFrom]
  simp

end Unicode.Bidi
