import Unicode.Normalization.Data

/-!
# The Stream-Safe Text Process gives texts in Stream-Safe Text Format (UAX #15 §13)

What the process gives is in the format (`isStreamSafe_streamSafe`), and so are all of its normalization forms
(`isStreamSafe_normalize`). All that counts is which characters are starters. The canonical ordering does not change that at any
place, and no character is decomposed to more than 30.
-/

namespace Unicode.Database

/-! ## Which characters are starters -/

/-- The most in a row that are not true, after `now` of them. -/
def longestRun : (now : Nat) → List Bool → Nat
  | now, [] => now
  | now, true :: rest => max now (longestRun 0 rest)
  | now, false :: rest => longestRun (now + 1) rest

/-- How many at the end are not true, after `now` of them. -/
def lastRun : (now : Nat) → List Bool → Nat
  | now, [] => now
  | _, true :: rest => lastRun 0 rest
  | now, false :: rest => lastRun (now + 1) rest

/-- How many at the beginning are not true. -/
def firstRun (starters : List Bool) : Nat := (starters.takeWhile (!·)).length

theorem firstRun_le (starters : List Bool) : firstRun starters ≤ starters.length := (List.takeWhile_sublist _).length_le

theorem firstRun_append (a b : List Bool) : firstRun (a ++ b) = if a.any id then firstRun a else a.length + firstRun b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    unfold firstRun at ih ⊢
    cases x with
    | true => simp
    | false =>
      simp only [List.cons_append, List.takeWhile_cons, Bool.not_false, ite_true, List.length_cons, List.any_cons, id,
          Bool.false_or]
      rw [ih]; split <;> omega

/-- What step 3.4 of the process counts. -/
theorem lastRun_eq (now : Nat) (starters : List Bool) :
    lastRun now starters = if starters.any id then firstRun starters.reverse else now + starters.length := by
  induction starters generalizing now with
  | nil => rfl
  | cons x rest ih =>
    rw [List.reverse_cons, firstRun_append]
    cases x with
    | true =>
      rw [lastRun, ih]
      cases h : rest.any id <;> simp [h, firstRun]
    | false =>
      rw [lastRun, ih]
      cases h : rest.any id <;> simp [h, firstRun]; omega

theorem lastRun_le {most now : Nat} {starters : List Bool} (h : now + firstRun starters ≤ most) (hl : starters.length ≤ most) :
    lastRun now starters ≤ most := by
  induction starters generalizing now with
  | nil => show now ≤ most; omega
  | cons x rest ih =>
    simp only [List.length_cons] at hl
    cases x with
    | true => exact ih (by have := firstRun_le rest; omega) (by omega)
    | false => refine ih ?_ (by omega); simp only [firstRun, List.takeWhile_cons] at h ⊢; simp at h; omega

theorem longestRun_append {most now : Nat} {a b : List Bool} (h : now + firstRun a ≤ most) (hl : a.length ≤ most)
    (hb : longestRun (lastRun now a) b ≤ most) : longestRun now (a ++ b) ≤ most := by
  induction a generalizing now with
  | nil => exact hb
  | cons x rest ih =>
    simp only [List.length_cons] at hl
    cases x with
    | true =>
      refine Nat.max_le.2 ⟨by omega, ih ?_ (by omega) hb⟩
      have := firstRun_le rest; omega
    | false => refine ih ?_ (by omega) hb; simp only [firstRun, List.takeWhile_cons] at h ⊢; simp at h; omega

variable (db : Database)

theorem longestMarks_eq (now : Nat) (text : List Nat) : db.longestMarks now text = longestRun now (text.map db.isStarter) := by
  induction text generalizing now with
  | nil => rfl
  | cons c rest ih =>
    rw [longestMarks, List.map_cons]
    cases db.isStarter c <;> simp only [longestRun, ih]

theorem map_isStarter_insert (a : Nat) (rest : List Nat) : (db.insert a rest).map db.isStarter = (a :: rest).map db.isStarter :=
    by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    rw [insert]
    split
    · next h =>
      have h := db.isReorderable_iff.1 h
      have ha : db.isStarter a = false := by
        rw [Bool.eq_false_iff]; intro hs; have : db.canonicalCombiningClass a = 0 := Nat.eq_of_beq_eq_true hs; omega
      have hb : db.isStarter b = false := by
        rw [Bool.eq_false_iff]; intro hs; have : db.canonicalCombiningClass b = 0 := Nat.eq_of_beq_eq_true hs; omega
      rw [List.map_cons, ih]; simp [ha, hb]
    · rfl

/-- The canonical ordering has a starter at each place where there was one, and at no other. -/
theorem map_isStarter_order (text : List Nat) : (db.order text).map db.isStarter = text.map db.isStarter := by
  induction text with
  | nil => rfl
  | cons a rest ih => rw [order, map_isStarter_insert, List.map_cons, ih, List.map_cons]

/-! ## The process -/

/-- Which characters are starters in what a character is decomposed to by the compatibility mappings. -/
def startersOf (c : Nat) : List Bool := (db.decompose true c).map db.isStarter

theorem map_isStarter_nfkd (text : List Nat) :
    (db.normalize .nfkd text).map db.isStarter = text.flatMap db.startersOf := by
  show (db.order (text.flatMap (db.decompose true))).map _ = _
  rw [map_isStarter_order, List.map_flatMap]; rfl

variable {db}

/-- What the process asks of the data of a version. -/
structure IsStreamable (db : Database) : Prop where
  /-- What a character is decomposed to is short, also in NFKD, whose rows of non-starters are the longest of all forms. -/
  length_le (c : Nat) : (db.decompose true c).length ≤ 30
  /-- U+034F is a starter that is not decomposed. -/
  ofJoiner : db.decompose true graphemeJoiner = [graphemeJoiner] ∧ db.isStarter graphemeJoiner = true

theorem IsStreamable.streamSafeAfter (h : db.IsStreamable) {count : Nat} (hc : count ≤ 30) (text : List Nat) :
    longestRun count ((db.streamSafeAfter count text).flatMap db.startersOf) ≤ 30 := by
  have hj : db.startersOf graphemeJoiner = [true] := by rw [startersOf, h.ofJoiner.1]; simp [h.ofJoiner.2]
  induction text generalizing count with
  | nil => exact hc
  | cons c rest ih =>
    have hl : (db.startersOf c).length ≤ 30 := by rw [startersOf, List.length_map]; exact h.length_le c
    have hs : (db.normalize .nfkd [c]).map db.isStarter = db.startersOf c := by rw [map_isStarter_nfkd]; simp
    -- The counts of the process are those of the starters.
    have marks (s : List Nat) : db.initialMarks s = firstRun (s.map db.isStarter) := by
      rw [firstRun, List.takeWhile_map, List.length_map]; rfl
    have next (count : Nat) : db.marksAfter count (db.normalize .nfkd [c]) = lastRun count (db.startersOf c) := by
      rw [lastRun_eq, ← hs, marksAfter, marks, List.map_reverse, List.length_map, List.any_map, show id ∘ db.isStarter =
          db.isStarter from rfl]
      cases (db.normalize .nfkd [c]).any db.isStarter <;> rfl
    have hf := firstRun_le (db.startersOf c)
    rw [Database.streamSafeAfter]
    dsimp only
    rw [marks, hs, next, next]
    split
    · rw [List.flatMap_cons, List.flatMap_cons, hj]
      exact Nat.max_le.2 ⟨hc, longestRun_append (a := db.startersOf c) (by omega) hl (ih (lastRun_le (by omega) hl))⟩
    · next hfull =>
      have hfull : ¬ 30 < count + firstRun (db.startersOf c) := fun h => by rw [Nat.blt_eq.mpr h] at hfull; cases hfull
      rw [List.flatMap_cons]
      exact longestRun_append (by omega) hl (ih (lastRun_le (by omega) hl))

theorem firstRun_le_longestRun (starters : List Bool) (now : Nat) : now + firstRun starters ≤ longestRun now starters := by
  induction starters generalizing now with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    cases x with
    | true => simp only [firstRun, longestRun]; simp; omega
    | false => have := ih (now + 1); simp only [firstRun, longestRun, List.takeWhile_cons] at this ⊢; simp at this ⊢; omega

theorem longestRun_append_left (now : Nat) (a b : List Bool) : now + firstRun a ≤ longestRun now (a ++ b) := by
  refine Nat.le_trans ?_ (firstRun_le_longestRun (a ++ b) now)
  rw [firstRun_append]; split
  · exact Nat.le_refl _
  · have := firstRun_le a; omega

theorem lastRun_le_longestRun (now : Nat) (a b : List Bool) : longestRun (lastRun now a) b ≤ longestRun now (a ++ b) := by
  induction a generalizing now with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    cases x with
    | true => exact Nat.le_trans (ih 0) (Nat.le_max_right ..)
    | false => exact ih (now + 1)

/-- The process leaves a text in the format as it is. -/
theorem streamSafeAfter_of_le {count : Nat} {text : List Nat} (h : longestRun count (text.flatMap db.startersOf) ≤ 30) :
    db.streamSafeAfter count text = text := by
  induction text generalizing count with
  | nil => rfl
  | cons c rest ih =>
    have hs : (db.normalize .nfkd [c]).map db.isStarter = db.startersOf c := by rw [map_isStarter_nfkd]; simp
    have marks (s : List Nat) : db.initialMarks s = firstRun (s.map db.isStarter) := by
      rw [firstRun, List.takeWhile_map, List.length_map]; rfl
    have next (count : Nat) : db.marksAfter count (db.normalize .nfkd [c]) = lastRun count (db.startersOf c) := by
      rw [lastRun_eq, ← hs, marksAfter, marks, List.map_reverse, List.length_map, List.any_map, show id ∘ db.isStarter =
          db.isStarter from rfl]
      cases (db.normalize .nfkd [c]).any db.isStarter <;> rfl
    rw [List.flatMap_cons] at h
    have h1 := longestRun_append_left count (db.startersOf c) (rest.flatMap db.startersOf)
    have h2 := lastRun_le_longestRun count (db.startersOf c) (rest.flatMap db.startersOf)
    rw [Database.streamSafeAfter]
    dsimp only
    rw [marks, hs, next, next]
    split
    · next hfull => have : 30 < count + firstRun (db.startersOf c) := Nat.blt_eq.mp hfull; omega
    · rw [ih (by omega)]

theorem streamSafe_of_isStreamSafe {text : List Nat} (h : db.isStreamSafe text = true) : db.streamSafe text = text := by
  rw [Database.isStreamSafe, longestMarks_eq, map_isStarter_nfkd, decide_eq_true_iff] at h
  exact streamSafeAfter_of_le h

theorem IsStreamable.isStreamSafe (h : db.IsStreamable) (text : List Nat) : db.isStreamSafe (db.streamSafe text) = true := by
  rw [Database.isStreamSafe, longestMarks_eq, map_isStarter_nfkd, decide_eq_true_iff]
  exact h.streamSafeAfter (Nat.zero_le _) text

/-! ## The data of the versions -/

/-- How long the full decompositions of the characters of a mapping are together. -/
def lengthOf (db : Database) : (text : List Nat) → Nat
  | [] => 0
  | c :: rest => match db.isAlone c with
    | true => Nat.add 1 (lengthOf db rest)
    | false => Nat.add (db.decomposeWith true 2 c).length (lengthOf db rest)

/-- What is checked of a mapping. Most have only characters without a mapping, and are as long as they are. -/
def isShort (db : Database) (text : List Nat) : Bool :=
  text.all (ofNumber db.isAlone) && Nat.ble text.length 30 || Nat.ble (db.lengthOf text) 30

def mappingsAreShort (db : Database) : Bool :=
  db.decompositionMappingTable.check (fun _ number => db.isShort (textOf number)) && db.isAlone graphemeJoiner &&
    db.isStarter graphemeJoiner

set_option maxRecDepth 4000 in
theorem mappings_are_short : ∀ db ∈ editions, db.mappingsAreShort = true := of_editions (by decide +kernel) (by decide +kernel)

theorem lengthOf_eq (text : List Nat) : db.lengthOf text = (text.flatMap (db.decomposeWith true 2)).length := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    rw [lengthOf, List.flatMap_cons, List.length_append, ih]
    split
    · next h => rw [decomposeWith_of_none (mapping?_of_isAlone h _)]; rfl
    · rfl

theorem lengthOf_of_isAlone {text : List Nat} (h : text.all db.isAlone = true) : db.lengthOf text = text.length := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [lengthOf, h.1, ih h.2]
    exact Nat.add_comm 1 rest.length

theorem lengthOf_le_of_isShort {text : List Nat} (h : db.isShort text = true) : db.lengthOf text ≤ 30 := by
  rw [isShort, Bool.or_eq_true, Bool.and_eq_true, funext (ofNumber_eq db.isAlone)] at h
  rcases h with ⟨h1, h2⟩ | h
  · rw [lengthOf_of_isAlone h1]; exact Nat.le_of_ble_eq_true h2
  · exact Nat.le_of_ble_eq_true h

theorem editions_are_streamable {db : Database} (h : db ∈ editions) : db.IsStreamable := by
  have hr := mappings_are_right db h
  simp only [mappingsAreRight, Bool.and_eq_true] at hr
  obtain ⟨⟨hd, hl⟩, _⟩ := hr
  have hm := mappings_are_short db h
  simp only [mappingsAreShort, Bool.and_eq_true] at hm
  obtain ⟨⟨hm, hj⟩, hj'⟩ := hm
  refine ⟨fun c => ?_, decompose_of_none (mapping?_of_isAlone hj _), hj'⟩
  show (db.decomposeWith true (2 + 1) c).length ≤ 30
  rw [decomposeWith]
  unfold mapping?
  cases hh : Hangul.mapping? c with
  | some text =>
    -- An LV syllable has two jamo, and an LVT syllable one more.
    have hj := jamo_are_alone db h
    simp only [jamoAreAlone, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hj
    obtain ⟨⟨hl, hv⟩, ht⟩ := hj
    have alone {d : Nat} (hd : db.isAlone d = true) (depth : Nat) : db.decomposeWith true depth d = [d] :=
      decomposeWith_of_none (mapping?_of_isAlone hd _) depth
    obtain ⟨i, _, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := Hangul.mapping?_iff.1 hh
    · simp [alone (hl (i / 588) (by omega)), alone (hv (i % 588 / 28) (by omega))]
    · have hs : db.decomposeWith true 2 (0xAC00 + i / 28 * 28) = [0x1100 + i / 588, 0x1161 + i % 588 / 28] := by
        rw [decomposeWith, mapping?, Hangul.mapping?_iff.2 ⟨i / 28 * 28, rfl, by omega, .inl ⟨by omega, by
          rw [show i / 28 * 28 / 588 = i / 588 by omega, show i / 28 * 28 % 588 / 28 = i % 588 / 28 by omega]⟩⟩]
        simp [alone (hl (i / 588) (by omega)), alone (hv (i % 588 / 28) (by omega))]
      simp [hs, alone (ht (i % 28) (by omega))]
  | none =>
    by_cases hn : db.decompositionMappingTable.get c = 0
    · rw [sequence_eq_none hn]; exact show 1 ≤ 30 by omega
    · rw [sequence_eq hn]
      dsimp only
      cases (db.decompositionType c).isApplied true with
      | true =>
        have := lengthOf_le_of_isShort (Table.check_spec hd hl hm hn)
        rwa [lengthOf_eq] at this
      | false => exact show 1 ≤ 30 by omega

/-- spec 061 FR2: what the process gives is in the format (UAX #15 §13). It is so of code points that are not assigned as well. [UAX #15: 4/requirement-5/2] -/
theorem isStreamSafe_streamSafe {db : Database} (h : db ∈ editions) (text : List Nat) :
    db.isStreamSafe (db.streamSafe text) = true :=
  (editions_are_streamable h).isStreamSafe text

/-- spec 061 FR2: a text is in the format exactly when any of its normalization forms is, so those of the result are too (UAX #15
§13). -/
theorem isStreamSafe_normalize {db : Database} (h : db ∈ editions) (form : Form) (text : List Nat) :
    db.isStreamSafe (db.normalize form text) = db.isStreamSafe text := by
  rw [Database.isStreamSafe, normalize_normalize h, Database.isStreamSafe]
  cases form <;> rfl

end Unicode.Database
